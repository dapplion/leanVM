//! Threads that the process keeps for signing, so that a signature does not wait for threads to start: [`run`] shares
//! a call's work with the free ones.
//!
//! Signing puts values derived from a key's seed on the stacks and in the vector registers of the threads that sign.
//! A thread overwrites both after each call's work, and a call its caller's before it returns ([`scrub`]), so that no
//! thread keeps a secret value once the call has returned.

use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, OnceLock, PoisonError};

/// The work of a call: each thread `id` of the call runs `work(id)`, the caller `0`.
type Work = dyn Fn(usize) + Sync;

/// The bytes of stack below its caller that [`scrub`] overwrites: more than signing uses, which `stack_used` measures.
const WIPE_BYTES: usize = 64 * 1024;

/// The stack of a thread of the pool.
const STACK_BYTES: usize = 2 * 1024 * 1024;

/// Locks are taken in this order: `Pool::shares`, then a call's `Call::left`. A worker's `Worker::task` is never held
/// with another.
struct Pool {
    workers: Vec<Worker>,
    shares: Mutex<Shares>,
}

/// What the threads of the pool may take.
struct Shares {
    /// Which workers have no part.
    free: Vec<bool>,
    /// The calls that would take more threads, oldest first.
    wanting: Vec<Wanting>,
}

struct Worker {
    task: Mutex<Option<Part>>,
    /// Signalled when the worker gets a part.
    wake: Condvar,
}

/// Part `id` of a call: `work(id)`.
#[derive(Clone)]
struct Part {
    work: *const Work,
    id: usize,
    call: Arc<Call>,
}

// SAFETY: `work` is `Sync`, and [`run`] returns only once every part of the call is done with it.
unsafe impl Send for Part {}

/// A call that would take more threads: its next part, and how many threads it may have.
struct Wanting {
    next: Part,
    threads: usize,
}

/// A call's count of the parts on the pool's threads not done yet.
struct Call {
    left: Mutex<usize>,
    done: Condvar,
    panicked: AtomicBool,
}

fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

/// The pool, started on first use: a thread for each CPU the process may run on but one, which the caller is. `None`
/// if no thread could be started, and calls run on their caller alone.
fn pool() -> Option<&'static Pool> {
    static POOL: OnceLock<Option<&'static Pool>> = OnceLock::new();
    *POOL.get_or_init(|| {
        let workers = std::thread::available_parallelism().map_or(1, usize::from) - 1;
        let pool: &'static Pool = Box::leak(Box::new(Pool {
            workers: (0..workers)
                .map(|_| Worker {
                    task: Mutex::new(None),
                    wake: Condvar::new(),
                })
                .collect(),
            shares: Mutex::new(Shares {
                free: vec![false; workers],
                wanting: Vec::new(),
            }),
        }));
        let mut started = 0;
        for index in 0..workers {
            let spawned = std::thread::Builder::new()
                .name(format!("lean-xmss-{index}"))
                .stack_size(STACK_BYTES)
                .spawn(move || work_loop(pool, index));
            if spawned.is_err() {
                break;
            }
            started += 1;
        }
        lock(&pool.shares).free[..started].fill(true);
        (started > 0).then_some(pool)
    })
}

/// Runs `work` over up to `threads` threads: `work(0)` on the caller, and `work(1)` up to `work(k)` on the first `k`
/// free threads of the pool, `k` at most `threads - 1`. A thread that becomes free while the call runs takes its next
/// part, until one of its parts has returned: so `work` must return only once the call has no work left that another
/// part would take. Returns once every part has returned, each thread of the pool having wiped what its part left on
/// its stack and in its registers. The caller's own part is its caller's to scrub.
///
/// # Panics
///
/// If a part panics, once every part has returned.
pub(crate) fn run(threads: usize, work: &(dyn Fn(usize) + Sync)) {
    let call = Arc::new(Call {
        left: Mutex::new(0),
        done: Condvar::new(),
        panicked: AtomicBool::new(false),
    });
    // SAFETY: only the lifetime is erased. The parts use `work` until they count themselves done, and `wait` below
    // returns, even when `work(0)` panics, only once each has.
    let work_ptr: *const Work = unsafe { std::mem::transmute::<*const (dyn Fn(usize) + Sync + '_), *const Work>(work) };
    let part = |id| Part {
        work: work_ptr,
        id,
        call: call.clone(),
    };
    let pool = pool().filter(|_| threads > 1);
    if let Some(pool) = pool {
        let mut shares = lock(&pool.shares);
        let claimed: Vec<usize> = (0..shares.free.len())
            .filter(|&worker| shares.free[worker])
            .take(threads - 1)
            .collect();
        for &worker in &claimed {
            shares.free[worker] = false;
        }
        *lock(&call.left) = claimed.len();
        if claimed.len() + 1 < threads {
            shares.wanting.push(Wanting {
                next: part(claimed.len() + 1),
                threads,
            });
        }
        drop(shares);
        for (id, worker) in claimed.into_iter().enumerate() {
            give(&pool.workers[worker], part(id + 1));
        }
    }
    struct Wait<'a>(Option<&'static Pool>, &'a Arc<Call>);
    impl Drop for Wait<'_> {
        fn drop(&mut self) {
            if let Some(pool) = self.0 {
                stop_sharing(&mut lock(&pool.shares), self.1);
            }
            let mut left = lock(&self.1.left);
            while *left > 0 {
                left = self.1.done.wait(left).unwrap_or_else(PoisonError::into_inner);
            }
        }
    }
    let wait = Wait(pool, &call);
    work(0);
    drop(wait);
    if call.panicked.load(Ordering::Relaxed) {
        panic!("a thread signing for this call panicked");
    }
}

/// Takes `call` off the calls that would take more threads.
fn stop_sharing(shares: &mut Shares, call: &Arc<Call>) {
    shares.wanting.retain(|wanting| !Arc::ptr_eq(&wanting.next.call, call));
}

/// The next part of the oldest call that would take more threads, counted on its call.
fn take_wanted(shares: &mut Shares) -> Option<Part> {
    let wanting = shares.wanting.first_mut()?;
    let part = wanting.next.clone();
    *lock(&part.call.left) += 1;
    wanting.next.id += 1;
    if wanting.next.id >= wanting.threads {
        shares.wanting.remove(0);
    }
    Some(part)
}

fn give(worker: &Worker, part: Part) {
    *lock(&worker.task) = Some(part);
    worker.wake.notify_one();
}

impl Pool {
    /// The next part `worker` is given.
    fn wait_for_part(&self, worker: &Worker) -> Part {
        let mut task = lock(&worker.task);
        loop {
            if let Some(part) = task.take() {
                return part;
            }
            task = worker.wake.wait(task).unwrap_or_else(PoisonError::into_inner);
        }
    }
}

fn work_loop(pool: &'static Pool, index: usize) {
    let worker = &pool.workers[index];
    let mut part = pool.wait_for_part(worker);
    loop {
        // SAFETY: see `Part`.
        let work = unsafe { &*part.work };
        let id = part.id;
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| work(id)));
        scrub();
        if result.is_err() {
            part.call.panicked.store(true, Ordering::Relaxed);
        }
        let next = {
            let mut shares = lock(&pool.shares);
            // The call has no work left for another part.
            stop_sharing(&mut shares, &part.call);
            let next = take_wanted(&mut shares);
            if next.is_none() {
                shares.free[index] = true;
            }
            next
        };
        let mut left = lock(&part.call.left);
        *left -= 1;
        if *left == 0 {
            part.call.done.notify_one();
        }
        drop(left);
        part = match next {
            Some(next) => next,
            None => pool.wait_for_part(worker),
        };
    }
}

/// Overwrites [`WIPE_BYTES`] of the stack below its caller's frame, where the functions that the caller called kept
/// their values, and the vector registers.
#[inline(never)]
pub(crate) fn scrub() {
    #[cfg(test)]
    if KEEP_STACKS.load(Ordering::Relaxed) {
        return;
    }
    let mut stack = [0u8; WIPE_BYTES];
    // The zeros must be stored: the call may read them.
    std::hint::black_box(&mut stack);
    zero_vector_registers();
}

/// Makes [`scrub`] do nothing, for the test that shows that without it the stacks keep secret values.
#[cfg(test)]
pub(crate) static KEEP_STACKS: AtomicBool = AtomicBool::new(false);

#[cfg(target_arch = "x86_64")]
fn zero_vector_registers() {
    // SAFETY: the instructions only clear registers that the asm block declares it clobbers.
    unsafe {
        if std::arch::is_x86_feature_detected!("avx") {
            std::arch::asm!(
                "vzeroall",
                out("ymm0") _, out("ymm1") _, out("ymm2") _, out("ymm3") _,
                out("ymm4") _, out("ymm5") _, out("ymm6") _, out("ymm7") _,
                out("ymm8") _, out("ymm9") _, out("ymm10") _, out("ymm11") _,
                out("ymm12") _, out("ymm13") _, out("ymm14") _, out("ymm15") _,
            );
        } else {
            std::arch::asm!(
                "xorps xmm0, xmm0", "xorps xmm1, xmm1", "xorps xmm2, xmm2", "xorps xmm3, xmm3",
                "xorps xmm4, xmm4", "xorps xmm5, xmm5", "xorps xmm6, xmm6", "xorps xmm7, xmm7",
                "xorps xmm8, xmm8", "xorps xmm9, xmm9", "xorps xmm10, xmm10", "xorps xmm11, xmm11",
                "xorps xmm12, xmm12", "xorps xmm13, xmm13", "xorps xmm14, xmm14", "xorps xmm15, xmm15",
                out("xmm0") _, out("xmm1") _, out("xmm2") _, out("xmm3") _,
                out("xmm4") _, out("xmm5") _, out("xmm6") _, out("xmm7") _,
                out("xmm8") _, out("xmm9") _, out("xmm10") _, out("xmm11") _,
                out("xmm12") _, out("xmm13") _, out("xmm14") _, out("xmm15") _,
            );
        }
    }
}

#[cfg(target_arch = "aarch64")]
fn zero_vector_registers() {
    // SAFETY: the instructions only clear registers that the asm block declares it clobbers.
    unsafe {
        std::arch::asm!(
            "movi v0.16b, #0", "movi v1.16b, #0", "movi v2.16b, #0", "movi v3.16b, #0",
            "movi v4.16b, #0", "movi v5.16b, #0", "movi v6.16b, #0", "movi v7.16b, #0",
            "movi v8.16b, #0", "movi v9.16b, #0", "movi v10.16b, #0", "movi v11.16b, #0",
            "movi v12.16b, #0", "movi v13.16b, #0", "movi v14.16b, #0", "movi v15.16b, #0",
            "movi v16.16b, #0", "movi v17.16b, #0", "movi v18.16b, #0", "movi v19.16b, #0",
            "movi v20.16b, #0", "movi v21.16b, #0", "movi v22.16b, #0", "movi v23.16b, #0",
            "movi v24.16b, #0", "movi v25.16b, #0", "movi v26.16b, #0", "movi v27.16b, #0",
            "movi v28.16b, #0", "movi v29.16b, #0", "movi v30.16b, #0", "movi v31.16b, #0",
            out("v0") _, out("v1") _, out("v2") _, out("v3") _, out("v4") _, out("v5") _, out("v6") _, out("v7") _,
            out("v8") _, out("v9") _, out("v10") _, out("v11") _, out("v12") _, out("v13") _, out("v14") _,
            out("v15") _, out("v16") _, out("v17") _, out("v18") _, out("v19") _, out("v20") _, out("v21") _,
            out("v22") _, out("v23") _, out("v24") _, out("v25") _, out("v26") _, out("v27") _, out("v28") _,
            out("v29") _, out("v30") _, out("v31") _,
        );
    }
}

#[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
fn zero_vector_registers() {}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{LeanXmssExpandedSecretKey, sign_many, wots::wots_secrets_many};
    use std::collections::HashSet;
    use std::time::{Duration, Instant};

    /// The bytes of the calling thread's stack from `len` below its frame up to its frame, copied by a function that
    /// itself uses little stack.
    #[inline(never)]
    fn stack_below(len: usize) -> Vec<u8> {
        let here = 0u8;
        let top = std::ptr::addr_of!(here) as usize - 4096;
        let mut copy = vec![0u8; len - 4096];
        // SAFETY: the bytes below a thread's frame, within its stack, are its own and mapped; nothing writes them
        // while the copy runs, which is a leaf call.
        unsafe { std::ptr::copy_nonoverlapping((top - copy.len()) as *const u8, copy.as_mut_ptr(), copy.len()) };
        copy
    }

    /// How many of the values in `secrets` the stacks of the pool's free threads and of the caller hold, each looked
    /// up by its first 8 bytes.
    fn secrets_on_stacks(secrets: &HashSet<u64>) -> (usize, usize) {
        let found = |stack: &[u8]| {
            stack
                .windows(8)
                .filter(|window| secrets.contains(&u64::from_le_bytes((*window).try_into().unwrap())))
                .count()
        };
        let workers = Mutex::new(0);
        let caller = Mutex::new(0);
        run(usize::MAX, &|id| {
            let stack = stack_below(STACK_BYTES / 2);
            *lock(if id == 0 { &caller } else { &workers }) += found(&stack);
        });
        (caller.into_inner().unwrap(), workers.into_inner().unwrap())
    }

    /// Signs over the pool, at leaves that need a new subtree, and gives the seed, `SK.prf` and every chain start of
    /// the leaves hashed meanwhile. The key and the values are made on threads that end, so that only the calls leave
    /// values on the caller's stack.
    fn sign_and_collect_secrets(seed_byte: u8) -> HashSet<u64> {
        let sk = std::thread::spawn(move || LeanXmssExpandedSecretKey::pruned(&[seed_byte; 32], 11).map(Box::new))
            .join()
            .unwrap()
            .unwrap();
        let message = [seed_byte; crate::MESSAGE_LEN];
        for leaf in [0, 1, 1023, 1024, 1500] {
            assert!(crate::verify(
                &sk.public_key(),
                &message,
                &sk.sign_on(&message, leaf, 8)
            ));
        }
        let jobs: Vec<_> = (1501..1510).map(|leaf| (&*sk, &message, leaf)).collect();
        sign_many(&jobs, 8);
        std::thread::scope(|scope| {
            scope
                .spawn(|| {
                    let seed = [seed_byte; 32];
                    let prefix = |bytes: &[u8]| u64::from_le_bytes(bytes[..8].try_into().unwrap());
                    let mut secrets: HashSet<u64> = wots_secrets_many(&sk.public_key().public_param, &seed, 0, 2048)
                        .iter()
                        .map(|start| prefix(start))
                        .collect();
                    secrets.insert(prefix(&seed));
                    secrets.insert(prefix(&sk.sk_prf));
                    secrets.remove(&0);
                    secrets
                })
                .join()
                .unwrap()
        })
    }

    /// No thread keeps on its stack a secret value of a call once the call has returned: neither the pool's threads
    /// nor the caller, below the call's frame. Without the scrubs, the stacks keep them, so the search finds what it
    /// looks for.
    #[test]
    fn no_thread_keeps_a_secret_value_on_its_stack() {
        let secrets = sign_and_collect_secrets(0x5a);
        assert_eq!(secrets_on_stacks(&secrets), (0, 0));

        KEEP_STACKS.store(true, Ordering::Relaxed);
        let secrets = sign_and_collect_secrets(0xa5);
        let kept = secrets_on_stacks(&secrets);
        KEEP_STACKS.store(false, Ordering::Relaxed);
        println!(
            "without the scrubs: {} on the caller's stack, {} on the pool's",
            kept.0, kept.1
        );
        assert!(kept.0 > 0 && kept.1 > 0, "{kept:?}");
    }

    /// A call that starts while another holds every thread of the pool gets the threads as the other call frees them:
    /// it does not run on its caller alone.
    #[test]
    fn a_call_takes_the_threads_another_call_frees() {
        let Some(workers) = pool().map(|pool| pool.workers.len()) else {
            return;
        };
        let threads = workers.min(3) + 1;
        let holding = std::sync::Barrier::new(2);
        std::thread::scope(|scope| {
            scope.spawn(|| {
                run(usize::MAX, &|id| {
                    if id == 0 {
                        holding.wait();
                    }
                    std::thread::sleep(Duration::from_millis(100));
                })
            });
            holding.wait();
            let started = Instant::now();
            let seen = Mutex::new(Vec::new());
            run(threads, &|id| {
                lock(&seen).push(id);
                while lock(&seen).len() < threads && started.elapsed() < Duration::from_secs(10) {
                    std::thread::sleep(Duration::from_millis(1));
                }
            });
            let mut seen = seen.into_inner().unwrap();
            seen.sort_unstable();
            assert_eq!(seen, (0..threads).collect::<Vec<_>>());
        });
    }

    /// A call that panics on a thread of the pool panics on its caller, and the pool goes on.
    #[test]
    fn a_panic_reaches_the_caller() {
        // The caller's part waits for part 1 to start, so that a thread of the pool takes it.
        let started = Instant::now();
        let reached = AtomicBool::new(false);
        let panicked = std::panic::catch_unwind(|| {
            run(2, &|id| {
                if id == 1 {
                    reached.store(true, Ordering::Relaxed);
                    panic!("part 1 panics");
                }
                while !reached.load(Ordering::Relaxed) && started.elapsed() < Duration::from_secs(10) {
                    std::thread::sleep(Duration::from_millis(1));
                }
            })
        });
        assert!(panicked.is_err());
        let ran = std::sync::atomic::AtomicUsize::new(0);
        run(4, &|_| {
            ran.fetch_add(1, Ordering::Relaxed);
        });
        assert!(ran.load(Ordering::Relaxed) >= 1);
    }
}
