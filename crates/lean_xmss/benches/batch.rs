//! Time to the last signature when many validators sign at once, each its own key at its next leaf, as a validator
//! client does every slot. Two schedulers over every CPU:
//!
//! - `per`: a thread signs one job at a time, on one thread, taking the next job when done.
//! - `pool`: [`sign_many`]: `per`, then free threads join the grinds still running.
//!
//! ```text
//! cargo bench -p lean_xmss --bench batch
//! ```
//!
//! Both schedulers sign the same messages at the same leaves, so they do the same grinds. A batch of `n` jobs runs
//! `max(4, SIGNATURES / n)` slots, the grind's time varying as much as it does.

use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
use std::time::Instant;

use lean_xmss::*;

/// Signatures a batch size signs, over its slots.
const SIGNATURES: usize = 256;

fn message(v: usize, slot: usize) -> Message {
    let k = (v as u64) << 32 | slot as u64;
    core::array::from_fn(|i| (k.wrapping_mul(0x9E37_79B9_7F4A_7C15).rotate_left(i as u32 * 5) as u8) ^ i as u8)
}

/// The keys of `n` validators over leaves `0..=2047`, expanded and prepared at `leaf` over `threads` threads.
fn keys(n: usize, leaf: LeafIndex, threads: usize) -> Vec<LeanXmssExpandedSecretKey> {
    let next = AtomicUsize::new(0);
    let made: Vec<_> = std::thread::scope(|scope| {
        let workers: Vec<_> = (0..threads)
            .map(|_| {
                scope.spawn(|| {
                    let mut mine = Vec::new();
                    loop {
                        let v = next.fetch_add(1, Relaxed);
                        if v >= n {
                            return mine;
                        }
                        let seed = core::array::from_fn(|i| (v * 131 + i * 7 + 3) as u8 ^ (v >> 8) as u8);
                        let sk = LeanXmssExpandedSecretKey::pruned(&seed, 11).unwrap();
                        sk.prepare(leaf);
                        mine.push((v, sk));
                    }
                })
            })
            .collect();
        workers.into_iter().flat_map(|w| w.join().unwrap()).collect()
    });
    let mut made = made;
    made.sort_by_key(|(v, _)| *v);
    made.into_iter().map(|(_, sk)| sk).collect()
}

/// One slot's jobs signed by `scheduler` over `threads` threads.
fn run(
    scheduler: &str,
    jobs: &[(&LeanXmssExpandedSecretKey, &Message, LeafIndex)],
    threads: usize,
) -> Vec<LeanXmssSignature> {
    match scheduler {
        "per" => {
            let next = AtomicUsize::new(0);
            let out: Vec<std::sync::OnceLock<LeanXmssSignature>> = jobs.iter().map(|_| Default::default()).collect();
            std::thread::scope(|scope| {
                for _ in 0..threads {
                    scope.spawn(|| {
                        loop {
                            let k = next.fetch_add(1, Relaxed);
                            let Some(&(sk, m, leaf)) = jobs.get(k) else { return };
                            let _ = out[k].set(sign(sk, m, leaf));
                        }
                    });
                }
            });
            out.into_iter().map(|s| s.into_inner().unwrap()).collect()
        }
        "pool" => sign_many(jobs, threads),
        other => panic!("no scheduler {other}"),
    }
}

fn main() {
    let threads = std::thread::available_parallelism().map_or(1, usize::from);
    let sizes = [1, 4, 16, 64, 256, 1024];
    let first_leaf: LeafIndex = 100;

    let started = Instant::now();
    let sks = keys(sizes[sizes.len() - 1], first_leaf, threads);
    println!(
        "{} keys over leaves 0..=2047, expanded and prepared in {:.1} s, {threads} threads",
        sks.len(),
        started.elapsed().as_secs_f64()
    );

    let slots_of = |n: usize| (SIGNATURES / n).max(4);
    let mut want: Vec<Vec<LeanXmssSignature>> = vec![Vec::new(); slots_of(sizes[0])];
    for n in sizes {
        let slots = slots_of(n);
        let messages: Vec<Vec<Message>> = (0..slots).map(|s| (0..n).map(|v| message(v, s)).collect()).collect();
        for scheduler in ["per", "pool"] {
            let mut makespans = Vec::new();
            for (s, messages) in messages.iter().enumerate() {
                let leaf = first_leaf + s as LeafIndex;
                let jobs: Vec<_> = sks[..n].iter().zip(messages).map(|(sk, m)| (sk, m, leaf)).collect();
                let started = Instant::now();
                let signatures = run(scheduler, &jobs, threads);
                makespans.push(started.elapsed().as_secs_f64());
                // Every scheduler signs as the first did.
                if want[s].len() < n {
                    want[s] = signatures;
                } else {
                    assert!(signatures[..] == want[s][..n], "{scheduler} at {n}");
                }
            }
            let mean = makespans.iter().sum::<f64>() / slots as f64;
            let max = makespans.iter().copied().fold(0.0, f64::max);
            println!(
                "n {n:5}  {scheduler:4}  slots {slots:3}  last signature: mean {:8.2} ms  max {:8.2} ms  \
                 {:7.0} signatures/s",
                mean * 1e3,
                max * 1e3,
                n as f64 / mean
            );
        }
    }
}
