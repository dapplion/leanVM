//! Signing time and memory of a pruned `2^16` key through the public API: a sequential run of leaves, as a validator
//! client signs, and random leaves. Pin it to one core:
//!
//! ```text
//! taskset -c 4 cargo bench -p lean_xmss --bench sign
//! ```
//!
//! Signing is deterministic, so every build signs the same messages at the same leaves with the same grinds.

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicIsize, Ordering};
use std::time::Instant;

use lean_xmss::*;

/// The system allocator, counting the bytes live.
struct Counting;

static LIVE: AtomicIsize = AtomicIsize::new(0);
static PEAK: AtomicIsize = AtomicIsize::new(0);

unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let live = LIVE.fetch_add(layout.size() as isize, Ordering::Relaxed) + layout.size() as isize;
        PEAK.fetch_max(live, Ordering::Relaxed);
        // SAFETY: as the caller's.
        unsafe { System.alloc(layout) }
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        LIVE.fetch_sub(layout.size() as isize, Ordering::Relaxed);
        // SAFETY: as the caller's.
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

fn live() -> isize {
    LIVE.load(Ordering::Relaxed)
}

fn message(k: u64) -> Message {
    core::array::from_fn(|i| (k.wrapping_mul(0x9E37_79B9_7F4A_7C15).rotate_left(i as u32 * 5) as u8) ^ i as u8)
}

/// Mean, median, 90th and 99th percentile and maximum, in milliseconds.
fn summary(times: &mut [f64]) -> String {
    times.sort_by(f64::total_cmp);
    let at = |q: f64| times[((times.len() - 1) as f64 * q).round() as usize] * 1e3;
    let mean = times.iter().sum::<f64>() / times.len() as f64 * 1e3;
    format!(
        "n {:4}  mean {mean:7.3}  median {:7.3}  p90 {:7.3}  p99 {:7.3}  max {:7.3} ms",
        times.len(),
        at(0.5),
        at(0.9),
        at(0.99),
        at(1.0)
    )
}

fn main() {
    let seed = [0x42; SECRET_KEY_LEN];
    let sequential: usize = std::env::var("SIGN_SEQUENTIAL").map_or(1100, |n| n.parse().unwrap());
    let random: usize = std::env::var("SIGN_RANDOM").map_or(100, |n| n.parse().unwrap());
    let threads: usize = std::env::var("SIGN_THREADS").map_or(1, |n| n.parse().unwrap());
    let sign = |sk: &LeanXmssExpandedSecretKey, m: &Message, leaf: LeafIndex| sk.sign_on(m, leaf, threads);

    // Stdout's buffer, allocated at its first use, is not the key's.
    println!("{sequential} sequential leaves, then {random} random");
    let before = live();
    let t = Instant::now();
    let sk = LeanXmssExpandedSecretKey::pruned(&seed, 16).unwrap();
    let expand = t.elapsed().as_secs_f64();
    let after_expand = live() - before;
    PEAK.store(live(), Ordering::Relaxed);
    let pk = sk.public_key();
    println!("key expansion (2^16 leaves): {expand:.3} s, heap after expansion {after_expand} B");

    // A sequential run from leaf 1000, across a subtree boundary.
    let first = 1000;
    let mut times = Vec::with_capacity(sequential + random);
    let reserved = live();
    // The key's heap 6 and 76 leaves past the subtree boundary at leaf 1024, and 576 past it.
    let mut heap = Vec::with_capacity(3);
    for k in 0..sequential {
        let leaf = first + k as u32;
        let m = message(u64::from(leaf));
        let t = Instant::now();
        let signature = sign(&sk, &m, leaf);
        times.push(t.elapsed().as_secs_f64());
        if k < 3 {
            assert!(verify(&pk, &m, &signature));
        }
        if [30, 100, 600].contains(&k) {
            heap.push((leaf, live() - reserved + after_expand));
        }
    }
    println!("key heap at leaf offsets (offset, bytes): {heap:?}");
    let first_signature = times[0] * 1e3;
    println!(
        "sequential: first {first_signature:.3} ms, rest {}",
        summary(&mut times[1..])
    );
    println!(
        "key heap after sequential run {} B, peak while signing {} B",
        live() - reserved + after_expand,
        PEAK.load(Ordering::Relaxed) - reserved + after_expand
    );

    // Random leaves, from a fixed generator.
    let mut x = 0x2545_F491_4F6C_DD1Du64;
    times.clear();
    for _ in 0..random {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        let leaf = (x % 0x1_0000) as u32;
        let m = message(u64::from(leaf) ^ 0xabcd);
        let t = Instant::now();
        let signature = sign(&sk, &m, leaf);
        times.push(t.elapsed().as_secs_f64());
        std::hint::black_box(signature);
    }
    println!("random:     {}", summary(&mut times));
    println!("key heap after random leaves {} B", live() - reserved + after_expand);
    drop(sk);
    println!("heap after drop {} B, the bench's own buffers", live() - before);
}
