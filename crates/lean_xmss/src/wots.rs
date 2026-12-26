//! The one-time signature, WOTS+C: `v` hash chains of `w - 1` steps, and a
//! target-sum code in place of the Winternitz checksum.
//!
//! The message digest of key `e` is `H(R | P | root | FRAME | M | BE32(e))`, its first `n` bytes read as `v` digits of
//! `log2 w` bits, most significant first within a byte. It is a codeword when they sum to `T`. The signer grinds the
//! randomizer `R` until it is, one permutation a trial.

use keccak256::RATE;

use crate::*;

/// The signed context: `leanXMSS:160-v1`, then 3 zero bytes, as long as leanSPHINCS's.
pub const CONTEXT: [u8; 18] = *b"leanXMSS:160-v1\0\0\0";
/// FIPS 205's pure framing, `0 | len(CONTEXT) | CONTEXT`.
pub const FRAME: [u8; CONTEXT.len() + 2] = keccak256::frame(&CONTEXT);
/// Bytes of the message digest's input `R | P | root | FRAME | M | BE32(e)`: one block.
pub const DIGEST_INPUT_LEN: usize = RANDOMIZER_LEN + PUBLIC_PARAM_LEN + N + FRAME.len() + MESSAGE_LEN + LEAF_INDEX_SIZE;
const _: () = assert!(DIGEST_INPUT_LEN == 124 && DIGEST_INPUT_LEN < RATE);

/// The starts of the `v` chains of key `e`, into `out`: SHAKE256 of `P | ADRSc(WOTS_PRF, e) | S`, read to `v n` bytes.
/// Into the caller's buffer, which the caller wipes: an array returned by value can leave a second copy on the stack.
pub(crate) fn wots_secrets(pp: &PublicParam, seed: &SecretKey, e: LeafIndex, out: &mut [Digest; V]) {
    secrets(pp, seed, &adrs(ADRS_WOTS_PRF, e, 0, 0), out);
}

/// One step of chain `i` of key `e`, from position `j` to `j + 1`: `Th(P, ADRSc(CHAIN, e, i, j), value)`.
pub fn chain_step(pp: &PublicParam, e: LeafIndex, i: usize, j: usize, value: &Digest) -> Digest {
    th(pp, &chain_adrs(e, i, j), value)
}

/// `steps` steps of chain `i` of key `e` from position `start`.
pub fn chain(pp: &PublicParam, e: LeafIndex, i: usize, start: usize, steps: usize, value: Digest) -> Digest {
    debug_assert!(start + steps < CHAIN_LEN);
    (start..start + steps).fold(value, |current, j| chain_step(pp, e, i, j, &current))
}

/// The address of the step of chain `i` of key `e` from position `j`.
pub fn chain_adrs(e: LeafIndex, i: usize, j: usize) -> Adrs {
    adrs(ADRS_CHAIN, e, i as u32, j as u32)
}

/// The address of key `e`'s one-time public key.
pub fn wots_pk_adrs(e: LeafIndex) -> Adrs {
    adrs(ADRS_WOTS_PK, e, 0, 0)
}

/// The Merkle leaf of key `e`, its one-time public key: `Th` over its `v` chain ends.
pub fn wots_pk(pp: &PublicParam, e: LeafIndex, ends: &[Digest; V]) -> Digest {
    th_digests(pp, &wots_pk_adrs(e), ends)
}

/// The digest's input of key `e`, `R | P | root | FRAME | M | BE32(e)`. The leaf index makes a randomizer search
/// target one key's codeword, not any of the keys'.
pub fn digest_input(
    randomizer: &Randomizer,
    pp: &PublicParam,
    root: &Digest,
    e: LeafIndex,
    message: &Message,
) -> [u8; DIGEST_INPUT_LEN] {
    let mut out = [0; DIGEST_INPUT_LEN];
    let parts: [&[u8]; 6] = [randomizer, pp, root, &FRAME, message, &e.to_be_bytes()];
    let mut at = 0;
    for part in parts {
        out[at..at + part.len()].copy_from_slice(part);
        at += part.len();
    }
    out
}

/// The message digest of key `e`, `Keccak-256(R | P | root | FRAME | M | BE32(e))`, all 32 bytes.
pub fn message_digest(
    randomizer: &Randomizer,
    pp: &PublicParam,
    root: &Digest,
    e: LeafIndex,
    message: &Message,
) -> keccak256::Hash {
    keccak256::hash(&digest_input(randomizer, pp, root, e, message))
}

/// The randomizer `base + c`, both big endian, modulo `2^(8 RANDOMIZER_LEN)`: a 32-bit word, then a 128-bit one.
pub(crate) fn randomizer_plus(base: &Randomizer, c: u64) -> Randomizer {
    let (high, low) = base.split_first_chunk::<4>().unwrap();
    let (low, carry) = u128::from_be_bytes(*low.as_array().unwrap()).overflowing_add(c.into());
    let high = u32::from_be_bytes(*high).wrapping_add(carry.into());
    let mut out = [0; RANDOMIZER_LEN];
    out[..4].copy_from_slice(&high.to_be_bytes());
    out[4..].copy_from_slice(&low.to_be_bytes());
    out
}
const _: () = assert!(RANDOMIZER_LEN == 16 + 4);

/// The digest's `v` digits, if it is a codeword: they sum to `T`.
pub fn codeword(digest: &keccak256::Hash) -> Option<[u8; V]> {
    let x = digits(digest);
    (x.iter().map(|&d| usize::from(d)).sum::<usize>() == TARGET_SUM).then_some(x)
}

/// The `v` digits of the digest's first `n` bytes, codeword or not: digit `4 b + k` is `(byte_b >> (6 - 2 k)) & 3`.
pub fn digits(digest: &keccak256::Hash) -> [u8; V] {
    const _: () = assert!(W == 2);
    core::array::from_fn(|i| (digest[i / 4] >> (6 - 2 * (i % 4))) & 3)
}

/// The digit sum of a digest whose first `n` bytes are the first lanes of `row`, little endian: each 2-bit digit's
/// value is its low bit plus twice its high bit, so the sum counts every bit and once more each high bit.
fn digit_sum(row: &[u64; 5]) -> u32 {
    const HIGH: u64 = 0xAAAA_AAAA_AAAA_AAAA;
    let tail = row[2] & 0xFFFF_FFFF;
    let bits = row[0].count_ones() + row[1].count_ones() + tail.count_ones();
    bits + (row[0] & HIGH).count_ones() + (row[1] & HIGH).count_ones() + (tail & HIGH).count_ones()
}
const _: () = assert!(W == 2 && N == 2 * 8 + 4);

/// Lane 2 of the digest's input holds the randomizer's last 4 bytes, the low 32 bits of `base + c` big endian, then
/// 4 bytes of `P`.
const TRIAL_LANE: usize = 2;
const _: () = assert!(RANDOMIZER_LEN == 8 * TRIAL_LANE + 4);

/// The least `c` below `MAX_RANDOMIZER_TRIALS` whose randomizer `base + c`, as the first [`RANDOMIZER_LEN`] bytes of
/// `input`, makes its digest a codeword, and that codeword: the least, so signing one message again at a leaf index
/// gives the same signature. A trial costs one permutation, the input being one block.
///
/// The trials run in stretches over which the randomizer's last 32 bits do not wrap, so that a trial changes one lane
/// of the permutation's input: [`keccak256::first_trial`] grinds each.
#[cfg(all(test, feature = "std"))]
pub(crate) fn least_trial(input: &[u8; DIGEST_INPUT_LEN], base: &Randomizer) -> Option<(u64, [u8; V])> {
    least_trial_on(input, base, 1)
}

/// [`least_trial`] over `threads` threads, each working on one [`Grind`].
#[cfg(feature = "std")]
pub(crate) fn least_trial_on(
    input: &[u8; DIGEST_INPUT_LEN],
    base: &Randomizer,
    threads: usize,
) -> Option<(u64, [u8; V])> {
    if threads <= 1 {
        let trial = least_trial_in(input, base, 0..MAX_RANDOMIZER_TRIALS)?;
        return Some((trial, trial_codeword(input, base, trial)));
    }
    let grind = Grind::new(*input, *base);
    crate::pool::run(threads, &|_| grind.work());
    grind.finish()
}

/// The codeword of trial `c`, which the grind found admissible.
fn trial_codeword(input: &[u8; DIGEST_INPUT_LEN], base: &Randomizer, c: u64) -> [u8; V] {
    let mut input = *input;
    input[..RANDOMIZER_LEN].copy_from_slice(&randomizer_plus(base, c));
    codeword(&keccak256::hash(&input)).expect("the grind's codeword")
}

/// A search for [`least_trial`] that any number of threads join at any time: they take stretches of [`TRIAL_STRETCH`]
/// trials in order and stop at the first stretch past the least admissible trial found, so every stretch below it is
/// ground whole and the least trial wins, as on one thread. Its input is public: the randomizer it finds is in the
/// signature, and the first one is that less a trial count.
#[cfg(feature = "std")]
pub(crate) struct Grind {
    input: [u8; DIGEST_INPUT_LEN],
    base: Randomizer,
    next: std::sync::atomic::AtomicU64,
    least: std::sync::atomic::AtomicU64,
    /// Threads between taking a stretch and recording what it found.
    busy: std::sync::atomic::AtomicUsize,
}

#[cfg(feature = "std")]
impl Grind {
    pub(crate) fn new(input: [u8; DIGEST_INPUT_LEN], base: Randomizer) -> Self {
        Self {
            input,
            base,
            next: 0.into(),
            least: u64::MAX.into(),
            busy: 0.into(),
        }
    }

    /// Grinds stretches until none is left below the least admissible trial found.
    pub(crate) fn work(&self) {
        use std::sync::atomic::Ordering::SeqCst;
        loop {
            // Counted busy before taking a stretch, so that `finish` waits for every stretch taken below the least.
            self.busy.fetch_add(1, SeqCst);
            let start = self.next.fetch_add(TRIAL_STRETCH, SeqCst);
            if start >= MAX_RANDOMIZER_TRIALS.min(self.least.load(SeqCst)) {
                self.busy.fetch_sub(1, SeqCst);
                return;
            }
            let end = (start + TRIAL_STRETCH).min(MAX_RANDOMIZER_TRIALS);
            if let Some(trial) = least_trial_in(&self.input, &self.base, start..end) {
                self.least.fetch_min(trial, SeqCst);
            }
            self.busy.fetch_sub(1, SeqCst);
        }
    }

    /// Whether no stretch is left to take.
    pub(crate) fn is_done(&self) -> bool {
        use std::sync::atomic::Ordering::SeqCst;
        self.next.load(SeqCst) >= MAX_RANDOMIZER_TRIALS.min(self.least.load(SeqCst))
    }

    /// Once [`Self::work`] has returned on this thread: waits for the stretches other threads are grinding, then the
    /// least admissible trial and its codeword.
    pub(crate) fn finish(&self) -> Option<(u64, [u8; V])> {
        use std::sync::atomic::Ordering::SeqCst;
        while self.busy.load(SeqCst) != 0 {
            std::thread::yield_now();
        }
        let trial = self.least.load(SeqCst);
        (trial < MAX_RANDOMIZER_TRIALS).then(|| (trial, trial_codeword(&self.input, &self.base, trial)))
    }
}

/// Trials a thread of a [`Grind`] takes at once: about 0.1 ms on one core.
const TRIAL_STRETCH: u64 = 1024;

/// The least admissible trial of `trials`.
fn least_trial_in(input: &[u8; DIGEST_INPUT_LEN], base: &Randomizer, trials: core::ops::Range<u64>) -> Option<u64> {
    let mut c = trials.start;
    while c < trials.end {
        let randomizer = randomizer_plus(base, c);
        let low = u32::from_be_bytes(*randomizer.last_chunk().unwrap());
        let end = (c + (1 << 32) - u64::from(low)).min(trials.end);
        let mut block = [0; RATE];
        block[..DIGEST_INPUT_LEN].copy_from_slice(input);
        block[..RANDOMIZER_LEN - 4].copy_from_slice(&randomizer[..RANDOMIZER_LEN - 4]);
        block[DIGEST_INPUT_LEN] ^= keccak256::PAD_FIRST;
        block[RATE - 1] ^= keccak256::PAD_LAST;
        let mut template = [0; keccak256::STATE_LANES];
        for (lane, bytes) in template.iter_mut().zip(block.as_chunks::<8>().0) {
            *lane = u64::from_le_bytes(*bytes);
        }
        let word = |trial: u64| u64::from((low + (trial - c) as u32).swap_bytes());
        let accept = |row: &[u64; 5]| digit_sum(row) as usize == TARGET_SUM;
        if let Some(trial) = keccak256::first_trial(&template, TRIAL_LANE, c..end, word, accept) {
            return Some(trial);
        }
        c = end;
    }
    None
}

/// The value of each chain of key `e` at its digit's position.
#[cfg(feature = "std")]
pub(crate) fn wots_open(pp: &PublicParam, seed: &SecretKey, e: LeafIndex, x: &[u8; V]) -> [Digest; V] {
    let mut secrets = [[0; N]; V];
    wots_secrets(pp, seed, e, &mut secrets);
    let mut values = [[0; 3]; V];
    for (value, secret) in values.iter_mut().zip(&secrets) {
        *value = digest_lanes(secret);
    }
    wipe(secrets.as_flattened_mut());
    // Step `j` of every chain whose digit is above `j`, in registers ([`keccak256::chain_many`]).
    let [p0, p1, p2] = digest_lanes(pp);
    let mut template = [0; keccak256::STATE_LANES];
    template[RATE / 8 - 1] = keccak256::END_BIT;
    let mut running = Vec::with_capacity(V);
    let mut moving = Vec::with_capacity(V);
    for j in 0..CHAIN_LEN - 1 {
        running.clear();
        running.extend((0..V).filter(|&i| usize::from(x[i]) > j));
        moving.clear();
        moving.extend(running.iter().map(|&i| values[i]));
        let block = |k: usize, j: usize, value: &[u64; 3]| chain_block(p0, p1, p2, e, running[k], j, value);
        keccak256::chain_many(&template, &mut moving, j..j + 1, block);
        for (&i, value) in running.iter().zip(&moving) {
            values[i] = *value;
        }
    }
    wipe(moving.as_flattened_mut());
    let opened = values.map(|value| lanes_digest(&value));
    wipe(values.as_flattened_mut());
    opened
}

/// `Ots.sign`: the randomizer of the least admissible trial `R_0 + c` ([`least_trial`]), `R_0` the
/// [`first_randomizer`], and the chain value each digit opens.
#[cfg(feature = "std")]
pub(crate) fn wots_sign(
    pp: &PublicParam,
    root: &Digest,
    seed: &SecretKey,
    sk_prf: &SkPrf,
    e: LeafIndex,
    message: &Message,
    threads: usize,
) -> Option<(Randomizer, [Digest; V])> {
    let (input, base) = wots_grind_input(pp, root, sk_prf, e, message);
    let (c, x) = least_trial_on(&input, &base, threads)?;
    Some((randomizer_plus(&base, c), wots_open(pp, seed, e, &x)))
}

/// The digest's input with a zero randomizer, and the first randomizer `R_0`: what the grind of a signature of
/// `message` at key `e` searches from.
#[cfg(feature = "std")]
pub(crate) fn wots_grind_input(
    pp: &PublicParam,
    root: &Digest,
    sk_prf: &SkPrf,
    e: LeafIndex,
    message: &Message,
) -> ([u8; DIGEST_INPUT_LEN], Randomizer) {
    (
        digest_input(&[0; RANDOMIZER_LEN], pp, root, e, message),
        first_randomizer(sk_prf, pp, e, message),
    )
}

/// `Ots.leaf`: the leaf a claimed signature recovers, or `None` if the digest is not a codeword.
pub fn wots_leaf(
    pp: &PublicParam,
    root: &Digest,
    e: LeafIndex,
    message: &Message,
    randomizer: &Randomizer,
    values: &[Digest; V],
) -> Option<Digest> {
    let x = codeword(&message_digest(randomizer, pp, root, e, message))?;
    Some(wots_pk(pp, e, &chain_ends(pp, e, &x, values)))
}

/// Each chain's end, from the value at its digit's position.
#[cfg(not(feature = "std"))]
pub(crate) fn chain_ends(pp: &PublicParam, e: LeafIndex, x: &[u8; V], values: &[Digest; V]) -> [Digest; V] {
    core::array::from_fn(|i| {
        let start = x[i] as usize;
        chain(pp, e, i, start, CHAIN_LEN - 1 - start, values[i])
    })
}

/// Each chain's end, from the value at its digit's position: as [`chain`] computes it, each step one batch over the
/// chains still running.
#[cfg(feature = "std")]
pub fn chain_ends(pp: &PublicParam, e: LeafIndex, x: &[u8; V], values: &[Digest; V]) -> [Digest; V] {
    let mut ends = *values;
    for from in 0..CHAIN_LEN - 1 {
        let running: Vec<usize> = (0..V).filter(|&i| usize::from(x[i]) <= from).collect();
        let steps = running.iter().map(|&i| (chain_adrs(e, i, from), [ends[i]]));
        for (&i, end) in running.iter().zip(th_many(pp, steps)) {
            ends[i] = end;
        }
    }
    ends
}

/// The leaves of the `n` keys from `first` on, from the seed: what key generation and a
/// signature's path spend their hashes on. As [`wots_secrets`], [`chain`] and
/// [`wots_pk`] compute them, each stage after the secrets one batch over every key: each
/// chain step, then the leaves.
#[cfg(feature = "std")]
pub(crate) fn wots_public_leaves(pp: &PublicParam, seed: &SecretKey, first: LeafIndex, n: usize) -> Vec<Digest> {
    wots_public_leaves_on(pp, seed, first, n, 1)
}

/// [`wots_public_leaves`] over up to `threads` threads, which take runs of [`LEAVES_PER_THREAD`] keys in order, each
/// the next one left: a thread on a slower core takes fewer.
#[cfg(feature = "std")]
pub(crate) fn wots_public_leaves_on(
    pp: &PublicParam,
    seed: &SecretKey,
    first: LeafIndex,
    n: usize,
    threads: usize,
) -> Vec<Digest> {
    let hash = |at: usize, count: usize| -> Vec<Digest> {
        let groups = (0..count).step_by(LEAF_GROUP);
        let leaves =
            groups.map(|k| wots_public_leaves_group(pp, seed, first + (at + k) as u32, LEAF_GROUP.min(count - k)));
        leaves.flatten().collect()
    };
    let runs = n.div_ceil(LEAVES_PER_THREAD);
    if threads <= 1 || runs <= 1 {
        return hash(0, n);
    }
    use std::sync::{OnceLock, atomic::AtomicUsize, atomic::Ordering::Relaxed};
    let hashed: Vec<OnceLock<Vec<Digest>>> = (0..runs).map(|_| OnceLock::new()).collect();
    let next = AtomicUsize::new(0);
    let work = || {
        loop {
            let run = next.fetch_add(1, Relaxed);
            if run >= runs {
                return;
            }
            let at = run * LEAVES_PER_THREAD;
            let _ = hashed[run].set(hash(at, LEAVES_PER_THREAD.min(n - at)));
        }
    };
    crate::pool::run(threads.min(runs), &|_| work());
    hashed
        .into_iter()
        .flat_map(|run| run.into_inner().expect("every run hashed"))
        .collect()
}

/// The keys a thread of [`wots_public_leaves_on`] takes at once.
const LEAVES_PER_THREAD: usize = 16;

/// Leaves hashed stage by stage at once, few enough that the stages' buffers stay in the core's cache.
pub(crate) const LEAF_GROUP: usize = 32;

/// [`wots_public_leaves`] of up to [`LEAF_GROUP`] keys: their chains' starts, then the chains in registers
/// ([`keccak256::chain_many`]), then the leaves.
#[cfg(feature = "std")]
fn wots_public_leaves_group(pp: &PublicParam, seed: &SecretKey, first: LeafIndex, n: usize) -> Vec<Digest> {
    // Chain `i` of the `k`th key at `k * V + i`.
    let mut starts = wots_secrets_many(pp, seed, first, n);
    let mut values: Vec<[u64; 3]> = starts.iter().map(digest_lanes).collect();
    wipe(starts.as_flattened_mut());
    let [p0, p1, p2] = digest_lanes(pp);
    let block = |k: usize, j: usize, value: &[u64; 3]| chain_block(p0, p1, p2, first + (k / V) as u32, k % V, j, value);
    let mut template = [0; keccak256::STATE_LANES];
    template[RATE / 8 - 1] = keccak256::END_BIT;
    keccak256::chain_many(&template, &mut values, 0..CHAIN_LEN - 1, block);
    let mut ends: Vec<Digest> = values.iter().map(lanes_digest).collect();
    wipe(values.as_flattened_mut());
    let keys = ends.as_chunks::<V>().0.iter().enumerate();
    let leaves = th_many(pp, keys.map(|(k, &ends)| (wots_pk_adrs(first + k as u32), ends)));
    wipe(ends.as_flattened_mut());
    leaves
}

/// A digest's first `n` bytes as the first three lanes of a state, little endian, the last one's top half zero.
fn digest_lanes(digest: &Digest) -> [u64; 3] {
    let (head, tail) = digest.as_chunks::<8>();
    let tail: [u8; 4] = tail.try_into().unwrap();
    [
        u64::from_le_bytes(head[0]),
        u64::from_le_bytes(head[1]),
        u64::from(u32::from_le_bytes(tail)),
    ]
}

/// The `n` bytes of a value as the first lanes of a digest's state hold it.
fn lanes_digest(lanes: &[u64; 3]) -> Digest {
    let mut out = [0; N];
    out[..8].copy_from_slice(&lanes[0].to_le_bytes());
    out[8..16].copy_from_slice(&lanes[1].to_le_bytes());
    out[16..].copy_from_slice(&lanes[2].to_le_bytes()[..4]);
    out
}
const _: () = assert!(N == 20);

/// The first eight lanes of the one block of [`chain_step`]'s input, `P | ADRSc(CHAIN, e, i, j) | value`, then the
/// padding's first byte; `p0`, `p1`, `p2` are `P`'s lanes ([`digest_lanes`]) and `value` the previous digest's first
/// lanes. Bytes 20 to 41 are the address: layer, tree and type zero, then `e`, `i` and `j` big endian, so `j < 256`
/// is byte 41; the value starts at byte 42, two bytes into lane 5.
#[inline(always)]
fn chain_block(p0: u64, p1: u64, p2: u64, e: LeafIndex, i: usize, j: usize, value: &[u64; 3]) -> [u64; 8] {
    let [e0, e1, e2, e3] = e.to_be_bytes().map(u64::from);
    let low = value[2] & 0xFFFF_FFFF;
    [
        p0,
        p1,
        p2,
        e0 << 48 | e1 << 56,
        e2 | e3 << 8 | u64::from((i as u32).swap_bytes()) << 16,
        (j as u64) << 8 | value[0] << 16,
        value[0] >> 48 | value[1] << 16,
        value[1] >> 48 | low << 16 | u64::from(keccak256::PAD_FIRST) << 48,
    ]
}
const _: () = assert!(PREFIX_LEN == 42 && ADRS_CHAIN == 0 && CHAIN_LEN <= 256);

/// [`wots_secrets`] of the `n` keys from `first`, the keys' chains in order.
#[cfg(feature = "std")]
pub(crate) fn wots_secrets_many(pp: &PublicParam, seed: &SecretKey, first: LeafIndex, n: usize) -> Vec<Digest> {
    const LEN: usize = PREFIX_LEN + SECRET_KEY_LEN;
    let mut inputs = Vec::with_capacity(n * LEN);
    for k in 0..n as u32 {
        inputs.extend_from_slice(pp);
        inputs.extend_from_slice(&adrs(ADRS_WOTS_PRF, first + k, 0, 0));
        inputs.extend_from_slice(seed);
    }
    let mut out = vec![[0; N]; n * V];
    keccak256::shake256_many(&inputs, LEN, out.as_flattened_mut(), V * N);
    wipe(&mut inputs);
    out
}

#[cfg(all(test, feature = "std"))]
pub(crate) mod tests {
    use super::*;

    /// The leaf of key `e`, one hash input at a time.
    pub(crate) fn one_key_leaf(pp: &PublicParam, seed: &SecretKey, e: LeafIndex) -> Digest {
        let mut secrets = [[0; N]; V];
        wots_secrets(pp, seed, e, &mut secrets);
        let ends = core::array::from_fn(|i| chain(pp, e, i, 0, CHAIN_LEN - 1, secrets[i]));
        wots_pk(pp, e, &ends)
    }

    /// The first randomizer, counting up from zero, under which the digits of the digest of `message` under `pp`,
    /// `root` and key `e` sum to `sum`, and those digits.
    pub(crate) fn randomizer_of_sum(
        pp: &PublicParam,
        root: &Digest,
        e: LeafIndex,
        message: &Message,
        sum: usize,
    ) -> (Randomizer, [u8; V]) {
        let trials = (0..).map(|c| randomizer_plus(&[0; RANDOMIZER_LEN], c));
        let mut trials = trials.map(|r| (r, digits(&message_digest(&r, pp, root, e, message))));
        trials
            .find(|(_, x)| x.iter().map(|&d| usize::from(d)).sum::<usize>() == sum)
            .unwrap()
    }

    fn least_trial_key() -> (SkPrf, PublicParam, Digest, LeafIndex) {
        let (pp, sk_prf) = key_values(&[7; 32], &(0..=u32::MAX));
        (sk_prf, pp, [0x5a; N], 5)
    }

    fn least_trial_message(k: u32) -> Message {
        let mut message = [0; MESSAGE_LEN];
        message[..4].copy_from_slice(&k.to_le_bytes());
        message
    }

    /// The signer takes the least admissible trial, for a message whose next admissible trial is within 64 trials of
    /// it.
    #[test]
    fn sign_takes_the_least_trial() {
        let (sk_prf, pp, root, e) = least_trial_key();
        let message = least_trial_message(1716);
        let base = first_randomizer(&sk_prf, &pp, e, &message);
        let trial = |c: u64| codeword(&message_digest(&randomizer_plus(&base, c), &pp, &root, e, &message));
        let (least, x) = least_trial(&digest_input(&[0; RANDOMIZER_LEN], &pp, &root, e, &message), &base).unwrap();
        assert_eq!(trial(least), Some(x));
        assert!((0..least).all(|c| trial(c).is_none()));
        let batch_end = (least / 64 + 1) * 64;
        assert!(
            (least + 1..batch_end).any(|c| trial(c).is_some()),
            "two codewords in 64 trials"
        );
        assert_eq!(
            wots_sign(&pp, &root, &[7; 32], &sk_prf, e, &message, 1).unwrap().0,
            randomizer_plus(&base, least)
        );
    }

    /// The least trial is the one-trial-at-a-time search's when the randomizer's last 32 bits wrap during the grind,
    /// with a carry into the next word, and through the 128-bit word into the 32-bit one.
    #[test]
    fn least_trial_across_a_wrap() {
        let (_, pp, root, e) = least_trial_key();
        let message = least_trial_message(3);
        let input = digest_input(&[0; RANDOMIZER_LEN], &pp, &root, e, &message);
        let mut near: Randomizer = core::array::from_fn(|i| (i * 29 + 5) as u8);
        near[16..].copy_from_slice(&(u32::MAX - 4).to_be_bytes());
        for base in [
            [0xff; RANDOMIZER_LEN],
            near,
            core::array::from_fn(|i| (i * 13 + 1) as u8),
        ] {
            let trial = |c: u64| codeword(&message_digest(&randomizer_plus(&base, c), &pp, &root, e, &message));
            let want = (0..).find_map(|c| Some((c, trial(c)?))).unwrap();
            assert_eq!(least_trial(&input, &base), Some(want), "{base:?}");
            assert!(want.0 > 5, "the least trial is past the wrap");
        }
    }

    /// The first randomizer binds the leaf index: one key's first randomizers of one message at two leaf indices
    /// differ.
    #[test]
    fn first_randomizer_binds_the_leaf_index() {
        let (sk_prf, pp, _, e) = least_trial_key();
        let message = least_trial_message(0);
        assert_ne!(
            first_randomizer(&sk_prf, &pp, e, &message),
            first_randomizer(&sk_prf, &pp, e + 1, &message)
        );
    }

    /// A trial's randomizer carries across its 128-bit word and wraps at `2^160`.
    #[test]
    fn randomizer_plus_carries() {
        let mut base = [0xff; RANDOMIZER_LEN];
        assert_eq!(
            randomizer_plus(&base, 2),
            core::array::from_fn(|k| u8::from(k == RANDOMIZER_LEN - 1))
        );
        base[..4].copy_from_slice(&[0, 0, 0, 7]);
        assert_eq!(
            randomizer_plus(&base, 1),
            core::array::from_fn(|k| if k == 3 { 8 } else { 0 })
        );
    }

    /// Batched leaves equal the one-key computation: from a first key that is not aligned, for counts that are not a
    /// whole number of lanes or of a thread's run, up to the last key index, on one thread and on three.
    #[test]
    fn batched_leaves_match_one_key() {
        let seed = [7; 32];
        let (pp, _) = key_values(&seed, &(0..=u32::MAX));
        for (first, n) in [(3, 1), (0x1_0005, 18), (0x2_0003, 70), (u32::MAX - 4, 5)] {
            let leaves = wots_public_leaves(&pp, &seed, first, n);
            assert_eq!(leaves.len(), n);
            for (e, leaf) in (0..n).map(|k| first + k as u32).zip(&leaves) {
                assert_eq!(*leaf, one_key_leaf(&pp, &seed, e), "key {e}");
            }
            assert_eq!(
                wots_public_leaves_on(&pp, &seed, first, n, 3),
                leaves,
                "{n} keys on three threads"
            );
        }
    }
}
