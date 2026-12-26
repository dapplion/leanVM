//! Signatures of the original signer (leanVM bindings-v0.26.0, 5693a0f, `lean_xmss::sign`), pinned in
//! `equivalence.txt`: for keys pruned at `b` from 0 to 16 and a full key over a made-up level of its tree, in the order
//! a validator client signs (sequential runs across subtree boundaries, small reorderings, retries at one leaf, big
//! jumps both ways, the first and last leaves, random leaves). Each line `key` is a seed, `b` and its public key; each
//! `sig` line under it a leaf index, a message and the Keccak-256 of the signature's bytes, in signing order.

use lean_xmss::internals::{Digest, PublicParam, node};
use lean_xmss::*;
use rand::{Rng, SeedableRng, rngs::StdRng};
use std::fmt::Write;
use std::ops::RangeInclusive;
use std::sync::OnceLock;

fn hex(bytes: &[u8]) -> String {
    bytes.iter().fold(String::new(), |mut s, b| {
        write!(s, "{b:02x}").unwrap();
        s
    })
}

fn unhex(hex: &str) -> Vec<u8> {
    (0..hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap())
        .collect()
}

/// The keys of the fixture, a seed and `b` each: 2^16 leaves three times, then below, at and above one subtree of 2^10
/// leaves, and a full key ([`full_key`]).
fn keys() -> Vec<(SecretKey, u32)> {
    [16, 16, 16, 0, 1, 3, 10, 11, 13, 32]
        .into_iter()
        .enumerate()
        .map(|(k, b)| (core::array::from_fn(|i| (k * 31 + i * 7 + 1) as u8), b))
        .collect()
}

/// The key of `seed` pruned at `b`, or [`full_key`].
fn key_of(seed: &SecretKey, b: u32) -> LeanXmssExpandedSecretKey {
    if b == 32 {
        let (pk, cache) = full_key(seed);
        return LeanXmssExpandedSecretKey::from_cache_bytes(seed, pk, cache).unwrap();
    }
    LeanXmssExpandedSecretKey::pruned(seed, b).unwrap()
}

/// The public key and cache of the full key of the fixture's `seed` over a made-up level 10 of its tree, node `j`
/// holding `j`: no test hashes all `2^32` one-time keys. Its signatures are the real key's below that level.
fn full_key(seed: &SecretKey) -> &'static (LeanXmssPublicKey, Vec<u8>) {
    static KEY: OnceLock<(LeanXmssPublicKey, Vec<u8>)> = OnceLock::new();
    KEY.get_or_init(|| {
        let mut level: Vec<Digest> = (0..1u32 << 22)
            .map(|j| core::array::from_fn(|k| j.to_le_bytes().get(k).copied().unwrap_or(0)))
            .collect();
        let mut cache = [0u32.to_le_bytes(), u32::MAX.to_le_bytes()].concat();
        cache.extend(level.as_flattened());
        // The public parameter, from the independent signer.
        let pp: PublicParam = crate::independent::public_param(seed, 0..=u32::MAX);
        for z in 11..=32 {
            level = (0..level.len() / 2)
                .map(|j| node(&pp, z, j as u32, &[level[2 * j], level[2 * j + 1]]))
                .collect();
        }
        let bytes = [pp, level[0]].concat().try_into().unwrap();
        (LeanXmssPublicKey::from_bytes(&bytes), cache)
    })
}

/// The leaf indices a key signs at, in order, each with the salt of its message: what a validator client does to a
/// stateful signer. A retry at a leaf signs the same message again.
fn schedule(range: &RangeInclusive<LeafIndex>, rng: &mut StdRng) -> Vec<(LeafIndex, u8)> {
    let (first, last) = (*range.start(), *range.end());
    let len = u64::from(last) + 1;
    if len <= 16 {
        // Every leaf, then the last again and the first again.
        let mut all: Vec<LeafIndex> = range.clone().collect();
        all.extend([last, first]);
        return all.into_iter().map(|leaf| (leaf, 0)).collect();
    }
    let at = |offset: u64| offset.min(len - 1) as LeafIndex;
    let mut leaves = Vec::new();
    // A sequential run from the first leaf.
    leaves.extend((0..24).map(at));
    // A run across the first subtree boundary, with a retry and small reorderings.
    let boundary = 1024;
    for d in [-3i64, -2, -1, 1, 0, 2, 2, 4, 3, 5, 6, -4, 7] {
        leaves.push(at((boundary as i64 + d).max(0) as u64));
    }
    // A run across a later boundary.
    let later = boundary + 1024 * u64::from(len > 3000);
    leaves.extend((later.saturating_sub(5)..later + 6).map(at));
    // A big jump forward, a run across the last subtree boundary, the last leaves, then back to the first.
    leaves.extend((len.saturating_sub(1027)..len.saturating_sub(1021)).map(at));
    leaves.extend([at(len - 3), at(len - 2), at(len - 1), at(0), at(1)]);
    // Random leaves, each followed by its neighbour sometimes.
    for _ in 0..12 {
        let offset = rng.random_range(0..len);
        leaves.push(at(offset));
        if rng.random_bool(0.5) {
            leaves.push(at(offset + 1));
        }
    }
    // A jump forward in the middle, as after a restore, then a sequential run from there.
    let middle = len / 2 + 517;
    leaves.extend((middle..middle + 20).map(at));
    let mut leaves: Vec<(LeafIndex, u8)> = leaves.into_iter().map(|leaf| (leaf, 0)).collect();
    // Another message at a leaf already signed, which the signer must not tell from a first signature.
    leaves.push((at(boundary), 1));
    leaves
}

/// The message of a signature at `leaf`, under `salt`.
fn message(seed: &SecretKey, leaf: LeafIndex, salt: u8) -> Message {
    let mut out = [0; MESSAGE_LEN];
    for (i, byte) in out.iter_mut().enumerate() {
        *byte = seed[i % 32] ^ (leaf.rotate_left(i as u32 % 32) as u8) ^ salt.wrapping_mul(i as u8 + 1);
    }
    out
}

const FIXTURE: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/lean_xmss/equivalence.txt");

/// Writes the fixture with the signer under test: run once, on the original signer, with `--ignored`.
#[test]
#[ignore]
fn write_equivalence_fixture() {
    let mut rng = StdRng::seed_from_u64(0x1ea4_c5a5);
    let mut out = String::from("# leanXMSS signatures of the original signer, leanVM bindings-v0.26.0, 5693a0f899bf\n");
    for (seed, b) in keys() {
        let sk = key_of(&seed, b);
        let pk = sk.public_key();
        writeln!(out, "key {} {b} {}", hex(&seed), hex(&pk.to_bytes())).unwrap();
        for (leaf, salt) in schedule(&sk.leaf_indices(), &mut rng) {
            let m = message(&seed, leaf, salt);
            let signature = sign(&sk, &m, leaf);
            assert_eq!(verify(&pk, &m, &signature), b < 32);
            let digest = keccak256_of(&signature.to_bytes());
            writeln!(out, "sig {leaf} {} {}", hex(&m), hex(&digest)).unwrap();
        }
    }
    std::fs::write(FIXTURE, out).unwrap();
}

fn keccak256_of(bytes: &[u8]) -> [u8; 32] {
    use sha3::Digest;
    sha3::Keccak256::digest(bytes).into()
}

/// One key of the fixture and its signatures, in order.
struct FixtureKey {
    seed: SecretKey,
    b: u32,
    public_key: [u8; PUB_KEY_SIZE],
    signatures: Vec<(LeafIndex, Message, [u8; 32])>,
}

fn fixture() -> Vec<FixtureKey> {
    let mut keys: Vec<FixtureKey> = Vec::new();
    for line in std::fs::read_to_string(FIXTURE).unwrap().lines() {
        let p: Vec<&str> = line.split(' ').collect();
        match p[0] {
            "key" => keys.push(FixtureKey {
                seed: unhex(p[1]).try_into().unwrap(),
                b: p[2].parse().unwrap(),
                public_key: unhex(p[3]).try_into().unwrap(),
                signatures: Vec::new(),
            }),
            "sig" => keys.last_mut().unwrap().signatures.push((
                p[1].parse().unwrap(),
                unhex(p[2]).try_into().unwrap(),
                unhex(p[3]).try_into().unwrap(),
            )),
            comment => assert!(comment.starts_with('#'), "{line}"),
        }
    }
    keys
}

/// Runs `check` on every key of the fixture, each on its own thread, and returns the signatures checked.
fn on_every_key(check: impl Fn(&FixtureKey) + Sync) -> usize {
    let keys = fixture();
    assert_eq!(keys.len(), 10);
    std::thread::scope(|scope| {
        for key in &keys {
            scope.spawn(|| check(key));
        }
    });
    keys.iter().map(|key| key.signatures.len()).sum()
}

/// The signer gives the original signer's signatures, byte for byte, in the fixture's order, and they verify: on one
/// thread, and on four from a key loaded from the first's cache and prepared at its first leaf.
#[test]
fn signatures_equal_the_original_signers() {
    let count = on_every_key(|key| {
        let sk = key_of(&key.seed, key.b);
        let pk = sk.public_key();
        assert_eq!(pk.to_bytes(), key.public_key, "b = {}", key.b);
        let loaded = LeanXmssExpandedSecretKey::from_cache_bytes(&key.seed, &pk, &sk.cache_to_bytes()).unwrap();
        loaded.prepare(key.signatures[0].0);
        for (leaf, m, digest) in &key.signatures {
            let signature = sign(&sk, m, *leaf);
            let at = format!("b = {} at {leaf}", key.b);
            assert_eq!(keccak256_of(&signature.to_bytes()), *digest, "{at}");
            assert_eq!(verify(&pk, m, &signature), key.b < 32, "{at}");
            assert_eq!(loaded.sign_on(m, *leaf, 4), signature, "{at}, four threads");
        }
    });
    assert_eq!(count, 703);
}

/// A key that loads the frontier's subtree another key of its seed kept signs on from there as that key does, and
/// as the original did. The subtree of another key, or an altered one, is refused, as is one after the key signed.
#[test]
fn a_kept_frontier_signs_as_the_original() {
    on_every_key(|key| {
        // The made-up level 10 of the full key is not above its subtrees.
        if key.signatures.len() < 30 || key.b == 32 {
            return;
        }
        let sk = key_of(&key.seed, key.b);
        let pk = sk.public_key();
        let cache = sk.cache_to_bytes();
        // Restart after the first ten signatures.
        let (before, after) = key.signatures.split_at(10);
        for (leaf, m, _) in before {
            sk.sign(m, *leaf);
        }
        let frontier = sk.frontier_to_bytes().unwrap();
        let restarted = LeanXmssExpandedSecretKey::from_cache_bytes(&key.seed, &pk, &cache).unwrap();
        let mut altered = frontier.clone();
        *altered.last_mut().unwrap() ^= 1;
        assert!(!restarted.load_frontier(&altered), "b = {}", key.b);
        assert!(!restarted.load_frontier(&frontier[..frontier.len() - 20]));
        assert!(!restarted.load_frontier(&[&[0xff; 4], &frontier[4..]].concat()));
        assert!(restarted.load_frontier(&frontier));
        for (leaf, m, digest) in after {
            let at = format!("b = {} at {leaf}", key.b);
            assert_eq!(keccak256_of(&restarted.sign(m, *leaf).to_bytes()), *digest, "{at}");
        }
        assert!(!restarted.load_frontier(&frontier), "after signing");
    });
}

/// [`sign_many`] gives the original signer's signatures: every signature of the fixture in one batch over five
/// threads, and batches fewer than their threads, whose free threads join the grinds.
#[test]
fn batches_equal_the_original_signers() {
    let keys = fixture();
    let sks: Vec<_> = keys.iter().map(|key| key_of(&key.seed, key.b)).collect();
    let all: Vec<_> = keys
        .iter()
        .zip(&sks)
        .flat_map(|(key, sk)| {
            key.signatures
                .iter()
                .map(move |(leaf, m, digest)| (sk, m, *leaf, digest))
        })
        .collect();
    let check = |batch: &[(&LeanXmssExpandedSecretKey, &Message, LeafIndex, &[u8; 32])], threads: usize| {
        let jobs: Vec<_> = batch.iter().map(|&(sk, m, leaf, _)| (sk, m, leaf)).collect();
        let signatures = sign_many(&jobs, threads);
        assert_eq!(signatures.len(), batch.len());
        for (signature, (_, _, leaf, digest)) in signatures.iter().zip(batch) {
            assert_eq!(
                keccak256_of(&signature.to_bytes()),
                **digest,
                "leaf {leaf}, {threads} threads"
            );
        }
    };
    check(&all, 5);
    for (from, len, threads) in [(0, 1, 6), (30, 3, 8), (100, 7, 3), (200, 0, 4)] {
        check(&all[from..from + len], threads);
    }

    // A batch of which only some jobs are still wanted signs those, as the original did, and only those.
    let batch = &all[300..340];
    let jobs: Vec<_> = batch.iter().map(|&(sk, m, leaf, _)| (sk, m, leaf)).collect();
    let signed = std::sync::Mutex::new(Vec::new());
    sign_many_while(
        &jobs,
        6,
        |k| k % 3 != 1,
        |k, signature| signed.lock().unwrap().push((k, signature)),
    );
    let mut signed = signed.into_inner().unwrap();
    signed.sort_by_key(|(k, _)| *k);
    let wanted: Vec<usize> = (0..batch.len()).filter(|k| k % 3 != 1).collect();
    assert_eq!(signed.iter().map(|(k, _)| *k).collect::<Vec<_>>(), wanted);
    for (k, signature) in &signed {
        assert_eq!(keccak256_of(&signature.to_bytes()), *batch[*k].3, "job {k}");
    }
}

/// The upstream known answer (`known_answer.hex`): the specification's key over every leaf index, its tree at level
/// 10 made up (node `j` holding `j`) but for the node above the known leaf index, loaded from that cache, signs the
/// known message at the known leaf index to the fixture's bytes, all of them, on one thread and on four.
#[test]
fn known_answer_byte_for_byte() {
    use lean_xmss::internals::*;
    let mut lines = include_str!("known_answer.hex").lines().map(unhex);
    let pk_bytes: [u8; PUB_KEY_SIZE] = lines.next().unwrap().try_into().unwrap();
    let sig_bytes: [u8; SIG_SIZE] = lines.next().unwrap().try_into().unwrap();
    let (pk, known) = (
        LeanXmssPublicKey::from_bytes(&pk_bytes),
        LeanXmssSignature::from_bytes(&sig_bytes),
    );
    let seed: SecretKey = core::array::from_fn(|i| (37 * i + 11) as u8);
    let message: Message = core::array::from_fn(|i| (7 * i + 3) as u8);
    let e = known.leaf_index();
    let (pp, root) = (pk_public_param(&pk), pk_root(&pk));
    let leaf = wots_leaf(pp, root, e, &message, sig_randomizer(&known), sig_chain_values(&known)).unwrap();
    let path = sig_path(&known);
    let above = (0..10).fold(leaf, |current, z| {
        let children = if (e >> z) & 1 == 0 {
            [current, path[z]]
        } else {
            [path[z], current]
        };
        node(pp, z + 1, e >> (z + 1), &children)
    });
    let mut cache = [0u32.to_le_bytes(), u32::MAX.to_le_bytes()].concat();
    for j in 0..1u32 << 22 {
        let made_up: Digest = core::array::from_fn(|k| j.to_le_bytes().get(k).copied().unwrap_or(0));
        cache.extend(if j == e >> 10 { above } else { made_up });
    }
    let sk = LeanXmssExpandedSecretKey::from_cache_bytes(&seed, &pk, &cache).unwrap();
    assert_eq!(sign(&sk, &message, e).to_bytes(), sig_bytes);
    let other = LeanXmssExpandedSecretKey::from_cache_bytes(&seed, &pk, &cache).unwrap();
    assert_eq!(other.sign_on(&message, e, 4).to_bytes(), sig_bytes);
}

/// The traversal key of each fixture key from `b` 2 to 16 gives the original signer's signatures in the fixture's order
/// (runs, reorderings, retries, jumps both ways, random leaves): one key signing them all, one restarted from its top
/// level and the state after the first ten, and batches of each key's signatures.
#[test]
fn traversal_keys_sign_as_the_original() {
    let checked = std::sync::atomic::AtomicUsize::new(0);
    on_every_key(|key| {
        if !(2..=16).contains(&key.b) {
            return;
        }
        let height = key.b as usize;
        let (k, top_level) = (2 + height % 2, height.saturating_sub(6));
        let sk = LeanXmssTraversalKey::generate(&key.seed, height, k, top_level, 2).unwrap();
        let pk = sk.public_key();
        assert_eq!(pk.to_bytes(), key.public_key, "b = {}", key.b);
        let digest_at = |signature: &LeanXmssSignature| keccak256_of(&signature.to_bytes());
        for (leaf, m, digest) in &key.signatures {
            assert_eq!(digest_at(&sk.sign(m, *leaf)), *digest, "b = {} at {leaf}", key.b);
        }

        let fresh = LeanXmssTraversalKey::generate(&key.seed, height, k, top_level, 1).unwrap();
        let (before, after) = key.signatures.split_at(10.min(key.signatures.len()));
        for (leaf, m, _) in before {
            fresh.sign(m, *leaf);
        }
        let restarted = LeanXmssTraversalKey::from_top_bytes(&key.seed, &pk, &fresh.top_to_bytes()).unwrap();
        assert!(restarted.load_state(&fresh.state_to_bytes().unwrap()), "b = {}", key.b);
        restarted.prepare_on(after.first().map_or(0, |(leaf, _, _)| *leaf), 2);
        for (leaf, m, digest) in after {
            assert_eq!(
                digest_at(&restarted.sign(m, *leaf)),
                *digest,
                "b = {} at {leaf}, restarted",
                key.b
            );
        }

        let batched = LeanXmssTraversalKey::generate(&key.seed, height, k, top_level, 1).unwrap();
        for chunk in key.signatures.chunks(7) {
            let jobs: Vec<_> = chunk.iter().map(|(leaf, m, _)| (&batched, m, *leaf)).collect();
            let signed: Vec<OnceLock<LeanXmssSignature>> = chunk.iter().map(|_| OnceLock::new()).collect();
            sign_many_traversal_while(&jobs, 3, |_| true, |j, signature| signed[j].set(signature).unwrap());
            for ((leaf, _, digest), signature) in chunk.iter().zip(signed) {
                assert_eq!(
                    digest_at(&signature.into_inner().unwrap()),
                    *digest,
                    "b = {} at {leaf}, batch",
                    key.b
                );
            }
        }
        checked.fetch_add(key.signatures.len(), std::sync::atomic::Ordering::Relaxed);
    });
    assert_eq!(checked.into_inner(), 598);
}
