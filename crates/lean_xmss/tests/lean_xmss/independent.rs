//! A second signer, from the specification's text alone, over the `sha3` crate's Keccak-256 and SHAKE256, one hash at
//! a time and recursive: random keys, leaf orders and messages sign to the same bytes with it as with the crate's
//! signer, on one thread and on several, and verify.

use lean_xmss::*;
use rand::{Rng, SeedableRng, rngs::StdRng};
use sha3::digest::{Digest as _, ExtendableOutput, Update};
use std::collections::HashMap;
use std::ops::RangeInclusive;

const N: usize = 20;
const V: usize = 80;
const FRAME: &[u8] = b"\x00\x12leanXMSS:160-v1\x00\x00\x00";

fn adrs(typ: u8, keypair: u32, word2: u32, word3: u32) -> Vec<u8> {
    [
        &[0u8; 9][..],
        &[typ],
        &keypair.to_be_bytes(),
        &word2.to_be_bytes(),
        &word3.to_be_bytes(),
    ]
    .concat()
}

fn keccak(parts: &[&[u8]]) -> [u8; 32] {
    let mut h = sha3::Keccak256::new();
    for part in parts {
        sha3::Digest::update(&mut h, part);
    }
    h.finalize().into()
}

fn shake(parts: &[&[u8]], len: usize) -> Vec<u8> {
    let mut h = sha3::Shake256::default();
    for part in parts {
        h.update(part);
    }
    let mut out = vec![0; len];
    h.finalize_xof_into(&mut out);
    out
}

/// A pruned key, every node of its tree computed when first asked for.
struct Reference {
    seed: [u8; 32],
    leaves: RangeInclusive<u32>,
    pp: Vec<u8>,
    sk_prf: Vec<u8>,
    nodes: HashMap<(usize, u32), Vec<u8>>,
}

impl Reference {
    fn new(seed: [u8; 32], leaves: RangeInclusive<u32>) -> Self {
        let block = [
            &b"leanXMSS"[..],
            &[0; 4],
            &leaves.start().to_be_bytes(),
            &leaves.end().to_be_bytes(),
        ]
        .concat();
        let keys = shake(&[&block, &adrs(9, 0, 0, 0), &seed], N + 32);
        Self {
            seed,
            leaves,
            pp: keys[..N].to_vec(),
            sk_prf: keys[N..].to_vec(),
            nodes: HashMap::new(),
        }
    }

    fn th(&self, a: &[u8], x: &[u8]) -> Vec<u8> {
        keccak(&[&self.pp, a, x])[..N].to_vec()
    }

    fn chain(&self, e: u32, i: usize, from: usize, to: usize, mut value: Vec<u8>) -> Vec<u8> {
        for j in from..to {
            value = self.th(&adrs(0, e, i as u32, j as u32), &value);
        }
        value
    }

    fn starts(&self, e: u32) -> Vec<u8> {
        shake(&[&self.pp, &adrs(5, e, 0, 0), &self.seed], V * N)
    }

    fn node(&mut self, level: usize, j: u32) -> Vec<u8> {
        if let Some(node) = self.nodes.get(&(level, j)) {
            return node.clone();
        }
        let (first, last) = (u64::from(j) << level, ((u64::from(j) + 1) << level) - 1);
        let real = first <= u64::from(*self.leaves.end()) && last >= u64::from(*self.leaves.start());
        let node = if !real {
            shake(&[&self.pp, &adrs(8, 0, level as u32, j), &self.seed], N)
        } else if level == 0 {
            let starts = self.starts(j);
            let ends: Vec<u8> = (0..V)
                .flat_map(|i| self.chain(j, i, 0, 3, starts[i * N..][..N].to_vec()))
                .collect();
            self.th(&adrs(1, j, 0, 0), &ends)
        } else {
            let (left, right) = (self.node(level - 1, 2 * j), self.node(level - 1, 2 * j + 1));
            self.th(&adrs(2, 0, level as u32, j), &[left, right].concat())
        };
        self.nodes.insert((level, j), node.clone());
        node
    }

    fn public_key(&mut self) -> Vec<u8> {
        [self.pp.clone(), self.node(32, 0)].concat()
    }

    fn sign(&mut self, message: &[u8; 40], e: u32) -> Vec<u8> {
        let root = self.node(32, 0);
        let r0 = keccak(&[&self.sk_prf, &self.pp, FRAME, message, &e.to_be_bytes()]);
        let (high, low) = (
            u32::from_be_bytes(r0[..4].try_into().unwrap()),
            u128::from_be_bytes(r0[4..N].try_into().unwrap()),
        );
        let (r, digits) = (0u64..)
            .find_map(|c| {
                let (low, carry) = low.overflowing_add(c.into());
                let r = [&high.wrapping_add(carry.into()).to_be_bytes()[..], &low.to_be_bytes()].concat();
                let d = keccak(&[&r, &self.pp, &root, FRAME, message, &e.to_be_bytes()]);
                let digits: Vec<usize> = d[..N]
                    .iter()
                    .flat_map(|b| [b >> 6, (b >> 4) & 3, (b >> 2) & 3, b & 3])
                    .map(usize::from)
                    .collect();
                (digits.iter().sum::<usize>() == 160).then_some((r, digits))
            })
            .unwrap();
        let starts = self.starts(e);
        let values: Vec<u8> = (0..V)
            .flat_map(|i| self.chain(e, i, 0, digits[i], starts[i * N..][..N].to_vec()))
            .collect();
        let path: Vec<u8> = (0..32)
            .flat_map(|level| self.node(level, ((u64::from(e) >> level) as u32) ^ 1))
            .collect();
        [&e.to_be_bytes()[..], &r, &values, &path].concat()
    }
}

/// The public parameter of the key of `seed` over `leaves`.
pub(crate) fn public_param(seed: &[u8; 32], leaves: RangeInclusive<u32>) -> [u8; N] {
    Reference::new(*seed, leaves).pp.try_into().unwrap()
}

/// Random keys of up to `2^12` leaves, each signing at random leaves in runs: forward steps of one, small steps back,
/// retries, jumps either way and the first and last leaves.
#[test]
fn random_keys_sign_as_the_independent_signer() {
    let mut rng = StdRng::seed_from_u64(0x0005_eed0_f1ea);
    let mut count = 0;
    for k in 0..6 {
        let seed: [u8; 32] = rng.random();
        let b = [0, 1, 3, 10, 11, 12][k];
        let leaves = 0..=(1u32 << b) - 1;
        let mut reference = Reference::new(seed, leaves.clone());
        let sk = LeanXmssExpandedSecretKey::pruned(&seed, b).unwrap();
        let pk = sk.public_key();
        assert_eq!(pk.to_bytes()[..], reference.public_key()[..], "{leaves:?}");
        let mut leaf = 0u32;
        for step in 0..30 {
            leaf = match rng.random_range(0..10u32) {
                0 => leaf.saturating_sub(rng.random_range(1..4)),
                1 => rng.random_range(leaves.clone()),
                2 => *[0, *leaves.end()].get(step % 2).unwrap(),
                3 => leaf,
                4..=u32::MAX => leaf.saturating_add(1).min(*leaves.end()),
            };
            let message: [u8; 40] = rng.random();
            let want = reference.sign(&message, leaf);
            let got = sign(&sk, &message, leaf);
            assert_eq!(got.to_bytes()[..], want[..], "{leaves:?} at {leaf}");
            assert_eq!(
                sk.sign_on(&message, leaf, 3),
                got,
                "{leaves:?} at {leaf}, three threads"
            );
            assert!(verify(&pk, &message, &got));
            count += 1;
        }
    }
    assert_eq!(count, 180);
}
