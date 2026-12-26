//! The Merkle tree over the `2^32` one-time keys. A key pruned at `b` has the leaves `0..2^b`. On each level from `b`
//! to 31, node `1` is a surrogate: a node derived from the seed, in place of the missing subtree.

use crate::*;

/// The lowest level a [`Tree`] stores, whose nodes each have `2^10` leaves under them.
pub(crate) const CACHED_LEVEL: usize = 10;

/// The Merkle node at height `level` and index `j`: `Th(P, ADRSc(TREE, 0, level, j), left | right)`.
pub fn node(pp: &PublicParam, level: usize, j: u32, children: &[Digest; 2]) -> Digest {
    th_digests(pp, &node_adrs(level, j), children)
}

/// The address of node `j` at `level`.
pub fn node_adrs(level: usize, j: u32) -> Adrs {
    adrs(ADRS_TREE, 0, level as u32, j)
}

/// The root that `leaf`, at leaf index `e`, and its `path` reach.
pub(crate) fn tree_fold(pp: &PublicParam, e: LeafIndex, leaf: Digest, path: &[Digest]) -> Digest {
    keccak256::path_fold(leaf, e as usize, path, |level, j, children| {
        node(pp, level, j as u32, children)
    })
}
// `e as usize` keeps every bit of a leaf index.
const _: () = assert!(usize::BITS >= LeafIndex::BITS);

/// The index of the node of `level` above `leaf`.
pub(crate) fn above(leaf: LeafIndex, level: usize) -> u32 {
    (u64::from(leaf) >> level) as u32
}

/// Node `j` of `level`: `nodes[j - first]` if it exists, else the surrogate.
#[cfg(feature = "std")]
fn node_or_surrogate(pp: &PublicParam, seed: &SecretKey, nodes: &[Digest], first: u32, level: usize, j: u32) -> Digest {
    let real = j.checked_sub(first).and_then(|k| nodes.get(k as usize));
    real.copied().unwrap_or_else(|| surrogate(pp, seed, level, j))
}

/// The surrogate node `j` of `level`: the first `n` bytes of SHAKE256 of `P | ADRSc(SURROGATE, 0, level, j) | S`.
#[cfg(feature = "std")]
pub(crate) fn surrogate(pp: &PublicParam, seed: &SecretKey, level: usize, j: u32) -> Digest {
    let mut out = [[0; N]];
    secrets(pp, seed, &adrs(ADRS_SURROGATE, 0, level as u32, j), &mut out);
    out[0]
}

/// Levels `from..=to`, built up from `base`: the nodes of level `from`, starting at node `first`.
#[cfg(feature = "std")]
fn levels(
    pp: &PublicParam,
    seed: &SecretKey,
    first: u32,
    from: usize,
    to: usize,
    base: Vec<Digest>,
) -> Vec<Vec<Digest>> {
    let mut levels = vec![base];
    for level in from + 1..=to {
        let below = levels.last().unwrap();
        let (first_below, first) = (first >> (level - 1 - from), first >> (level - from));
        let child = |c| node_or_surrogate(pp, seed, below, first_below, level - 1, c);
        // As `node` computes them, one batch per level.
        let nodes = (first..first + below.len().div_ceil(2) as u32)
            .map(|j| (node_adrs(level, j), [child(2 * j), child(2 * j + 1)]));
        levels.push(th_many(pp, Vec::from_iter(nodes).into_iter()));
    }
    levels
}

/// The number of nodes at [`CACHED_LEVEL`]: `2^(b - CACHED_LEVEL)`, at least 1.
#[cfg(feature = "std")]
fn cached_nodes(b: u32) -> usize {
    1 << (b as usize).saturating_sub(CACHED_LEVEL)
}

/// Levels `0..=CACHED_LEVEL` under the [`CACHED_LEVEL`] node above `leaf`, hashed over up to `threads` threads.
#[cfg(feature = "std")]
pub(crate) fn subtree(pp: &PublicParam, seed: &SecretKey, b: u32, leaf: LeafIndex, threads: usize) -> Vec<Vec<Digest>> {
    let first = above(leaf, CACHED_LEVEL) << CACHED_LEVEL;
    let base = wots_public_leaves_on(pp, seed, first, 1 << (b as usize).min(CACHED_LEVEL), threads);
    levels(pp, seed, first, 0, CACHED_LEVEL, base)
}

/// The tree of a key pruned at `b`: level `CACHED_LEVEL + k` is `upper[k]`.
#[cfg(feature = "std")]
pub(crate) struct Tree {
    pub(crate) b: u32,
    upper: Vec<Vec<Digest>>,
}

#[cfg(feature = "std")]
impl Tree {
    pub(crate) fn build(pp: &PublicParam, seed: &SecretKey, b: u32) -> Self {
        let cached = (0..cached_nodes(b) as u32)
            .map(|j| subtree(pp, seed, b, j << CACHED_LEVEL, 1)[CACHED_LEVEL][0])
            .collect();
        Self::over(pp, seed, b, cached)
    }

    /// The tree over `cached`, its nodes at [`CACHED_LEVEL`].
    fn over(pp: &PublicParam, seed: &SecretKey, b: u32, cached: Vec<Digest>) -> Self {
        let upper = levels(pp, seed, 0, CACHED_LEVEL, LOG_LIFETIME, cached);
        Self { b, upper }
    }

    /// The tree over the bytes of [`Self::cached`]. `None` if the node count is wrong.
    pub(crate) fn load(pp: &PublicParam, seed: &SecretKey, b: u32, cached: &[u8]) -> Option<Self> {
        let (cached, []) = cached.as_chunks::<N>() else {
            return None;
        };
        (cached.len() == cached_nodes(b)).then(|| Self::over(pp, seed, b, cached.to_vec()))
    }

    /// The nodes at [`CACHED_LEVEL`].
    pub(crate) fn cached(&self) -> &[Digest] {
        &self.upper[0]
    }

    pub(crate) fn root(&self) -> Digest {
        self.upper[LOG_LIFETIME - CACHED_LEVEL][0]
    }

    /// The path of `leaf`, a leaf of the tree, its subtree under [`CACHED_LEVEL`] rebuilt over up to `threads`
    /// threads.
    pub(crate) fn path(
        &self,
        pp: &PublicParam,
        seed: &SecretKey,
        leaf: LeafIndex,
        threads: usize,
    ) -> [Digest; LOG_LIFETIME] {
        let lower = subtree(pp, seed, self.b, leaf, threads);
        core::array::from_fn(|level| {
            let (nodes, first) = match level.checked_sub(CACHED_LEVEL) {
                None => (&lower[level], above(leaf, CACHED_LEVEL) << (CACHED_LEVEL - level)),
                Some(k) => (&self.upper[k], 0),
            };
            node_or_surrogate(pp, seed, nodes, first, level, above(leaf, level) ^ 1)
        })
    }

    /// The path of `leaf`, a leaf of `lower`: below [`LOW_LEVEL`] its siblings are hashed from the seed, from there
    /// to [`CACHED_LEVEL`] they are `lower`'s, and above, the tree's.
    fn path_over(
        &self,
        pp: &PublicParam,
        seed: &SecretKey,
        lower: &Subtree,
        leaf: LeafIndex,
    ) -> [Digest; LOG_LIFETIME] {
        debug_assert_eq!(lower.index, above(leaf, CACHED_LEVEL));
        core::array::from_fn(|level| {
            let j = above(leaf, level) ^ 1;
            if level < LOW_LEVEL {
                return sibling(pp, seed, self.b, level, j);
            }
            let (nodes, first) = match level.checked_sub(CACHED_LEVEL) {
                None => (&lower.levels[level - LOW_LEVEL], lower.index << (CACHED_LEVEL - level)),
                Some(k) => (&self.upper[k], 0),
            };
            node_or_surrogate(pp, seed, nodes, first, level, j)
        })
    }
}

/// Node `j` of `level`, a sibling on a path below [`LOW_LEVEL`], hashed from the seed.
#[cfg(feature = "std")]
fn sibling(pp: &PublicParam, seed: &SecretKey, b: u32, level: usize, j: u32) -> Digest {
    if u64::from(j) << level >= 1 << b {
        return surrogate(pp, seed, level, j);
    }
    let base = wots_public_leaves(pp, seed, j << level, 1 << level);
    levels(pp, seed, j << level, 0, level, base).pop().unwrap()[0]
}

/// The lowest level a cached subtree keeps: a path hashes its siblings below it from the seed, `2^LOW_LEVEL - 1`
/// leaves.
#[cfg(feature = "std")]
pub(crate) const LOW_LEVEL: usize = 1;
#[cfg(feature = "std")]
const _: () = assert!(LOW_LEVEL <= CACHED_LEVEL);

/// The nodes of levels [`LOW_LEVEL`]`..=`[`CACHED_LEVEL`] of one subtree under [`CACHED_LEVEL`], level
/// `LOW_LEVEL + k` at `levels[k]`. Public: no secret.
#[cfg(feature = "std")]
struct Subtree {
    /// The subtree's node at [`CACHED_LEVEL`].
    index: u32,
    levels: Vec<Vec<Digest>>,
}

/// A subtree hashed a block of `2^LOW_LEVEL` leaves at a time: its nodes of [`LOW_LEVEL`] so far, from the first.
#[cfg(feature = "std")]
struct Partial {
    b: u32,
    index: u32,
    built: Vec<Digest>,
}

#[cfg(feature = "std")]
impl Partial {
    /// Subtree `index` of a key pruned at `b`, nothing hashed yet, if the key has it.
    fn new(b: u32, index: u32) -> Option<Self> {
        ((index as usize) < cached_nodes(b)).then(|| Self {
            b,
            index,
            built: Vec::new(),
        })
    }

    /// The blocks of the subtree, built or not.
    fn blocks(&self) -> usize {
        1 << (self.b as usize).min(CACHED_LEVEL).saturating_sub(LOW_LEVEL)
    }

    /// The subtree's first node of [`LOW_LEVEL`].
    fn first(&self) -> u32 {
        self.index << (CACHED_LEVEL - LOW_LEVEL)
    }

    /// Hashes the next `count` blocks, or those left, over up to `threads` threads.
    fn build(&mut self, pp: &PublicParam, seed: &SecretKey, count: usize, threads: usize) {
        let count = count.min(self.blocks() - self.built.len());
        if count == 0 {
            return;
        }
        let first = (self.first() + self.built.len() as u32) << LOW_LEVEL;
        let leaves = count << (self.b as usize).min(LOW_LEVEL);
        let base = wots_public_leaves_on(pp, seed, first, leaves, threads);
        let nodes = levels(pp, seed, first, 0, LOW_LEVEL, base).pop().unwrap();
        debug_assert_eq!(nodes.len(), count);
        self.built.extend(nodes);
    }

    /// The whole subtree, its blocks left hashed.
    fn finish(mut self, pp: &PublicParam, seed: &SecretKey, threads: usize) -> Subtree {
        self.build(pp, seed, usize::MAX, threads);
        let first = self.first();
        Subtree {
            index: self.index,
            levels: levels(pp, seed, first, LOW_LEVEL, CACHED_LEVEL, self.built),
        }
    }
}

/// How far past the start of its subtree the frontier keeps the subtree before.
#[cfg(feature = "std")]
const PREVIOUS_KEPT: LeafIndex = 64;

/// The place of `leaf` in its subtree.
#[cfg(feature = "std")]
fn within_subtree(leaf: LeafIndex) -> LeafIndex {
    leaf % (1 << CACHED_LEVEL)
}

/// What a key keeps between signatures to give paths without rebuilding their subtrees: the subtree of the highest
/// leaf signed (the frontier), the one before it until the frontier is [`PREVIOUS_KEPT`] leaves into its own, for a
/// leaf signed out of order across their boundary, and the next one, hashed a few blocks a signature, so that it is
/// whole when a sequential signer reaches it. Public nodes only: the one-time keys' secrets are hashed and wiped as
/// [`wots_public_leaves`] does.
#[cfg(feature = "std")]
#[derive(Default)]
pub(crate) struct Paths {
    frontier: Option<LeafIndex>,
    current: Option<Subtree>,
    previous: Option<Subtree>,
    next: Option<Partial>,
    /// Subtrees the frontier reached before they were hashed ahead whole, and paths given by rebuilding their subtree.
    #[cfg(test)]
    rebuilt: (usize, usize),
}

#[cfg(feature = "std")]
impl Paths {
    /// The path of `leaf` in `tree`, as [`Tree::path`] gives it, from the cached subtrees when they hold it.
    pub(crate) fn path(
        &mut self,
        tree: &Tree,
        pp: &PublicParam,
        seed: &SecretKey,
        leaf: LeafIndex,
        threads: usize,
    ) -> [Digest; LOG_LIFETIME] {
        self.prepare(tree, pp, seed, leaf, threads);
        let index = above(leaf, CACHED_LEVEL);
        let cached = [&self.current, &self.previous]
            .into_iter()
            .flatten()
            .find(|t| t.index == index);
        let path = match cached {
            Some(lower) => tree.path_over(pp, seed, lower, leaf),
            None => {
                #[cfg(test)]
                {
                    self.rebuilt.1 += 1;
                }
                tree.path(pp, seed, leaf, threads)
            }
        };
        self.pace(pp, seed);
        path
    }

    /// Hashes the subtree of `leaf` ahead of a signature there, as [`Self::path`] does: moves the frontier up to
    /// `leaf`, into its subtree, the next one if it was hashed ahead, else built.
    pub(crate) fn prepare(&mut self, tree: &Tree, pp: &PublicParam, seed: &SecretKey, leaf: LeafIndex, threads: usize) {
        if self.frontier.is_some_and(|frontier| leaf <= frontier) {
            return;
        }
        self.frontier = Some(leaf);
        let index = above(leaf, CACHED_LEVEL);
        if self.current.as_ref().is_some_and(|t| t.index == index) {
            if within_subtree(leaf) >= PREVIOUS_KEPT {
                self.previous = None;
            }
            return;
        }
        let old = self.current.take();
        self.previous = old.filter(|t| t.index + 1 == index);
        let next = self.next.take().filter(|p| p.index == index);
        #[cfg(test)]
        {
            let ready = next.as_ref().is_some_and(|p| p.built.len() == p.blocks());
            self.rebuilt.0 += usize::from(!ready);
        }
        let partial = next.or_else(|| Partial::new(tree.b, index)).expect("a leaf of the key");
        self.current = Some(partial.finish(pp, seed, threads));
        self.next = Partial::new(tree.b, index + 1);
    }

    /// Hashes the next subtree's blocks, spread over the leaves of the frontier's subtree after the frontier.
    fn pace(&mut self, pp: &PublicParam, seed: &SecretKey) {
        let (Some(next), Some(frontier)) = (&mut self.next, self.frontier) else {
            return;
        };
        let from_frontier = (1 << CACHED_LEVEL) - within_subtree(frontier) as usize;
        let left = next.blocks() - next.built.len();
        next.build(pp, seed, left.div_ceil(from_frontier), 1);
    }

    /// The frontier's subtree, to keep across a restart ([`Self::load_frontier`]): its index and its nodes of
    /// [`LOW_LEVEL`]. Public nodes only. `None` before the key signs.
    pub(crate) fn frontier_bytes(&self) -> Option<Vec<u8>> {
        let current = self.current.as_ref()?;
        let mut out = current.index.to_le_bytes().to_vec();
        out.extend(current.levels[0].as_flattened());
        Some(out)
    }

    /// Takes the subtree of [`Self::frontier_bytes`], if the key has not signed yet and its nodes hash to the tree's
    /// node above them: the key then signs in it without hashing it. Whether it is taken. The frontier stays where it
    /// is until the key signs or prepares a leaf: a subtree that does not hold that leaf is dropped then, and the
    /// frontier starts at the leaf, so that a subtree ahead of the key's next leaf costs one subtree, not one for each
    /// leaf before it.
    pub(crate) fn load_frontier(&mut self, tree: &Tree, pp: &PublicParam, seed: &SecretKey, bytes: &[u8]) -> bool {
        let Some((index, nodes)) = bytes.split_first_chunk() else {
            return false;
        };
        let (nodes, []) = nodes.as_chunks::<N>() else {
            return false;
        };
        let Some(partial) = Partial::new(tree.b, u32::from_le_bytes(*index)) else {
            return false;
        };
        if self.frontier.is_some() || nodes.len() != partial.blocks() {
            return false;
        }
        let index = partial.index;
        let levels = levels(pp, seed, partial.first(), LOW_LEVEL, CACHED_LEVEL, nodes.to_vec());
        if levels[CACHED_LEVEL - LOW_LEVEL][0] != tree.cached()[index as usize] {
            return false;
        }
        self.next = Partial::new(tree.b, index + 1);
        self.current = Some(Subtree { index, levels });
        true
    }
}

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::*;

    /// Node `j` of `level`, computed directly: real if a leaf below `2^b` is under it, else a surrogate.
    fn by_the_rule(pp: &PublicParam, seed: &SecretKey, b: u32, level: usize, j: u32) -> Digest {
        if u64::from(j) > ((1u64 << b) - 1) >> level {
            node_or_surrogate(pp, seed, &[], 0, level, j)
        } else if level == 0 {
            crate::wots::tests::one_key_leaf(pp, seed, j)
        } else {
            let child = |c| by_the_rule(pp, seed, b, level - 1, c);
            node(pp, level, j, &[child(2 * j), child(2 * j + 1)])
        }
    }

    /// `Tree::build` gives the same root as `by_the_rule`, for `b` below, at and above [`CACHED_LEVEL`].
    #[test]
    fn root_follows_the_rule() {
        let seed = [5; 32];
        for b in [0, 1, 3, 10, 11] {
            let (pp, _) = key_values(&seed, &(0..=((1u64 << b) - 1) as LeafIndex));
            let root = Tree::build(&pp, &seed, b).root();
            assert_eq!(root, by_the_rule(&pp, &seed, b, LOG_LIFETIME, 0), "b = {b}");
        }
    }

    /// A sequential signer across three subtrees, from inside the first, with a few leaves out of order across each
    /// boundary, builds one subtree whole, the first, and gets every path from the cache: the paths `Tree::path`
    /// gives.
    #[test]
    fn sequential_paths_come_from_the_cache() {
        let (seed, b) = ([8; 32], 13);
        let (pp, _) = key_values(&seed, &(0..=8191));
        let tree = Tree::build(&pp, &seed, b);
        let mut paths = Paths::default();
        let mut order: Vec<LeafIndex> = (3500..6200).collect();
        for boundary in [4096, 5120, 6144] {
            let at = order.iter().position(|&leaf| leaf == boundary).unwrap();
            order.swap(at - 1, at);
            order.swap(at + 2, at + 3);
        }
        for (k, &leaf) in order.iter().enumerate() {
            let path = paths.path(&tree, &pp, &seed, leaf, 1);
            if k % 151 == 0 || (4090..4100).contains(&leaf) {
                assert_eq!(path, tree.path(&pp, &seed, leaf, 1), "{leaf}");
            }
        }
        assert_eq!(paths.rebuilt, (1, 0));
    }

    /// A kept subtree serves the paths of its leaves without building one. A kept subtree ahead of the leaves the key
    /// signs at costs one subtree, that of the first of them, and is dropped; so does one behind them.
    #[test]
    fn a_kept_subtree_is_taken_only_where_the_key_signs() {
        let (seed, b) = ([6; 32], 13);
        let (pp, _) = key_values(&seed, &(0..=8191));
        let tree = Tree::build(&pp, &seed, b);
        let kept_at = |leaf| {
            let mut kept = Paths::default();
            kept.prepare(&tree, &pp, &seed, leaf, 1);
            kept.frontier_bytes().unwrap()
        };
        let (ahead, behind) = (kept_at(3500), kept_at(1100));
        for (bytes, signed, rebuilt) in [
            (&ahead, 3500..3600, (0, 0)),
            (&ahead, 2100..2300, (1, 0)),
            (&behind, 2100..2300, (1, 0)),
        ] {
            let mut paths = Paths::default();
            assert!(paths.load_frontier(&tree, &pp, &seed, bytes));
            for leaf in signed.clone() {
                let path = paths.path(&tree, &pp, &seed, leaf, 1);
                if leaf % 37 == 0 {
                    assert_eq!(path, tree.path(&pp, &seed, leaf, 1), "{leaf}");
                }
            }
            assert_eq!(paths.rebuilt, rebuilt, "{signed:?}");
            assert!(!paths.load_frontier(&tree, &pp, &seed, bytes));
        }
    }
}
