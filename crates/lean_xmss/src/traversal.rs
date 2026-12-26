//! A key that keeps only what its next signatures need: the path of the next leaf, updated by Merkle tree traversal
//! (the BDS algorithm, as RFC 8391's fast XMSS keeps it, with its parameter `k`), the paths of the last leaves, up to
//! [`WINDOW`], for messages signed out of order or again, and one level of its tree near the top, from which a jump
//! rebuilds the traversal. The same signatures as [`LeanXmssExpandedSecretKey`] over the same leaves.
//!
//! The key's leaves are those of the specification's `keygen S b`, `0..2^b` (`b` is `height` here, 32 for the full
//! key). Above level `b`, the path's nodes are surrogates, as for [`LeanXmssExpandedSecretKey::pruned`] with that `b`.

use core::ops::RangeInclusive;
use std::collections::VecDeque;
use std::sync::Mutex;

use crate::scheme::BatchKey;
use crate::*;

/// The paths a key keeps of the leaves it signed last: a leaf that many below the highest one signed or prepared
/// still signs without rebuilding the traversal, and a rebuild keeps the leaves below its own, up to the jump. A signer
/// that reserves leaves ahead of the ones it uses starts again past all of them, and further at each start before it
/// signs again: one that writes 32 at a time, writes again below 16 and writes once at each start is 48 ahead after one
/// start and `48 + 32 * (n - 1)` after `n`, so it signs its last messages again after up to 31 starts. Neighbouring
/// paths share most of their nodes, and the window keeps each once: about `2 * WINDOW + height` nodes, 42 KB for the
/// specification's key.
///
/// A key keeps at most `jump + 1` leaves: a leaf further below rebuilds for about what moving on `jump` leaves costs.
/// So a key below `2^22` leaves keeps fewer, 25 for one of `2^16` leaves (2 KB).
pub const WINDOW: usize = 1024;

/// The rounds whose one-time keys [`Bds::round`] hashes at once.
const LOOKAHEAD: usize = 4;

/// The rounds whose one-time keys a traversal moving on to a leaf further ahead hashes at once: pieces enough to share
/// among the threads.
const MOVE_AHEAD: u64 = 256;

/// The leaves under a node that [`subtree_node`] hashes at once, on one thread.
const BLOCK_LEVEL: usize = 10;

/// What a traversal hashes: the leaves and nodes of one aligned block of a tree, indices counted from the block's
/// first leaf and first node of each level.
pub(crate) trait Nodes: Sync {
    /// Leaves `first..first + n`, over up to `threads` threads.
    fn leaves(&self, first: u64, n: usize, threads: usize) -> Vec<Digest>;
    /// Node `j` of `level`, from its two children.
    fn node(&self, level: usize, j: u64, children: &[Digest; 2]) -> Digest;
}

/// A key's leaves and nodes in its block from leaf `first`.
pub(crate) struct KeyNodes<'a> {
    pub(crate) pp: &'a PublicParam,
    pub(crate) seed: &'a SecretKey,
    pub(crate) first: LeafIndex,
}

impl Nodes for KeyNodes<'_> {
    fn leaves(&self, first: u64, n: usize, threads: usize) -> Vec<Digest> {
        wots_public_leaves_on(self.pp, self.seed, self.first + first as LeafIndex, n, threads)
    }

    fn node(&self, level: usize, j: u64, children: &[Digest; 2]) -> Digest {
        node(self.pp, level, above(self.first, level) + j as u32, children)
    }
}

/// Node `j` of `level` of the block, hashed from its leaves over up to `threads` threads.
pub(crate) fn subtree_node(nodes: &impl Nodes, level: usize, j: u64, threads: usize) -> Digest {
    let low = level.min(BLOCK_LEVEL);
    let blocks = 1usize << (level - low);
    let first = j << (level - low);
    let block = |b: usize| -> Digest {
        let leaves = nodes.leaves((first + b as u64) << low, 1 << low, 1);
        hash_up(nodes, 0, (first + b as u64) << low, leaves)[0]
    };
    let roots: Vec<Digest> = if threads <= 1 || blocks == 1 {
        (0..blocks).map(block).collect()
    } else {
        use std::sync::{OnceLock, atomic::AtomicUsize, atomic::Ordering::Relaxed};
        let roots: Vec<OnceLock<Digest>> = (0..blocks).map(|_| OnceLock::new()).collect();
        let next = AtomicUsize::new(0);
        crate::pool::run(threads.min(blocks), &|_| {
            loop {
                let b = next.fetch_add(1, Relaxed);
                if b >= blocks {
                    return;
                }
                let _ = roots[b].set(block(b));
            }
        });
        roots
            .into_iter()
            .map(|root| root.into_inner().expect("every block hashed"))
            .collect()
    };
    hash_up(nodes, low, first, roots)[0]
}

/// Every node of `level` of the block of height `height`, hashed from the leaves over up to `threads` threads.
pub(crate) fn level_nodes(nodes: &impl Nodes, height: usize, level: usize, threads: usize) -> Vec<Digest> {
    // Each task hashes one node of `unit` and returns its nodes of `level`.
    let unit = level.max(BLOCK_LEVEL).min(height);
    let tasks = 1usize << (height - unit);
    let task = |t: usize| -> Vec<Digest> {
        if unit == level {
            return vec![subtree_node(nodes, level, t as u64, 1)];
        }
        let first = (t as u64) << unit;
        let mut values = nodes.leaves(first, 1 << unit, 1);
        let mut at = (0, first);
        while at.0 < level {
            values = hash_up_once(nodes, at.0, at.1, &values);
            at = (at.0 + 1, at.1 >> 1);
        }
        values
    };
    if threads <= 1 || tasks == 1 {
        return (0..tasks).flat_map(task).collect();
    }
    use std::sync::{OnceLock, atomic::AtomicUsize, atomic::Ordering::Relaxed};
    let done: Vec<OnceLock<Vec<Digest>>> = (0..tasks).map(|_| OnceLock::new()).collect();
    let next = AtomicUsize::new(0);
    crate::pool::run(threads.min(tasks), &|_| {
        loop {
            let t = next.fetch_add(1, Relaxed);
            if t >= tasks {
                return;
            }
            let _ = done[t].set(task(t));
        }
    });
    done.into_iter()
        .flat_map(|nodes| nodes.into_inner().expect("every task hashed"))
        .collect()
}

/// The nodes of `level + 1` above `values`, the nodes `first..` of `level`.
fn hash_up_once(nodes: &impl Nodes, level: usize, first: u64, values: &[Digest]) -> Vec<Digest> {
    values
        .as_chunks::<2>()
        .0
        .iter()
        .enumerate()
        .map(|(i, pair)| nodes.node(level + 1, (first >> 1) + i as u64, pair))
        .collect()
}

/// The nodes above `values`, the nodes `first..` of `level`, up to the one node they are under.
fn hash_up(nodes: &impl Nodes, mut level: usize, mut first: u64, mut values: Vec<Digest>) -> Vec<Digest> {
    while values.len() > 1 {
        values = hash_up_once(nodes, level, first, &values);
        level += 1;
        first >>= 1;
    }
    values
}

/// One level of the block's tree, `level`, every node of it: public, and enough to rebuild the traversal at any leaf.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct Top {
    pub(crate) level: usize,
    pub(crate) nodes: Vec<Digest>,
}

impl Top {
    /// Node `j` of `level`, at or above the top's level.
    fn node(&self, nodes: &impl Nodes, level: usize, j: u64) -> Digest {
        let span = level - self.level;
        let first = j << span;
        let under = self.nodes[first as usize..(first + (1 << span)) as usize].to_vec();
        hash_up(nodes, self.level, first, under)[0]
    }
}

/// A treehash instance: it hashes, ahead of time, the node of its level that the path takes next.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Treehash {
    node: Digest,
    /// The next leaf it hashes.
    next: u64,
    /// Its nodes on the shared stack, at the top.
    used: u8,
    done: bool,
}

/// The BDS state of a block of height `height` at leaf `next`: the leaf's path, and what the next paths need.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Bds {
    height: usize,
    k: usize,
    /// The leaf whose path `auth` is.
    next: u64,
    auth: Vec<Digest>,
    /// Right nodes kept for the parent that the path takes later, one for each two levels.
    keep: Vec<Digest>,
    /// One instance for each level below `height - k`.
    treehash: Vec<Treehash>,
    /// The treehash instances' shared stack: nodes and their levels.
    stack: Vec<(Digest, u8)>,
    /// The right nodes of the `k - 1` levels below the top, kept whole.
    retain: Vec<Digest>,
    /// The one-time keys the next rounds take, in order, hashed ahead. Not part of the state's bytes.
    ahead: VecDeque<Digest>,
}

/// Where the right node `j` (odd, at least 3) of `level`, one of the `k - 1` levels below the top, is in `retain`.
fn retain_at(height: usize, level: usize, j: u64) -> usize {
    (1 << (height - 1 - level)) + level - height + ((j - 3) >> 1) as usize
}

impl Bds {
    /// The traversal at leaf `at`, its nodes hashed from the leaves below the top's level and from the top above it.
    pub(crate) fn restore(nodes: &impl Nodes, height: usize, k: usize, top: &Top, at: u64, threads: usize) -> Self {
        assert!(
            k >= 2 && k <= height && (height - k).is_multiple_of(2),
            "k from 2 to the height, of its parity"
        );
        let value = |level: usize, j: u64| {
            if level >= top.level {
                top.node(nodes, level, j)
            } else {
                subtree_node(nodes, level, j, threads)
            }
        };
        let auth = (0..height).map(|level| value(level, (at >> level) ^ 1)).collect();
        let mut keep = vec![[0; N]; height / 2];
        for level in 0..height - 1 {
            if (at >> level) & 1 == 1 && (at >> (level + 1)) & 1 == 0 {
                keep[level / 2] = value(level, at >> level);
            }
        }
        let treehash = (0..height - k)
            .map(|level| {
                // The path takes level `level`'s instance at the next leaf above `at` whose index is a multiple of
                // `2^(level + 1)`: the node right of that leaf's.
                let taken = (at | ((1 << (level + 1)) - 1)) + 1;
                let j = (taken >> level) + 1;
                let node = if (j << level) < 1 << height {
                    value(level, j)
                } else {
                    [0; N]
                };
                Treehash {
                    node,
                    next: 0,
                    used: 0,
                    done: true,
                }
            })
            .collect();
        let mut retain = vec![[0; N]; (1 << k) - k - 1];
        for level in height - k..height - 1 {
            for j in ((at >> level) + 1..1 << (height - level)).filter(|j| j % 2 == 1 && *j >= 3) {
                retain[retain_at(height, level, j)] = value(level, j);
            }
        }
        Self {
            height,
            k,
            next: at,
            auth,
            keep,
            treehash,
            stack: Vec::new(),
            retain,
            ahead: VecDeque::new(),
        }
    }

    /// The treehash instance that updates next: the one whose lowest node on the stack is lowest.
    fn chosen(&self) -> Option<usize> {
        let mut chosen = None;
        let mut lowest = self.height;
        for (level, instance) in self.treehash.iter().enumerate() {
            let low = if instance.done {
                self.height
            } else if instance.used == 0 {
                level
            } else {
                let on_stack = &self.stack[self.stack.len() - usize::from(instance.used)..];
                on_stack
                    .iter()
                    .map(|&(_, l)| usize::from(l))
                    .min()
                    .unwrap_or(self.height)
            };
            if low < lowest {
                lowest = low;
                chosen = Some(level);
            }
        }
        chosen
    }

    /// One update of instance `level` with its next leaf, `leaf`; without `nodes`, only its schedule.
    fn update(&mut self, level: usize, leaf: Digest, nodes: Option<&impl Nodes>) {
        let instance = &mut self.treehash[level];
        let index = instance.next;
        let mut value = leaf;
        let mut height = 0;
        while instance.used > 0 && self.stack.last().is_some_and(|&(_, l)| usize::from(l) == height) {
            let (left, _) = self.stack.pop().expect("a node on the stack");
            if let Some(nodes) = nodes {
                value = nodes.node(height + 1, index >> (height + 1), &[left, value]);
            }
            height += 1;
            instance.used -= 1;
        }
        if height == level {
            instance.node = value;
            instance.done = true;
        } else {
            self.stack.push((value, height as u8));
            instance.used += 1;
            instance.next += 1;
        }
    }

    /// Moves to the next leaf: its path, and `(height - k) / 2` treehash updates. The one-time keys of the next
    /// `rounds` rounds, at least [`LOOKAHEAD`], are hashed at once over up to `threads` threads when none are hashed
    /// ahead, so that their runs are long enough for the batched hash. Returns the one-time keys it hashed.
    pub(crate) fn round(&mut self, nodes: &impl Nodes, threads: usize, rounds: usize) -> usize {
        let mut hashed = 0;
        if self.ahead.is_empty() {
            // The rounds' choices depend on indices only: a copy that hashes nothing makes the same ones.
            let mut dry = self.clone();
            let mut wanted = Vec::new();
            for _ in 0..rounds.max(LOOKAHEAD) {
                dry.step(None::<&KeyNodes<'_>>, &mut |index| {
                    wanted.push(index);
                    [0; N]
                });
            }
            let mut sorted = wanted.clone();
            sorted.sort_unstable();
            sorted.dedup();
            let values = leaves_of(nodes, &sorted, threads);
            hashed = sorted.len();
            self.ahead = wanted
                .iter()
                .map(|index| values[sorted.binary_search(index).expect("a wanted leaf")])
                .collect();
        }
        let mut ahead = core::mem::take(&mut self.ahead);
        self.step(Some(nodes), &mut |_| {
            ahead.pop_front().expect("the leaves of the rounds ahead")
        });
        // The memory of a long move's one-time keys goes once they are taken.
        if !ahead.is_empty() {
            self.ahead = ahead;
        }
        hashed
    }

    /// One round, its leaves from `leaf`; without `nodes`, only its choices.
    fn step(&mut self, nodes: Option<&impl Nodes>, leaf: &mut dyn FnMut(u64) -> Digest) {
        let s = self.next;
        self.next += 1;
        if self.next >= 1 << self.height {
            return;
        }
        let height = self.height;
        let tau = (s.trailing_ones() as usize).min(height - 1);
        let children = (tau > 0).then(|| [self.auth[tau - 1], self.keep[(tau - 1) / 2]]);
        if (s >> (tau + 1)) & 1 == 0 && tau < height - 1 {
            self.keep[tau / 2] = self.auth[tau];
        }
        match children {
            None => self.auth[0] = leaf(s),
            Some(children) => {
                if let Some(nodes) = nodes {
                    self.auth[tau] = nodes.node(tau, s >> tau, &children);
                }
                for level in 0..tau {
                    self.auth[level] = if level < height - self.k {
                        self.treehash[level].node
                    } else {
                        self.retain[retain_at(height, level, (((s >> level) - 1) >> 1) * 2 + 3)]
                    };
                }
                for level in 0..tau.min(height - self.k) {
                    let first = s + 1 + 3 * (1 << level);
                    if first < 1 << height {
                        self.treehash[level] = Treehash {
                            node: [0; N],
                            next: first,
                            used: 0,
                            done: false,
                        };
                    }
                }
            }
        }
        for _ in 0..(height - self.k) / 2 {
            let Some(level) = self.chosen() else { break };
            let value = leaf(self.treehash[level].next);
            self.update(level, value, nodes);
        }
    }

    /// Bytes for [`Self::from_bytes`]. Public nodes only.
    pub(crate) fn to_bytes(&self) -> Vec<u8> {
        let mut out = vec![self.height as u8, self.k as u8];
        out.extend(self.next.to_le_bytes());
        for nodes in [&self.auth, &self.keep, &self.retain] {
            out.extend(nodes.as_flattened());
        }
        for instance in &self.treehash {
            out.extend(instance.node);
            out.extend(instance.next.to_le_bytes());
            out.extend([instance.used, u8::from(instance.done)]);
        }
        out.push(self.stack.len() as u8);
        for (node, level) in &self.stack {
            out.extend(node);
            out.push(*level);
        }
        out
    }

    /// The state of [`Self::to_bytes`], if the bytes are one of a block of height `height` with `k`.
    pub(crate) fn from_bytes(bytes: &[u8], height: usize, k: usize) -> Option<Self> {
        let mut rest = bytes;
        let mut take = |n: usize| -> Option<&[u8]> {
            let (head, tail) = rest.split_at_checked(n)?;
            rest = tail;
            Some(head)
        };
        if take(2)? != [height as u8, k as u8] {
            return None;
        }
        let next = u64::from_le_bytes(take(8)?.try_into().ok()?);
        let mut digests = |count: usize| -> Option<Vec<Digest>> { Some(take(count * N)?.as_chunks::<N>().0.to_vec()) };
        let auth = digests(height)?;
        let keep = digests(height / 2)?;
        let retain = digests((1 << k) - k - 1)?;
        let mut treehash = Vec::with_capacity(height - k);
        for _ in 0..height - k {
            let node: Digest = take(N)?.try_into().ok()?;
            let next = u64::from_le_bytes(take(8)?.try_into().ok()?);
            let [used, done] = take(2)?.try_into().ok()?;
            treehash.push(Treehash {
                node,
                next,
                used,
                done: done == 1,
            });
        }
        let [count] = take(1)?.try_into().ok()?;
        let mut stack = Vec::with_capacity(usize::from(count));
        for _ in 0..count {
            let node: Digest = take(N)?.try_into().ok()?;
            let [level] = take(1)?.try_into().ok()?;
            stack.push((node, level));
        }
        let used: usize = treehash.iter().map(|instance| usize::from(instance.used)).sum();
        (rest.is_empty() && next <= 1 << height && used == stack.len()).then_some(Self {
            height,
            k,
            next,
            auth,
            keep,
            treehash,
            stack,
            retain,
            ahead: VecDeque::new(),
        })
    }

    /// The bytes of memory the state holds: its nodes, instances and stack, at their capacity.
    pub(crate) fn heap_bytes(&self) -> usize {
        (self.auth.capacity() + self.keep.capacity() + self.retain.capacity()) * N
            + self.treehash.capacity() * size_of::<Treehash>()
            + self.stack.capacity() * size_of::<(Digest, u8)>()
            + self.ahead.capacity() * N
    }
}

/// The leaves at `indices`, in order, over up to `threads` threads: each run of consecutive ones in pieces of up to
/// [`LEAF_GROUP`], a piece hashed at once on one thread.
fn leaves_of(nodes: &impl Nodes, indices: &[u64], threads: usize) -> Vec<Digest> {
    let mut pieces = Vec::new();
    let mut start = 0;
    while start < indices.len() {
        let mut end = start + 1;
        while end < indices.len() && indices[end] == indices[end - 1] + 1 && end - start < LEAF_GROUP {
            end += 1;
        }
        pieces.push((indices[start], end - start));
        start = end;
    }
    let hash = |&(first, n): &(u64, usize)| nodes.leaves(first, n, 1);
    if threads <= 1 || pieces.len() <= 1 {
        return pieces.iter().flat_map(hash).collect();
    }
    use std::sync::{OnceLock, atomic::AtomicUsize, atomic::Ordering::Relaxed};
    let hashed: Vec<OnceLock<Vec<Digest>>> = pieces.iter().map(|_| OnceLock::new()).collect();
    let next = AtomicUsize::new(0);
    crate::pool::run(threads.min(pieces.len()), &|_| {
        loop {
            let p = next.fetch_add(1, Relaxed);
            let Some(piece) = pieces.get(p) else {
                return;
            };
            let _ = hashed[p].set(hash(piece));
        }
    });
    hashed
        .into_iter()
        .flat_map(|leaves| leaves.into_inner().expect("every piece hashed"))
        .collect()
}

/// The paths of the leaves `first..first + len` of a block, each node once: at level `l`, for each node `x` from
/// `first >> l` to `(first + len - 1) >> l`, its sibling `x ^ 1`, which is the path's node at level `l` of every leaf
/// under `x`.
struct Window {
    first: u64,
    len: u64,
    /// The most leaves it keeps.
    most: u64,
    levels: Vec<VecDeque<Digest>>,
}

impl Window {
    /// The most leaves the window of a key whose jump is `jump` keeps: [`WINDOW`], and no more than `jump + 1`.
    fn most(jump: u64) -> u64 {
        (WINDOW as u64).min(jump + 1)
    }

    fn new(height: usize, first: u64, jump: u64) -> Self {
        let most = Self::most(jump);
        Self {
            first,
            len: 0,
            most,
            levels: (0..height)
                .map(|level| VecDeque::with_capacity((most >> level) as usize + 2))
                .collect(),
        }
    }

    fn end(&self) -> u64 {
        self.first + self.len
    }

    fn contains(&self, leaf: u64) -> bool {
        (self.first..self.end()).contains(&leaf)
    }

    /// The nodes at `level` of the paths of the leaves `first..first + len`.
    fn count(first: u64, len: u64, level: usize) -> usize {
        if len == 0 {
            0
        } else {
            (((first + len - 1) >> level) - (first >> level) + 1) as usize
        }
    }

    /// Takes `path`, the path of the leaf after the window.
    fn push(&mut self, path: &[Digest]) {
        let leaf = self.end();
        for (level, (nodes, node)) in self.levels.iter_mut().zip(path).enumerate() {
            if self.len == 0 || leaf >> level != (leaf - 1) >> level {
                nodes.push_back(*node);
            }
        }
        self.len += 1;
    }

    /// Lets go of the path of the window's first leaf.
    fn pop(&mut self) {
        let leaf = self.first;
        for (level, nodes) in self.levels.iter_mut().enumerate() {
            if self.len == 1 || leaf >> level != (leaf + 1) >> level {
                nodes.pop_front();
            }
        }
        self.first += 1;
        self.len -= 1;
    }

    /// The path of `leaf`, which the window holds.
    fn path(&self, leaf: u64) -> Vec<Digest> {
        let first = self.first;
        self.levels
            .iter()
            .enumerate()
            .map(|(level, nodes)| nodes[((leaf >> level) - (first >> level)) as usize])
            .collect()
    }

    fn clear(&mut self, first: u64) {
        self.levels.iter_mut().for_each(VecDeque::clear);
        self.first = first;
        self.len = 0;
    }

    fn heap_bytes(&self) -> usize {
        self.levels.capacity() * size_of::<VecDeque<Digest>>()
            + self.levels.iter().map(|nodes| nodes.capacity() * N).sum::<usize>()
    }
}

/// The traversal and the window of the last paths.
pub(crate) struct Traversal {
    /// At the leaf after the window.
    pub(crate) bds: Bds,
    window: Window,
    /// Leaves hashed, and rebuilds, since the key was made: for the benches.
    pub(crate) leaves_hashed: u64,
    pub(crate) rebuilds: u64,
}

impl Traversal {
    fn new(bds: Bds, jump: u64) -> Self {
        Self {
            window: Window::new(bds.height, bds.next, jump),
            bds,
            leaves_hashed: 0,
            rebuilds: 0,
        }
    }

    /// Bytes for [`Self::from_bytes`]: the window's leaf count and first leaf, its nodes level by level, then the BDS
    /// state. Public nodes only.
    fn to_bytes(&self) -> Vec<u8> {
        let mut out = (self.window.len as u32).to_le_bytes().to_vec();
        out.extend(self.window.first.to_le_bytes());
        for nodes in &self.window.levels {
            nodes.iter().for_each(|node| out.extend(node));
        }
        out.extend(self.bds.to_bytes());
        out
    }

    /// The traversal of [`Self::to_bytes`], if the bytes are one of a block of height `height` with `k`, for a key
    /// whose jump is `jump`.
    fn from_bytes(bytes: &[u8], height: usize, k: usize, jump: u64) -> Option<Self> {
        let (len, rest) = bytes.split_first_chunk::<4>()?;
        let (first, mut rest) = rest.split_first_chunk::<8>()?;
        let (len, first) = (u64::from(u32::from_le_bytes(*len)), u64::from_le_bytes(*first));
        let end = first.checked_add(len).filter(|_| len <= Window::most(jump))?;
        let mut levels = Vec::with_capacity(height);
        for level in 0..height {
            let (nodes, tail) = rest.split_at_checked(Window::count(first, len, level) * N)?;
            levels.push(nodes.as_chunks::<N>().0.to_vec());
            rest = tail;
        }
        let bds = Bds::from_bytes(rest, height, k).filter(|bds| bds.next == end)?;
        let mut traversal = Self::new(bds, jump);
        traversal.window.first = first;
        traversal.window.len = len;
        for (nodes, read) in traversal.window.levels.iter_mut().zip(levels) {
            nodes.extend(read);
        }
        Some(traversal)
    }

    /// The path in the block of leaf `leaf`: from the window, by moving the traversal on, or after rebuilding it at
    /// [`rebuild_leaf`] when `leaf` is below the window or more than `jump` leaves ahead.
    fn path(&mut self, nodes: &impl Nodes, top: &Top, leaf: u64, jump: u64, threads: usize) -> Vec<Digest> {
        if self.window.contains(leaf) {
            return self.window.path(leaf);
        }
        if leaf < self.window.first || leaf - self.window.end() > jump {
            let (height, k, at) = (self.bds.height, self.bds.k, rebuild_leaf(leaf, jump));
            self.bds = Bds::restore(nodes, height, k, top, at, threads);
            self.window.clear(at);
            self.rebuilds += 1;
        }
        while self.bds.next <= leaf {
            if self.window.len == self.window.most {
                self.window.pop();
            }
            self.window.push(&self.bds.auth);
            let rounds = (leaf + 1 - self.bds.next).min(MOVE_AHEAD) as usize;
            self.leaves_hashed += self.bds.round(nodes, threads, rounds) as u64;
        }
        self.window.path(leaf)
    }

    fn heap_bytes(&self) -> usize {
        self.bds.heap_bytes() + self.window.heap_bytes()
    }
}

/// Where a traversal for a signature at `leaf` is rebuilt: [`WINDOW`] leaves below it, or `jump` if fewer, so that
/// moving on to `leaf` fills the window with the leaves below it.
fn rebuild_leaf(leaf: u64, jump: u64) -> u64 {
    leaf.saturating_sub((WINDOW as u64 - 1).min(jump))
}

/// The byte count of a state's authentication tag.
const TAG_LEN: usize = 32;

/// The start of the state tag's input, apart from every input of the scheme.
const STATE_TAG: &[u8] = b"leanXMSS traversal state v2";

/// The tag of a traversal state's bytes `body` for the key of `key_seed` and `public_key`.
fn state_tag(public_key: &LeanXmssPublicKey, key_seed: &SecretKey, body: &[u8]) -> [u8; TAG_LEN] {
    let mut tag = [0; TAG_LEN];
    keccak256::shake256(&[STATE_TAG, &public_key.to_bytes(), key_seed, body], &mut tag);
    tag
}

/// A signing key that keeps the path of its next leaf by traversal: about 66 KB for the specification's key (its top
/// level, the window's paths and the traversal), where [`LeanXmssExpandedSecretKey`] keeps its tree from level 10 up
/// (160 MiB). The same signatures.
///
/// Leaf indices are signed in increasing order: a leaf in the window, up to [`WINDOW`] below the highest one signed,
/// signs at once, a leaf ahead moves the traversal on (about `(height - k) / 2 + 1` one-time keys hashed a leaf), and
/// a leaf below the window or far ahead rebuilds the traversal there from the top level it keeps.
pub struct LeanXmssTraversalKey {
    key_seed: SecretKey,
    sk_prf: SkPrf,
    public_key: LeanXmssPublicKey,
    leaves: RangeInclusive<LeafIndex>,
    height: usize,
    k: usize,
    top: Top,
    /// The path's nodes above the block: surrogates.
    above: Vec<Digest>,
    /// Leaves ahead beyond which a signature rebuilds the traversal rather than moving it on.
    jump: u64,
    /// `None` until the first signature, [`Self::prepare`] or [`Self::load_state`].
    traversal: Mutex<Option<Traversal>>,
}

impl Drop for LeanXmssTraversalKey {
    fn drop(&mut self) {
        wipe(&mut self.key_seed);
        wipe(&mut self.sk_prf);
    }
}

impl core::fmt::Debug for LeanXmssTraversalKey {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("LeanXmssTraversalKey")
            .field("public_key", &self.public_key)
            .field("leaf_indices", &self.leaves)
            .finish_non_exhaustive()
    }
}

impl LeanXmssTraversalKey {
    /// The key of `key_seed` over the leaves `0..2^height`, the key [`LeanXmssExpandedSecretKey::pruned`] makes with
    /// `b` = `height` (32: the full key), hashing every one-time key once over up to `threads` threads. It keeps
    /// level `top_level` of its tree (`2^(height - top_level)` nodes) and BDS's parameter `k` (from 2 to the height,
    /// of the height's parity: `2^k - k - 1` nodes kept, about `(height - k) / 2` one-time keys hashed a signature).
    /// `None` if the parameters are out of range. The first signature or [`Self::prepare`] makes the traversal, at
    /// its leaf.
    pub fn generate(key_seed: &SecretKey, height: usize, k: usize, top_level: usize, threads: usize) -> Option<Self> {
        let leaves = key_leaves(height)?;
        if top_level > height {
            return None;
        }
        let (pp, mut sk_prf) = key_values(key_seed, &leaves);
        let nodes = KeyNodes {
            pp: &pp,
            seed: key_seed,
            first: *leaves.start(),
        };
        let top = Top {
            level: top_level,
            nodes: level_nodes(&nodes, height, top_level, threads),
        };
        let key = Self::with_top(key_seed, &pp, &sk_prf, leaves, height, k, top);
        wipe(&mut sk_prf);
        crate::pool::scrub();
        key
    }

    /// A key over every leaf index whose top level `top_level` is made up but for node 0, which is hashed from its
    /// leaves: its signatures at the first `2^top_level` leaves verify under its own public key, which is not the
    /// seed's. A key of the specification's height for tests and benchmarks, that hashes `2^top_level` one-time keys
    /// rather than `2^32`. `None` if the parameters are out of range.
    #[cfg(any(test, feature = "stand-in-keys"))]
    pub fn stand_in(key_seed: &SecretKey, k: usize, top_level: usize, threads: usize) -> Option<Self> {
        let leaves = key_leaves(LOG_LIFETIME)?;
        if top_level > LOG_LIFETIME {
            return None;
        }
        let (pp, mut sk_prf) = key_values(key_seed, &leaves);
        let nodes = KeyNodes {
            pp: &pp,
            seed: key_seed,
            first: 0,
        };
        let mut level: Vec<Digest> = (0..1u64 << (LOG_LIFETIME - top_level))
            .map(|j| {
                let mut node = [0xa5; N];
                node[..8].copy_from_slice(&j.to_le_bytes());
                node
            })
            .collect();
        level[0] = subtree_node(&nodes, top_level, 0, threads);
        let top = Top {
            level: top_level,
            nodes: level,
        };
        let key = Self::with_top(key_seed, &pp, &sk_prf, leaves, LOG_LIFETIME, k, top);
        wipe(&mut sk_prf);
        crate::pool::scrub();
        key
    }

    /// The key from its top level, with no traversal yet.
    fn with_top(
        key_seed: &SecretKey,
        pp: &PublicParam,
        sk_prf: &SkPrf,
        leaves: RangeInclusive<LeafIndex>,
        height: usize,
        k: usize,
        top: Top,
    ) -> Option<Self> {
        if k < 2 || k > height || !(height - k).is_multiple_of(2) {
            return None;
        }
        let first = *leaves.start();
        let nodes = KeyNodes {
            pp,
            seed: key_seed,
            first,
        };
        let block_root = top.node(&nodes, height, 0);
        let siblings: Vec<Digest> = (height..LOG_LIFETIME)
            .map(|level| surrogate(pp, key_seed, level, above(first, level) ^ 1))
            .collect();
        let merkle_root = (height..LOG_LIFETIME)
            .zip(&siblings)
            .fold(block_root, |value, (level, &sibling)| {
                let j = above(first, level);
                let children = if j.is_multiple_of(2) {
                    [value, sibling]
                } else {
                    [sibling, value]
                };
                node(pp, level + 1, j >> 1, &children)
            });
        // Rebuilding costs about three nodes of the top level's leaves; moving on, about `(height - k) / 2 + 1` a leaf.
        let jump = (3u64 << top.level) / ((height - k) as u64 / 2 + 1);
        Some(Self {
            key_seed: *key_seed,
            sk_prf: *sk_prf,
            public_key: LeanXmssPublicKey {
                merkle_root,
                public_param: *pp,
            },
            leaves,
            height,
            k,
            top,
            above: siblings,
            jump,
            traversal: Mutex::new(None),
        })
    }

    pub fn public_key(&self) -> LeanXmssPublicKey {
        self.public_key
    }

    /// The key's leaf indices.
    pub fn leaf_indices(&self) -> RangeInclusive<LeafIndex> {
        self.leaves.clone()
    }

    /// The top level the key keeps, which holds no secret: its first and last leaf, the level, `k`, the level's nodes.
    /// With the seed and the public key, enough to make the key again at any leaf ([`Self::from_top_bytes`]).
    pub fn top_to_bytes(&self) -> Vec<u8> {
        let mut out = [self.leaves.start().to_le_bytes(), self.leaves.end().to_le_bytes()].concat();
        out.extend([self.top.level as u8, self.k as u8]);
        out.extend(self.top.nodes.as_flattened());
        out
    }

    /// The key from its seed, its public key and [`Self::top_to_bytes`], with no traversal yet: give it its state
    /// ([`Self::load_state`]), then the first signature or [`Self::prepare`] moves on from there, or rebuilds the
    /// traversal at its leaf if the state is below the leaf's window or far behind it. `None` if the level does not
    /// hash to the public key's root, the range does not give its public parameter, or the parameters are out of range.
    /// `public_key` must be authentic, as for [`LeanXmssExpandedSecretKey::from_cache_bytes`].
    pub fn from_top_bytes(key_seed: &SecretKey, public_key: &LeanXmssPublicKey, bytes: &[u8]) -> Option<Self> {
        let (first, rest) = bytes.split_first_chunk::<4>()?;
        let (last, rest) = rest.split_first_chunk::<4>()?;
        let (&[level, k], nodes) = rest.split_first_chunk::<2>()?;
        let leaves = LeafIndex::from_le_bytes(*first)..=LeafIndex::from_le_bytes(*last);
        let height = (u64::from(*leaves.end()) - u64::from(*leaves.start()) + 1).checked_ilog2()? as usize;
        key_leaves(height).filter(|key| *key == leaves && usize::from(level) <= height)?;
        let (nodes, []) = nodes.as_chunks::<N>() else {
            return None;
        };
        if nodes.len() != 1 << (height - usize::from(level)) {
            return None;
        }
        let (pp, mut sk_prf) = key_values(key_seed, &leaves);
        let top = Top {
            level: usize::from(level),
            nodes: nodes.to_vec(),
        };
        let key = (pp == public_key.public_param)
            .then(|| Self::with_top(key_seed, &pp, &sk_prf, leaves, height, usize::from(k), top))
            .flatten()
            .filter(|key| key.public_key == *public_key);
        wipe(&mut sk_prf);
        crate::pool::scrub();
        key
    }

    /// The key from its seed, its public key and the bytes of [`LeanXmssExpandedSecretKey::cache_to_bytes`] (level 10
    /// of its tree), keeping level `top_level` of its tree and BDS's parameter `k` as [`Self::generate`] does: a level
    /// at or above 10 is hashed from the cache's nodes, with no one-time key. `None` if `top_level` is below 10 or
    /// above the key's height, and as for [`Self::from_top_bytes`]. `public_key` must be authentic, as there.
    pub fn from_expanded_cache_bytes(
        key_seed: &SecretKey,
        public_key: &LeanXmssPublicKey,
        bytes: &[u8],
        k: usize,
        top_level: usize,
    ) -> Option<Self> {
        let (first, rest) = bytes.split_first_chunk::<4>()?;
        let (last, nodes) = rest.split_first_chunk::<4>()?;
        let leaves = LeafIndex::from_le_bytes(*first)..=LeafIndex::from_le_bytes(*last);
        let height = (u64::from(*leaves.end()) - u64::from(*leaves.start()) + 1).checked_ilog2()? as usize;
        key_leaves(height).filter(|key| *key == leaves && (CACHED_LEVEL..=height).contains(&top_level))?;
        let (nodes, []) = nodes.as_chunks::<N>() else {
            return None;
        };
        if nodes.len() != 1 << (height - CACHED_LEVEL) {
            return None;
        }
        let (pp, mut sk_prf) = key_values(key_seed, &leaves);
        let key_nodes = KeyNodes {
            pp: &pp,
            seed: key_seed,
            first: *leaves.start(),
        };
        let mut level = nodes.to_vec();
        for below in CACHED_LEVEL..top_level {
            level = hash_up_once(&key_nodes, below, 0, &level);
        }
        let top = Top {
            level: top_level,
            nodes: level,
        };
        let key = (pp == public_key.public_param)
            .then(|| Self::with_top(key_seed, &pp, &sk_prf, leaves, height, k, top))
            .flatten()
            .filter(|key| key.public_key == *public_key);
        wipe(&mut sk_prf);
        crate::pool::scrub();
        key
    }

    /// The traversal's state, to keep across a restart and give to [`Self::load_state`]: public nodes (the BDS state,
    /// about 2 KB for the specification's key with `k` 2, and the window, up to 42 KB), and a tag keyed by the
    /// seed. `None` until the key has a traversal.
    pub fn state_to_bytes(&self) -> Option<Vec<u8>> {
        let mut out = self.traversal().as_ref()?.to_bytes();
        let tag = state_tag(&self.public_key, &self.key_seed, &out);
        out.extend(tag);
        Some(out)
    }

    /// Takes the state of [`Self::state_to_bytes`] in place of the traversal if its tag is this key's and it is a state
    /// of this key's tree: a restart then moves on from it rather than rebuilding the traversal. Whether it is taken. A
    /// state that is old or wrong anyway can only cost moving on or a rebuild: every signature is verified before it is
    /// returned.
    pub fn load_state(&self, bytes: &[u8]) -> bool {
        let Some((body, tag)) = bytes.split_last_chunk::<TAG_LEN>() else {
            return false;
        };
        if state_tag(&self.public_key, &self.key_seed, body) != *tag {
            return false;
        }
        let Some(loaded) = Traversal::from_bytes(body, self.height, self.k, self.jump) else {
            return false;
        };
        *self.traversal() = Some(loaded);
        true
    }

    /// Moves the traversal on so that a signature at `leaf_index` takes its path from the window, as a signer does
    /// between messages, or makes it there. A leaf below the window leaves the traversal where it is: only a signature
    /// there rebuilds it. Signatures do not depend on it.
    pub fn prepare(&self, leaf_index: LeafIndex) {
        self.prepare_on(leaf_index, 1);
    }

    /// [`Self::prepare`] over up to `threads` threads, which a rebuild uses.
    pub fn prepare_on(&self, leaf_index: LeafIndex, threads: usize) {
        if self.leaves.contains(&leaf_index) {
            let (pp, seed) = (&self.public_key.public_param, &self.key_seed);
            let nodes = KeyNodes {
                pp,
                seed,
                first: *self.leaves.start(),
            };
            let local = u64::from(leaf_index - self.leaves.start());
            let mut traversal = self.traversal();
            match traversal.as_mut() {
                Some(traversal) if local < traversal.window.first => {}
                Some(traversal) => {
                    traversal.path(&nodes, &self.top, local, self.jump, threads);
                }
                None => {
                    traversal
                        .insert(self.made_at(&nodes, local, threads))
                        .path(&nodes, &self.top, local, self.jump, threads);
                }
            }
            drop(traversal);
            crate::pool::scrub();
        }
    }

    /// Signs `message` at `leaf_index`, deterministically: the signature [`LeanXmssExpandedSecretKey::sign`] makes over
    /// the same leaves. Verified before it is returned: if it does not verify, the traversal is rebuilt at the leaf and
    /// the signature made again.
    ///
    /// # Panics
    ///
    /// As [`LeanXmssExpandedSecretKey::sign`].
    pub fn sign(&self, message: &Message, leaf_index: LeafIndex) -> LeanXmssSignature {
        self.sign_on(message, leaf_index, 1)
    }

    /// [`Self::sign`] over up to `threads` threads.
    pub fn sign_on(&self, message: &Message, leaf_index: LeafIndex, threads: usize) -> LeanXmssSignature {
        assert!(
            self.leaves.contains(&leaf_index),
            "leaf index {leaf_index} is outside the key's range"
        );
        let (pp, root, seed) = (
            &self.public_key.public_param,
            &self.public_key.merkle_root,
            &self.key_seed,
        );
        let (randomizer, chain_values) =
            wots_sign(pp, root, seed, &self.sk_prf, leaf_index, message, threads).expect("an admissible encoding");
        let signature = self.released(message, leaf_index, randomizer, chain_values, threads);
        crate::pool::scrub();
        signature
    }

    /// The signature of `message` at `leaf_index` with `randomizer` and `chain_values`, and its path, once it verifies:
    /// if it does not, the traversal is rebuilt at the leaf and the path taken again.
    fn released(
        &self,
        message: &Message,
        leaf_index: LeafIndex,
        randomizer: Randomizer,
        chain_values: [Digest; V],
        threads: usize,
    ) -> LeanXmssSignature {
        let nodes = KeyNodes {
            pp: &self.public_key.public_param,
            seed: &self.key_seed,
            first: *self.leaves.start(),
        };
        let local = u64::from(leaf_index - self.leaves.start());
        let mut signature = LeanXmssSignature {
            leaf_index,
            randomizer,
            chain_values,
            path: self.path(&nodes, local, threads),
        };
        if !verify(&self.public_key, message, &signature) {
            let mut traversal = self.traversal();
            traversal.insert(self.made_at(&nodes, local, threads)).rebuilds += 1;
            drop(traversal);
            signature.path = self.path(&nodes, local, threads);
            assert!(verify(&self.public_key, message, &signature), "a rebuilt path verifies");
        }
        signature
    }

    fn path(&self, nodes: &KeyNodes<'_>, local: u64, threads: usize) -> [Digest; LOG_LIFETIME] {
        let low = self.low_path(nodes, local, threads);
        let mut path = [[0; N]; LOG_LIFETIME];
        path[..self.height].copy_from_slice(&low);
        path[self.height..].copy_from_slice(&self.above);
        path
    }

    /// The path below the top of the tree of leaf `local`, the traversal made for it first if the key has none.
    fn low_path(&self, nodes: &KeyNodes<'_>, local: u64, threads: usize) -> Vec<Digest> {
        let mut traversal = self.traversal();
        let traversal = traversal.get_or_insert_with(|| self.made_at(nodes, local, threads));
        traversal.path(nodes, &self.top, local, self.jump, threads)
    }

    /// A traversal made from the top level for a signature at leaf `local`, at [`rebuild_leaf`].
    fn made_at(&self, nodes: &KeyNodes<'_>, local: u64, threads: usize) -> Traversal {
        let at = rebuild_leaf(local, self.jump);
        Traversal::new(
            Bds::restore(nodes, self.height, self.k, &self.top, at, threads),
            self.jump,
        )
    }

    fn traversal(&self) -> std::sync::MutexGuard<'_, Option<Traversal>> {
        self.traversal.lock().unwrap_or_else(std::sync::PoisonError::into_inner)
    }

    /// The bytes of memory the key holds beside itself: the traversal, the window and the top level.
    pub fn heap_bytes(&self) -> usize {
        self.traversal().as_ref().map_or(0, Traversal::heap_bytes)
            + self.top.nodes.capacity() * N
            + self.above.capacity() * N
    }

    /// One-time keys hashed and traversal rebuilds since the key's traversal was made or its state loaded, not counting
    /// the traversal's first making.
    pub fn traversal_counts(&self) -> (u64, u64) {
        self.traversal()
            .as_ref()
            .map_or((0, 0), |traversal| (traversal.leaves_hashed, traversal.rebuilds))
    }
}

impl BatchKey for LeanXmssTraversalKey {
    fn grind(&self, message: &Message, leaf_index: LeafIndex) -> (Grind, Randomizer) {
        assert!(
            self.leaves.contains(&leaf_index),
            "leaf index {leaf_index} is outside the key's range"
        );
        let (pp, root) = (&self.public_key.public_param, &self.public_key.merkle_root);
        let (input, base) = wots_grind_input(pp, root, &self.sk_prf, leaf_index, message);
        (Grind::new(input, base), base)
    }

    fn signature_of(
        &self,
        message: &Message,
        leaf_index: LeafIndex,
        randomizer: Randomizer,
        x: &[u8; V],
        threads: usize,
    ) -> LeanXmssSignature {
        let chain_values = wots_open(&self.public_key.public_param, &self.key_seed, leaf_index, x);
        self.released(message, leaf_index, randomizer, chain_values, threads)
    }
}

/// [`sign_many_while`] for traversal keys: each job's signature is the one [`LeanXmssTraversalKey::sign`] makes,
/// verified before `each` gets it. Jobs of one key may finish in any order: a key's later leaves move its traversal on,
/// and its earlier ones, in its window, take their paths from it.
///
/// # Panics
///
/// As [`LeanXmssTraversalKey::sign`].
pub fn sign_many_traversal_while(
    jobs: &[(&LeanXmssTraversalKey, &Message, LeafIndex)],
    threads: usize,
    wanted: impl Fn(usize) -> bool + Sync,
    each: impl Fn(usize, LeanXmssSignature) + Sync,
) {
    crate::scheme::sign_jobs_while(jobs, threads, wanted, each);
}

/// The leaf indices `0..2^height` of a key of `height` from 1 to 32.
fn key_leaves(height: usize) -> Option<RangeInclusive<LeafIndex>> {
    let b = u32::try_from(height)
        .ok()
        .filter(|b| (1..=LOG_LIFETIME as u32).contains(b))?;
    crate::scheme::pruned_leaves(b)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Leaves that cost one hash, for sweeps over whole trees; the nodes are the scheme's.
    struct CheapNodes {
        pp: PublicParam,
    }

    impl Nodes for CheapNodes {
        fn leaves(&self, first: u64, n: usize, _threads: usize) -> Vec<Digest> {
            (first..first + n as u64)
                .map(|i| keccak256::truncate(keccak256::hash(&i.to_le_bytes())))
                .collect()
        }

        fn node(&self, level: usize, j: u64, children: &[Digest; 2]) -> Digest {
            node(&self.pp, level, j as u32, children)
        }
    }

    /// Every level of the tree of height `height` over `nodes`' leaves.
    fn full_tree(nodes: &impl Nodes, height: usize) -> Vec<Vec<Digest>> {
        let mut levels = vec![nodes.leaves(0, 1 << height, 1)];
        for level in 0..height {
            let next = hash_up_once(nodes, level, 0, levels.last().unwrap());
            levels.push(next);
        }
        levels
    }

    fn path_of(tree: &[Vec<Digest>], leaf: u64) -> Vec<Digest> {
        (0..tree.len() - 1)
            .map(|level| tree[level][((leaf >> level) ^ 1) as usize])
            .collect()
    }

    /// Restores the traversal at `at` and checks every path from there to the end of the tree, or `count` of them.
    fn sweep(nodes: &impl Nodes, tree: &[Vec<Digest>], k: usize, top_level: usize, at: u64, count: u64) -> u64 {
        let height = tree.len() - 1;
        let top = Top {
            level: top_level,
            nodes: tree[top_level].clone(),
        };
        let mut bds = Bds::restore(nodes, height, k, &top, at, 1);
        let mut hashed = 0;
        let end = (at + count).min(1 << height);
        for leaf in at..end {
            assert_eq!(bds.next, leaf);
            assert_eq!(
                bds.auth,
                path_of(tree, leaf),
                "height {height}, k {k}, top {top_level}, from {at}, leaf {leaf}"
            );
            hashed += bds.round(nodes, 1, LOOKAHEAD) as u64;
        }
        hashed
    }

    #[test]
    fn paths_of_every_leaf_of_small_trees() {
        let nodes = CheapNodes { pp: [7; N] };
        for height in [2, 3, 4, 5, 6, 8, 10] {
            let tree = full_tree(&nodes, height);
            for k in (2..=height).filter(|k| (height - k) % 2 == 0) {
                for top_level in [0, height / 2, height] {
                    sweep(&nodes, &tree, k, top_level, 0, u64::MAX);
                    // Rebuilt in the middle, at odd and even leaves.
                    for at in [1, 3, (1 << height) / 2 - 1, (1 << height) / 2, (1 << height) - 3] {
                        sweep(&nodes, &tree, k, top_level, at, u64::MAX);
                    }
                }
            }
        }
    }

    #[test]
    fn treehash_stays_within_its_budget() {
        // Every instance finishes before the path takes it: the sweeps above would fail otherwise. Here, the leaves
        // hashed a leaf on average stay at about `(height - k) / 2 + 1`.
        let nodes = CheapNodes { pp: [3; N] };
        let height = 12;
        let tree = full_tree(&nodes, height);
        for k in [2, 4, 6] {
            let hashed = sweep(&nodes, &tree, k, height, 0, u64::MAX);
            let per_leaf = hashed as f64 / (1u64 << height) as f64;
            assert!(per_leaf <= ((height - k) / 2 + 1) as f64, "k {k}: {per_leaf}");
        }
    }

    /// Whole sweeps of trees of height 16, 20 and 24 with cheap leaves, from leaf 0 and from rebuilds at random
    /// leaves: `cargo test --release -p lean_xmss traversal::tests::big_trees -- --ignored --nocapture`.
    #[test]
    #[ignore = "minutes"]
    fn big_trees() {
        use rand::{Rng, SeedableRng};
        let nodes = CheapNodes { pp: [9; N] };
        let mut rng = rand::rngs::StdRng::seed_from_u64(16);
        for height in [16, 20, 24] {
            let started = std::time::Instant::now();
            let tree = full_tree(&nodes, height);
            for (k, top_level) in [(2, height - 6), (4, height - 8), (height % 2 + 8, height - 10)] {
                let hashed = sweep(&nodes, &tree, k, top_level, 0, u64::MAX);
                for _ in 0..8 {
                    let at = rng.random_range(0..1u64 << height);
                    sweep(&nodes, &tree, k, top_level, at, 1 << 12);
                }
                println!(
                    "height {height}, k {k}: every path right, {:.3} leaves hashed a leaf",
                    hashed as f64 / (1u64 << height) as f64
                );
            }
            println!("height {height}: {:.1} s", started.elapsed().as_secs_f64());
        }
    }

    #[test]
    fn state_bytes_round_trip_and_tags() {
        let seed = [5; SECRET_KEY_LEN];
        let key = LeanXmssTraversalKey::generate(&seed, 6, 2, 3, 2).unwrap();
        let message = [1; MESSAGE_LEN];
        let first = *key.leaf_indices().start();
        for leaf in first..first + 21 {
            key.sign(&message, leaf);
        }
        let state = key.state_to_bytes().unwrap();
        let other = LeanXmssTraversalKey::generate(&seed, 6, 2, 3, 2).unwrap();
        assert_eq!(other.state_to_bytes(), None);
        assert!(other.load_state(&state));
        assert_eq!(other.state_to_bytes().unwrap(), state);
        // One byte changed, the tag cut, or another key's state: refused.
        let mut bad = state.clone();
        bad[20] ^= 1;
        assert!(!other.load_state(&bad));
        assert!(!other.load_state(&state[..state.len() - 1]));
        let stranger = LeanXmssTraversalKey::generate(&[6; SECRET_KEY_LEN], 6, 2, 3, 2).unwrap();
        assert!(!stranger.load_state(&state));
        // The top level: refused under another public key, with a node changed, `k` changed or cut short.
        let top = key.top_to_bytes();
        let from_top =
            |public_key: &LeanXmssPublicKey, top: &[u8]| LeanXmssTraversalKey::from_top_bytes(&seed, public_key, top);
        let restarted = from_top(&key.public_key(), &top).unwrap();
        assert_eq!(
            (restarted.state_to_bytes(), restarted.top_to_bytes()),
            (None, top.clone())
        );
        assert_eq!(restarted.sign(&message, first + 9), key.sign(&message, first + 9));
        assert!(from_top(&stranger.public_key(), &top).is_none());
        for (i, change) in [(12, 1), (9, 2), (9, 1)] {
            let mut bad_top = top.clone();
            bad_top[i] ^= change;
            assert!(from_top(&key.public_key(), &bad_top).is_none(), "byte {i}");
        }
        assert!(from_top(&key.public_key(), &top[..top.len() - 1]).is_none());
        // With the state, a leaf in its window or ahead of it signs without a rebuild, as the key it came from signs.
        key.prepare(first + 22);
        let state = key.state_to_bytes().unwrap();
        // Its window holds 9 leaves, the jump of 8 and one.
        for at in [first + 14, first + 21, first + 23, first + 30] {
            let restarted = from_top(&key.public_key(), &top).unwrap();
            assert!(restarted.load_state(&state));
            assert_eq!(restarted.state_to_bytes().unwrap(), state, "at {at}");
            restarted.prepare_on(at, 2);
            for leaf in at..at + 3 {
                assert_eq!(restarted.sign(&message, leaf), key.sign(&message, leaf), "leaf {leaf}");
            }
            assert_eq!(restarted.traversal_counts().1, 0, "at {at}");
        }
        // Below its window the state costs a rebuild; with a byte changed it is not taken. Each signs.
        let restarted = from_top(&key.public_key(), &top).unwrap();
        assert!(restarted.load_state(&state));
        assert_eq!(restarted.sign(&message, first + 13), key.sign(&message, first + 13));
        assert_eq!(restarted.traversal_counts().1, 1);
        let restarted = from_top(&key.public_key(), &top).unwrap();
        assert!(!restarted.load_state(&bad));
        assert_eq!(restarted.sign(&message, first + 21), key.sign(&message, first + 21));
        // The state after the last leaf, whose window can still sign again.
        let last = *key.leaf_indices().end();
        for leaf in last - 3..=last {
            key.sign(&message, leaf);
        }
        assert!(restarted.load_state(&key.state_to_bytes().unwrap()));
        assert_eq!(restarted.sign(&message, last - 1), key.sign(&message, last - 1));
        assert_eq!(restarted.traversal_counts().1, 0);
    }

    /// The same signatures as the expanded key over the same block, in order, a little out of order, after jumps and
    /// rebuilds, and after a state that is wrong.
    fn same_signatures(height: usize, k: usize, top_level: usize, leaves: &[LeafIndex]) {
        let seed = [11; SECRET_KEY_LEN];
        let key = LeanXmssTraversalKey::generate(&seed, height, k, top_level, 4).unwrap();
        let expanded = LeanXmssExpandedSecretKey::pruned(&seed, key.leaf_indices().end().count_ones()).unwrap();
        assert_eq!(key.public_key(), expanded.public_key());
        for (i, &leaf) in leaves.iter().enumerate() {
            let message = [i as u8; MESSAGE_LEN];
            assert_eq!(key.sign(&message, leaf), expanded.sign(&message, leaf), "leaf {leaf}");
        }
    }

    #[test]
    fn same_signatures_as_the_expanded_key() {
        let first = 3 << 6;
        let mut leaves: Vec<LeafIndex> = (first..first + 40).collect();
        // Out of order within the window, then jumps ahead and back.
        leaves.extend([
            first + 30,
            first + 25,
            first + 41,
            first + 39,
            first + 200,
            first + 100,
            first + 255,
            first + 63,
            first + 64,
        ]);
        same_signatures(10, 2, 4, &leaves);
        same_signatures(10, 4, 8, &leaves);
        // A long move on over several threads: 150 leaves, under the jump of 192 leaves for top level 8 and k 4.
        let seed = [11; SECRET_KEY_LEN];
        let key = LeanXmssTraversalKey::generate(&seed, 10, 4, 8, 4).unwrap();
        let expanded = LeanXmssExpandedSecretKey::pruned(&seed, 10).unwrap();
        let message = [0xfa; MESSAGE_LEN];
        for leaf in [first, first + 150] {
            key.prepare_on(leaf, 4);
            assert_eq!(key.sign(&message, leaf), expanded.sign(&message, leaf), "leaf {leaf}");
        }
        assert_eq!(key.traversal_counts().1, 0);
    }

    /// A key keeps no more leaves than its jump and one, where a rebuild costs about what moving on through them does:
    /// all [`WINDOW`] for the specification's key, 25 for a key of `2^16` leaves.
    #[test]
    fn a_window_keeps_no_more_leaves_than_the_jump_and_one() {
        let seed = [5; SECRET_KEY_LEN];
        let message = [1; MESSAGE_LEN];
        // Height 6, top level 3 and k 2: a jump of 8 leaves.
        let key = LeanXmssTraversalKey::generate(&seed, 6, 2, 3, 2).unwrap();
        let first = *key.leaf_indices().start();
        for leaf in first..first + 21 {
            key.sign(&message, leaf);
        }
        let traversal = key.traversal();
        let window = &traversal.as_ref().unwrap().window;
        assert_eq!((key.jump, window.most, window.len), (8, 9, 9));
        let most = |height: usize, k: usize| Window::most((3u64 << (height - 10)) / ((height - k) as u64 / 2 + 1));
        assert_eq!((most(32, 2), most(16, 2)), (WINDOW as u64, 25));
    }

    #[test]
    fn restarts_further_on_sign_the_last_messages_again_without_a_rebuild() {
        // Top level 11 and k 4: a jump of 1,228 leaves, more than the window.
        let seed = [17; SECRET_KEY_LEN];
        let key = LeanXmssTraversalKey::generate(&seed, 12, 4, 11, 4).unwrap();
        let expanded = LeanXmssExpandedSecretKey::pruned(&seed, 12).unwrap();
        let message = |leaf: LeafIndex| [leaf as u8; MESSAGE_LEN];
        for leaf in 10..20 {
            key.prepare(leaf);
            key.sign(&message(leaf), leaf);
        }
        let restart = |state: Option<&Vec<u8>>| {
            let restarted =
                LeanXmssTraversalKey::from_top_bytes(&seed, &expanded.public_key(), &key.top_to_bytes()).unwrap();
            if let Some(state) = state {
                assert!(restarted.load_state(state));
            }
            restarted
        };
        let signs = |key: &LeanXmssTraversalKey, leaf: LeafIndex| {
            assert_eq!(
                key.sign(&message(leaf), leaf),
                expanded.sign(&message(leaf), leaf),
                "leaf {leaf}"
            );
        };
        // A signer that writes 32 leaves at each start and signs nothing between starts prepares its `n`-th start
        // `48 + 32 * (n - 1)` leaves past the last leaf signed. Each start from the state of the one before, and
        // without a state.
        for starts in [1, 2, 31] {
            for with_state in [true, false] {
                let mut state = key.state_to_bytes();
                let mut restarted = restart(None);
                for n in 1..=starts {
                    restarted = restart(state.as_ref().filter(|_| with_state));
                    restarted.prepare(19 + 48 + 32 * (n - 1));
                    state = restarted.state_to_bytes();
                }
                let at = 19 + 48 + 32 * (starts - 1);
                for leaf in [19, 10, at - at.min(WINDOW as LeafIndex - 1)] {
                    signs(&restarted, leaf);
                }
                assert_eq!(
                    restarted.traversal_counts().1,
                    0,
                    "{starts} starts, with a state: {with_state}"
                );
                if starts == 31 {
                    // A prepare below the window leaves the traversal where it is; a leaf below it rebuilds.
                    restarted.prepare(0);
                    signs(&restarted, at + 1);
                    assert_eq!(restarted.traversal_counts().1, 0);
                    signs(&restarted, 3);
                    assert_eq!(restarted.traversal_counts().1, 1);
                }
            }
        }
    }

    #[test]
    fn keys_from_expanded_caches() {
        let seed = [13; SECRET_KEY_LEN];
        let message = [4; MESSAGE_LEN];
        for height in [10, 12] {
            let expanded = LeanXmssExpandedSecretKey::pruned(&seed, height as u32).unwrap();
            let (public_key, cache) = (expanded.public_key(), expanded.cache_to_bytes());
            let from_cache = |public_key: &LeanXmssPublicKey, cache: &[u8], top_level| {
                LeanXmssTraversalKey::from_expanded_cache_bytes(&seed, public_key, cache, 2, top_level)
            };
            for top_level in CACHED_LEVEL..=height {
                let key = from_cache(&public_key, &cache, top_level).unwrap();
                let generated = LeanXmssTraversalKey::generate(&seed, height, 2, top_level, 2).unwrap();
                assert_eq!(
                    key.top_to_bytes(),
                    generated.top_to_bytes(),
                    "height {height}, top {top_level}"
                );
                assert_eq!(key.sign(&message, 77), expanded.sign(&message, 77));
            }
            // A level below the cache's, another public key, a node changed or the cache cut short: refused.
            assert!(from_cache(&public_key, &cache, CACHED_LEVEL - 1).is_none());
            let stranger = LeanXmssExpandedSecretKey::pruned(&[14; SECRET_KEY_LEN], height as u32).unwrap();
            assert!(from_cache(&stranger.public_key(), &cache, height).is_none());
            let mut bad = cache.clone();
            bad[9] ^= 1;
            assert!(from_cache(&public_key, &bad, height).is_none());
            assert!(from_cache(&public_key, &cache[..cache.len() - 1], height).is_none());
        }
    }

    #[test]
    fn batches_sign_as_sign_does() {
        let seeds = [[15; SECRET_KEY_LEN], [16; SECRET_KEY_LEN]];
        let keys: Vec<LeanXmssTraversalKey> = seeds
            .iter()
            .map(|seed| LeanXmssTraversalKey::generate(seed, 8, 2, 4, 2).unwrap())
            .collect();
        let expanded: Vec<LeanXmssExpandedSecretKey> = seeds
            .iter()
            .map(|seed| LeanXmssExpandedSecretKey::pruned(seed, 8).unwrap())
            .collect();
        let messages: Vec<Message> = (0..6u8).map(|i| [i; MESSAGE_LEN]).collect();
        // Several leaves of each key in one batch, one far ahead, then one left out of the batch.
        let jobs: Vec<(usize, usize, LeafIndex)> =
            vec![(0, 0, 0), (1, 1, 100), (0, 2, 1), (1, 3, 101), (0, 4, 90), (1, 5, 102)];
        let batch: Vec<_> = jobs
            .iter()
            .map(|&(key, message, leaf)| (&keys[key], &messages[message], leaf))
            .collect();
        let signed: Vec<std::sync::OnceLock<LeanXmssSignature>> = jobs.iter().map(|_| Default::default()).collect();
        sign_many_traversal_while(
            &batch,
            3,
            |k| k != 5,
            |k, signature| {
                signed[k].set(signature).unwrap();
            },
        );
        for (k, &(key, message, leaf)) in jobs.iter().enumerate() {
            match signed[k].get() {
                Some(signature) => assert_eq!(*signature, expanded[key].sign(&messages[message], leaf), "job {k}"),
                None => assert_eq!(k, 5),
            }
        }
    }

    #[test]
    fn a_wrong_state_costs_a_rebuild_not_a_wrong_signature() {
        let seed = [12; SECRET_KEY_LEN];
        let key = LeanXmssTraversalKey::generate(&seed, 8, 2, 4, 2).unwrap();
        let expanded = LeanXmssExpandedSecretKey::pruned(&seed, key.leaf_indices().end().count_ones()).unwrap();
        let message = [3; MESSAGE_LEN];
        key.sign(&message, 0);
        // A node of the next path changed in memory, as a state from a bad disk would after its tag was checked.
        key.traversal().as_mut().unwrap().bds.auth[0][0] ^= 1;
        assert_eq!(key.sign(&message, 1), expanded.sign(&message, 1));
        assert_eq!(key.traversal_counts().1, 1);
    }

    fn env_or(name: &str, default: usize) -> usize {
        std::env::var(name).map_or(default, |v| v.parse().unwrap())
    }

    fn threads() -> usize {
        std::thread::available_parallelism().map_or(1, |n| n.get())
    }

    /// Every path of a real key over `2^TRAVERSAL_HEIGHT` leaves (default 16), and the signatures at one leaf in 4099,
    /// against the expanded key over the same leaves:
    /// `TRAVERSAL_HEIGHT=20 cargo test --release -p lean_xmss traversal::tests::every_path_of_a_real_key -- --ignored
    /// --nocapture`.
    #[test]
    #[ignore = "minutes"]
    fn every_path_of_a_real_key() {
        let height = env_or("TRAVERSAL_HEIGHT", 16);
        let k = env_or("TRAVERSAL_K", 2 + height % 2);
        let seed = [13; SECRET_KEY_LEN];
        let started = std::time::Instant::now();
        let key = LeanXmssTraversalKey::generate(&seed, height, k, height - 6, threads()).unwrap();
        println!(
            "traversal key, height {height}, k {k}: {:.1} s",
            started.elapsed().as_secs_f64()
        );
        let started = std::time::Instant::now();
        let expanded = LeanXmssExpandedSecretKey::pruned(&seed, key.leaf_indices().end().count_ones()).unwrap();
        println!("expanded key: {:.1} s", started.elapsed().as_secs_f64());
        assert_eq!(key.public_key(), expanded.public_key());
        let pp = key.public_key().public_param;
        let nodes = KeyNodes {
            pp: &pp,
            seed: &seed,
            first: 0,
        };
        let started = std::time::Instant::now();
        let mut signatures = 0;
        for leaf in key.leaf_indices() {
            let ours = key.path(&nodes, u64::from(leaf), 1);
            let theirs = expanded.paths().path(&expanded.tree, &pp, &seed, leaf, 1);
            assert_eq!(ours, theirs, "leaf {leaf}");
            if leaf % 4099 == 0 {
                let message = [leaf as u8; MESSAGE_LEN];
                assert_eq!(key.sign(&message, leaf), expanded.sign(&message, leaf));
                signatures += 1;
            }
        }
        let (hashed, rebuilds) = key.traversal_counts();
        println!(
            "{} paths and {signatures} signatures the same in {:.1} s; {:.3} one-time keys hashed a leaf, {rebuilds} rebuilds",
            1u64 << height,
            started.elapsed().as_secs_f64(),
            hashed as f64 / (1u64 << height) as f64
        );
    }

    /// Timings for the write-up, on one thread unless said: `cargo test --release -p lean_xmss
    /// traversal::tests::traversal_bench -- --ignored --nocapture --test-threads 1`. `TRAVERSAL_BENCH` picks the parts:
    /// `s` signatures against the expanded key, `r` rounds and memory at height 32, `j` rebuilds at height 32, `g` key
    /// generation (default all but `g`).
    #[test]
    #[ignore = "timing"]
    fn traversal_bench() {
        use std::time::Instant;
        let parts = std::env::var("TRAVERSAL_BENCH").unwrap_or_else(|_| "srj".into());
        let seed = [14; SECRET_KEY_LEN];
        if parts.contains('s') {
            // Signatures at the next leaf, one thread, the traversal key against the expanded key over the same 2^20
            // leaves, interleaved in rounds of 256.
            let height = env_or("TRAVERSAL_SIGN_HEIGHT", 20);
            for k in [2, 4, 8] {
                let k = k + height % 2;
                let key = LeanXmssTraversalKey::generate(&seed, height, k, height - 6, threads()).unwrap();
                let expanded = LeanXmssExpandedSecretKey::pruned(&seed, key.leaf_indices().end().count_ones()).unwrap();
                let first = 5000;
                key.prepare(first);
                expanded.prepare(first);
                let before = key.traversal_counts().0;
                let (mut ours, mut theirs) = (Vec::new(), Vec::new());
                let mut leaf = first;
                for round in 0..6 {
                    let message = [round as u8; MESSAGE_LEN];
                    let started = Instant::now();
                    for i in 0..256 {
                        std::hint::black_box(key.sign(&message, leaf + i));
                    }
                    ours.push(started.elapsed().as_secs_f64() * 1e3 / 256.0);
                    let started = Instant::now();
                    for i in 0..256 {
                        std::hint::black_box(expanded.sign(&message, leaf + i));
                    }
                    theirs.push(started.elapsed().as_secs_f64() * 1e3 / 256.0);
                    leaf += 256;
                }
                let mean = |v: &[f64]| v.iter().sum::<f64>() / v.len() as f64;
                let min = |v: &[f64]| v.iter().copied().fold(f64::MAX, f64::min);
                println!(
                    "sign, height {height}, k {k}: traversal {:.3} ms (min round {:.3}), expanded {:.3} ms (min {:.3}): {:+.1}% \
                     mean, {:+.1}% min",
                    mean(&ours),
                    min(&ours),
                    mean(&theirs),
                    min(&theirs),
                    100.0 * (mean(&ours) / mean(&theirs) - 1.0),
                    100.0 * (min(&ours) / min(&theirs) - 1.0)
                );
                // The traversal alone, moved on in idle time by `prepare`: the signature then pays only its grind.
                let started = Instant::now();
                for i in 0..256 {
                    key.prepare(leaf + i);
                }
                println!(
                    "  prepare alone: {:.3} ms a leaf; {:.2} one-time keys hashed a leaf from leaf {first}",
                    started.elapsed().as_secs_f64() * 1e3 / 256.0,
                    (key.traversal_counts().0 - before) as f64 / f64::from(leaf + 256 - first)
                );
            }
        }
        if parts.contains('r') || parts.contains('j') {
            // Height 32: the specification's key. Its top level is not hashed here (2^32 one-time keys): a level of
            // stand-in nodes, which leaves the work of a round and of a rebuild below it as it is.
            let leaves = 0..=LeafIndex::MAX;
            let (pp, _) = key_values(&seed, &leaves);
            let nodes = KeyNodes {
                pp: &pp,
                seed: &seed,
                first: 0,
            };
            if parts.contains('r') {
                let top_level = 16;
                let top = Top {
                    level: top_level,
                    nodes: (0..1u32 << (32 - top_level)).map(|j| [j as u8; N]).collect(),
                };
                for k in [2, 4, 6, 8, 10, 12] {
                    let at = (1u64 << 31) + 12_345;
                    let mut bds = Bds::restore(&nodes, 32, k, &top, at, threads());
                    let rounds = env_or("TRAVERSAL_ROUNDS", 4096);
                    let (mut hashed, mut worst) = (0, 0.0f64);
                    let started = Instant::now();
                    for _ in 0..rounds {
                        let one = Instant::now();
                        hashed += bds.round(&nodes, 1, LOOKAHEAD);
                        worst = worst.max(one.elapsed().as_secs_f64());
                    }
                    let elapsed = started.elapsed().as_secs_f64();
                    let window = (0..32)
                        .map(|level| Window::count(at, WINDOW as u64, level))
                        .sum::<usize>()
                        * N;
                    println!(
                        "height 32, k {k}: round {:.3} ms mean, {:.3} ms max, {:.2} one-time keys a leaf; state {} B in \
                         memory, window {} B in memory; as bytes {} B with a full window, {} B with none",
                        elapsed * 1e3 / rounds as f64,
                        worst * 1e3,
                        hashed as f64 / rounds as f64,
                        bds.heap_bytes(),
                        window,
                        12 + window + bds.to_bytes().len() + TAG_LEN,
                        12 + bds.to_bytes().len() + TAG_LEN
                    );
                }
                let started = Instant::now();
                let leaves = wots_public_leaves(&pp, &seed, 7 << 20, 1 << 12);
                let batched = started.elapsed().as_secs_f64() * 1e3 / 4096.0;
                let started = Instant::now();
                for i in 0..512 {
                    std::hint::black_box(wots_public_leaves(&pp, &seed, (9 << 20) + i, 1));
                }
                let single = started.elapsed().as_secs_f64() * 1e3 / 512.0;
                println!(
                    "one-time key: {batched:.4} ms in runs of 4096, {single:.4} ms alone ({} leaves)",
                    leaves.len()
                );
            }
            if parts.contains('j') {
                // A rebuild at a random leaf, over every thread, for tops of levels 16 to 22.
                for top_level in [16, 18, 20, 21, 22] {
                    let top = Top {
                        level: top_level,
                        nodes: (0..1u32 << (32 - top_level)).map(|j| [j as u8; N]).collect(),
                    };
                    let started = Instant::now();
                    let bds = Bds::restore(&nodes, 32, 2, &top, 0x9e37_79b9, threads());
                    println!(
                        "rebuild at height 32, top level {top_level} ({} KB kept): {:.2} s over {} threads",
                        (top.nodes.len() * N) >> 10,
                        started.elapsed().as_secs_f64(),
                        threads()
                    );
                    std::hint::black_box(bds);
                }
            }
        }
        if parts.contains('w') {
            // The traversal alone over every leaf of a tree, one thread: the mean cost of a round in the long run.
            for height in [16, env_or("TRAVERSAL_WHOLE_MAX", 16)] {
                for k in [2, 8] {
                    let key = LeanXmssTraversalKey::generate(&seed, height, k, height - 6, threads()).unwrap();
                    let started = Instant::now();
                    for leaf in 0..1u32 << height {
                        key.prepare(leaf);
                    }
                    let (hashed, rebuilds) = key.traversal_counts();
                    println!(
                        "whole tree, height {height}, k {k}: {:.4} ms a round, {:.3} one-time keys a leaf, {rebuilds} \
                         rebuilds",
                        started.elapsed().as_secs_f64() * 1e3 / f64::from(1u32 << height),
                        hashed as f64 / f64::from(1u32 << height)
                    );
                }
            }
        }
        if parts.contains('g') {
            for height in [16, 20, env_or("TRAVERSAL_GEN_MAX", 20)] {
                let started = Instant::now();
                let key = LeanXmssTraversalKey::generate(&seed, height, 2, height - 6, threads()).unwrap();
                println!(
                    "generate, height {height}, {} threads: {:.1} s",
                    threads(),
                    started.elapsed().as_secs_f64()
                );
                std::hint::black_box(key);
            }
        }
    }

    #[test]
    fn a_stand_in_key_signs_under_its_public_key() {
        let key = LeanXmssTraversalKey::stand_in(&[17; SECRET_KEY_LEN], 2, 16, threads()).unwrap();
        assert_eq!(key.leaf_indices(), 0..=LeafIndex::MAX);
        let message = [4; MESSAGE_LEN];
        for leaf in [1, 2, 3, 200, (1 << 16) - 1] {
            assert!(
                verify(&key.public_key(), &message, &key.sign(&message, leaf)),
                "leaf {leaf}"
            );
        }
        let restarted =
            LeanXmssTraversalKey::from_top_bytes(&[17; SECRET_KEY_LEN], &key.public_key(), &key.top_to_bytes());
        assert!(restarted.unwrap().load_state(&key.state_to_bytes().unwrap()));
    }

    #[test]
    fn the_specification_block_is_every_leaf() {
        assert_eq!(key_leaves(32), Some(0..=LeafIndex::MAX));
        assert_eq!(key_leaves(16), Some(0..=(1 << 16) - 1));
        assert_eq!(key_leaves(33), None);
        assert_eq!(key_leaves(0), None);
    }
}
