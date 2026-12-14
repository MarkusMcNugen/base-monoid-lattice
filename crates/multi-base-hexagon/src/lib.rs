//! The hexagon values of `tools/multi_base`, for instances too large for
//! the Python checkers. Six relations join domain i to domain i + 1 (mod 6).
//! Each relation is covered by the greedy best-fit chain partition, and a
//! value takes the domain values in non-increasing degree with ties by
//! (domain, value): the order the Python checkers take with
//! `multi_base_frontier.CANONICAL_TIES` set. Node contents are keyed
//! exactly, so a node is shared only when its whole content repeats; with
//! `Prepared::fingerprint` set they are keyed by a 128-bit fingerprint
//! instead, so two contents share a node only if their fingerprints
//! collide, about 10^-23 for 10^8 nodes.

use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasherDefault, Hasher};

/// A multiplicative hasher for integer keys.
#[derive(Default, Clone, Copy)]
pub struct Fx(u64);

impl Fx {
    fn add(&mut self, v: u64) {
        self.0 = (self.0.rotate_left(5) ^ v).wrapping_mul(0x517c_c1b7_2722_0a95);
    }
}

impl Hasher for Fx {
    fn write(&mut self, bytes: &[u8]) {
        for chunk in bytes.chunks(8) {
            let mut word = [0u8; 8];
            word[..chunk.len()].copy_from_slice(chunk);
            self.add(u64::from_le_bytes(word));
        }
    }
    fn write_u32(&mut self, v: u32) {
        self.add(u64::from(v));
    }
    fn write_u64(&mut self, v: u64) {
        self.add(v);
    }
    fn write_usize(&mut self, v: usize) {
        self.add(v as u64);
    }
    fn finish(&self) -> u64 {
        self.0
    }
}

pub type FxMap<K, V> = HashMap<K, V, BuildHasherDefault<Fx>>;
pub type FxSet<K> = HashSet<K, BuildHasherDefault<Fx>>;

/// Six relations over dense value indices: domain d's values are 0 ..
/// n[d], in the order of the values they stand for. Each relation is
/// sorted and without repeats.
pub struct Instance {
    pub n: [usize; 6],
    pub rels: [Vec<(u32, u32)>; 6],
}

impl Instance {
    /// Lines `r x y` (relation r joins value x of domain r to value y of
    /// domain r + 1); blank lines and lines starting with `#` are skipped.
    pub fn parse(text: &str) -> Result<Instance, String> {
        let mut raw: [Vec<(i64, i64)>; 6] = Default::default();
        for (line_no, line) in text.lines().enumerate() {
            let line = line.trim();
            if line.is_empty() || line.starts_with('#') {
                continue;
            }
            let fields: Vec<&str> = line.split_whitespace().collect();
            if fields.len() != 3 {
                return Err(format!("line {}: expected 'relation x y'", line_no + 1));
            }
            let r: usize = fields[0].parse().map_err(|e| format!("line {}: {e}", line_no + 1))?;
            if r >= 6 {
                return Err(format!("line {}: relation {r} is not below 6", line_no + 1));
            }
            let x: i64 = fields[1].parse().map_err(|e| format!("line {}: {e}", line_no + 1))?;
            let y: i64 = fields[2].parse().map_err(|e| format!("line {}: {e}", line_no + 1))?;
            raw[r].push((x, y));
        }
        let mut values: [Vec<i64>; 6] = Default::default();
        for (r, tuples) in raw.iter().enumerate() {
            for &(x, y) in tuples {
                values[r].push(x);
                values[(r + 1) % 6].push(y);
            }
        }
        for v in &mut values {
            v.sort_unstable();
            v.dedup();
        }
        let mut rels: [Vec<(u32, u32)>; 6] = Default::default();
        for (r, tuples) in raw.iter().enumerate() {
            let mut out = Vec::with_capacity(tuples.len());
            for &(x, y) in tuples {
                out.push((rank(&values[r], x)?, rank(&values[(r + 1) % 6], y)?));
            }
            out.sort_unstable();
            out.dedup();
            rels[r] = out;
        }
        let n = [0, 1, 2, 3, 4, 5].map(|d| values[d].len());
        Ok(Instance { n, rels })
    }

    pub fn tuples(&self) -> usize {
        self.rels.iter().map(Vec::len).sum()
    }
}

fn rank(sorted: &[i64], v: i64) -> Result<u32, String> {
    match sorted.binary_search(&v) {
        Ok(i) => u32::try_from(i).map_err(|e| format!("value index {i}: {e}")),
        Err(at) => Err(format!("value {v} missing from its domain (it would sit at {at})")),
    }
}

/// The width of a relation: the longest antichain, by patience sorting on
/// the second coordinate taken in decreasing order.
pub fn dilworth_width(rel: &[(u32, u32)]) -> usize {
    let mut tails: Vec<i64> = Vec::new();
    for &(_x, y) in rel {
        let key = -i64::from(y);
        let i = tails.partition_point(|&t| t < key);
        if i == tails.len() {
            tails.push(key);
        } else {
            tails[i] = key;
        }
    }
    tails.len()
}

/// The greedy best-fit chain partition of a sorted relation, as
/// `multi_base_square_proof.chain_partition` builds it, with each tuple's
/// run lengths in its chain at both ends.
pub struct Cover {
    pub chain: Vec<u32>,
    pub chains: usize,
    pub out_run: Vec<u32>,
    pub in_run: Vec<u32>,
}

pub fn cover(rel: &[(u32, u32)]) -> Cover {
    let mut tails: Vec<u32> = Vec::new();
    let mut owner: Vec<u32> = Vec::new();
    let mut chains = 0u32;
    let mut chain = Vec::with_capacity(rel.len());
    for &(_x, y) in rel {
        let i = tails.partition_point(|&t| t <= y);
        let ci = if i > 0 {
            tails.remove(i - 1);
            owner.remove(i - 1)
        } else {
            chains += 1;
            chains - 1
        };
        chain.push(ci);
        let j = tails.partition_point(|&t| t < y);
        tails.insert(j, y);
        owner.insert(j, ci);
    }
    let mut out_count: FxMap<(u32, u32), u32> = FxMap::default();
    let mut in_count: FxMap<(u32, u32), u32> = FxMap::default();
    for (k, &(x, y)) in rel.iter().enumerate() {
        *out_count.entry((x, chain[k])).or_insert(0) += 1;
        *in_count.entry((y, chain[k])).or_insert(0) += 1;
    }
    let mut out_run = Vec::with_capacity(rel.len());
    let mut in_run = Vec::with_capacity(rel.len());
    for (k, &(x, y)) in rel.iter().enumerate() {
        out_run.push(count_of(&out_count, (x, chain[k])));
        in_run.push(count_of(&in_count, (y, chain[k])));
    }
    Cover { chain, chains: chains as usize, out_run, in_run }
}

fn count_of(map: &FxMap<(u32, u32), u32>, key: (u32, u32)) -> u32 {
    match map.get(&key) {
        Some(&c) => c,
        None => 0,
    }
}

/// Live adjacency: `out[d][x]` lists (y, tuple index in rels[d]) and
/// `inn[d][y]` lists (x, tuple index in rels[d - 1]).
#[derive(Clone)]
pub struct Graph {
    pub out: [Vec<Vec<(u32, u32)>>; 6],
    pub inn: [Vec<Vec<(u32, u32)>>; 6],
}

impl Graph {
    pub fn new(n: &[usize; 6], rels: &[Vec<(u32, u32)>; 6]) -> Graph {
        let mut out: [Vec<Vec<(u32, u32)>>; 6] = Default::default();
        let mut inn: [Vec<Vec<(u32, u32)>>; 6] = Default::default();
        for d in 0..6 {
            out[d] = vec![Vec::new(); n[d]];
            inn[d] = vec![Vec::new(); n[d]];
        }
        for (r, rel) in rels.iter().enumerate() {
            let next = (r + 1) % 6;
            for (t, &(x, y)) in rel.iter().enumerate() {
                out[r][x as usize].push((y, t as u32));
                inn[next][y as usize].push((x, t as u32));
            }
        }
        Graph { out, inn }
    }

    /// Deletes the tuple (x, y) of rels[r].
    pub fn remove(&mut self, r: usize, x: u32, y: u32) {
        self.out[r][x as usize].retain(|&(v, _t)| v != y);
        self.inn[(r + 1) % 6][y as usize].retain(|&(v, _t)| v != x);
    }

    /// The live tuples, relation by relation, sorted.
    pub fn relations(&self) -> [Vec<(u32, u32)>; 6] {
        let mut rels: [Vec<(u32, u32)>; 6] = Default::default();
        for (r, rows) in self.out.iter().enumerate() {
            for (x, row) in rows.iter().enumerate() {
                for &(y, _t) in row {
                    rels[r].push((x as u32, y));
                }
            }
            rels[r].sort_unstable();
        }
        rels
    }

    /// Every value with a tuple, in non-increasing degree, ties by (domain,
    /// value).
    pub fn degree_order(&self) -> Vec<(usize, u32)> {
        let mut vs = Vec::new();
        for d in 0..6 {
            for x in 0..self.out[d].len() {
                let deg = self.out[d][x].len() + self.inn[d][x].len();
                if deg > 0 {
                    vs.push((deg, d, x as u32));
                }
            }
        }
        vs.sort_unstable_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(&b.1)).then(a.2.cmp(&b.2)));
        vs.into_iter().map(|(_deg, d, x)| (d, x)).collect()
    }
}

/// Closed walks through rels[0] to rels[5].
pub fn cycle_count(n: &[usize; 6], rels: &[Vec<(u32, u32)>; 6]) -> u128 {
    let g = Graph::new(n, rels);
    let mut total = 0u128;
    let mut back: FxSet<u32> = FxSet::default();
    for start in 0..n[0] {
        if g.out[0][start].is_empty() {
            continue;
        }
        let mut frontier: FxMap<u32, u128> = FxMap::default();
        for &(y, _t) in &g.out[0][start] {
            frontier.insert(y, 1);
        }
        for out in &g.out[1..5] {
            let mut next: FxMap<u32, u128> = FxMap::default();
            for (&x, &cnt) in &frontier {
                for &(y, _t) in &out[x as usize] {
                    *next.entry(y).or_insert(0) += cnt;
                }
            }
            frontier = next;
        }
        back.clear();
        for &(x5, _t) in &g.inn[0][start] {
            back.insert(x5);
        }
        for (x, &cnt) in &frontier {
            if back.contains(x) {
                total += cnt;
            }
        }
    }
    total
}

/// One level of a walk: each value reached, with the paths reaching it and
/// its distinct predecessors.
pub type Level = FxMap<u32, (u128, u32)>;

fn level_cost(level: &Level) -> u64 {
    level.values().map(|&(_paths, preds)| 1 + u64::from(preds)).sum()
}

fn step(g: &Graph, dom: usize, level: &Level, forward: bool, dead: Option<&[Vec<bool>; 6]>) -> Level {
    let next_dom = if forward { (dom + 1) % 6 } else { (dom + 5) % 6 };
    let mut grown: Level = FxMap::default();
    for (&u, &(paths, _preds)) in level {
        let adj = if forward { &g.out[dom][u as usize] } else { &g.inn[dom][u as usize] };
        for &(y, _t) in adj {
            if let Some(dead) = dead
                && dead[next_dom][y as usize]
            {
                continue;
            }
            let slot = grown.entry(y).or_insert((0, 0));
            slot.0 += paths;
            slot.1 += 1;
        }
    }
    grown
}

fn first_level(start: &[u32]) -> Level {
    let mut level: Level = FxMap::default();
    for &y in start {
        level.insert(y, (1, 1));
    }
    level
}

/// Levels 1 and 2 of the live paths from v's given first level.
fn walk2(g: &Graph, i: usize, start: &[u32], forward: bool) -> (Level, Level) {
    let dom = if forward { (i + 1) % 6 } else { (i + 5) % 6 };
    let level = first_level(start);
    let grown = step(g, dom, &level, forward, None);
    (level, grown)
}

/// The shared value of the 6-cycles of six relations, in degree order with
/// dead values skipped (`multi_base_k_cycle.k_cycle_value`): size and the
/// cycles it holds.
pub fn k_cycle_value(n: &[usize; 6], rels: &[Vec<(u32, u32)>; 6]) -> (u64, u128) {
    let g = Graph::new(n, rels);
    let mut dead: [Vec<bool>; 6] = Default::default();
    for d in 0..6 {
        dead[d] = vec![false; n[d]];
    }
    let (mut size, mut held) = (0u64, 0u128);
    for (i, x) in g.degree_order() {
        let walk = |forward: bool, dead: &[Vec<bool>; 6]| {
            let mut levels = Vec::with_capacity(3);
            let mut frontier: Level = FxMap::default();
            frontier.insert(x, (1, 0));
            let mut dom = i;
            for _ in 0..3 {
                let grown = step(&g, dom, &frontier, forward, Some(dead));
                levels.push(grown.clone());
                frontier = grown;
                dom = if forward { (dom + 1) % 6 } else { (dom + 5) % 6 };
            }
            levels
        };
        let fwd = walk(true, &dead);
        let bwd = walk(false, &dead);
        let mut products = 0u64;
        let mut cost = 0u64;
        for (z, &(pf, preds_f)) in &fwd[2] {
            if let Some(&(pb, preds_b)) = bwd[2].get(z) {
                products += 1;
                held += pf * pb;
                cost += 2 + u64::from(preds_f) + u64::from(preds_b);
            }
        }
        dead[i][x as usize] = true;
        if products == 0 {
            continue;
        }
        for levels in [&fwd, &bwd] {
            for level in &levels[..2] {
                size += level_cost(level);
            }
        }
        size += cost + 4 * products + 1;
    }
    (size, held)
}

/// Everything a value needs: the instance, its covers, the original
/// adjacency and degree order, and whether node stores key contents by
/// fingerprint.
pub struct Prepared<'a> {
    pub inst: &'a Instance,
    pub cov: [Cover; 6],
    pub graph: Graph,
    pub order: Vec<(usize, u32)>,
    pub fingerprint: bool,
}

impl<'a> Prepared<'a> {
    pub fn new(inst: &'a Instance, fingerprint: bool) -> Prepared<'a> {
        let cov = [0, 1, 2, 3, 4, 5].map(|r| cover(&inst.rels[r]));
        let graph = Graph::new(&inst.n, &inst.rels);
        let order = graph.degree_order();
        Prepared { inst, cov, graph, order, fingerprint }
    }
}

/// A value's starts at v: its live forward and backward tuples (value,
/// tuple index), split by whether they are fat at v.
struct Starts {
    fwd_all: Vec<(u32, u32)>,
    bwd_all: Vec<(u32, u32)>,
    fwd_fat: Vec<u32>,
    bwd_fat: Vec<u32>,
}

fn starts(p: &Prepared, g: &Graph, i: usize, x: u32) -> Starts {
    let back = (i + 5) % 6;
    let fwd_all = g.out[i][x as usize].clone();
    let bwd_all = g.inn[i][x as usize].clone();
    let fwd_fat = fwd_all.iter().filter(|&&(_y, t)| p.cov[i].out_run[t as usize] >= 2).map(|&(y, _t)| y).collect();
    let bwd_fat =
        bwd_all.iter().filter(|&&(_u, t)| p.cov[back].in_run[t as usize] >= 2).map(|&(u, _t)| u).collect();
    Starts { fwd_all, bwd_all, fwd_fat, bwd_fat }
}

fn delete_fat(g: &mut Graph, i: usize, x: u32, s: &Starts) {
    let back = (i + 5) % 6;
    for &y in &s.fwd_fat {
        g.remove(i, x, y);
    }
    for &u in &s.bwd_fat {
        g.remove(back, u, x);
    }
}

/// Levels 1 to 3 of the live paths from v's given first level.
fn walk3(g: &Graph, i: usize, start: &[u32], forward: bool) -> [Level; 3] {
    let dom = if forward { (i + 1) % 6 } else { (i + 5) % 6 };
    let next = if forward { (dom + 1) % 6 } else { (dom + 5) % 6 };
    let l0 = first_level(start);
    let l1 = step(g, dom, &l0, forward, None);
    let l2 = step(g, next, &l1, forward, None);
    [l0, l1, l2]
}

/// The fat-thin order's product of v's given first levels: size and cycles.
fn piece(g: &Graph, i: usize, fwd_start: &[u32], bwd_start: &[u32]) -> (u64, u128) {
    let fwd = walk3(g, i, fwd_start, true);
    let bwd = walk3(g, i, bwd_start, false);
    let (mut meets, mut held, mut tails) = (0u64, 0u128, 0u64);
    for (z, &(pf, preds_f)) in &fwd[2] {
        if let Some(&(pb, preds_b)) = bwd[2].get(z) {
            meets += 1;
            held += pf * pb;
            tails += 2 + u64::from(preds_f) + u64::from(preds_b);
        }
    }
    if meets == 0 {
        return (0, 0);
    }
    let head: u64 = fwd[..2].iter().chain(bwd[..2].iter()).map(level_cost).sum();
    (head + tails + 4 * meets + 1, held)
}

/// The fat-thin value (`multi_base_hexagon_fat.fat_thin_value`).
pub fn fat_thin_value(p: &Prepared) -> (u64, u128) {
    let mut g = p.graph.clone();
    let (mut size, mut held) = (0u64, 0u128);
    for &(i, x) in &p.order {
        let s = starts(p, &g, i, x);
        let bwd_vals: Vec<u32> = s.bwd_all.iter().map(|&(u, _t)| u).collect();
        let fwd_thin: Vec<u32> =
            s.fwd_all.iter().map(|&(y, _t)| y).filter(|y| !s.fwd_fat.contains(y)).collect();
        for (fs, bs) in [(&s.fwd_fat, &bwd_vals), (&fwd_thin, &s.bwd_fat)] {
            if !fs.is_empty() && !bs.is_empty() {
                let (sz, h) = piece(&g, i, fs, bs);
                size += sz;
                held += h;
            }
        }
        delete_fat(&mut g, i, x, &s);
    }
    let (s, h) = k_cycle_value(&p.inst.n, &g.relations());
    (size + s, held + h)
}

/// Hash-consed nodes: a node costs one plus two per entry, paid the first
/// time its content appears.
pub trait Nodes {
    fn node(&mut self, content: Vec<u32>, entries: usize) -> u32;
}

/// A content's 128-bit fingerprint: two SipHash-1-3 digests under fixed
/// keys, salted apart.
fn fingerprint(content: &[u32]) -> u128 {
    use std::hash::{DefaultHasher, Hash};
    let mut a = DefaultHasher::new();
    0u8.hash(&mut a);
    content.hash(&mut a);
    let mut b = DefaultHasher::new();
    1u8.hash(&mut b);
    content.hash(&mut b);
    (u128::from(a.finish()) << 64) | u128::from(b.finish())
}

/// Nodes keyed by their whole content, or with `fingerprint` by its
/// 128-bit fingerprint, which keeps a key's memory fixed when contents run
/// to hundreds of millions.
#[derive(Default)]
pub struct Store {
    exact: FxMap<Vec<u32>, u32>,
    prints: FxMap<u128, u32>,
    fingerprint: bool,
    pub size: u64,
}

impl Store {
    pub fn new(fingerprint: bool) -> Store {
        Store { fingerprint, ..Store::default() }
    }

    fn len(&self) -> usize {
        self.exact.len() + self.prints.len()
    }

    fn find(&self, content: &[u32], print: Option<u128>) -> Option<u32> {
        match print {
            Some(p) => self.prints.get(&p).copied(),
            None => self.exact.get(content).copied(),
        }
    }

    fn print_of(&self, content: &[u32]) -> Option<u128> {
        if self.fingerprint { Some(fingerprint(content)) } else { None }
    }
}

impl Nodes for Store {
    fn node(&mut self, content: Vec<u32>, entries: usize) -> u32 {
        let print = self.print_of(&content);
        if let Some(id) = self.find(&content, print) {
            return id;
        }
        let id = self.len() as u32;
        match print {
            Some(p) => self.prints.insert(p, id),
            None => self.exact.insert(content, id),
        };
        self.size += 1 + 2 * entries as u64;
        id
    }
}

/// A trial over a store: new nodes are priced and kept apart.
pub struct Trial<'a> {
    base: &'a Store,
    local: Store,
    pub size: u64,
}

impl<'a> Trial<'a> {
    pub fn new(base: &'a Store) -> Trial<'a> {
        Trial { base, local: Store::new(base.fingerprint), size: 0 }
    }
}

impl Nodes for Trial<'_> {
    fn node(&mut self, content: Vec<u32>, entries: usize) -> u32 {
        let print = self.base.print_of(&content);
        if let Some(id) = self.base.find(&content, print) {
            return id;
        }
        if let Some(id) = self.local.find(&content, print) {
            return id;
        }
        let id = (self.base.len() + self.local.len()) as u32;
        match print {
            Some(p) => self.local.prints.insert(p, id),
            None => self.local.exact.insert(content, id),
        };
        self.size += 1 + 2 * entries as u64;
        id
    }
}

/// Node kinds, one per (side, kind) of the Python content tags.
const P: [u32; 2] = [1, 2];
const U: [u32; 2] = [3, 4];
const G: [u32; 2] = [5, 6];
const R_START: [u32; 2] = [7, 8];
const R_ALONE: [u32; 2] = [9, 10];
const B: [u32; 2] = [11, 12];
const C: [u32; 2] = [13, 14];
const T: [u32; 2] = [15, 16];
const K: [u32; 2] = [17, 18];

/// Entry types inside U and G contents.
const E_OTHER: u32 = 0;
const E_REST: u32 = 1;
const E_ROOT: u32 = 2;
const E_Z: u32 = 3;
const E_B: u32 = 4;

fn flat_pairs(mut pairs: Vec<(u32, u32)>) -> Vec<u32> {
    pairs.sort_unstable();
    pairs.into_iter().flat_map(|(a, b)| [a, b]).collect()
}

fn flat_triples(mut triples: Vec<[u32; 3]>) -> Vec<u32> {
    triples.sort_unstable();
    triples.into_iter().flatten().collect()
}

/// P nodes for the two-step values reached, each with how many starts.
fn p_nodes(store: &mut dyn Nodes, reach: FxMap<u32, Vec<u32>>, dom: usize, side: usize) -> FxMap<u32, (u32, u32)> {
    let mut front = FxMap::default();
    for (u, mut ss) in reach {
        ss.sort_unstable();
        let count = ss.len() as u32;
        let mut content = vec![P[side], dom as u32, u];
        content.extend_from_slice(&ss);
        front.insert(u, (store.node(content, ss.len()), count));
    }
    front
}

/// The two-step values next to the starts, each with the node of the
/// starts it reaches and how many (`multi_base_hexagon_joint.frontier`).
fn frontier(
    store: &mut dyn Nodes,
    g: &Graph,
    starts: &[u32],
    start_dom: usize,
    forward: bool,
    side: usize,
) -> FxMap<u32, (u32, u32)> {
    let dom = if forward { (start_dom + 1) % 6 } else { (start_dom + 5) % 6 };
    let mut reach: FxMap<u32, Vec<u32>> = FxMap::default();
    for &s in starts {
        let adj = if forward { &g.out[start_dom][s as usize] } else { &g.inn[start_dom][s as usize] };
        for &(u, _t) in adj {
            reach.entry(u).or_default().push(s);
        }
    }
    p_nodes(store, reach, dom, side)
}

/// The joint value (`multi_base_hexagon_joint.joint_value`).
pub fn joint_value(p: &Prepared) -> (u64, u128) {
    let mut g = p.graph.clone();
    let mut store = Store::new(p.fingerprint);
    let (mut local, mut held) = (0u64, 0u128);
    for &(i, x) in &p.order {
        let s = starts(p, &g, i, x);
        if !s.fwd_fat.is_empty() && !s.bwd_all.is_empty() {
            let (f1, f2) = walk2(&g, i, &s.fwd_fat, true);
            let bwd_vals: Vec<u32> = s.bwd_all.iter().map(|&(u, _t)| u).collect();
            let front = frontier(&mut store, &g, &bwd_vals, (i + 5) % 6, false, 0);
            let mut products = 0u64;
            for (&y2, &(paths, _preds)) in &f2 {
                let near = &g.out[(i + 2) % 6][y2 as usize];
                let (found, count) = joined(&mut store, &g, near, (i + 3) % 6, true, &front, y2, (i + 2) % 6, 0);
                if found {
                    products += 1;
                    held += paths * u128::from(count);
                }
            }
            if products > 0 {
                local += 2 + 2 * products + level_cost(&f1) + level_cost(&f2);
            }
        }
        let fwd_thin: Vec<u32> =
            s.fwd_all.iter().map(|&(y, _t)| y).filter(|y| !s.fwd_fat.contains(y)).collect();
        if !fwd_thin.is_empty() && !s.bwd_fat.is_empty() {
            let (b1, b2) = walk2(&g, i, &s.bwd_fat, false);
            let front = frontier(&mut store, &g, &fwd_thin, (i + 1) % 6, true, 1);
            let mut products = 0u64;
            for (&x4, &(paths, _preds)) in &b2 {
                let near = &g.inn[(i + 4) % 6][x4 as usize];
                let (found, count) = joined(&mut store, &g, near, (i + 3) % 6, false, &front, x4, (i + 4) % 6, 1);
                if found {
                    products += 1;
                    held += paths * u128::from(count);
                }
            }
            if products > 0 {
                local += 2 + 2 * products + level_cost(&b1) + level_cost(&b2);
            }
        }
        delete_fat(&mut g, i, x, &s);
    }
    let (s, h) = k_cycle_value(&p.inst.n, &g.relations());
    (local + store.size + s, held + h)
}

/// The node of the live paths from one two-step value to the starts
/// through the frontier (`multi_base_hexagon_joint.joined`): whether any
/// exist and how many.
#[allow(clippy::too_many_arguments)]
fn joined(
    store: &mut dyn Nodes,
    g: &Graph,
    near: &[(u32, u32)],
    mid_dom: usize,
    forward: bool,
    front: &FxMap<u32, (u32, u32)>,
    far: u32,
    far_dom: usize,
    side: usize,
) -> (bool, u32) {
    let mut entries: Vec<(u32, u32)> = Vec::new();
    let mut count = 0u32;
    for &(z, _t) in near {
        let mids = if forward { &g.out[mid_dom][z as usize] } else { &g.inn[mid_dom][z as usize] };
        let mut hits: Vec<(u32, u32)> = Vec::new();
        for &(u, _t) in mids {
            if let Some(&(pid, c)) = front.get(&u) {
                hits.push((u, pid));
                count += c;
            }
        }
        if !hits.is_empty() {
            let n_hits = hits.len();
            let mut content = vec![U[side], mid_dom as u32, z];
            content.extend(flat_pairs(hits));
            entries.push((z, store.node(content, n_hits)));
        }
    }
    if entries.is_empty() {
        return (false, count);
    }
    let n_entries = entries.len();
    let mut content = vec![G[side], far, far_dom as u32];
    content.extend(flat_pairs(entries));
    store.node(content, n_entries);
    (true, count)
}

/// How the start-keyed family keys a value's rest starts
/// (`multi_base_hexagon_startkey.startkey_value`'s modes).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Keying {
    Start,
    StartTree,
    Opposite,
    OppositeSplit,
    OppositeSplitTree,
    Joint,
}

/// The start-keyed family's values: one keying everywhere, or the cheapest
/// of start-keyed, opposite-rest and joint keying at each value and side,
/// and under PerValueTries also of the start-keyed and split tries, taken
/// after those three.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mode {
    Uniform(Keying),
    PerValue,
    PerValueTries,
}

/// rest_tree: a compressed binary trie over chain indices lo .. hi - 1 of
/// items sorted by chain.
fn rest_tree(store: &mut dyn Nodes, side: usize, mid_dom: usize, items: &[(u32, u32)], lo: u32, hi: u32) -> u32 {
    if items.len() == 1 {
        return items[0].1;
    }
    let mid = (lo + hi) / 2;
    let split = items.partition_point(|&(c, _id)| c < mid);
    let (left, right) = items.split_at(split);
    if left.is_empty() {
        return rest_tree(store, side, mid_dom, right, mid, hi);
    }
    if right.is_empty() {
        return rest_tree(store, side, mid_dom, left, lo, mid);
    }
    let l = rest_tree(store, side, mid_dom, left, lo, mid);
    let r = rest_tree(store, side, mid_dom, right, mid, hi);
    store.node(vec![K[side], mid_dom as u32, lo, hi, l, r], 2)
}

/// A rest start: its value, the chain of its tuple to the querying value,
/// and its two-step values joined thin at their own end.
struct RestStart {
    start: u32,
    chain: u32,
    ins: FxSet<u32>,
}

/// One value side's frontier split (`split_frontier`): the two-step values
/// reached from the other starts, or from a rest start by a tuple fat at
/// the two-step value, with their P nodes; and the rest starts.
#[allow(clippy::too_many_arguments)]
fn split_frontier(
    store: &mut dyn Nodes,
    p: &Prepared,
    g: &Graph,
    others: &[u32],
    rests: &[(u32, u32)],
    start_dom: usize,
    forward: bool,
    side: usize,
) -> (FxMap<u32, (u32, u32)>, Vec<RestStart>) {
    let dom = if forward { (start_dom + 1) % 6 } else { (start_dom + 5) % 6 };
    let adj = |s: u32| if forward { &g.out[start_dom][s as usize] } else { &g.inn[start_dom][s as usize] };
    let mut reach: FxMap<u32, Vec<u32>> = FxMap::default();
    for &s in others {
        for &(u, _t) in adj(s) {
            reach.entry(u).or_default().push(s);
        }
    }
    let mut rest_in = Vec::with_capacity(rests.len());
    for &(s, chain) in rests {
        let mut ins: FxSet<u32> = FxSet::default();
        for &(u, t) in adj(s) {
            let run = if forward { p.cov[start_dom].in_run[t as usize] } else { p.cov[dom].out_run[t as usize] };
            if run >= 2 {
                reach.entry(u).or_default().push(s);
            } else {
                ins.insert(u);
            }
        }
        rest_in.push(RestStart { start: s, chain, ins });
    }
    (p_nodes(store, reach, dom, side), rest_in)
}

/// Per rest start, its (meeting value, R node, chain of the tuple from the
/// two-step value to the meeting value) entries.
type RestPairs = Vec<(u32, Vec<(u32, u32, u32)>)>;

/// Where a side's joins run: the domain and direction of the meeting
/// values' next step, the relation holding the two-step values' tuples to
/// the meeting values, and the side's tag.
#[derive(Clone, Copy)]
struct JoinSide {
    mid_dom: usize,
    forward: bool,
    near_rel: usize,
    side: usize,
}

/// The node G of the live paths from one two-step value to the starts
/// (`keyed_join`): whether any exist and how many.
#[allow(clippy::too_many_arguments)]
fn keyed_join(
    store: &mut dyn Nodes,
    p: &Prepared,
    g: &Graph,
    near: &[(u32, u32)],
    at: JoinSide,
    front: &FxMap<u32, (u32, u32)>,
    rests: &[RestStart],
    far: u32,
    far_dom: usize,
    keying: Keying,
) -> (bool, u64) {
    let (mid_dom, side) = (at.mid_dom, at.side);
    let mut entries: Vec<[u32; 3]> = Vec::new();
    let mut count = 0u64;
    let mut rest_b: RestPairs = Vec::new();
    for &(z, zt) in near {
        let mids = if at.forward { &g.out[mid_dom][z as usize] } else { &g.inn[mid_dom][z as usize] };
        let mut content: Vec<[u32; 3]> = Vec::new();
        for &(u, _t) in mids {
            if let Some(&(pid, c)) = front.get(&u) {
                content.push([E_OTHER, u, pid]);
                count += u64::from(c);
            }
        }
        let mut tree_items: Vec<(u32, u32)> = Vec::new();
        for rest in rests {
            let mut hits: Vec<u32> = mids.iter().map(|&(u, _t)| u).filter(|u| rest.ins.contains(u)).collect();
            if hits.is_empty() {
                continue;
            }
            hits.sort_unstable();
            count += hits.len() as u64;
            let n_hits = hits.len();
            match keying {
                Keying::Start | Keying::Joint | Keying::StartTree => {
                    let mut key = vec![R_START[side], mid_dom as u32, z, rest.start];
                    key.extend_from_slice(&hits);
                    let rid = store.node(key, n_hits);
                    if keying == Keying::StartTree {
                        tree_items.push((rest.chain, rid));
                    } else {
                        content.push([E_REST, rest.start, rid]);
                    }
                }
                Keying::Opposite | Keying::OppositeSplit | Keying::OppositeSplitTree => {
                    let mut key = vec![R_ALONE[side], mid_dom as u32];
                    key.extend_from_slice(&hits);
                    let rid = store.node(key, n_hits);
                    let chain = p.cov[at.near_rel].chain[zt as usize];
                    match rest_b.iter_mut().find(|(s, _pairs)| *s == rest.start) {
                        Some((_s, pairs)) => pairs.push((z, rid, chain)),
                        None => rest_b.push((rest.start, vec![(z, rid, chain)])),
                    }
                }
            }
        }
        if !tree_items.is_empty() {
            tree_items.sort_unstable();
            content.push([E_ROOT, rest_tree(store, side, mid_dom, &tree_items, 0, 64), 0]);
        }
        if content.len() == 1 && content[0][0] == E_ROOT {
            entries.push([E_Z, z, content[0][1]]);
        } else if !content.is_empty() {
            let n_content = content.len();
            let mut key = vec![U[side], mid_dom as u32, z];
            key.extend(flat_triples(content));
            entries.push([E_Z, z, store.node(key, n_content)]);
        }
    }
    for (start, pairs) in rest_b {
        if matches!(keying, Keying::OppositeSplit | Keying::OppositeSplitTree) {
            let mut by_chain: Vec<(u32, Vec<(u32, u32)>)> = Vec::new();
            for (z, r, b) in pairs {
                match by_chain.iter_mut().find(|(c, _ps)| *c == b) {
                    Some((_c, ps)) => ps.push((z, r)),
                    None => by_chain.push((b, vec![(z, r)])),
                }
            }
            let mut cuts: Vec<(u32, u32)> = Vec::with_capacity(by_chain.len());
            for (b, ps) in by_chain {
                let n_ps = ps.len();
                let mut key = vec![C[side], mid_dom as u32];
                key.extend(flat_pairs(ps));
                cuts.push((b, store.node(key, n_ps)));
            }
            cuts.sort_unstable();
            let top = if cuts.len() == 1 {
                cuts[0].1
            } else if keying == Keying::OppositeSplitTree {
                rest_tree(store, side, mid_dom, &cuts, 0, 64)
            } else {
                let n_cuts = cuts.len();
                let mut key = vec![T[side], mid_dom as u32];
                key.extend(flat_pairs(cuts));
                store.node(key, n_cuts)
            };
            entries.push([E_B, start, top]);
            continue;
        }
        let n_pairs = pairs.len();
        let mut key = vec![B[side], mid_dom as u32];
        key.extend(flat_pairs(pairs.into_iter().map(|(z, r, _b)| (z, r)).collect()));
        entries.push([E_B, start, store.node(key, n_pairs)]);
    }
    if entries.is_empty() {
        return (false, count);
    }
    let n_entries = entries.len();
    let mut key = vec![G[side], far, far_dom as u32];
    key.extend(flat_triples(entries));
    store.node(key, n_entries);
    (true, count)
}

/// One value side's joins over its two-step values under one keying: the
/// products found and the cycles they hold. `rest` lists each rest start
/// with the chain of its tuple to v.
#[allow(clippy::too_many_arguments)]
fn run_side(
    store: &mut dyn Nodes,
    p: &Prepared,
    g: &Graph,
    i: usize,
    backward_rest: bool,
    starts_all: &[u32],
    rest: &[(u32, u32)],
    two_step: &Level,
    keying: Keying,
) -> (u64, u128) {
    let (kept, keying): (&[(u32, u32)], Keying) =
        if keying == Keying::Joint { (&[], Keying::Start) } else { (rest, keying) };
    let others: Vec<u32> = starts_all.iter().copied().filter(|s| !kept.iter().any(|(k, _c)| k == s)).collect();
    let (mut found_count, mut add) = (0u64, 0u128);
    let (start_dom, start_forward, side, at, far_dom) = if backward_rest {
        let at = JoinSide { mid_dom: (i + 3) % 6, forward: true, near_rel: (i + 2) % 6, side: 0 };
        ((i + 5) % 6, false, 0, at, (i + 2) % 6)
    } else {
        let at = JoinSide { mid_dom: (i + 3) % 6, forward: false, near_rel: (i + 3) % 6, side: 1 };
        ((i + 1) % 6, true, 1, at, (i + 4) % 6)
    };
    let (front, rests) = split_frontier(store, p, g, &others, kept, start_dom, start_forward, side);
    for (&far, &(paths, _preds)) in two_step {
        let near = if backward_rest { &g.out[far_dom][far as usize] } else { &g.inn[far_dom][far as usize] };
        let (found, count) = keyed_join(store, p, g, near, at, &front, &rests, far, far_dom, keying);
        if found {
            found_count += 1;
            add += paths * u128::from(count);
        }
    }
    (found_count, add)
}

/// The start-keyed family (`multi_base_hexagon_startkey.startkey_value`):
/// size and the cycles it holds.
pub fn startkey_value(p: &Prepared, mode: Mode) -> (u64, u128) {
    let mut g = p.graph.clone();
    let mut store = Store::new(p.fingerprint);
    let (mut local, mut held) = (0u64, 0u128);
    for &(i, x) in &p.order {
        let s = starts(p, &g, i, x);
        let back = (i + 5) % 6;
        if !s.fwd_fat.is_empty() && !s.bwd_all.is_empty() {
            let rest: Vec<(u32, u32)> = s
                .bwd_all
                .iter()
                .filter(|&&(u, t)| !s.bwd_fat.contains(&u) && p.cov[back].out_run[t as usize] >= 2)
                .map(|&(u, t)| (u, p.cov[back].chain[t as usize]))
                .collect();
            let (f1, f2) = walk2(&g, i, &s.fwd_fat, true);
            let bwd_vals: Vec<u32> = s.bwd_all.iter().map(|&(u, _t)| u).collect();
            let keying = choose(&store, mode, |st, k| run_side(st, p, &g, i, true, &bwd_vals, &rest, &f2, k));
            let (products, add) = run_side(&mut store, p, &g, i, true, &bwd_vals, &rest, &f2, keying);
            held += add;
            if products > 0 {
                local += 2 + 2 * products + level_cost(&f1) + level_cost(&f2);
            }
        }
        let fwd_thin: Vec<(u32, u32)> =
            s.fwd_all.iter().copied().filter(|(y, _t)| !s.fwd_fat.contains(y)).collect();
        if !fwd_thin.is_empty() && !s.bwd_fat.is_empty() {
            let rest: Vec<(u32, u32)> = fwd_thin
                .iter()
                .filter(|&&(_y, t)| p.cov[i].in_run[t as usize] >= 2)
                .map(|&(y, t)| (y, p.cov[i].chain[t as usize]))
                .collect();
            let (b1, b2) = walk2(&g, i, &s.bwd_fat, false);
            let thin_vals: Vec<u32> = fwd_thin.iter().map(|&(y, _t)| y).collect();
            let keying = choose(&store, mode, |st, k| run_side(st, p, &g, i, false, &thin_vals, &rest, &b2, k));
            let (products, add) = run_side(&mut store, p, &g, i, false, &thin_vals, &rest, &b2, keying);
            held += add;
            if products > 0 {
                local += 2 + 2 * products + level_cost(&b1) + level_cost(&b2);
            }
        }
        delete_fat(&mut g, i, x, &s);
    }
    let (sz, h) = k_cycle_value(&p.inst.n, &g.relations());
    (local + store.size + sz, held + h)
}

/// The keying one value side takes: the mode's own, or the candidate whose
/// trial adds the least node cost, the first on a tie.
fn choose(store: &Store, mode: Mode, run: impl Fn(&mut dyn Nodes, Keying) -> (u64, u128)) -> Keying {
    let candidates: &[Keying] = match mode {
        Mode::Uniform(k) => return k,
        Mode::PerValue => &[Keying::Start, Keying::Opposite, Keying::Joint],
        Mode::PerValueTries => {
            &[Keying::Start, Keying::Opposite, Keying::Joint, Keying::StartTree, Keying::OppositeSplitTree]
        }
    };
    let mut best = (Keying::Start, u64::MAX);
    for &k in candidates {
        let mut trial = Trial::new(store);
        run(&mut trial, k);
        if trial.size < best.1 {
            best = (k, trial.size);
        }
    }
    best.0
}

#[cfg(test)]
mod tests {
    use super::*;

    const MODES: [Mode; 8] = [
        Mode::Uniform(Keying::Start),
        Mode::Uniform(Keying::StartTree),
        Mode::Uniform(Keying::Opposite),
        Mode::Uniform(Keying::OppositeSplit),
        Mode::Uniform(Keying::OppositeSplitTree),
        Mode::Uniform(Keying::Joint),
        Mode::PerValue,
        Mode::PerValueTries,
    ];

    /// Six copies of the band x -> x - 1, x, x + 1 over 0 .. n.
    fn band(n: u32) -> Instance {
        let rel: Vec<(u32, u32)> = (0..n)
            .flat_map(|x| [x.wrapping_sub(1), x, x + 1].into_iter().filter(move |&y| y < n).map(move |y| (x, y)))
            .collect();
        Instance { n: [n as usize; 6], rels: [0, 1, 2, 3, 4, 5].map(|_r| rel.clone()) }
    }

    fn holds_every_walk(inst: &Instance) {
        let walks = cycle_count(&inst.n, &inst.rels);
        let p = Prepared::new(inst, false);
        assert_eq!(fat_thin_value(&p).1, walks);
        assert_eq!(joint_value(&p).1, walks);
        for mode in MODES {
            assert_eq!(startkey_value(&p, mode).1, walks, "{mode:?}");
        }
    }

    #[test]
    fn one_hexagon_is_held_once() {
        let inst = Instance { n: [1; 6], rels: [0, 1, 2, 3, 4, 5].map(|_r| vec![(0, 0)]) };
        assert_eq!(cycle_count(&inst.n, &inst.rels), 1);
        holds_every_walk(&inst);
    }

    #[test]
    fn every_value_holds_every_walk_of_a_band() {
        let inst = band(24);
        assert!(cycle_count(&inst.n, &inst.rels) > 24);
        holds_every_walk(&inst);
    }

    #[test]
    fn fingerprint_keys_price_as_exact_keys() {
        let inst = band(24);
        let exact = Prepared::new(&inst, false);
        let printed = Prepared::new(&inst, true);
        assert_eq!(joint_value(&exact), joint_value(&printed));
        for mode in MODES {
            assert_eq!(startkey_value(&exact, mode), startkey_value(&printed, mode), "{mode:?}");
        }
    }

    #[test]
    fn instances_parse_to_dense_sorted_relations() {
        let inst = Instance::parse("# two tuples\n0 10 7\n0 3 7\n1 7 -2\n").map_err(|e| e.to_string());
        match inst {
            Ok(inst) => {
                assert_eq!(inst.n[0], 2);
                assert_eq!(inst.rels[0], vec![(0, 0), (1, 0)]);
                assert_eq!(inst.rels[1], vec![(0, 0)]);
                assert_eq!(inst.tuples(), 3);
            }
            Err(e) => panic!("parse failed: {e}"),
        }
    }
}
