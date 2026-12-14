"""Counting hexagons in O(w^2 N) time with the fat-thin order. At each value v
the fat-forward product is the sum, over v's live backward 2-paths
x4 -> x5 -> v, of the forward counts f(z) of v's meeting values z behind x4.
A 2-path outside the rest class (x5 fat at v, (x4, x5) fat at x4, or
(x5, v) thin at both ends) reads every live in-tuple of x4: Lemma F,
Theorem L's endpoint charge and its w^2-per-tuple charge keep those reads
O(w^2 N). A rest 2-path (x5 thin at v and fat at x5, (x4, x5) thin at x4)
reads only x4's in-tuples thin at x4, at most w; its in-tuples fat at x4
are summed through lists shared by every value: for each two-step value y2
and rest start x5, the S paths y2 -> z -> x4 -> x5 with (z, x4) fat at x4,
at most 2 w^2 per tuple into z, ordered by when they die, read with a
pointer that only moves forward as the order advances. The thin-forward
product is the same read backward, its backward starts thin at v. The
all-thin remainder is counted by the plain degree order. Work counts every
step and is compared with w^2 N.
"""
import collections
import math
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multi_base_frontier import band, chain_union, dilworth_width  # noqa: E402
from multi_base_hexagon_fatcount import remainder_count  # noqa: E402
from multi_base_square_proof import chain_partition  # noqa: E402
from multi_base_width_cycles import cycle_count  # noqa: E402

NEVER = float('inf')


class Graph:
    """The six relations with a chain cover, fat and thin read from the runs, the live tuples
    as adjacency sets, and each tuple's death: the earliest turn of an end at which it is fat.
    A tuple is (r, a, b) with a in domain r and b in domain r + 1."""

    def __init__(self, rels):
        self.chain_of = [{} for _ in range(6)]
        out_run = [collections.Counter() for _ in range(6)]
        in_run = [collections.Counter() for _ in range(6)]
        for r, rel in enumerate(rels):
            for c, chain in enumerate(chain_partition(rel)):
                for a, b in chain:
                    self.chain_of[r][(a, b)] = c
                    out_run[r][(a, c)] += 1
                    in_run[r][(b, c)] += 1
        self.fat_out = {(r, a, b) for r, rel in enumerate(rels) for a, b in rel
                        if out_run[r][(a, self.chain_of[r][(a, b)])] >= 2}
        self.fat_in = {(r, a, b) for r, rel in enumerate(rels) for a, b in rel
                       if in_run[r][(b, self.chain_of[r][(a, b)])] >= 2}
        self.nxt = [collections.defaultdict(set) for _ in range(6)]
        self.prv = [collections.defaultdict(set) for _ in range(6)]
        for r, rel in enumerate(rels):
            for a, b in rel:
                self.nxt[r][a].add(b)
                self.prv[(r + 1) % 6][b].add(a)
        deg = collections.Counter()
        for r, rel in enumerate(rels):
            for a, b in rel:
                deg[(r, a)] += 1
                deg[((r + 1) % 6, b)] += 1
        self.order = sorted(deg, key=lambda key: -deg[key])
        self.pos = {u: k for k, u in enumerate(self.order)}

    def death(self, t):
        r, a, b = t
        d = NEVER
        if t in self.fat_out:
            d = min(d, self.pos[(r, a)])
        if t in self.fat_in:
            d = min(d, self.pos[((r + 1) % 6, b)])
        return d

    def step(self, s, d, u):
        """The live neighbours of u (domain d) one step in direction s."""
        return self.nxt[d].get(u, ()) if s == 1 else self.prv[d].get(u, ())

    def static_step(self, s, d, u):
        return self.all_nxt[d].get(u, ()) if s == 1 else self.all_prv[d].get(u, ())

    @staticmethod
    def tup(s, d, u, y):
        """The tuple joining u (domain d) to y, its neighbour in direction s."""
        return (d, u, y) if s == 1 else ((d - 1) % 6, y, u)

    def fat_near(self, s, d, u, y):
        """Whether the tuple from u to y (direction s) is fat at u."""
        t = self.tup(s, d, u, y)
        return t in (self.fat_out if s == 1 else self.fat_in)

    def fat_far(self, s, d, u, y):
        """Whether the tuple from u to y (direction s) is fat at y."""
        t = self.tup(s, d, u, y)
        return t in (self.fat_in if s == 1 else self.fat_out)


def s_lists(g, s):
    """For direction s, each S path y2 -> z -> x4 -> x5 (z -> x4 fat at x4, x4 -> x5 thin at
    x4) listed under (domain of y2, y2, x5) by the turn it dies at, the earlier of the deaths
    of y2 -> z and z -> x4; each list sorted. Returns the lists and their total length."""
    lists = collections.defaultdict(list)
    fat_far_next = {}
    thin_near_next = {}
    entries = 0
    for d in range(6):
        for y2 in list(g.all_adj(s, d)):
            for z in g.static_step(s, d, y2):
                dz = (d + s) % 6
                key = (dz, z)
                if key not in fat_far_next:
                    fat_far_next[key] = [x4 for x4 in g.static_step(s, dz, z) if g.fat_far(s, dz, z, x4)]
                d1 = g.death(g.tup(s, d, y2, z))
                for x4 in fat_far_next[key]:
                    d4 = (dz + s) % 6
                    k4 = (d4, x4)
                    if k4 not in thin_near_next:
                        thin_near_next[k4] = [x5 for x5 in g.static_step(s, d4, x4)
                                              if not g.fat_near(s, d4, x4, x5)]
                    die = min(d1, g.death(g.tup(s, dz, z, x4)))
                    for x5 in thin_near_next[k4]:
                        lists[(d, y2, x5)].append(die)
                        entries += 1
    for lst in lists.values():
        lst.sort()
    return lists, entries


def w2_count(rels):
    """Returns (hexagons, work): the fat-thin order's two products counted by 2-paths with the
    rest class's S part through shared death-ordered lists, plus the all-thin remainder."""
    g = Graph(rels)
    g.all_nxt = [{a: set(bs) for a, bs in g.nxt[r].items()} for r in range(6)]
    g.all_prv = [{b: set(as_) for b, as_ in g.prv[r].items()} for r in range(6)]
    g.all_adj = lambda s, d: (g.all_nxt[d] if s == 1 else g.all_prv[d]).keys()
    lists = {}
    work = 0
    for s in (1, -1):
        lists[s], entries = s_lists(g, s)
        work += entries
    pointer = {}
    thin_pred = {}

    def sigma(s, d, y2, x5, t):
        """Live S paths of (y2, x5) at turn t: those dying at t or later."""
        nonlocal work
        key = (s, d, y2, x5)
        lst = lists[s].get((d, y2, x5))
        if not lst:
            return 0
        p = pointer.get(key, 0)
        while p < len(lst) and lst[p] < t:
            p += 1
            work += 1
        pointer[key] = p
        work += 1
        return len(lst) - p

    def product(v, s, thin_back_only):
        """Hexagons through v using a tuple fat at v on its direction-s side: the fat
        direction-s steps out of v with all backward steps (or only those thin at v)."""
        nonlocal work
        i, x = v
        t = g.pos[v]
        firsts = [y1 for y1 in g.step(s, i, x) if g.fat_near(s, i, x, y1)]
        work += len(g.step(s, i, x))
        if not firsts:
            return 0
        d1, d2, d3 = (i + s) % 6, (i + 2 * s) % 6, (i + 3 * s) % 6
        gcount = collections.Counter()
        for y1 in firsts:
            outs = g.step(s, d1, y1)
            work += len(outs)
            for y2 in outs:
                gcount[y2] += 1
        f = collections.Counter()
        for y2, cnt in gcount.items():
            outs = g.step(s, d2, y2)
            work += len(outs)
            for z in outs:
                f[z] += cnt
        total = 0
        b5, b4 = (i - s) % 6, (i - 2 * s) % 6
        full = {}
        rest_starts = []
        starts = g.step(-s, i, x)
        work += len(starts)
        for x5 in starts:
            thin_v = not g.fat_far(s, b5, x5, x)
            if thin_back_only and not thin_v:
                continue
            fat_5 = g.fat_near(s, b5, x5, x)
            if thin_v and fat_5:
                rest_starts.append(x5)
            preds = g.step(-s, b5, x5)
            work += len(preds)
            for x4 in preds:
                if thin_v and fat_5 and not g.fat_near(s, b4, x4, x5):
                    k4 = (s, b4, x4)
                    if k4 not in thin_pred:
                        thin_pred[k4] = [z for z in g.static_step(-s, b4, x4)
                                         if not g.fat_far(s, d3, z, x4)]
                    zs = thin_pred[k4]
                    work += len(zs)
                    total += sum(f.get(z, 0) for z in zs if z in g.step(-s, b4, x4))
                else:
                    if x4 not in full:
                        zs = g.step(-s, b4, x4)
                        work += len(zs)
                        full[x4] = sum(f.get(z, 0) for z in zs)
                    total += full[x4]
        for x5 in rest_starts:
            for y2, cnt in gcount.items():
                total += cnt * sigma(s, d2, y2, x5, t)
        return total

    total = 0
    for v in g.order:
        i, x = v
        total += product(v, 1, False)
        total += product(v, -1, True)
        for y in [y for y in g.nxt[i].get(x, ()) if (i, x, y) in g.fat_out]:
            g.nxt[i][x].discard(y)
            g.prv[(i + 1) % 6][y].discard(x)
        back = (i - 1) % 6
        for u in [u for u in g.prv[i].get(x, ()) if (back, u, x) in g.fat_in]:
            g.prv[i][x].discard(u)
            g.nxt[back][u].discard(x)
    rest_total, rest_work, _met = remainder_count(g.nxt, g.prv)
    return total + rest_total, work + rest_work


def x4_value(rels):
    """Returns (size, hexagons held): the counter's numbers made nodes. At each value and product
    a node G(y2) of the first steps v -> y1 -> y2, a node F(z) of the G(y2) behind each meeting
    value, a node X(x4) of the F(z) behind the in-tuples a backward 2-path reads (all of them, or
    those thin at x4), and a root with one product per backward 2-path and one per S read, the
    S read pointing at the cell its pointer has reached in the shared list of (y2, x5); every
    node hash-consed by content, a node costing one plus two per entry. The all-thin remainder
    is the plain k-cycle value."""
    from multi_base_hexagon_opposite import Shared
    from multi_base_k_cycle import k_cycle_value
    g = Graph(rels)
    g.all_nxt = [{a: set(bs) for a, bs in g.nxt[r].items()} for r in range(6)]
    g.all_prv = [{b: set(as_) for b, as_ in g.prv[r].items()} for r in range(6)]
    g.all_adj = lambda s, d: (g.all_nxt[d] if s == 1 else g.all_prv[d]).keys()
    shared = Shared()
    lists = {s: s_lists_cells(g, s) for s in (1, -1)}
    cells = {}

    def cell_at(s, d, y2, x5, t):
        """The node of the live suffix of (y2, x5)'s S list at turn t, and its length."""
        lst = lists[s].get((d, y2, x5))
        if not lst:
            return None, 0
        k = 0
        while k < len(lst) and lst[k][0] < t:
            k += 1
        if k == len(lst):
            return None, 0
        key = (s, d, y2, x5, k)
        if key not in cells:
            nxt_id = None
            for j in range(len(lst) - 1, k - 1, -1):
                _die, z, x4 = lst[j]
                nxt_id = shared.node(('S', s, d, z, x4, nxt_id), 1 if nxt_id is None else 2)
            cells[key] = nxt_id
        return cells[key], len(lst) - k

    held = 0
    for v in g.order:
        i, x = v
        for s, thin_back_only in ((1, False), (-1, True)):
            t = g.pos[v]
            firsts = [y1 for y1 in g.step(s, i, x) if g.fat_near(s, i, x, y1)]
            if not firsts:
                continue
            d1, d2, d3 = (i + s) % 6, (i + 2 * s) % 6, (i + 3 * s) % 6
            gsets = collections.defaultdict(set)
            for y1 in firsts:
                for y2 in g.step(s, d1, y1):
                    gsets[y2].add(y1)
            gnode = {y2: shared.node(('G', s, d2, frozenset(ys)), len(ys)) for y2, ys in gsets.items()}
            gcount = {y2: len(ys) for y2, ys in gsets.items()}
            fsets = collections.defaultdict(list)
            for y2 in gsets:
                for z in g.step(s, d2, y2):
                    fsets[z].append(y2)
            fnode = {z: shared.node(('F', s, d3, frozenset((y2, gnode[y2]) for y2 in y2s)), len(y2s))
                     for z, y2s in fsets.items()}
            fcount = {z: sum(gcount[y2] for y2 in y2s) for z, y2s in fsets.items()}
            b5, b4 = (i - s) % 6, (i - 2 * s) % 6
            root = []
            rest_starts = []
            for x5 in g.step(-s, i, x):
                thin_v = not g.fat_far(s, b5, x5, x)
                if thin_back_only and not thin_v:
                    continue
                fat_5 = g.fat_near(s, b5, x5, x)
                if thin_v and fat_5:
                    rest_starts.append(x5)
                for x4 in g.step(-s, b5, x5):
                    rest = thin_v and fat_5 and not g.fat_near(s, b4, x4, x5)
                    zs = [z for z in g.step(-s, b4, x4) if z in fnode and
                          (not rest or not g.fat_far(s, d3, z, x4))]
                    if zs:
                        xnode = shared.node(('X', s, b4, frozenset((z, fnode[z]) for z in zs)), len(zs))
                        root.append(('P', x4, x5, xnode))
                        held += sum(fcount[z] for z in zs)
            for x5 in rest_starts:
                for y2 in gsets:
                    cid, length = cell_at(s, d2, y2, x5, t)
                    if cid is not None:
                        root.append(('S', y2, x5, gnode[y2], cid))
                        held += gcount[y2] * length
            if root:
                shared.node(('V', s, i, x, frozenset(root)), len(root))
        for y in [y for y in g.nxt[i].get(x, ()) if (i, x, y) in g.fat_out]:
            g.nxt[i][x].discard(y)
            g.prv[(i + 1) % 6][y].discard(x)
        back = (i - 1) % 6
        for u in [u for u in g.prv[i].get(x, ()) if (back, u, x) in g.fat_in]:
            g.prv[i][x].discard(u)
            g.nxt[back][u].discard(x)
    rest_rels = [{(a, b) for a, bs in g.nxt[r].items() for b in bs} for r in range(6)]
    rest_size, rest_held, _ = k_cycle_value(rest_rels)
    return shared.size + rest_size, held + rest_held


def s_lists_cells(g, s):
    """s_lists with each entry's (z, x4) kept: (death, z, x4), sorted by death."""
    lists = collections.defaultdict(list)
    for d in range(6):
        for y2 in list(g.all_adj(s, d)):
            for z in g.static_step(s, d, y2):
                dz = (d + s) % 6
                d1 = g.death(g.tup(s, d, y2, z))
                for x4 in g.static_step(s, dz, z):
                    if not g.fat_far(s, dz, z, x4):
                        continue
                    d4 = (dz + s) % 6
                    die = min(d1, g.death(g.tup(s, dz, z, x4)))
                    for x5 in g.static_step(s, d4, x4):
                        if not g.fat_near(s, d4, x4, x5):
                            lists[(d, y2, x5)].append((die, z, x4))
    for lst in lists.values():
        lst.sort()
    return lists


def main():
    from multi_base_hexagon_joint import cases
    from multi_base_hexagon_startkey import closers_instance, cluster_instance, subsets_instance
    from multi_base_hexagon_tight import tight_instance
    rng = random.Random(47)
    rows = [(label, make) for label, make in cases((2, 3))]
    rows += [(f'tight w={w}', lambda w=w: tight_instance(w)) for w in (4, 5)]
    rows += [(f'subsets w={w}', lambda w=w: subsets_instance(w)) for w in (2, 3, 4)]
    rows += [(f'cluster w={w}', lambda w=w: cluster_instance(w)) for w in (3, 4, 5)]
    rows += [(f'closers w={w}', lambda w=w: closers_instance(w)) for w in (2, 3, 4)]
    rows += [(f'band w={w} m=1024', lambda w=w: [band(1024, w) for _ in range(6)]) for w in (2, 4, 8)]
    rows += [(f'chains w={w}', lambda w=w: [chain_union(rng, 1024, w) for _ in range(6)]) for w in (2, 4, 8)]
    value = sys.argv[1:2] == ['value']
    print('Hexagons counted at w^2: count checked against closed walks, work against W^2 N'
          + ('; the x4-joined value, its hexagons checked and its size against W^2 N' if value else ''),
          flush=True)
    for step, (label, make) in enumerate(rows, 1):
        rels = make()
        n = sum(len(rel) for rel in rels)
        w = max(dilworth_width(rel) for rel in rels)
        total, work = w2_count(rels)
        want = cycle_count(rels)
        if total != want:
            raise AssertionError(f'{label}: counted {total} of {want} hexagons')
        cell = ''
        if value:
            size, held = x4_value(rels)
            if held != want:
                raise AssertionError(f'{label}: x4-joined value holds {held} of {want} hexagons')
            cell = f' | x4-joined value {size / (w * w * n):7.3f} W^2N'
        print(f'[{step}/{len(rows)} done] {label:<22} W {w} N {n:>7} hexagons {want:>12} '
              f'| work/(W^2 N) {work / (w * w * n):7.3f} work/(W N log2 N) '
              f'{work / (w * n * math.log2(n)):7.3f}{cell}', flush=True)


if __name__ == '__main__':
    main()
