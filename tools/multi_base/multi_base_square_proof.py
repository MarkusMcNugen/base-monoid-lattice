"""The square's factorized value from monotone chains, by construction.

Rooted at alpha, the cycles through one alpha are paths beta-gamma-delta
with beta in R1[alpha] and delta in R0^-1[alpha]. After a semijoin pass,
the gammas whose beta and delta lists both lie inside alpha's ranges form a
contiguous run, covered by O(log N) nodes of a Pyramid of unions over the
gamma blocks R2^-1[gamma] x {gamma} x R3[gamma]; at most four gammas
straddle a range end, and each is cut to contiguous sub-lists through
small per-gamma Pyramids. The value is a DAG of disjoint unions and
products with shared nodes; its count is read off without expanding it.

  chains   width 1: exact counts against path products, expansion against
           enumerated cycles on small inputs, DAG size against N log N.
  width    width w: the relations split into w chains each by the greedy
           minimum chain partition; the w^4 chain combinations partition
           the cycles; size against N * w.
  pentagon a fixed factorization tree (alpha1, then alpha3, then alpha4)
           without sharing, on bands, chain unions and uniform relations.
"""
import bisect
import collections
import math
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multi_base_frontier import (  # noqa: E402
    as_map, band, chain_union, dilworth_width, slope, uniform_random)
from multi_base_width_cycles import cycle_count  # noqa: E402
from multi_base_factorized import (  # noqa: E402
    enumerate_cycles, ordered_square, schedules)


class Dag:
    def __init__(self):
        self.nodes = 0
        self.edges = 0

    def atom(self, var, val):
        self.nodes += 1
        return ('a', var, val)

    def union(self, xs):
        xs = [x for x in xs if x is not None]
        if not xs:
            return None
        if len(xs) == 1:
            return xs[0]
        self.nodes += 1
        self.edges += len(xs)
        return ('u', tuple(xs))

    def prod(self, xs):
        if any(x is None for x in xs):
            return None
        self.nodes += 1
        self.edges += len(xs)
        return ('p', tuple(xs))

    def size(self):
        return self.nodes + self.edges


class Pyr:
    """Unions over every power-of-two run of a list of nodes."""

    def __init__(self, dag, items):
        self.dag = dag
        size = 1
        while size < max(1, len(items)):
            size *= 2
        self.size = size
        self.tree = [None] * (2 * size)
        for i, x in enumerate(items):
            self.tree[size + i] = x
        for i in range(size - 1, 0, -1):
            self.tree[i] = dag.union([self.tree[2 * i], self.tree[2 * i + 1]])

    def query(self, lo, hi):
        left, right = [], []
        lo += self.size
        hi += self.size
        while lo < hi:
            if lo & 1:
                left.append(self.tree[lo])
                lo += 1
            if hi & 1:
                hi -= 1
                right.append(self.tree[hi])
            lo >>= 1
            hi >>= 1
        return self.dag.union(left + right[::-1])

    def whole(self):
        return self.tree[1]


def reduce_square(c1, c2, c3, c0):
    """Drop tuples whose values a neighbouring relation never uses."""
    while True:
        a0 = {a for _, a in c0}
        a1 = {a for a, _ in c1}
        b1 = {b for _, b in c1}
        b2 = {b for b, _ in c2}
        g2 = {g for _, g in c2}
        g3 = {g for g, _ in c3}
        d3 = {d for _, d in c3}
        d0 = {d for d, _ in c0}
        n1 = {(a, b) for a, b in c1 if a in a0 and b in b2}
        n2 = {(b, g) for b, g in c2 if b in b1 and g in g3}
        n3 = {(g, d) for g, d in c3 if g in g2 and d in d0}
        n0 = {(d, a) for d, a in c0 if d in d3 and a in a1}
        if (len(n1), len(n2), len(n3), len(n0)) == (len(c1), len(c2), len(c3), len(c0)):
            return n1, n2, n3, n0
        c1, c2, c3, c0 = n1, n2, n3, n0


def square_chain_dag(dag, c1, c2, c3, c0):
    """c1 on (alpha, beta), c2 on (beta, gamma), c3 on (gamma, delta),
    c0 on (delta, alpha), each a monotone chain in the natural orders."""
    c1, c2, c3, c0 = reduce_square(c1, c2, c3, c0)
    if not c1:
        return None
    betas = collections.defaultdict(list)
    deltas = collections.defaultdict(list)
    for b, g in c2:
        betas[g].append(b)
    for g, d in c3:
        deltas[g].append(d)
    gammas = sorted(set(betas) & set(deltas))
    bl = {g: sorted(betas[g]) for g in gammas}
    dl = {g: sorted(deltas[g]) for g in gammas}
    bpyr = {g: Pyr(dag, [dag.atom('b', b) for b in bl[g]]) for g in gammas}
    dpyr = {g: Pyr(dag, [dag.atom('d', d) for d in dl[g]]) for g in gammas}
    gat = {g: dag.atom('g', g) for g in gammas}
    gpyr = Pyr(dag, [dag.prod([bpyr[g].whole(), gat[g], dpyr[g].whole()]) for g in gammas])
    bmin = [bl[g][0] for g in gammas]
    bmax = [bl[g][-1] for g in gammas]
    dmin = [dl[g][0] for g in gammas]
    dmax = [dl[g][-1] for g in gammas]
    r1 = collections.defaultdict(list)
    r0inv = collections.defaultdict(list)
    for a, b in c1:
        r1[a].append(b)
    for d, a in c0:
        r0inv[a].append(d)
    tops = []
    for a in sorted(set(r1) & set(r0inv)):
        ilo, ihi = min(r1[a]), max(r1[a])
        jlo, jhi = min(r0inv[a]), max(r0inv[a])
        g1 = max(bisect.bisect_left(bmax, ilo), bisect.bisect_left(dmax, jlo))
        g2 = min(bisect.bisect_right(bmin, ihi), bisect.bisect_right(dmin, jhi))
        if g1 >= g2:
            continue
        h1 = max(g1, bisect.bisect_left(bmin, ilo), bisect.bisect_left(dmin, jlo))
        h2 = min(g2, bisect.bisect_right(bmax, ihi), bisect.bisect_right(dmax, jhi))
        parts = []
        if h1 < h2:
            parts.append(gpyr.query(h1, h2))
            edge = list(range(g1, h1)) + list(range(h2, g2))
        else:
            edge = list(range(g1, g2))
        for idx in edge:
            g = gammas[idx]
            lo = bisect.bisect_left(bl[g], ilo)
            hi = bisect.bisect_right(bl[g], ihi)
            lo2 = bisect.bisect_left(dl[g], jlo)
            hi2 = bisect.bisect_right(dl[g], jhi)
            if lo < hi and lo2 < hi2:
                parts.append(dag.prod([bpyr[g].query(lo, hi), gat[g],
                                       dpyr[g].query(lo2, hi2)]))
        q = dag.union(parts)
        if q is not None:
            tops.append(dag.prod([dag.atom('a', a), q]))
    return dag.union(tops)


def dag_count(node, memo):
    key = id(node)
    if key in memo:
        return memo[key]
    if node[0] == 'a':
        out = 1
    elif node[0] == 'u':
        out = sum(dag_count(c, memo) for c in node[1])
    else:
        out = 1
        for c in node[1]:
            out *= dag_count(c, memo)
    memo[key] = out
    return out


def dag_expand(node, memo):
    key = id(node)
    if key in memo:
        return memo[key]
    if node[0] == 'a':
        out = {frozenset([(node[1], node[2])])}
    elif node[0] == 'u':
        out = set()
        for c in node[1]:
            out |= dag_expand(c, memo)
    else:
        out = {frozenset()}
        for c in node[1]:
            sub = dag_expand(c, memo)
            out = {x | y for x in out for y in sub}
    memo[key] = out
    return out


def to_cycles(expanded):
    out = set()
    for fs in expanded:
        d = dict(fs)
        out.add((d['a'], d['b'], d['g'], d['d']))
    return out


def chain_partition(rel):
    tails, owner, chains = [], [], []
    for x, y in sorted(rel):
        i = bisect.bisect_right(tails, y) - 1
        if i >= 0:
            ci = owner.pop(i)
            tails.pop(i)
            chains[ci].add((x, y))
        else:
            ci = len(chains)
            chains.append({(x, y)})
        j = bisect.bisect_left(tails, y)
        tails.insert(j, y)
        owner.insert(j, ci)
    return chains


def square_width_dag(dag, c1, c2, c3, c0):
    parts = [chain_partition(r) for r in (c1, c2, c3, c0)]
    tops = []
    for p1 in parts[0]:
        for p2 in parts[1]:
            for p3 in parts[2]:
                for p0 in parts[3]:
                    node = square_chain_dag(dag, p1, p2, p3, p0)
                    if node is not None:
                        tops.append(node)
    return dag.union(tops)


def ordered_rels(n, sched_name):
    sched = dict(schedules())[sched_name]
    r0a, r1, r2, r3 = ordered_square(random.Random(n), n, sched)
    c1 = {(a, b) for a, bs in r1.items() for b in bs}
    c2 = {(b, g) for b, gs in r2.items() for g in gs}
    c3 = {(g, d) for g, ds in r3.items() for d in ds}
    c0 = {(d, a) for a, ds in r0a.items() for d in ds}
    return c1, c2, c3, c0


def report(label, rels, builder, check_expand):
    c1, c2, c3, c0 = rels
    n = sum(len(r) for r in rels)
    w = max(dilworth_width(r) for r in rels)
    dag = Dag()
    root = builder(dag, c1, c2, c3, c0)
    want = cycle_count([c1, c2, c3, c0])
    got = dag_count(root, {}) if root is not None else 0
    exact = got == want
    if check_expand and root is not None:
        r0a = collections.defaultdict(set)
        for d, a in c0:
            r0a[a].add(d)
        exact = exact and to_cycles(dag_expand(root, {})) == enumerate_cycles(
            r0a, as_map(c1), as_map(c2), as_map(c3))
    size = dag.size()
    return n, w, want, exact, size


def part_chains():
    rng = random.Random(89)
    print('Square from width-1 chains: DAG size against N log2 N.')
    rows = []
    for m in (4096, 16384, 65536):
        rows.append((f'diagonal m={m}', [band(m, 1) for _ in range(4)], m <= 4096))
    for m in (4096, 16384, 65536):
        rows.append((f'one random chain m={m}', [chain_union(rng, m, 1) for _ in range(4)], m <= 4096))
    for name in ('alpha and gamma idle together', 'the two opposite pairs alternate'):
        for n in (8192, 32768, 131072):
            rows.append((f'ordered runs n={n}', ordered_rels(n, name), n <= 8192))
    xs, ys = [], []
    for label, rels, check in rows:
        n, w, cycles, exact, size = report(label, rels, square_chain_dag, check)
        nl = n * math.log2(max(2, n))
        xs.append(nl)
        ys.append(size)
        print(f'  {label:<26} N {n:>7} w {w} cycles {cycles:>9} exact {exact!s:<5} '
              f'DAG size {size:>8} size/(N log2 N) {size / nl:.3f}')
    print(f'  slope of size against N log2 N: {slope(xs, ys):.2f}')


def part_width():
    rng = random.Random(97)
    print('Square from width-w relations: chain combinations, size against N * w.')
    rows = []
    for w in (1, 2, 4):
        rows.append((f'band w={w}', [band(2048, w) for _ in range(4)]))
    for w in (1, 2, 4):
        rows.append((f'chain union w={w}', [chain_union(rng, 2048, w) for _ in range(4)]))
    for label, rels in rows:
        n, w, cycles, exact, size = report(label, rels, square_width_dag, w <= 2)
        print(f'  {label:<18} N {n:>7} w {w} cycles {cycles:>10} exact {exact!s:<5} '
              f'DAG size {size:>9} size/(N*w) {size / (n * w):.3f} '
              f'size/(N*w^3*log2 N) {size / (n * w ** 3 * math.log2(n)):.4f}')


def pentagon_ftree(c1, c2, c3, c4, c5):
    r1, r2, r3, r4 = as_map(c1), as_map(c2), as_map(c3), as_map(c4)
    r2inv = collections.defaultdict(set)
    for x, y in c2:
        r2inv[y].add(x)
    r5inv = collections.defaultdict(set)
    for x, y in c5:
        r5inv[y].add(x)
    size = count = 0
    for a1, left in r1.items():
        right_end = r5inv.get(a1)
        if not right_end:
            continue
        cands = set()
        for a2 in left:
            cands |= r2.get(a2, set())
        for a3 in cands:
            mid = r2inv[a3] & left
            if not mid:
                continue
            rsize = rcount = 0
            for a4 in r3.get(a3, ()):
                ends = r4.get(a4, set()) & right_end
                if ends:
                    rsize += 1 + len(ends)
                    rcount += len(ends)
            if rcount:
                size += 2 + len(mid) + rsize
                count += len(mid) * rcount
    return size, count


def part_pentagon():
    rng = random.Random(101)
    print('Pentagon, factorization tree alpha1 > alpha3 > alpha4, no sharing.')
    fams = collections.defaultdict(lambda: ([], [], []))
    rows = []
    for w in (1, 2, 4, 8):
        rows.append(('band', [band(2048, w) for _ in range(5)]))
    for w in (1, 2, 4, 8):
        rows.append(('chains', [chain_union(rng, 2048, w) for _ in range(5)]))
    for size in (2048, 8192, 32768):
        m = 2 * int(size ** 0.5)
        rows.append(('uniform', [uniform_random(rng, m, size) for _ in range(5)]))
    for family, rels in rows:
        n = sum(len(r) for r in rels)
        w = max(dilworth_width(r) for r in rels)
        size, count = pentagon_ftree(*rels)
        want = cycle_count(rels)
        fams[family][0].append(n * w)
        fams[family][1].append(n * w * w)
        fams[family][2].append(size)
        print(f'  {family:<8} N {n:>7} w {w:>4} cycles {want:>11} count ok {count == want!s:<5} '
              f'size {size:>10} size/(N*w) {size / (n * w):>7.3f} size/(N*w^2) {size / (n * w * w):>7.4f}')
    for family, (x1, x2, ys) in fams.items():
        print(f'  {family:<8} slope against N*w {slope(x1, ys):.2f}, against N*w^2 {slope(x2, ys):.2f}')


if __name__ == '__main__':
    part = sys.argv[1] if len(sys.argv) > 1 else 'chains'
    {'chains': part_chains, 'width': part_width, 'pentagon': part_pentagon}[part]()
