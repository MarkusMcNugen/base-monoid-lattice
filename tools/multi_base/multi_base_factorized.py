"""Factorized joint values for the four-channel cycle inside one ordered
input, against the flat set of cycles.

A cycle is (alpha, beta, gamma, delta) with (alpha, beta) in R1,
(beta, gamma) in R2, (gamma, delta) in R3 and (delta, alpha) in R0, each
relation taken from one track of an ordered input. With alpha and gamma
fixed, beta and delta are independent, so the cycles on that pair are a
product B x D; with beta and delta fixed, alpha and gamma are, A x G.

A factorized value is a disjoint union of such blocks. Its size counts
the values it stores: two for the fixed pair plus the members of both
sides. The flat value stores four values per cycle. The grouping can be
chosen per region of alpha: a dyadic program over the sorted alpha values
takes, for each range, the cheaper of the two groupings or the best split
into halves. Counts are read off the blocks as sums of products and
checked against the flat set.
"""
import collections
import math
import random


def ordered_square(rng, n, schedule):
    ch = [0, 0, 0, 0]
    rels = [collections.defaultdict(set) for _ in range(4)]
    letter_keys = {'x': (0, 3, 0), 'p': (0, 1, 1), 'u': (1, 2, 2), 'm': (2, 3, 3)}
    events = ('x', 'p', 'u', 'm', 0, 1, 2, 3)
    for step in range(n):
        w = schedule(step, n)
        ev = rng.choices(events, weights=(1, 1, 1, 1) + tuple(w))[0]
        if isinstance(ev, int):
            ch[ev] += 1
        else:
            key, val, rel = letter_keys[ev]
            rels[rel][ch[key]].add(ch[val])
    return rels


def enumerate_cycles(r0a, r1, r2, r3):
    r3inv = collections.defaultdict(set)
    for g, ds in r3.items():
        for d in ds:
            r3inv[d].add(g)
    via_delta = {a: sum(len(r3inv.get(d, ())) for d in ds) for a, ds in r0a.items()}
    via_gamma = {b: sum(len(r3.get(g, ())) for g in gs) for b, gs in r2.items()}
    cycles = set()
    for a, bs in r1.items():
        ds0 = r0a.get(a)
        if not ds0:
            continue
        for b in bs:
            gs2 = r2.get(b, ())
            if via_gamma.get(b, 0) <= via_delta[a]:
                for g in gs2:
                    for d in r3.get(g, ()):
                        if d in ds0:
                            cycles.add((a, b, g, d))
            else:
                for d in ds0:
                    for g in r3inv.get(d, ()):
                        if g in gs2:
                            cycles.add((a, b, g, d))
    return cycles


def groupings(cycles):
    ag = collections.defaultdict(lambda: (set(), set()))
    bd = collections.defaultdict(lambda: (set(), set()))
    for a, b, g, d in cycles:
        ag[(a, g)][0].add(b)
        ag[(a, g)][1].add(d)
        bd[(b, d)][0].add(a)
        bd[(b, d)][1].add(g)
    return ag, bd


def block_size(groups):
    return sum(2 + len(x) + len(y) for x, y in groups.values())


def block_count(groups):
    return sum(len(x) * len(y) for x, y in groups.values())


def adaptive_size(ag, bd):
    """Dyadic program over the sorted alpha values: each range takes the
    cheaper grouping for all of it, or the best split into halves."""
    alphas = sorted({a for a, _ in ag} | {a for grp in bd.values() for a in grp[0]})
    index = {a: i for i, a in enumerate(alphas)}
    ag_cost = [0] * len(alphas)
    for (a, _g), (bs, ds) in ag.items():
        ag_cost[index[a]] += 2 + len(bs) + len(ds)
    prefix = [0]
    for c in ag_cost:
        prefix.append(prefix[-1] + c)
    incid = [[] for _ in alphas]
    g_size = {}
    for key, (as_, gs) in bd.items():
        g_size[key] = len(gs)
        for a in as_:
            incid[index[a]].append(key)

    def bd_cost(lo, hi):
        touched = collections.Counter()
        for i in range(lo, hi):
            for key in incid[i]:
                touched[key] += 1
        return sum(2 + g_size[key] + cnt for key, cnt in touched.items())

    def best(lo, hi):
        whole = min(prefix[hi] - prefix[lo], bd_cost(lo, hi))
        if hi - lo <= 1:
            return whole
        mid = (lo + hi) // 2
        return min(whole, best(lo, mid) + best(mid, hi))

    return best(0, len(alphas)) if alphas else 0


def build_direct(r0a, r1, r2, r3):
    """Form the blocks from the relations without listing cycles.

    Returns (blocks, work). Each block is (kind, key, side_a, side_b): kind
    'ag' has key (alpha, gamma) and sides B, D; kind 'bd' has key
    (beta, delta) and sides A (restricted to its range), G. Work counts
    every set member touched, the estimates included."""
    r1inv, r2inv, r3inv = _invert(r1), _invert(r2), _invert(r3)
    work = 0
    alphas = sorted(a for a in r1 if a in r0a)
    len2 = {b: len(gs) for b, gs in r2.items()}
    len3i = {d: len(gs) for d, gs in r3inv.items()}
    cost_b, cost_d = [], []
    for a in alphas:
        cost_b.append(sum(len2.get(b, 0) for b in r1[a]))
        cost_d.append(sum(len3i.get(d, 0) for d in r0a[a]))
        work += len(r1[a]) + len(r0a[a])
    ag_est = [1 + min(x, y) for x, y in zip(cost_b, cost_d)]
    pg = [len(r1[a]) * len(r0a[a]) for a in alphas]
    ag_pre, pg_pre = [0], [0]
    for x, y in zip(ag_est, pg):
        ag_pre.append(ag_pre[-1] + x)
        pg_pre.append(pg_pre[-1] + y)

    def bd_estimate(lo, hi):
        nonlocal work
        pairs = set()
        for a in alphas[lo:hi]:
            for b in r1[a]:
                for d in r0a[a]:
                    pairs.add((b, d))
        work += pg_pre[hi] - pg_pre[lo]
        extra = sum(min(len2.get(b, 0), len3i.get(d, 0)) + 2 for b, d in pairs)
        return pg_pre[hi] - pg_pre[lo] + extra

    def plan(lo, hi):
        ag = ag_pre[hi] - ag_pre[lo]
        best = (ag, [('ag', lo, hi)])
        pgs = pg_pre[hi] - pg_pre[lo]
        if pgs < ag:
            be = bd_estimate(lo, hi)
            if be < best[0]:
                best = (be, [('bd', lo, hi)])
        if hi - lo > 1:
            mid = (lo + hi) // 2
            left, right = plan(lo, mid), plan(mid, hi)
            if left[0] + right[0] < best[0]:
                best = (left[0] + right[0], left[1] + right[1])
        return best

    regions = plan(0, len(alphas))[1] if alphas else []
    blocks = []
    for kind, lo, hi in regions:
        if kind == 'ag':
            for i in range(lo, hi):
                a = alphas[i]
                bs, ds = r1[a], r0a[a]
                cands = set()
                if cost_b[i] <= cost_d[i]:
                    for b in bs:
                        cands |= r2.get(b, set())
                        work += len2.get(b, 0)
                else:
                    for d in ds:
                        cands |= r3inv.get(d, set())
                        work += len3i.get(d, 0)
                for g in cands:
                    d_side = _meet(ds, r3.get(g, set()))
                    work += min(len(ds), len(r3.get(g, ())))
                    if not d_side:
                        continue
                    b_side = _meet(bs, r2inv.get(g, set()))
                    work += min(len(bs), len(r2inv.get(g, ())))
                    if b_side:
                        blocks.append(('ag', (a, g), b_side, d_side))
        else:
            a_side = collections.defaultdict(set)
            for i in range(lo, hi):
                a = alphas[i]
                for b in r1[a]:
                    for d in r0a[a]:
                        a_side[(b, d)].add(a)
                        work += 1
            for (b, d), as_ in a_side.items():
                g_side = _meet(r2.get(b, set()), r3inv.get(d, set()))
                work += min(len2.get(b, 0), len3i.get(d, 0))
                if g_side:
                    blocks.append(('bd', (b, d), as_, g_side))
    return blocks, work


def _invert(r):
    out = collections.defaultdict(set)
    for x, ys in r.items():
        for y in ys:
            out[y].add(x)
    return out


def _meet(s, t):
    small, big = (s, t) if len(s) <= len(t) else (t, s)
    return {v for v in small if v in big}


def expand(blocks):
    out = set()
    for kind, key, xs, ys in blocks:
        if kind == 'ag':
            a, g = key
            out |= {(a, b, g, d) for b in xs for d in ys}
        else:
            b, d = key
            out |= {(a, b, g, d) for a in xs for g in ys}
    return out


def slope(xs, ys):
    lx = [math.log(x) for x in xs]
    ly = [math.log(max(1, y)) for y in ys]
    mx, my = sum(lx) / len(lx), sum(ly) / len(ly)
    return sum((a - mx) * (b - my) for a, b in zip(lx, ly)) / \
        sum((a - mx) ** 2 for a in lx)


def schedules():
    def uniform(step, n):
        return (1, 1, 1, 1)

    def one_idle(step, n):
        w = [3, 3, 3, 3]
        w[(step // max(1, n // 8)) % 4] = 0
        return tuple(w)

    def idle_pair(pair):
        def sched(step, n):
            w = [3, 3, 3, 3]
            if (step // max(1, n // 8)) % 2 == 0:
                for i in pair:
                    w[i] = 0
            return tuple(w)
        return sched

    def alternating(step, n):
        w = [3, 3, 3, 3]
        phase = (step // max(1, n // 8)) % 4
        if phase == 0:
            w[0] = w[2] = 0
        elif phase == 2:
            w[1] = w[3] = 0
        return tuple(w)

    return [('uniform ticks', uniform),
            ('one channel idle in turn', one_idle),
            ('alpha and gamma idle together', idle_pair((0, 2))),
            ('beta and delta idle together', idle_pair((1, 3))),
            ('the two opposite pairs alternate', alternating)]


def main_direct():
    rng = random.Random(43)
    sizes = (8192, 32768, 131072)
    print('Direct factorized build: work in touched members, size in stored values.')
    for name, sched in schedules():
        works, reps, flats, ok = [], [], [], True
        for n in sizes:
            r0a, r1, r2, r3 = ordered_square(rng, n, sched)
            blocks, work = build_direct(r0a, r1, r2, r3)
            cycles = enumerate_cycles(r0a, r1, r2, r3)
            count = sum(len(x) * len(y) for _k, _key, x, y in blocks)
            ok = ok and count == len(cycles)
            if n <= 32768:
                ok = ok and expand(blocks) == cycles
            works.append(work)
            reps.append(sum(2 + len(x) + len(y) for _k, _key, x, y in blocks))
            flats.append(4 * len(cycles))
        print(f'\n  {name} (blocks equal the cycles: {ok})')
        print(f'    {"build work":<16} {str(works):<30} exponent {slope(sizes, works):.2f}')
        print(f'    {"block size":<16} {str(reps):<30} exponent {slope(sizes, reps):.2f}')
        print(f'    {"flat size":<16} {str(flats):<30} exponent {slope(sizes, flats):.2f}')


def main():
    import sys
    if sys.argv[1:] == ['direct']:
        main_direct()
        return
    rng = random.Random(41)
    sizes = (8192, 32768, 131072)
    print('Four-channel cycle in one ordered input; sizes in stored values.')
    for name, sched in schedules():
        flat, by_ag, by_bd, adapt, counts_ok = [], [], [], [], True
        for n in sizes:
            r0a, r1, r2, r3 = ordered_square(rng, n, sched)
            cycles = enumerate_cycles(r0a, r1, r2, r3)
            ag, bd = groupings(cycles)
            counts_ok = counts_ok and block_count(ag) == len(cycles) \
                and block_count(bd) == len(cycles)
            flat.append(4 * len(cycles))
            by_ag.append(block_size(ag))
            by_bd.append(block_size(bd))
            adapt.append(adaptive_size(ag, bd))
        print(f'\n  {name} (counts from blocks exact: {counts_ok})')
        for label, vals in (('flat cycles', flat),
                            ('blocks by (alpha, gamma)', by_ag),
                            ('blocks by (beta, delta)', by_bd),
                            ('blocks chosen per alpha range', adapt)):
            print(f'    {label:<30} {str(vals):<32} exponent {slope(sizes, vals):.2f}')


if __name__ == '__main__':
    main()
