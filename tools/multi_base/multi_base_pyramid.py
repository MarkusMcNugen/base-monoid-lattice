"""Checks for a k-track Pyramid, routing over kept pieces, and the cost of
joint readings over acyclic and cyclic sharing patterns.

A. k-track Pyramid. Tracks share a clock. A joint reading over all tracks
   is kept on a spine Pyramid over the fully aligned cuts; the partial
   intervals at each end of a span come from per-track presence Pyramids.
   Every answer is compared with direct evaluation and with a random tiling
   of the same span, and its join count against the intervals it covers.
B. Routing over kept pieces. The spine part of each query is planned as a
   shortest path over dyadic pieces and previously answered spans.
C. Joint-reading cost. Counting joint solutions from per-track relations
   over a path (acyclic) and a triangle (cyclic) of shared channels: first
   abstract worst-case families, then relations taken from one ordered
   input, where every per-track relation between two channels is monotone.
   Work is counted in elementary steps, not wall time.
"""
import collections
import itertools
import math
import random

TICK = 'T'
ALPHAS = ('xy', 'pq', 'uv')


# The joint co-occurrence reading over every track, with open edges.
def cross(sets):
    return frozenset(itertools.product(*sets))


def edges_of(pieces):
    segs = [p.split(TICK) for p in pieces]
    if len(segs[0]) == 1:
        return ('open', tuple(frozenset(s[0]) for s in segs))
    closed = frozenset(t for interval in zip(*(s[1:-1] for s in segs))
                       for t in itertools.product(*interval))
    return ('ticked', tuple(frozenset(s[0]) for s in segs), closed,
            tuple(frozenset(s[-1]) for s in segs))


def edges_join(left, right):
    if left[0] == 'open' and right[0] == 'open':
        return ('open', tuple(a | b for a, b in zip(left[1], right[1])))
    if left[0] == 'open':
        _, lead, closed, trail = right
        return ('ticked', tuple(a | b for a, b in zip(left[1], lead)),
                closed, trail)
    if right[0] == 'open':
        _, lead, closed, trail = left
        return ('ticked', lead, closed,
                tuple(a | b for a, b in zip(trail, right[1])))
    _, lead_l, closed_l, trail_l = left
    _, lead_r, closed_r, trail_r = right
    middle = cross([a | b for a, b in zip(trail_l, lead_r)])
    return ('ticked', lead_l, closed_l | closed_r | middle, trail_r)


def edges_identity(k):
    return ('open', tuple(frozenset() for _ in range(k)))


class SegTree:
    """Kept values for every power-of-two run; query joins in order."""

    def __init__(self, leaves, combine, identity):
        size = 1
        while size < max(1, len(leaves)):
            size *= 2
        self.size, self.combine, self.identity = size, combine, identity
        self.tree = [identity] * (2 * size)
        for i, v in enumerate(leaves):
            self.tree[size + i] = v
        for i in range(size - 1, 0, -1):
            self.tree[i] = combine(self.tree[2 * i], self.tree[2 * i + 1])

    def query(self, lo, hi):
        left, right, joins = self.identity, self.identity, 0
        lo += self.size
        hi += self.size
        while lo < hi:
            if lo & 1:
                left = self.combine(left, self.tree[lo])
                lo += 1
                joins += 1
            if hi & 1:
                hi -= 1
                right = self.combine(self.tree[hi], right)
                joins += 1
            lo >>= 1
            hi >>= 1
        return self.combine(left, right), joins + 1

    def node(self, start, length):
        return self.tree[(self.size + start) // length]


class Tracks:
    def __init__(self, rng, n, alphas):
        self.k, self.n = len(alphas), n
        self.iv = [[''.join(rng.choice(a) for _ in range(rng.randint(0, 2)))
                    for _ in range(n)] for a in alphas]
        self.words = [TICK.join(row) for row in self.iv]
        self.letters = [''.join(row) for row in self.iv]
        self.pos, self.lpos = [], []
        for row in self.iv:
            p, q, acc_p, acc_q = [], [], 0, 0
            for s in row:
                p.append(acc_p)
                q.append(acc_q)
                acc_p += len(s) + 1
                acc_q += len(s)
            self.pos.append(p)
            self.lpos.append(q)

    def random_cut(self, rng, c):
        return (c, tuple(rng.randint(0, len(self.iv[t][c])) for t in range(self.k)))

    def direct(self, cut1, cut2):
        (c1, o1), (c2, o2) = cut1, cut2
        return edges_of(tuple(
            self.words[t][self.pos[t][c1] + o1[t]:self.pos[t][c2] + o2[t]]
            for t in range(self.k)))


def build_pyramid(tr):
    presence = [SegTree([frozenset(ch) for ch in tr.letters[t]],
                        lambda a, b: a | b, frozenset()) for t in range(tr.k)]
    leaves = [edges_of(tuple(tr.iv[t][c] + (TICK if c < tr.n - 1 else '')
                             for t in range(tr.k))) for c in range(tr.n)]
    spine = SegTree(leaves, edges_join, edges_identity(tr.k))
    return presence, spine


def pyramid_query(tr, presence, spine, cut1, cut2, plan_body=None):
    (c1, o1), (c2, o2) = cut1, cut2
    joins = 0

    def pres(t, c, a, b):
        nonlocal joins
        if a >= b:
            return frozenset()
        base = tr.lpos[t][c]
        v, j = presence[t].query(base + a, base + b)
        joins += j
        return v

    k = tr.k
    if c1 == c2:
        return ('open', tuple(pres(t, c1, o1[t], o2[t]) for t in range(k))), joins
    head = ('ticked',
            tuple(pres(t, c1, o1[t], len(tr.iv[t][c1])) for t in range(k)),
            frozenset(), tuple(frozenset() for _ in range(k)))
    tail = ('open', tuple(pres(t, c2, 0, o2[t]) for t in range(k)))
    v = head
    if c2 > c1 + 1:
        if plan_body is None:
            body, j = spine.query(c1 + 1, c2)
        else:
            body, j = plan_body(c1 + 1, c2)
        joins += j + 1
        v = edges_join(v, body)
    joins += 1
    return edges_join(v, tail), joins


def random_span(tr, rng):
    c1 = rng.randrange(tr.n)
    c2 = rng.randrange(c1, tr.n)
    a, b = tr.random_cut(rng, c1), tr.random_cut(rng, c2)
    if c1 == c2:
        lo = tuple(min(x, y) for x, y in zip(a[1], b[1]))
        hi = tuple(max(x, y) for x, y in zip(a[1], b[1]))
        a, b = (c1, lo), (c2, hi)
    return a, b


def random_tiling_value(tr, rng, cut1, cut2):
    (c1, _), (c2, _) = cut1, cut2
    inner = list(range(c1 + 1, c2))
    mids = sorted(rng.sample(inner, min(len(inner), rng.randint(0, 6))))
    chain = [cut1] + [tr.random_cut(rng, c) for c in mids] + [cut2]
    v = edges_identity(tr.k)
    for x, y in zip(chain, chain[1:]):
        v = edges_join(v, tr.direct(x, y))
    return v


def part_a(rng):
    rows = []
    for n in (256, 1024, 4096, 16384):
        tr = Tracks(rng, n, ALPHAS)
        presence, spine = build_pyramid(tr)
        bad_direct = bad_tiling = 0
        joins, covered = [], []
        for _ in range(200):
            cut1, cut2 = random_span(tr, rng)
            got, j = pyramid_query(tr, presence, spine, cut1, cut2)
            want = tr.direct(cut1, cut2)
            bad_direct += got != want
            bad_tiling += random_tiling_value(tr, rng, cut1, cut2) != want
            joins.append(j)
            covered.append(cut2[0] - cut1[0] + 1)
        rows.append((n, bad_direct, bad_tiling,
                     sum(joins) / len(joins), max(joins),
                     sum(covered) / len(covered)))
    return rows


# B. Spine routing as a shortest path over dyadic pieces and kept spans.
def plan_route(spine, lo, hi, cache_from):
    prev = {lo: None}
    frontier = [lo]
    while frontier and hi not in prev:
        nxt = []
        for p in frontier:
            arcs = []
            length = 1
            while p % length == 0 and p + length <= hi and length <= spine.size:
                arcs.append((p + length, 'dyadic'))
                length *= 2
            for r in cache_from.get(p, ()):
                if r <= hi:
                    arcs.append((r, 'kept'))
            for r, kind in arcs:
                if r not in prev:
                    prev[r] = (p, kind)
                    nxt.append(r)
        frontier = nxt
    route, p = [], hi
    while prev[p] is not None:
        q, kind = prev[p]
        route.append((q, p, kind))
        p = q
    return route[::-1]


def part_b(rng):
    n = 4096
    tr = Tracks(rng, n, ALPHAS)
    _presence, spine = build_pyramid(tr)
    kept, cache_from = {}, collections.defaultdict(list)
    hot = [tuple(sorted(rng.sample(range(n + 1), 2))) for _ in range(12)]
    canonical, routed, wrong = [], [], 0
    for _ in range(600):
        lo, hi = rng.choice(hot)
        lo = max(0, lo + rng.randint(-3, 3))
        hi = min(n, max(lo + 1, hi + rng.randint(-3, 3)))
        want, j = spine.query(lo, hi)
        canonical.append(j)
        route = plan_route(spine, lo, hi, cache_from)
        v = edges_identity(tr.k)
        for a, b, kind in route:
            piece = kept[(a, b)] if kind == 'kept' else spine.node(a, b - a)
            v = edges_join(v, piece)
        wrong += v != want
        routed.append(len(route))
        if (lo, hi) not in kept:
            kept[(lo, hi)] = want
            cache_from[lo].append(hi)
    first, last = routed[:100], routed[-100:]
    return (sum(canonical) / len(canonical), sum(first) / len(first),
            sum(last) / len(last), wrong, len(kept))


# C. Joint-reading cost over acyclic and cyclic sharing.
def as_map(tuples):
    d = collections.defaultdict(set)
    for x, y in tuples:
        d[x].add(y)
    return d


def triangle_generic(r0, r1, r2):
    work = count = 0
    for a, bs in r1.items():
        cs0 = r0.get(a)
        if not cs0:
            continue
        for b in bs:
            cs2 = r2.get(b)
            if not cs2:
                continue
            small, big = (cs0, cs2) if len(cs0) <= len(cs2) else (cs2, cs0)
            work += len(small)
            count += sum(1 for c in small if c in big)
    return count, work


def triangle_binary(r0, r1, r2_pairs):
    work = count = 0
    for a, bs in r1.items():
        cs0 = r0.get(a, ())
        for b in bs:
            for c in cs0:
                work += 1
                count += (b, c) in r2_pairs
    return count, work


def path_count(r0, r1, r2):
    deg0 = {a: len(cs) for a, cs in r0.items()}
    deg2 = {b: len(cs) for b, cs in r2.items()}
    work = len(r0) + len(r2)
    count = 0
    for a, bs in r1.items():
        for b in bs:
            work += 1
            count += deg0.get(a, 0) * deg2.get(b, 0)
    return count, work


def family_star(size):
    m = size // 2
    return {(0, i) for i in range(m)} | {(i, 0) for i in range(m)}


def family_grid(size):
    s = math.isqrt(size)
    return {(i, j) for i in range(s) for j in range(s)}


def slope(xs, ys):
    lx = [math.log(x) for x in xs]
    ly = [math.log(max(1, y)) for y in ys]
    mx, my = sum(lx) / len(lx), sum(ly) / len(ly)
    return sum((a - mx) * (b - my) for a, b in zip(lx, ly)) / \
        sum((a - mx) ** 2 for a in lx)


def part_c1():
    out = []
    for name, fam, sizes, with_binary in (
            ('star', family_star, (256, 1024, 4096), True),
            ('grid', family_grid, (1024, 4096, 16384), True)):
        works = {'path, join tree': [], 'triangle, generic join': [],
                 'triangle, binary plan': []}
        for size in sizes:
            t = fam(size)
            m = as_map(t)
            works['path, join tree'].append(path_count(m, m, m)[1])
            works['triangle, generic join'].append(triangle_generic(m, m, m)[1])
            if with_binary:
                works['triangle, binary plan'].append(
                    triangle_binary(m, m, t)[1])
        rel = [len(fam(s)) for s in sizes]
        for label, w in works.items():
            if w:
                out.append((name, label, rel, w, slope(rel, w)))
    return out


def ordered_triangle(rng, n, schedule):
    a = b = c = 0
    r0, r1, r2 = (collections.defaultdict(set) for _ in range(3))
    events = ('x', 'p', 'u', 'alpha', 'beta', 'gamma')
    for step in range(n):
        wa, wb, wg = schedule(step, n)
        ev = rng.choices(events, weights=(1, 1, 1, wa, wb, wg))[0]
        if ev == 'alpha':
            a += 1
        elif ev == 'beta':
            b += 1
        elif ev == 'gamma':
            c += 1
        elif ev == 'x':
            r0[a].add(c)
        elif ev == 'p':
            r1[a].add(b)
        else:
            r2[b].add(c)
    return r0, r1, r2


def part_c2(rng):
    def uniform(step, n):
        return (1, 1, 1)

    def rotating_idle(step, n):
        phase = (step // 512) % 3
        w = [3, 3, 3]
        w[phase] = 0
        return tuple(w)

    out = []
    for name, sched in (('uniform ticks', uniform),
                        ('one channel idle in turn', rotating_idle)):
        ns, works, sizes = [], [], []
        for n in (8192, 32768, 131072):
            r0, r1, r2 = ordered_triangle(rng, n, sched)
            _count, work = triangle_generic(r0, r1, r2)
            ns.append(n)
            works.append(work)
            sizes.append(sum(len(v) for r in (r0, r1, r2) for v in r.values()))
        out.append((name, ns, sizes, works, slope(ns, works)))
    return out


def square_generic(r0a, r1, r2, r3):
    """Four channels in a cycle: r0a alpha->delta, r1 alpha->beta,
    r2 beta->gamma, r3 gamma->delta. Variables bound in that order."""
    work = count = 0
    for a, bs in r1.items():
        ds0 = r0a.get(a)
        if not ds0:
            continue
        for b in bs:
            for g in r2.get(b, ()):
                work += 1
                ds3 = r3.get(g)
                if not ds3:
                    continue
                small, big = (ds0, ds3) if len(ds0) <= len(ds3) else (ds3, ds0)
                work += len(small)
                count += sum(1 for d in small if d in big)
    return count, work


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


def part_c3(rng):
    out = []
    ns, works = [], []
    for size in (256, 1024, 2304):
        m = as_map(family_grid(size))
        ns.append(len(family_grid(size)))
        works.append(square_generic(m, m, m, m)[1])
    out.append(('orderless grid', ns, works, slope(ns, works)))

    def uniform(step, n):
        return (1, 1, 1, 1)

    def rotating_idle(step, n):
        phase = (step // 512) % 4
        w = [3, 3, 3, 3]
        w[phase] = 0
        return tuple(w)

    for name, sched in (('ordered, uniform ticks', uniform),
                        ('ordered, one channel idle in turn', rotating_idle)):
        ns, works = [], []
        for n in (8192, 32768, 131072):
            r0a, r1, r2, r3 = ordered_square(rng, n, sched)
            ns.append(n)
            works.append(square_generic(r0a, r1, r2, r3)[1])
        out.append((name, ns, works, slope(ns, works)))
    return out


def square_closing(r0a, r1, r2, r3):
    """The same cycle bound alpha, delta, beta, gamma, so the last
    variable meets two relations: gamma in r2[beta] and in r3^-1[delta]."""
    r3inv = collections.defaultdict(set)
    for g, ds in r3.items():
        for d in ds:
            r3inv[d].add(g)
    work = count = 0
    for a, ds in r0a.items():
        bs = r1.get(a)
        if not bs:
            continue
        for d in ds:
            gs3 = r3inv.get(d)
            work += 1
            if not gs3:
                continue
            for b in bs:
                gs2 = r2.get(b)
                work += 1
                if not gs2:
                    continue
                small, big = (gs2, gs3) if len(gs2) <= len(gs3) else (gs3, gs2)
                work += len(small)
                count += sum(1 for g in small if g in big)
    return count, work


def square_adaptive(r0a, r1, r2, r3):
    """Bind alpha and beta, then expand from whichever side is smaller:
    gamma through r2[beta], checked against delta in r0a[alpha] via r3; or
    delta through r0a[alpha] and gamma through r3^-1[delta], checked in r2.
    The side is chosen per pair from the sizes, the way a router chooses a
    route from measured cost."""
    r3inv = collections.defaultdict(set)
    for g, ds in r3.items():
        for d in ds:
            r3inv[d].add(g)
    via_delta = {a: sum(len(r3inv.get(d, ())) for d in ds) for a, ds in r0a.items()}
    via_gamma = {b: sum(len(r3.get(g, ())) for g in gs) for b, gs in r2.items()}
    seen = set()
    work = 0
    for a, bs in r1.items():
        ds0 = r0a.get(a)
        if not ds0:
            continue
        for b in bs:
            gs2 = r2.get(b, ())
            work += 1
            if via_gamma.get(b, 0) <= via_delta[a]:
                for g in gs2:
                    for d in r3.get(g, ()):
                        work += 1
                        if d in ds0:
                            seen.add((a, b, g, d))
            else:
                for d in ds0:
                    for g in r3inv.get(d, ()):
                        work += 1
                        if g in gs2:
                            seen.add((a, b, g, d))
    return len(seen), work


def part_scaled(rng):
    """Idle phases that grow with the input: one channel at a time is idle
    for an eighth of the whole run."""
    def scaled3(step, n):
        w = [3, 3, 3]
        w[(step // max(1, n // 8)) % 3] = 0
        return tuple(w)

    def scaled4(step, n):
        w = [3, 3, 3, 3]
        w[(step // max(1, n // 8)) % 4] = 0
        return tuple(w)

    out = []
    ns, works = [], []
    for n in (8192, 32768, 131072):
        r0, r1, r2 = ordered_triangle(rng, n, scaled3)
        ns.append(n)
        works.append(triangle_generic(r0, r1, r2)[1])
    out.append(('triangle, generic join', ns, works, slope(ns, works)))
    ns, works, closing, agree = [], [], [], True
    for n in (8192, 32768, 131072):
        r0a, r1, r2, r3 = ordered_square(rng, n, scaled4)
        ns.append(n)
        c1, w1 = square_generic(r0a, r1, r2, r3)
        c2, w2 = square_closing(r0a, r1, r2, r3)
        works.append(w1)
        closing.append(w2)
        agree = agree and c1 == c2
    out.append(('square, generic join in channel order', ns, works,
                slope(ns, works)))
    out.append(('square, closing order (same counts: %s)' % agree, ns,
                closing, slope(ns, closing)))
    def opposite_pair(step, n):
        w = [3, 3, 3, 3]
        if (step // max(1, n // 8)) % 2 == 0:
            w[0] = w[2] = 0
        return tuple(w)

    for sname, sched in (('one channel idle for n/8 in turn', scaled4),
                         ('alpha and gamma idle together for n/8', opposite_pair)):
        ns, works, outs, agree = [], [], [], True
        for n in (8192, 32768, 131072):
            r0a, r1, r2, r3 = ordered_square(rng, n, sched)
            count, work = square_adaptive(r0a, r1, r2, r3)
            agree = agree and count == square_generic(r0a, r1, r2, r3)[0]
            ns.append(n)
            works.append(work)
            outs.append(count)
        out.append(('square, adaptive side (%s): %s; agree %s'
                    % (sname, 'cycles ' + str(outs), agree), ns, works,
                    slope(ns, works)))
    return out


def main():
    import sys
    if sys.argv[1:] == ['scaled']:
        print('Ordered input, one channel idle for n/8 steps in turn:')
        for name, ns, works, s in part_scaled(random.Random(37)):
            print(f'  {name:<40} events {ns} work {works} exponent {s:.2f}')
        return
    if sys.argv[1:] == ['c3']:
        print('C3. Square of four channels, generic join in channel order:')
        for name, ns, works, s in part_c3(random.Random(31)):
            print(f'  {name:<34} sizes {ns} work {works} exponent {s:.2f}')
        return
    rng = random.Random(29)
    print('A. k-track Pyramid, 3 tracks with a clock, 200 random spans per size:')
    print(f'  {"intervals":>9} {"wrong":>6} {"tiling":>7} {"mean joins":>11} '
          f'{"max joins":>10} {"mean intervals covered":>23}')
    for n, bd, bt, mj, xj, cov in part_a(rng):
        print(f'  {n:>9} {bd:>6} {bt:>7} {mj:>11.1f} {xj:>10} {cov:>23.1f}')

    canon, first, last, wrong, kept = part_b(rng)
    print('\nB. Spine routing over dyadic pieces and kept spans, 600 queries '
          'near 12 hot ranges:')
    print(f'  canonical Pyramid query: {canon:.1f} joins on average')
    print(f'  shortest route, first 100 queries: {first:.1f} pieces; '
          f'last 100: {last:.1f} pieces; wrong values: {wrong}; '
          f'spans kept: {kept}')

    print('\nC1. Counting joint solutions, worst-case families (work in steps):')
    for name, label, rel, w, s in part_c1():
        print(f'  {name:<5} {label:<24} relation sizes {rel} work {w} '
              f'exponent {s:.2f}')

    print('\nC2. Triangle of channels inside one ordered input:')
    for name, ns, sizes, works, s in part_c2(rng):
        print(f'  {name:<26} events {ns} relation tuples {sizes} '
              f'work {works} exponent {s:.2f}')


if __name__ == '__main__':
    main()
