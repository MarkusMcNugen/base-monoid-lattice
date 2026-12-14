"""Width laws for cycles longer than the triangle, and the width router.

  output  Distinct k-cycles over relations R_1..R_k (R_i from domain i to
          domain i+1, R_k closing back), counted as closed walks through
          sparse path products, for k = 3, 4, 5 on bands, unions of random
          monotone chains, and uniform random relations, against N * w^(k-2).
          Plus the time-ordered square whose relations all have width 1.
  factor  The square's factorized size from the direct builder (blocks by
          the opposite pair, chosen per range) against N * w.
  router  Triangle: the narrowest relation as the outer one against the
          other two choices, and orders recovered by iterated barycenters
          after the domain labels are scrambled.
Imports the other scripts in this folder as modules.
"""
import collections
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multi_base_frontier import (  # noqa: E402
    as_map, band, chain_union, dilworth_width, slope, uniform_random)
from multi_base_factorized import (  # noqa: E402
    build_direct, ordered_square, schedules)


def cycle_count(rels):
    """Closed walks through rels[0], ..., rels[-1]; rels[i] maps i to i+1."""
    maps = [as_map(r) for r in rels]
    total = 0
    for start, firsts in maps[0].items():
        frontier = collections.Counter({b: 1 for b in firsts})
        for m in maps[1:-1]:
            nxt = collections.Counter()
            for x, cnt in frontier.items():
                for y in m.get(x, ()):
                    nxt[y] += cnt
            frontier = nxt
        last = maps[-1]
        total += sum(cnt for x, cnt in frontier.items() if start in last.get(x, ()))
    return total


def family_rows(rng, k):
    rows = []
    for w in (1, 2, 4, 8, 16):
        rows.append(('band', [band(4096, w) for _ in range(k)]))
    for w in (1, 2, 4, 8, 16):
        rows.append(('chains', [chain_union(rng, 4096, w) for _ in range(k)]))
    for size in (2048, 8192, 32768):
        m = 2 * int(size ** 0.5)
        rows.append(('uniform', [uniform_random(rng, m, size) for _ in range(k)]))
    return rows


def part_output():
    rng = random.Random(73)
    print('Flat k-cycle output against N * w^(k-2).')
    for k in (3, 4, 5):
        fits = collections.defaultdict(lambda: ([], []))
        print(f'  k = {k}')
        for family, rels in family_rows(rng, k):
            n = sum(len(r) for r in rels)
            w = max(dilworth_width(r) for r in rels)
            out = cycle_count(rels)
            x = n * w ** (k - 2)
            fits[family][0].append(x)
            fits[family][1].append(max(1, out))
            print(f'    {family:<8} N {n:>8} w {w:>4} cycles {out:>11} '
                  f'cycles/(N*w^(k-2)) {out / x:>8.3f}')
        for family, (xs, ys) in fits.items():
            print(f'    slope of cycles against N*w^(k-2), {family}: {slope(xs, ys):.2f}')

    print('  Time-ordered square, alpha and gamma idle together:')
    for n in (8192, 32768, 131072):
        sched = dict(schedules())['alpha and gamma idle together']
        r0a, r1, r2, r3 = ordered_square(random.Random(n), n, sched)
        rels = [{(a, b) for a, bs in r.items() for b in bs} for r in (r1, r2, r3)]
        r0 = {(d, a) for a, ds in r0a.items() for d in ds}
        rels.append(r0)
        n_tot = sum(len(r) for r in rels)
        w = max(dilworth_width(r) for r in rels)
        print(f'    events {n:>6} N {n_tot:>6} w {w} cycles {cycle_count(rels)}')


def part_factor():
    rng = random.Random(79)
    print('Square factorized size (direct builder) against N * w.')
    rows = []
    for w in (1, 2, 4, 8, 16, 32):
        r = band(4096, w)
        m = as_map(r)
        rows.append(('band', r, r, r, r))
    for w in (1, 2, 4, 8, 16, 32):
        rows.append(('chains',) + tuple(chain_union(rng, 4096, w) for _ in range(4)))
    for size in (2048, 8192, 32768):
        mdom = 2 * int(size ** 0.5)
        rows.append(('uniform',) + tuple(uniform_random(rng, mdom, size) for _ in range(4)))
    sched = dict(schedules())['alpha and gamma idle together']
    for n in (8192, 32768, 131072):
        r0a, r1, r2, r3 = ordered_square(random.Random(n), n, sched)
        rels = [{(a, b) for a, bs in r.items() for b in bs} for r in (r0a, r1, r2, r3)]
        rows.append(('ordered runs',) + tuple(rels))
    fits = collections.defaultdict(lambda: ([], []))
    for family, q0, q1, q2, q3 in rows:
        blocks, work = build_direct(as_map(q0), as_map(q1), as_map(q2), as_map(q3))
        size = sum(2 + len(x) + len(y) for _k, _key, x, y in blocks)
        count = sum(len(x) * len(y) for _k, _key, x, y in blocks)
        n = sum(len(r) for r in (q0, q1, q2, q3))
        w = max(dilworth_width(r) for r in (q0, q1, q2, q3))
        fits[family][0].append(n * w)
        fits[family][1].append(size)
        print(f'  {family:<13} N {n:>8} w {w:>4} cycles {count:>11} '
              f'blocks size {size:>9} size/(N*w) {size / (n * w):>7.3f} '
              f'build work {work:>9}')
    xs = [x for f in fits.values() for x in f[0]]
    ys = [y for f in fits.values() for y in f[1]]
    for family, (fx, fy) in fits.items():
        if len(fx) > 1:
            print(f'  slope of size against N*w, {family}: {slope(fx, fy):.2f}')
    print(f'  slope over all rows: {slope(xs, ys):.2f}')


def triangle_outer(r_outer, r_left, r_right):
    """Iterate (x, y) in r_outer; intersect r_left[x] with r_right[y]."""
    work = count = 0
    for x, ys in r_outer.items():
        left = r_left.get(x)
        if not left:
            continue
        for y in ys:
            right = r_right.get(y)
            if not right:
                continue
            small, big = (left, right) if len(left) <= len(right) else (right, left)
            work += len(small)
            count += sum(1 for v in small if v in big)
    return count, work


def inv(rel):
    return {(b, a) for a, b in rel}


def triangle_three_ways(r0, r1, r2):
    """r0 on (a, c), r1 on (a, b), r2 on (b, c). Returns work with each as outer."""
    out = {}
    out['R1'] = triangle_outer(as_map(r1), as_map(r0), as_map(r2))
    out['R2'] = triangle_outer(as_map(r2), as_map(inv(r1)), as_map(inv(r0)))
    out['R0'] = triangle_outer(as_map(r0), as_map(r1), as_map(inv(r2)))
    return out


def degree_estimates(r0, r1, r2):
    """Each plan's work from degrees alone: the sum over outer tuples of the
    smaller of the two degrees it intersects."""
    def deg(rel, side):
        d = collections.Counter()
        for t in rel:
            d[t[side]] += 1
        return d
    d0a, d0c = deg(r0, 0), deg(r0, 1)
    d1a, d1b = deg(r1, 0), deg(r1, 1)
    d2b, d2c = deg(r2, 0), deg(r2, 1)
    return {
        'R1': sum(min(d0a[a], d2b[b]) for a, b in r1 if d0a[a] and d2b[b]),
        'R2': sum(min(d1b[b], d0c[c]) for b, c in r2 if d1b[b] and d0c[c]),
        'R0': sum(min(d1a[a], d2c[c]) for a, c in r0 if d1a[a] and d2c[c]),
    }


def relabel(rel, pa, pb):
    return {(pa[a], pb[b]) for a, b in rel}


def barycenter_orders(rels, domains, rounds=8, seed=0):
    """rels: list of (rel, dom_x, dom_y). Returns a position map per domain."""
    rng = random.Random(seed)
    pos = {}
    for d, values in domains.items():
        order = list(values)
        rng.shuffle(order)
        pos[d] = {v: i for i, v in enumerate(order)}
    for _ in range(rounds):
        for d, values in domains.items():
            sums = collections.defaultdict(float)
            cnts = collections.defaultdict(int)
            for rel, dx, dy in rels:
                if dx == d:
                    for x, y in rel:
                        sums[x] += pos[dy][y]
                        cnts[x] += 1
                if dy == d:
                    for x, y in rel:
                        sums[y] += pos[dx][x]
                        cnts[y] += 1
            order = sorted(values, key=lambda v: (sums[v] / cnts[v]) if cnts[v] else pos[d][v])
            pos[d] = {v: i for i, v in enumerate(order)}
    return pos


def part_router():
    rng = random.Random(83)
    print('Triangle router A: the narrowest relation as the outer one.')
    m = 4096
    for wn in (1, 4, 16):
        r1 = band(m, wn)
        r0 = uniform_random(rng, m, len(r1))
        r2 = uniform_random(rng, m, len(r1))
        widths = {'R0': dilworth_width(r0), 'R1': dilworth_width(r1), 'R2': dilworth_width(r2)}
        works = triangle_three_ways(r0, r1, r2)
        est = degree_estimates(r0, r1, r2)
        pick = min(est, key=est.get)
        counts = {c for c, _w in works.values()}
        exact = all(est[k] == works[k][1] for k in est)
        print(f'  R1 band w={wn:<3} widths {widths} work {dict((k, v[1]) for k, v in works.items())} '
              f'degree estimate exact {exact}; router picks {pick}; counts agree {len(counts) == 1}')

    print('Triangle router B: orders recovered by barycenters after scrambling.')
    for family in ('band', 'chains'):
        for w in (2, 8):
            if family == 'band':
                base = [band(m, w) for _ in range(3)]
            else:
                base = [chain_union(rng, m, w) for _ in range(3)]
            r0, r1, r2 = base
            perms = {}
            for d in 'abc':
                order = list(range(m))
                rng.shuffle(order)
                perms[d] = {v: order[v] for v in range(m)}
            s0 = relabel(r0, perms['a'], perms['c'])
            s1 = relabel(r1, perms['a'], perms['b'])
            s2 = relabel(r2, perms['b'], perms['c'])
            domains = {d: set(range(m)) for d in 'abc'}
            pos = barycenter_orders([(s0, 'a', 'c'), (s1, 'a', 'b'), (s2, 'b', 'c')], domains)
            t0 = relabel(s0, pos['a'], pos['c'])
            t1 = relabel(s1, pos['a'], pos['b'])
            t2 = relabel(s2, pos['b'], pos['c'])
            def best(q0, q1, q2):
                ws = [dilworth_width(q) for q in (q0, q1, q2)]
                works = triangle_three_ways(q0, q1, q2)
                return max(ws), min(v[1] for v in works.values()), works['R1'][0]
            w_orig, work_orig, c_orig = best(r0, r1, r2)
            w_scr, work_scr, c_scr = best(s0, s1, s2)
            w_bar, work_bar, c_bar = best(t0, t1, t2)
            print(f'  {family:<7} w={w:<3} width original {w_orig:>4} scrambled {w_scr:>4} '
                  f'barycenter {w_bar:>4}; best work {work_orig} / {work_scr} / {work_bar}; '
                  f'counts agree {c_orig == c_scr == c_bar}')


if __name__ == '__main__':
    part = sys.argv[1] if len(sys.argv) > 1 else 'output'
    {'output': part_output, 'factor': part_factor, 'router': part_router}[part]()
