"""Two frontier checks for joint readings over synchronized tracks.

  k      Pattern size. The cell flags are a function of the input prefix,
         the same in every run, so a run's state is only the set of placed
         relations: at most 2^k states. For cycles of k relations and for
         the K_k edge pattern, the count is checked against the 4^k sweep
         where that is affordable, and the largest and mean number of live
         states are reported against 2^k.
  width  Hidden order in an orderless collection. With the domains in
         their natural order, each relation's Dilworth width is the least
         number of monotone chains covering it, computed as its longest
         antichain. The triangle is counted by generic join on band
         relations, unions of random monotone chains, and uniform random
         relations, and the work is set against N times the width.
"""
import bisect
import collections
import math
import random
import sys


def carry_masks(pattern):
    carry = collections.defaultdict(int)
    for i, chs in enumerate(pattern):
        for c in chs:
            carry[c] |= 1 << i
    return carry


def channels_of(pattern):
    return sorted({c for chs in pattern for c in chs})


def gen_events(rng, pattern, n):
    k = len(pattern)
    chans = channels_of(pattern)
    out = []
    for _ in range(n):
        j = rng.randrange(k + len(chans))
        out.append(('L', j) if j < k else ('T', chans[j - k]))
    return out


def sweep_placed_only(pattern, events):
    carry = carry_masks(pattern)
    full = (1 << len(pattern)) - 1
    used = 0
    states = {0: 1}
    peak, live_sum = 1, 0
    for kind, x in events:
        new = collections.defaultdict(int)
        if kind == 'T':
            m = carry[x]
            for pl, cnt in states.items():
                p = pl & m
                if p and p != m:
                    continue
                new[pl] += cnt
            used &= ~m
        else:
            bit = 1 << x
            fresh = not used & bit
            for pl, cnt in states.items():
                new[pl] += cnt
                if fresh and not pl & bit:
                    new[pl | bit] += cnt
            used |= bit
        states = new
        peak = max(peak, len(states))
        live_sum += len(states)
    return states.get(full, 0), peak, live_sum / max(1, len(events))


def sweep_full_state(pattern, events):
    carry = carry_masks(pattern)
    states = {(0, 0): 1}
    for kind, x in events:
        new = collections.defaultdict(int)
        if kind == 'T':
            m = carry[x]
            for (pl, us), cnt in states.items():
                p = pl & m
                if p and p != m:
                    continue
                new[(pl, us & ~m)] += cnt
        else:
            bit = 1 << x
            for (pl, us), cnt in states.items():
                new[(pl, us | bit)] += cnt
                if not pl & bit and not us & bit:
                    new[(pl | bit, us | bit)] += cnt
        states = new
    full = (1 << len(pattern)) - 1
    return sum(c for (pl, _), c in states.items() if pl == full)


def cycle_pattern(k):
    return [(i, (i + 1) % k) for i in range(k)]


def clique_edge_pattern(k):
    edges = {e: j for j, e in enumerate((a, b) for a in range(k) for b in range(a + 1, k))}
    return [tuple(edges[tuple(sorted((v, u)))] for u in range(k) if u != v)
            for v in range(k)]


def part_k():
    rng = random.Random(67)
    n = 32768
    print(f'Pattern size, {n} events with letters and ticks equally likely.')
    print(f'  {"pattern":<12} {"k":>3} {"2^k":>6} {"peak live":>10} '
          f'{"mean live":>10} {"tuples":>8} {"agrees with 4^k sweep":>22}')
    for label, maker, ks in (('cycle', cycle_pattern, range(3, 11)),
                             ('K_k edges', clique_edge_pattern, range(3, 7))):
        for k in ks:
            pattern = maker(k)
            ev = gen_events(rng, pattern, n)
            count, peak, mean = sweep_placed_only(pattern, ev)
            if k <= 6:
                small = ev[:4096]
                agree = sweep_placed_only(pattern, small)[0] == \
                    sweep_full_state(pattern, small)
            else:
                agree = 'not run'
            print(f'  {label:<12} {k:>3} {2 ** k:>6} {peak:>10} {mean:>10.2f} '
                  f'{count:>8} {str(agree):>22}')


CANONICAL_TIES = False


def degree_order(deg):
    """The keys of deg, (domain, value) pairs, in non-increasing degree.
    Equal degrees keep the dict's order, which follows CPython's set
    iteration where deg was built from sets; with CANONICAL_TIES set they
    go by (domain, value), the order the Rust checker uses."""
    if CANONICAL_TIES:
        return sorted(deg, key=lambda key: (-deg[key], key))
    return sorted(deg, key=lambda key: -deg[key])


# Hidden order.
def dilworth_width(rel):
    pts = sorted(rel)
    tails = []
    for _a, b in pts:
        key = -b
        i = bisect.bisect_left(tails, key)
        if i == len(tails):
            tails.append(key)
        else:
            tails[i] = key
    return len(tails)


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


def band(m, w):
    return {(i, j) for i in range(m) for j in range(max(0, i - w + 1), min(m, i + w))}


def chain_union(rng, m, w):
    rel = set()
    for _ in range(w):
        a = b = 0
        while a < m and b < m:
            rel.add((a, b))
            if rng.random() < 0.5:
                a += 1
            else:
                b += 1
    return rel


def uniform_random(rng, m, size):
    rel = set()
    while len(rel) < size:
        rel.add((rng.randrange(m), rng.randrange(m)))
    return rel


def measure(rels):
    r0, r1, r2 = rels
    widths = [dilworth_width(r) for r in rels]
    n = sum(len(r) for r in rels)
    count, work = triangle_generic(as_map(r0), as_map(r1), as_map(r2))
    return n, max(widths), count, work


def slope(xs, ys):
    lx = [math.log(x) for x in xs]
    ly = [math.log(max(1, y)) for y in ys]
    mx, my = sum(lx) / len(lx), sum(ly) / len(ly)
    return sum((a - mx) * (b - my) for a, b in zip(lx, ly)) / \
        sum((a - mx) ** 2 for a in lx)


def part_width():
    rng = random.Random(71)
    rows = []
    print('Triangle by generic join against N times the Dilworth width w.')
    print(f'  {"family":<26} {"N":>8} {"w":>5} {"triangles":>10} {"work":>10} '
          f'{"work/(N*w)":>11}')
    for w in (1, 2, 4, 8, 16, 32, 64):
        rels = [band(16384, w) for _ in range(3)]
        rows.append(('band m=16384', w) + measure(rels))
    for w in (1, 2, 4, 8, 16, 32, 64):
        rels = [chain_union(rng, 8192, w) for _ in range(3)]
        rows.append(('random chains m=8192', w) + measure(rels))
    for size in (4096, 16384, 65536):
        m = int(math.isqrt(size) * 2)
        rels = [uniform_random(rng, m, size) for _ in range(3)]
        rows.append((f'uniform random m={m}', None) + measure(rels))
    xs, ys = [], []
    for family, _w, n, width, count, work in rows:
        ratio = work / (n * width)
        xs.append(n * width)
        ys.append(work)
        print(f'  {family:<26} {n:>8} {width:>5} {count:>10} {work:>10} '
              f'{ratio:>11.3f}')
    print(f'  slope of work against N*w over all rows: {slope(xs, ys):.2f}')


if __name__ == '__main__':
    part = sys.argv[1] if len(sys.argv) > 1 else 'k'
    {'k': part_k, 'width': part_width}[part]()
