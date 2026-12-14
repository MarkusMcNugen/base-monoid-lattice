"""The square's degree-ordered value kept along alpha and read at every
consistent cut. An (alpha, gamma) group sits under its alpha; a (beta,
delta) group keeps its gammas as one shared node referenced under each of
its alphas; a Pyramid of unions over the alpha leaves reads any range of
alpha in at most 2 log2 pieces. At a consistent cut no tuple crosses, so a
cycle is below the cut exactly when its alpha is. Checked here: every leaf
against the brute-force cycles of its alpha, every alpha prefix and suffix
count against brute force, and that split at the least consistent cut above
every alpha prefix.
"""
import bisect
import collections
import itertools
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multi_base_frontier import as_map, band, dilworth_width, uniform_random  # noqa: E402
from multi_base_factorized import enumerate_cycles  # noqa: E402
from multi_base_degree_order import degree_groups  # noqa: E402
from multi_base_hub_padding import padded_cross  # noqa: E402
from multi_base_hub_hierarchy import alpha_gamma_hub_instance, overlap_instance  # noqa: E402
from multi_base_overlap_orient import central_instance, diagonal_instance  # noqa: E402
from multi_base_square_proof import ordered_rels  # noqa: E402


def alpha_pyramid(groups_ag, groups_bd):
    """Returns the sorted alphas, each alpha's children (('ag', t) for an
    (alpha, gamma) group, ('bd', t) for a reference to a (beta, delta)
    group), the bottom-up count tree with its leaf width, and the size."""
    leaves = collections.defaultdict(list)
    for t, (a, _g, _bs, _ds) in enumerate(groups_ag):
        leaves[a].append(('ag', t))
    for t, (_b, _d, as_, _gs) in enumerate(groups_bd):
        for a in as_:
            leaves[a].append(('bd', t))
    alphas = sorted(leaves)
    width = 1
    while width < len(alphas):
        width <<= 1
    count = [0] * (2 * width)
    for pos, a in enumerate(alphas):
        total = 0
        for kind, t in leaves[a]:
            if kind == 'ag':
                total += len(groups_ag[t][2]) * len(groups_ag[t][3])
            else:
                total += len(groups_bd[t][3])
        count[width + pos] = total
    for node in range(width - 1, 0, -1):
        count[node] = count[2 * node] + count[2 * node + 1]
    size = (sum(2 + len(bs) + len(ds) for _a, _g, bs, ds in groups_ag)
            + sum(2 + len(gs) + 2 * len(as_) for _b, _d, as_, gs in groups_bd)
            + sum(1 + len(kids) for kids in leaves.values())
            + 3 * max(len(alphas) - 1, 0))
    return alphas, leaves, count, width, size


def pieces(lo, hi, width):
    """The Pyramid nodes whose union is the leaves lo .. hi - 1."""
    out = []
    lo += width
    hi += width
    while lo < hi:
        if lo & 1:
            out.append(lo)
            lo += 1
        if hi & 1:
            hi -= 1
            out.append(hi)
        lo >>= 1
        hi >>= 1
    return out


def check_leaves(cycles, alphas, leaves, groups_ag, groups_bd):
    by_alpha = collections.defaultdict(set)
    for a, b, g, d in cycles:
        by_alpha[a].add((b, g, d))
    if set(by_alpha) != set(alphas):
        return False
    for a in alphas:
        got = set()
        for kind, t in leaves[a]:
            if kind == 'ag':
                _a, g, bs, ds = groups_ag[t]
                got |= {(b, g, d) for b in bs for d in ds}
            else:
                b, d, _as, gs = groups_bd[t]
                got |= {(b, g, d) for g in gs}
        if got != by_alpha[a]:
            return False
    return True


def check_ranges(cycles, alphas, count, width):
    """Every alpha prefix and suffix read from its pieces against the
    brute-force count. Returns whether all agree and the most pieces."""
    keys = sorted(c[0] for c in cycles)
    n = len(alphas)
    ok, most = True, 0
    for t in range(n + 1):
        for lo, hi in ((0, t), (t, n)):
            ps = pieces(lo, hi, width)
            most = max(most, len(ps))
            want = 0
            if lo < hi:
                want = (bisect.bisect_right(keys, alphas[hi - 1])
                        - bisect.bisect_left(keys, alphas[lo]))
            ok = ok and sum(count[p] for p in ps) == want
    return ok, most


def ranks(rels):
    """The relations and a rank map per variable, each variable's values
    replaced by their rank in its order."""
    values = [set() for _ in range(4)]
    for i, rel in enumerate(rels):
        for x, y in rel:
            values[i].add(x)
            values[(i + 1) % 4].add(y)
    rank = [{v: r for r, v in enumerate(sorted(vs))} for vs in values]
    ranked = [{(rank[i][x], rank[(i + 1) % 4][y]) for x, y in rel} for i, rel in enumerate(rels)]
    return ranked, rank


def consistent_cuts(rels, cycles):
    """For each alpha prefix, the least consistent cut above it. Returns the
    prefixes tried, how many are a consistent cut's alpha, and whether at
    each of those every cycle with its alpha below has all four below."""
    ranked, rank = ranks(rels)
    tables = []
    for rel in ranked:
        byx = sorted(rel)
        byy = sorted(rel, key=lambda t: t[1])
        tables.append(([x for x, _y in byx], list(itertools.accumulate((y for _x, y in byx), max)),
                       [y for _x, y in byy], list(itertools.accumulate((x for x, _y in byy), max))))

    def raise_to(keys, maxes, p):
        k = bisect.bisect_left(keys, p)
        return maxes[k - 1] + 1 if k else 0

    cyc = sorted((rank[0][a], rank[1][b], rank[2][g], rank[3][d]) for a, b, g, d in cycles)
    heads = [c[0] for c in cyc]
    tops = [list(itertools.accumulate((c[i] for c in cyc), max)) for i in (1, 2, 3)]
    n_alpha = len(rank[0])
    p = [0, 0, 0, 0]
    consistent, split_ok = 0, True
    for pa in range(n_alpha + 1):
        p[0] = max(p[0], pa)
        changed = True
        while changed:
            changed = False
            for i in range(4):
                j = (i + 1) % 4
                xs, ymax, ys, xmax = tables[i]
                up = raise_to(xs, ymax, p[i])
                if up > p[j]:
                    p[j] = up
                    changed = True
                up = raise_to(ys, xmax, p[j])
                if up > p[i]:
                    p[i] = up
                    changed = True
        if p[0] != pa:
            continue
        consistent += 1
        k = bisect.bisect_left(heads, pa)
        if k:
            split_ok = split_ok and all(tops[i][k - 1] < p[i + 1] for i in range(3))
    return n_alpha + 1, consistent, split_ok


def run(step, total, label, rels):
    r1, r2, r3, r0 = rels
    n = sum(len(r) for r in rels)
    w = max(dilworth_width(r) for r in rels)
    r0a = collections.defaultdict(set)
    for d, a in r0:
        r0a[a].add(d)
    cycles = enumerate_cycles(r0a, as_map(r1), as_map(r2), as_map(r3))
    groups_ag, groups_bd, _min_sum = degree_groups(rels)
    static = sum(2 + len(p) + len(q) for _x, _y, p, q in groups_ag + groups_bd)
    alphas, leaves, count, width, size = alpha_pyramid(groups_ag, groups_bd)
    leaves_ok = check_leaves(cycles, alphas, leaves, groups_ag, groups_bd)
    ranges_ok, most = check_ranges(cycles, alphas, count, width)
    tried, consistent, split_ok = consistent_cuts(rels, cycles)
    if not (leaves_ok and ranges_ok and split_ok):
        raise AssertionError(f'{label}: leaves {leaves_ok} ranges {ranges_ok} split {split_ok}')
    print(f'[{step}/{total} done] {label:<20} N {n:>6} w {w:>3} cycles {len(cycles):>8} '
          f'size/(N*w) {size / (n * w):.3f} size/static {size / static:.3f} '
          f'pieces <= {most} (2 log2 {width} = {2 * width.bit_length() - 2}) '
          f'consistent cuts {consistent}/{tried}', flush=True)


def main():
    cases = [('band m=2048 w=4', lambda: [band(2048, 4) for _ in range(4)]),
             ('band m=1024 w=8', lambda: [band(1024, 8) for _ in range(4)]),
             ('uniform m=128', lambda: [uniform_random(random.Random(7), 128, 4096) for _ in range(4)]),
             ('ordered runs', lambda: ordered_rels(131072, 'the two opposite pairs alternate')),
             ('cross s=16', lambda: padded_cross(256, 16, 0)),
             ('padded cross s=16', lambda: padded_cross(256, 16, 16)),
             ('alpha-gamma hub', lambda: alpha_gamma_hub_instance(128, 16)),
             ('overlap', lambda: overlap_instance(128, 16)),
             ('diagonal k=256', lambda: diagonal_instance(256, 16)),
             ('central h=256', lambda: central_instance(256, 8)),
             ('central q=32', lambda: central_instance(16, 32))]
    print('Degree-ordered value along alpha: size, pieces per read, consistent cuts', flush=True)
    for step, (label, build) in enumerate(cases, 1):
        run(step, len(cases), label, build())


if __name__ == '__main__':
    main()
