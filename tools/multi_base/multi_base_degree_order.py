"""The square's factorized value by degree-ordered elimination, checked
against N * w and against the sum over edges of the smaller endpoint degree.
Values of all four variables are taken in non-increasing degree; each takes
every live cycle through it as products keyed by the opposite value, then is
deleted. The size is at most twice that edge sum, which is at most 2 a N for
arboricity a <= 4w.
"""
import collections
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multi_base_frontier import as_map, band, dilworth_width, slope, uniform_random  # noqa: E402
from multi_base_factorized import enumerate_cycles  # noqa: E402
from multi_base_hub_padding import padded_cross  # noqa: E402
from multi_base_hub_hierarchy import alpha_gamma_hub_instance, overlap_instance  # noqa: E402
from multi_base_overlap_orient import central_instance, diagonal_instance  # noqa: E402
from multi_base_square_proof import ordered_rels  # noqa: E402

TOTAL = 17
DONE = [0]


def degree_groups(rels):
    """The groups of degree-ordered elimination, as (alpha, gamma, betas,
    deltas) for each group keyed by an alpha and a gamma and (beta, delta,
    alphas, gammas) for each keyed by a beta and a delta, with the sum over
    edges of the smaller endpoint degree."""
    r1, r2, r3, r0 = rels
    chain = (r1, r2, r3, r0)
    nxt = [collections.defaultdict(set) for _ in range(4)]
    prv = [collections.defaultdict(set) for _ in range(4)]
    for i, rel in enumerate(chain):
        for x, y in rel:
            nxt[i][x].add(y)
            prv[(i + 1) % 4][y].add(x)
    deg = {}
    for i in range(4):
        for x in set(nxt[i]) | set(prv[i]):
            deg[(i, x)] = len(nxt[i][x]) + len(prv[i][x])
    min_sum = sum(min(deg[(i, x)], deg[((i + 1) % 4, y)])
                  for i, rel in enumerate(chain) for x, y in rel)
    dead = set()
    groups_ag, groups_bd = [], []
    for v in sorted(deg, key=lambda key: -deg[key]):
        i, x = v
        j, k, m = (i + 1) % 4, (i + 2) % 4, (i + 3) % 4
        ahead = collections.defaultdict(set)
        behind = collections.defaultdict(set)
        for u in nxt[i][x]:
            if (j, u) in dead:
                continue
            for w in nxt[j][u]:
                if (k, w) not in dead:
                    ahead[w].add(u)
        for u in prv[i][x]:
            if (m, u) in dead:
                continue
            for w in prv[m][u]:
                if (k, w) not in dead:
                    behind[w].add(u)
        for w, us in ahead.items():
            if w not in behind:
                continue
            them = behind[w]
            if i == 0:
                groups_ag.append((x, w, us, them))
            elif i == 2:
                groups_ag.append((w, x, them, us))
            elif i == 1:
                groups_bd.append((x, w, them, us))
            else:
                groups_bd.append((w, x, us, them))
        dead.add(v)
    return groups_ag, groups_bd, min_sum


def degree_order(rels):
    """Returns the size of the representation, the cycles it holds, and the
    sum over edges of the smaller endpoint degree."""
    groups_ag, groups_bd, min_sum = degree_groups(rels)
    groups = groups_ag + groups_bd
    size = sum(2 + len(p) + len(q) for _x, _y, p, q in groups)
    held = sum(len(p) * len(q) for _x, _y, p, q in groups)
    return size, held, min_sum


def run(label, rels):
    r1, r2, r3, r0 = rels
    n = sum(len(r) for r in rels)
    w = max(dilworth_width(r) for r in rels)
    r0a = collections.defaultdict(set)
    for d, a in r0:
        r0a[a].add(d)
    cycles = enumerate_cycles(r0a, as_map(r1), as_map(r2), as_map(r3))
    size, held, min_sum = degree_order(rels)
    if held != len(cycles):
        raise AssertionError(f'{label}: groups hold {held} of {len(cycles)} cycles')
    DONE[0] += 1
    print(f'[{DONE[0]}/{TOTAL} done] {label:<22} N {n:>6} w {w:>3} cycles {len(cycles):>8} '
          f'size/(N*w) {size / (n * w):.3f} sum-min/(N*w) {min_sum / (n * w):.3f} '
          f'size/sum-min {size / min_sum:.3f}')
    return n, size


def sweep(label, builds):
    ns, sizes = [], []
    for arg, rels in builds:
        n, size = run(f'{label} {arg}', rels)
        ns.append(n)
        sizes.append(size)
    print(f'{label:<22} slope of size against N: {slope(ns, sizes):.2f}')


def main():
    print('Degree-ordered elimination, size against N * w and against the edge sum')
    run('band m=2048 w=4', [band(2048, 4) for _ in range(4)])
    run('band m=1024 w=8', [band(1024, 8) for _ in range(4)])
    run('uniform m=128', [uniform_random(random.Random(7), 128, 4096) for _ in range(4)])
    run('ordered runs', ordered_rels(131072, 'the two opposite pairs alternate'))
    run('cross s=16', padded_cross(256, 16, 0))
    run('padded cross s=16', padded_cross(256, 16, 16))
    run('alpha-gamma hub', alpha_gamma_hub_instance(128, 16))
    run('overlap', overlap_instance(128, 16))
    sweep('diagonal q=16 k=', [(k, diagonal_instance(k, 16)) for k in (64, 128, 256)])
    sweep('central q=8 h=', [(h, central_instance(h, 8)) for h in (64, 128, 256)])
    sweep('central h=16 q=', [(q, central_instance(16, q)) for q in (8, 16, 32)])


if __name__ == '__main__':
    main()
