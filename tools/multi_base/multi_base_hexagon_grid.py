"""A width-(w + 1) hexagon instance that tests the O(w N) meeting lemma for
the fat-thin order. Alphas v (p = 2M of them) have fat runs of two values in
w chains, both forward and backward. In each of w chains every run's values
map to one hub shared by the M = w^2 alphas of its group, so each alpha has
w^2 forward hubs and w^2 backward hubs, each joined to one block of D = 2w^2
values z. Private hexagons lift every alpha's degree above the hubs'. Each
alpha then meets w^2 D values; the sums, the fat-thin value's size and the
cycles held are checked against closed-walk counts.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multi_base_frontier import dilworth_width, slope  # noqa: E402
from multi_base_hexagon_fat import fat_thin_value  # noqa: E402
from multi_base_hexagon_fatcount import fat_thin_count  # noqa: E402
from multi_base_width_cycles import cycle_count  # noqa: E402


def grid_instance(w, groups=2):
    m, run = w * w, 2
    p, d = groups * m, 2 * w * w
    hub_degree = m * run + d
    private = (hub_degree - 2 * w * run) // 2 + 2
    off = 10 ** 7
    rels = [set() for _ in range(6)]

    def hub(c, c2, g):
        return (c * w + c2) * groups + g

    for v in range(p):
        g = v // m
        for c in range(w):
            for k in range(run):
                x1 = (c * p + v) * run + k
                x5 = (c * p + v) * run + k
                rels[0].add((v, x1))
                rels[5].add((x5, v))
                for c2 in range(w):
                    rels[1].add((x1, hub(c, c2, g)))
                    rels[4].add((hub(c, c2, g), x5))
        for t in range(private):
            y = off + v * private + t
            rels[0].add((v, y))
            rels[1].add((y, y))
            rels[2].add((y, y))
            rels[3].add((y, y))
            rels[4].add((y, y))
            rels[5].add((y, v))
    for c in range(w):
        for c2 in range(w):
            for g in range(groups):
                h = hub(c, c2, g)
                for t in range(d):
                    z = h * d + t
                    rels[2].add((h, z))
                    rels[3].add((z, h))
    return rels


def main():
    ladder = (2, 3, 4, 6, 8)
    ns, meets, sizes = [], [], []
    print('Hub-grid hexagons: meeting values, candidates and fat-thin size', flush=True)
    for step, w_arg in enumerate(ladder, 1):
        rels = grid_instance(w_arg)
        n = sum(len(rel) for rel in rels)
        w = max(dilworth_width(rel) for rel in rels)
        total, _work, meet, cand = fat_thin_count(rels)
        size, held = fat_thin_value(rels)
        want = cycle_count(rels)
        if total != want or held != want:
            raise AssertionError(f'w={w_arg}: counted {total}, held {held}, of {want} hexagons')
        ns.append(n)
        meets.append(meet)
        sizes.append(size)
        print(f'[{step}/{len(ladder)} done] w {w_arg} (measured {w}) N {n:>7} hexagons {want:>11} '
              f'| meeting/(w N) {meet / (w * n):6.3f} meeting/(w^2 N) {meet / (w * w * n):6.3f} '
              f'candidates/(w N) {cand / (w * n):6.3f} | size/(w^2 N) {size / (w * w * n):6.3f} '
              f'size/(w^3 N) {size / (w ** 3 * n):6.3f}', flush=True)
    print(f'  slope of meeting/N against w: {slope(ladder, [m / n for m, n in zip(meets, ns)]):.2f}; '
          f'of size/N against w: {slope(ladder, [s / n for s, n in zip(sizes, ns)]):.2f}', flush=True)


if __name__ == '__main__':
    main()
