"""Scalable structural tests for the hexagon at fixed width. The hub grid and
the fan grid grow by their number of groups; an overlay lays a band over a
grid's value ranges, shifted per domain, so the two interact. A random
search over overlay parameters scores the growth slope of the fat-thin
size across three sizes, the smaller of the two slopes, so the onset of
cycles cannot pass for growth. Cycles held are checked against closed
walks.
"""
import math
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multi_base_frontier import band, dilworth_width  # noqa: E402
from multi_base_hexagon_fan import fan_instance  # noqa: E402
from multi_base_hexagon_fat import fat_thin_value  # noqa: E402
from multi_base_hexagon_grid import grid_instance  # noqa: E402
from multi_base_hexagon_hybrid import hybrid_value  # noqa: E402
from multi_base_width_cycles import cycle_count  # noqa: E402

W = 3


def overlay(groups, band_w, span, shifts):
    rels = grid_instance(W, groups)
    reach = span * groups * W * W
    extra = band(reach, band_w)
    for i in range(6):
        sx, sy = shifts[i], shifts[(i + 1) % 6]
        rels[i] |= {(x + sx, y + sy) for x, y in extra}
    return rels


def slope(p, q):
    return math.log(q[1] / p[1]) / math.log(q[0] / p[0])


def measure(rels, check=True):
    n = sum(len(r) for r in rels)
    size, held = fat_thin_value(rels)
    if check and held != cycle_count(rels):
        raise AssertionError('wrong hexagon count')
    return n, size, held


def part_sweep():
    print('Scaling sweeps at width 3: fat-thin and two-phase size / N', flush=True)
    for name, build, ladder in (('grid', lambda g: grid_instance(W, g), (2, 4, 8, 16)),
                                ('fan', lambda g: fan_instance(W, g), (2, 4, 8))):
        pts = []
        for g in ladder:
            rels = build(g)
            n, size, held = measure(rels)
            w = max(dilworth_width(r) for r in rels)
            two, _two_held = hybrid_value(rels, 4 * w)
            pts.append((n, size))
            print(f'  {name} groups {g:>2} N {n:>7} hexagons {held:>9} | fat-thin size/N {size / n:6.2f} '
                  f'two-phase size/N {two / n:6.2f}', flush=True)
        print(f'  {name}: fat-thin slopes against N ' + ' '.join(f'{slope(a, b):.2f}' for a, b in zip(pts, pts[1:])),
              flush=True)


def part_search(rounds):
    rng = random.Random(89)

    def gene():
        return (rng.choice((1, 2)), rng.choice((1, 2, 4)), [rng.randrange(16) for _ in range(6)])

    def score(genome):
        band_w, span, shifts = genome
        pts = [measure(overlay(g, band_w, span, shifts), check=False) for g in (2, 4, 8)]
        if min(h for _n, _s, h in pts) == 0:
            return 0.0, pts
        return min(slope(pts[0], pts[1]), slope(pts[1], pts[2])), pts

    best_genome = gene()
    best, pts = score(best_genome)
    print(f'Overlay search: start min slope {best:.3f}', flush=True)
    for step in range(1, rounds + 1):
        trial = gene()
        s, pts = score(trial)
        if s > best:
            best, best_genome = s, trial
        print(f'[{step}/{rounds} rounds] trial min slope {s:.3f} best {best:.3f} '
              f'(hexagons {pts[0][2]} -> {pts[-1][2]})', flush=True)
    band_w, span, shifts = best_genome
    print(f'Best overlay band_w {band_w} span {span} shifts {shifts}, regrown:', flush=True)
    prev = None
    for g in (2, 4, 8, 16):
        n, size, held = measure(overlay(g, band_w, span, shifts))
        note = f' slope {slope(prev, (n, size)):.2f}' if prev else ''
        print(f'  groups {g:>2} N {n:>7} hexagons {held:>9} fat-thin size/N {size / n:6.2f}{note}', flush=True)
        prev = (n, size)


def main():
    part_sweep()
    part_search(int(sys.argv[1]) if len(sys.argv) > 1 else 12)


if __name__ == '__main__':
    main()
