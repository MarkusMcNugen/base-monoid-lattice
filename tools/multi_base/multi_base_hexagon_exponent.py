"""The w-exponent of the hexagon's best measured value: the two-phase value
on bands and on random chains at w = 2, 3, 4, 6, 8, at two sizes each, with
the exponent of size / N against w fit by least squares. Cycles held are
checked against closed walks.
"""
import math
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multi_base_frontier import band, chain_union, dilworth_width  # noqa: E402
from multi_base_hexagon_hybrid import hybrid_value  # noqa: E402
from multi_base_width_cycles import cycle_count  # noqa: E402


def fit(xs, ys):
    lx = [math.log(x) for x in xs]
    ly = [math.log(y) for y in ys]
    mx, my = sum(lx) / len(lx), sum(ly) / len(ly)
    return sum((a - mx) * (b - my) for a, b in zip(lx, ly)) / sum((a - mx) ** 2 for a in lx)


def main():
    rng = random.Random(83)
    plans = [('band', lambda m, w: [band(m, w) for _ in range(6)], (256, 512)),
             ('chains', lambda m, w: [chain_union(rng, m, w) for _ in range(6)], (512, 1024))]
    ladder = (2, 3, 4, 6, 8)
    total = sum(len(sizes) for _n, _b, sizes in plans) * len(ladder)
    step = 0
    print('Two-phase hexagon value: exponent of size/N in w', flush=True)
    for name, build, sizes in plans:
        for m in sizes:
            ws, ys = [], []
            for w_arg in ladder:
                rels = build(m, w_arg)
                n = sum(len(r) for r in rels)
                w = max(dilworth_width(r) for r in rels)
                size, held = hybrid_value(rels, 4 * w)
                if held != cycle_count(rels):
                    raise AssertionError(f'{name} m={m} w={w}: wrong hexagon count')
                step += 1
                ws.append(w)
                ys.append(size / n)
                print(f'[{step}/{total} done] {name} m={m} w {w} N {n:>7} hexagons {held:>11} '
                      f'size/N {size / n:8.2f} size/(w^2 N) {size / (w * w * n):6.3f}', flush=True)
            print(f'  {name} m={m}: exponent of size/N in w {fit(ws, ys):.2f}', flush=True)


if __name__ == '__main__':
    main()
