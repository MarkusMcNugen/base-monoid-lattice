"""The hexagon's fat-thin value after splitting off thin starts of high
degree. First, in decreasing in-degree, each value u of in-degree at least
theta takes the live hexagons through its out-tuples that are thin at their
far end, as one product joined at u's opposite value, and those tuples die;
then, the mirror way, each value of out-degree at least theta takes the
hexagons through its in-tuples that are thin at their near end. The
fat-thin order then runs on what is left with the original runs, so every
thin start it meets has degree below theta. Cycles held are checked against
closed walks.
"""
import collections
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multi_base_frontier import dilworth_width  # noqa: E402
from multi_base_hexagon_fat import fat_thin_value, piece, walk_from  # noqa: E402
from multi_base_hexagon_hybrid import hybrid_value  # noqa: E402
from multi_base_hexagon_joint import cases, joint_value  # noqa: E402
from multi_base_hexagon_tight import tight_instance  # noqa: E402
from multi_base_k_cycle import k_cycle_value  # noqa: E402
from multi_base_square_proof import chain_partition  # noqa: E402
from multi_base_width_cycles import cycle_count  # noqa: E402


def split_value(rels, theta, parts=None, rising=False, near_fat=False, stats=None):
    """Returns the size of the value and the hexagons it holds. With parts,
    sets the sizes of the split-off products, the fat-thin pass and the
    all-thin remainder. With rising, the high values split off in
    increasing degree; the fat-thin pass meets the same thin starts either
    way. With near_fat, a tuple splits off only when it is also fat at its
    near end, so tuples thin at both ends stay for the fat-thin pass. With
    a dict as stats, stats['tt_meet'] counts the meeting values each value
    reaches through backward starts thin at both ends, of in-degree at
    least theta and not yet processed."""
    chain_of = [{} for _ in range(6)]
    for i, rel in enumerate(rels):
        for c, chain in enumerate(chain_partition(rel)):
            for t in chain:
                chain_of[i][t] = c
    out_run = [collections.Counter() for _ in range(6)]
    in_run = [collections.Counter() for _ in range(6)]
    for i, rel in enumerate(rels):
        for t in rel:
            out_run[i][(t[0], chain_of[i][t])] += 1
            in_run[i][(t[1], chain_of[i][t])] += 1
    nxt = [collections.defaultdict(set) for _ in range(6)]
    prv = [collections.defaultdict(set) for _ in range(6)]
    for i, rel in enumerate(rels):
        for x, y in rel:
            nxt[i][x].add(y)
            prv[(i + 1) % 6][y].add(x)
    values = {(i, x) for i in range(6) for x in set(nxt[i]) | set(prv[i])}
    indeg = {v: len(prv[v[0]][v[1]]) for v in values}
    outdeg = {v: len(nxt[v[0]][v[1]]) for v in values}
    split, held = 0, 0
    sign = 1 if rising else -1
    for u in sorted((v for v in values if indeg[v] >= theta), key=lambda v: sign * indeg[v]):
        i, x = u
        targets = {y for y in nxt[i].get(x, ()) if in_run[i][(y, chain_of[i][(x, y)])] == 1
                   and (not near_fat or out_run[i][(x, chain_of[i][(x, y)])] >= 2)}
        backs = set(prv[i].get(x, ()))
        if targets and backs:
            s, h, _e_f, _e_b, _hv = piece(nxt, prv, i, targets, backs)
            split += s
            held += h
        for y in targets:
            nxt[i][x].discard(y)
            prv[(i + 1) % 6][y].discard(x)
    for u in sorted((v for v in values if outdeg[v] >= theta), key=lambda v: sign * outdeg[v]):
        i, x = u
        back = (i - 1) % 6
        sources = {y for y in prv[i].get(x, ()) if out_run[back][(y, chain_of[back][(y, x)])] == 1
                   and (not near_fat or in_run[back][(x, chain_of[back][(y, x)])] >= 2)}
        fwds = set(nxt[i].get(x, ()))
        if sources and fwds:
            s, h, _e_f, _e_b, _hv = piece(nxt, prv, i, fwds, sources)
            split += s
            held += h
        for y in sources:
            prv[i][x].discard(y)
            nxt[back][y].discard(x)
    deg = {}
    for i in range(6):
        for x in set(nxt[i]) | set(prv[i]):
            deg[(i, x)] = indeg[(i, x)] + outdeg[(i, x)]
    size, done = 0, set()
    for v in sorted(deg, key=lambda key: -deg[key]):
        i, x = v
        back = (i - 1) % 6
        fwd_all = set(nxt[i].get(x, ()))
        bwd_all = set(prv[i].get(x, ()))
        fwd_fat = {y for y in fwd_all if out_run[i][(x, chain_of[i][(x, y)])] >= 2}
        bwd_fat = {u for u in bwd_all if in_run[back][(x, chain_of[back][(u, x)])] >= 2}
        if stats is not None and fwd_fat:
            tt = {u for u in bwd_all - bwd_fat if out_run[back][(u, chain_of[back][(u, x)])] == 1
                  and indeg[(back, u)] >= theta and (back, u) not in done}
            if tt:
                last = walk_from(prv, i, tt, -1)[-1]
                reached = sum(1 for z in walk_from(nxt, i, fwd_fat, 1)[-1] if z in last)
                stats['tt_meet'] = stats.get('tt_meet', 0) + reached
        done.add(v)
        for fwd_start, bwd_start in ((fwd_fat, bwd_all), (fwd_all - fwd_fat, bwd_fat)):
            if fwd_start and bwd_start:
                s, h, _e_f, _e_b, _hv = piece(nxt, prv, i, fwd_start, bwd_start)
                size += s
                held += h
        for y in fwd_fat:
            nxt[i][x].discard(y)
            prv[(i + 1) % 6][y].discard(x)
        for u in bwd_fat:
            prv[i][x].discard(u)
            nxt[back][u].discard(x)
    rest = [{(x, y) for x, ys in nxt[i].items() for y in ys} for i in range(6)]
    s, h, _min_sum = k_cycle_value(rest)
    if parts is not None:
        parts.update(split=split, fat_thin=size, rest=s)
    return split + size + s, held + h


def fanin_instance(k, extra, fat=False):
    """Hub x = 0 in X5 has k in-neighbours in X4 and out-tuples to k values u
    in X0; each u has `extra` private in-neighbours in X5 and one hexagon of
    its own, u -> v -> a -> z -> b -> p -> u, through the first of them.
    With fat, u reaches a through two values v of one run, so u's
    out-tuples are fat at u and thin at v, and u has two hexagons."""
    rels = [set() for _ in range(6)]
    off, off_b = 10 ** 6, 2 * 10 ** 6
    for j in range(k):
        rels[4].add((j, 0))
        rels[5].add((0, j))
        for t in range(extra):
            rels[5].add((off + j * extra + t, j))
        for v in ((2 * j, 2 * j + 1) if fat else (j,)):
            rels[0].add((j, v))
            rels[1].add((v, j))
        rels[2].add((j, j))
        rels[3].add((j, off_b + j))
        rels[4].add((off_b + j, off + j * extra))
    return rels


def part_fanin(ladder):
    print('Fan-in hub: the split value in rising and falling order against fat-thin and two-phase, size / N',
          flush=True)
    for step, k in enumerate(ladder, 1):
        rels = fanin_instance(k, 8)
        n = sum(len(r) for r in rels)
        w = max(dilworth_width(r) for r in rels)
        rising, rising_held = split_value(rels, 4 * w, rising=True)
        falling, falling_held = split_value(rels, 4 * w)
        fat, fat_held = fat_thin_value(rels)
        two, two_held = hybrid_value(rels, 4 * w)
        want = cycle_count(rels)
        if (rising_held, falling_held, fat_held, two_held) != (want,) * 4:
            raise AssertionError(f'k={k}: held {rising_held}, {falling_held}, {fat_held}, {two_held} of {want}')
        print(f'[{step}/{len(ladder)} done] k {k:>4} W {w} N {n:>6} hexagons {want:>5} | split rising {rising / n:8.2f} '
              f'falling {falling / n:6.2f} | fat-thin {fat / n:6.2f} two-phase {two / n:6.2f}', flush=True)


def thinthin_instance(w):
    """The tight family's hubs with one closer per alpha: closer v feeds
    only alpha v, by a tuple thin at both ends, and takes in-tuples from a
    window of w^2 backward hubs that moves w hubs per alpha, so each
    backward hub feeds about w closers. Private hexagons lift the alphas
    above every hub."""
    hubs, run = w * w, 2 * w ** 3
    k_win, step = w * w, w
    alphas = (hubs * w - k_win) // step + 1
    private = (max(alphas + run, run + 1 + w, k_win + 1) - 2 * w) // 2 + 2
    rels = [set() for _ in range(6)]
    for v in range(alphas):
        for c in range(w):
            x1 = (c * alphas + v) * 2
            rels[0].update({(v, x1), (v, x1 + 1)})
            for c2 in range(w):
                rels[1].add((x1, c * w + c2))
        rels[5].add((v, v))
        for bh in range(v * step, v * step + k_win):
            rels[4].add((bh, v))
        for t in range(private):
            y = 10 ** 9 + v * private + t
            rels[0].add((v, y))
            for i in range(1, 5):
                rels[i].add((y, y))
            rels[5].add((y, v))
    for h in range(hubs):
        for t in range(run):
            z = h * run + t
            rels[2].add((h, z))
            for c3 in range(w):
                rels[3].add((z, h * w + c3))
    return rels


def part_thinthin(ladder):
    print('Closers joined by tuples thin at both ends: safe split, fat-thin and two-phase, size / (W^2 N)',
          flush=True)
    for step, w_arg in enumerate(ladder, 1):
        rels = thinthin_instance(w_arg)
        n = sum(len(r) for r in rels)
        w = max(dilworth_width(r) for r in rels)
        safe, safe_held = split_value(rels, 4 * w, rising=True, near_fat=True)
        fat, fat_held = fat_thin_value(rels)
        two, two_held = hybrid_value(rels, 4 * w)
        want = cycle_count(rels)
        if (safe_held, fat_held, two_held) != (want,) * 3:
            raise AssertionError(f'w={w_arg}: held {safe_held}, {fat_held}, {two_held} of {want}')
        ww = w * w * n
        print(f'[{step}/{len(ladder)} done] w {w_arg} W {w} N {n:>7} hexagons {want:>9} | safe {safe / ww:6.3f} '
              f'fat-thin {fat / ww:6.3f} two-phase {two / ww:6.3f} W^2N', flush=True)


def part_ttmeet():
    """The open sum of Theorem L under the safe rule: meeting values reached
    through unprocessed backward starts thin at both ends, of in-degree at
    least 4W, against W N."""
    rows = [(f'thinthin w={w}', lambda w=w: thinthin_instance(w)) for w in (5, 6, 7)]
    rows += [(f'fan-in k={k}', lambda k=k: fanin_instance(k, 8)) for k in (64, 256)]
    rows += [(label, make) for label, make in cases((4, 6)) if not label.startswith('short')]
    print('Meeting values through high starts thin at both ends, against W N', flush=True)
    for step, (label, make) in enumerate(rows, 1):
        rels = make()
        n = sum(len(r) for r in rels)
        w = max(dilworth_width(r) for r in rels)
        stats = {}
        _size, held = split_value(rels, 4 * w, rising=True, near_fat=True, stats=stats)
        if held != cycle_count(rels):
            raise AssertionError(f'{label}: wrong hexagon count')
        print(f'[{step}/{len(rows)} done] {label:<13} W {w} N {n:>7} | sum/(W N) {stats.get("tt_meet", 0) / (w * n):7.4f}',
              flush=True)


def part_refute():
    """The split rule (near end fat) in both orders against the families
    that defeat each: the fan-in hub whose values have fat out-runs, where
    in increasing in-degree every value splits before the hub and lists the
    hub's in-neighbours, and the tight family, whose alphas split before
    x5 = 0 in decreasing in-degree, and in increasing in-degree too once few
    private hexagons leave them below it. Fat-thin and two-phase beside."""
    rows = [(f'fan-in fat k={k}', lambda k=k: fanin_instance(k, 8, fat=True)) for k in (32, 64, 128, 256)]
    rows += [(f'tight w={w}', lambda w=w: tight_instance(w)) for w in (3, 4, 5)]
    rows += [(f'tight low w={w}', lambda w=w: tight_instance(w, private=4 * (w + 1))) for w in (3, 4, 5, 6)]
    print('Split rule (near end fat) in increasing and decreasing in-degree, against fat-thin and two-phase, '
          'size / (W^2 N)', flush=True)
    for step, (label, make) in enumerate(rows, 1):
        rels = make()
        n = sum(len(r) for r in rels)
        w = max(dilworth_width(r) for r in rels)
        parts = {}
        rising, rising_held = split_value(rels, 4 * w, parts, rising=True, near_fat=True)
        falling, falling_held = split_value(rels, 4 * w, near_fat=True)
        fat, fat_held = fat_thin_value(rels)
        two, two_held = hybrid_value(rels, 4 * w)
        want = cycle_count(rels)
        if (rising_held, falling_held, fat_held, two_held) != (want,) * 4:
            raise AssertionError(f'{label}: held {rising_held}, {falling_held}, {fat_held}, {two_held} of {want}')
        ww = w * w * n
        print(f'[{step}/{len(rows)} done] {label:<16} W {w} N {n:>7} | increasing {rising / ww:7.3f} (split-off '
              f'{parts["split"] / ww:7.3f}) decreasing {falling / ww:7.3f} | fat-thin {fat / ww:6.3f} '
              f'two-phase {two / ww:6.3f}', flush=True)


def part_safe():
    """The split value splitting only tuples fat at their near end, in
    increasing degree, on the fan-in hub and on every family."""
    print('Safe split (near end fat, increasing degree) against fat-thin and two-phase, size / (W^2 N)', flush=True)
    rows = [(f'fan-in k={k}', lambda k=k: fanin_instance(k, 8)) for k in (32, 64, 128, 256)] + cases((2, 3, 4, 5, 6))
    for step, (label, make) in enumerate(rows, 1):
        rels = make()
        n = sum(len(r) for r in rels)
        w = max(dilworth_width(r) for r in rels)
        parts = {}
        size, held = split_value(rels, 4 * w, parts, rising=True, near_fat=True)
        fat, fat_held = fat_thin_value(rels)
        two, two_held = hybrid_value(rels, 4 * w)
        want = cycle_count(rels)
        if (held, fat_held, two_held) != (want,) * 3:
            raise AssertionError(f'{label}: held {held}, {fat_held}, {two_held} of {want}')
        ww = w * w * n
        print(f'[{step}/{len(rows)} done] {label:<13} W {w} N {n:>7} | safe {size / ww:6.3f} W^2N (split-off '
              f'{parts["split"] / ww:6.3f}) | fat-thin {fat / ww:6.3f} two-phase {two / ww:6.3f}', flush=True)


def main():
    if sys.argv[1:2] == ['safe']:
        part_safe()
        return
    if sys.argv[1:2] == ['ttmeet']:
        part_ttmeet()
        return
    if sys.argv[1:2] == ['refute']:
        part_refute()
        return
    if sys.argv[1:2] == ['thinthin']:
        part_thinthin(tuple(int(a) for a in sys.argv[2:]) or (5, 6, 7))
        return
    if sys.argv[1:2] == ['fanin']:
        part_fanin(tuple(int(a) for a in sys.argv[2:]) or (32, 64, 128, 256))
        return
    rows = cases((2, 3, 4, 5, 6))
    print('Split value (theta = 4W), rising and falling, against the fat-thin, two-phase and joint values, '
          'size / (W^2 N)', flush=True)
    for step, (label, make) in enumerate(rows, 1):
        rels = make()
        n = sum(len(r) for r in rels)
        w = max(dilworth_width(r) for r in rels)
        parts = {}
        size, held = split_value(rels, 4 * w, parts, rising=True)
        down, down_held = split_value(rels, 4 * w)
        fat, fat_held = fat_thin_value(rels)
        two, two_held = hybrid_value(rels, 4 * w)
        joint, joint_held = joint_value(rels)
        want = cycle_count(rels)
        if (held, down_held, fat_held, two_held, joint_held) != (want,) * 5:
            raise AssertionError(f'{label}: held {held}, {down_held}, {fat_held}, {two_held}, {joint_held} of {want}')
        ww = w * w * n
        print(f'[{step}/{len(rows)} done] {label:<13} W {w} N {n:>7} | split rising {size / ww:6.3f} W^2N (split-off '
              f'{parts["split"] / ww:6.3f}, fat-thin {parts["fat_thin"] / ww:6.3f}, rest {parts["rest"] / ww:6.3f}), '
              f'falling {down / ww:6.3f} | fat-thin {fat / ww:6.3f} two-phase {two / ww:6.3f} joint {joint / ww:6.3f}',
              flush=True)


if __name__ == '__main__':
    main()
