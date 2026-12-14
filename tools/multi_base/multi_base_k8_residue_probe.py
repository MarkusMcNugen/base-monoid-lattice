"""Probe for the 8-cycle corner residue res233a of docs/MULTI_BASE_LATTICE.md (the k-cycle row).

The residue's class reads, from its top valley x0, tuples marked O I O O I O I I: an O tuple is
fat at its first value alone, an I tuple at its second value alone. Each relation here is a union
of w chains. An O chain sends each target to the single hub whose run holds it, every run at least
two long; an I chain sends each source to a single hub, every hub receiving at least two. So every
tuple is thin at its other end within its chain, and the marks hold by construction.

A cycle is in the residue when its value at x0 ranks above those at x2 and x5 and its value at x2
above the one at x4, ranking by degree then value. The probe counts, over the residue's cycles:
- pairs04: the diagonal pairs (x0, x4);
- trip024: the triples (x0, x2, x4), the diagonal value's left half through x2;
- peel: the sum over pairs (x0, x2) of the smaller of their x4 count and their x5 count, the
  closing paths peeled at whichever end has fewer pairs;
- cheap: the triples (x2, x4, x5) and (x4, x5, x0), which Lemma A keeps O(w^3 N).
Each is printed over w^3 N, N the number of tuples.

The other modes cost the plans of the residue's center pentagon (x0, x2, x3, x4, x5), whose every
triangulation keeps one triangle through x0 that no Lemma A charge bounds: the triples t024, t034,
t025 and t035, the cheaper of x2 and x3 per diagonal pair (mix04), and the plan keyed by (x1, x4)
(key14). They rank values by degree with ties broken at random, over:
- runs SEED RUN_MAX W:M...: random chain unions with hub runs of 2..RUN_MAX;
- spread SEED / shift SEED: shift families, chain c sending t to (t + s_c) // r;
- hard SEED W:N... / aligned SEED W:N...: connectors x1 joining w consecutive x0 to w values x2 a
  stride of w apart (consecutive when aligned), each x4's parents meeting a connector's x2 once;
- search SEED W N TRIALS SPREAD: random hub translations, ranked by their cheapest plan;
- misaligned SEED W:N[:F5]...: each diagonal pair (x0, x4) joined by w paths through w distinct x2
  and one path back, costed met in the middle at x4, with every balanced diagonal's pair count
  (pairsDD) and the cheapest junction's fan-in on each of its halves (halfDD); F5 = 2 puts x3
  above the tops in degree, F5 = 8 below them.
"""
import collections
import random
import sys

MARKS = 'OIOOIOII'


def o_relation(rng, n_src, n_dst, w, run_max):
    """A union of w chains from n_src hubs to n_dst targets, each hub owning runs of 2..run_max
    consecutive targets per chain, the chain's start shifted at random."""
    rel = set()
    for _ in range(w):
        hub = 0
        t = rng.randrange(run_max)
        while hub < n_src and t < n_dst:
            for _step in range(rng.randint(2, run_max)):
                if t >= n_dst:
                    break
                rel.add((hub, t))
                t += 1
            hub += 1
    return rel


def i_relation(rng, n_src, n_dst, w, run_max):
    """The mirror: each source sends one tuple per chain, each hub receiving runs of 2..run_max."""
    return {(s, h) for h, s in o_relation(rng, n_dst, n_src, w, run_max)}


def instance(rng, w, m, run_max):
    """Eight relations with the residue's marks over domains of m values."""
    rels = []
    for mark in MARKS:
        maker = o_relation if mark == 'O' else i_relation
        rels.append(maker(rng, m, m, w, run_max))
    return rels


def shift_instance(rng, w, n, r, spread):
    """A shift family: domain sizes follow the marks (an O step multiplies by r, an I step divides),
    and chain c of each relation sends a target t to the hub (t + s_c) // r, its shifts s_c spread
    evenly over [0, r) or drawn at random. Every hub of a domain has one degree."""
    sizes = [n]
    for mark in MARKS[:-1]:
        sizes.append(sizes[-1] * r if mark == 'O' else sizes[-1] // r)
    rels = []
    for i, mark in enumerate(MARKS):
        src, dst = sizes[i], sizes[(i + 1) % len(MARKS)]
        shifts = ([c * r // w for c in range(w)] if spread
                  else [rng.randrange(r) for _ in range(w)])
        if mark == 'O':
            rels.append({(((t + s) // r) % src, t) for t in range(dst) for s in shifts})
        else:
            rels.append({(t, ((t + s) // r) % dst) for t in range(src) for s in shifts})
    return rels


def design_instance(n, r, qs):
    """Relation i's chains send a target t to the hub t // r + q for each translation q in qs[i]:
    runs of r, the chains apart by whole hubs. Domain sizes follow the marks as in a shift family."""
    sizes = [n]
    for mark in MARKS[:-1]:
        sizes.append(sizes[-1] * r if mark == 'O' else sizes[-1] // r)
    rels = []
    for i, mark in enumerate(MARKS):
        src, dst = sizes[i], sizes[(i + 1) % len(MARKS)]
        if mark == 'O':
            rels.append({((t // r + q) % src, t) for t in range(dst) for q in qs[i]})
        else:
            rels.append({(t, (t // r + q) % dst) for t in range(src) for q in qs[i]})
    return rels


def hard_design(w, r, aligned):
    """The candidate hard family: connectors x1 join w consecutive x0 and w values x2 a stride of
    w apart (consecutive when aligned); x4's w parents x3 lie r apart, so their x2 are w consecutive
    values, meeting a misaligned connector's x2 once; the C window fans out by 1, w and w^2."""
    span = range(w)
    return [[c for c in span], [c if aligned else c * w for c in span], [0],
            [c * r for c in span], [0], [c for c in span], [c * w for c in span],
            [c * w * w for c in span]]


def misaligned_instance(w, n, f5=2, f4=2):
    """The candidate hard family as hub maps, K = w^2 (n a multiple of K), f5 even, F7 the least
    multiple of f5 / 2 at least 2 w^2 + w and f4 + f5 - 1, and F3 = 2 f4 F7 / f5:
    - E0: chain c sends x1 to v = x1 // 2 + c K, so each top's w runs of two connectors sit K apart;
    - E1: chain c' sends x1 to x1 // 2K + c' w, so the run of chain c reaches v // K - c + c' w;
    - E2: x3 to x3 // K; E3: chain c3 sends x4 to x4 // F3 + c3 K, so x4's parents have the w
      consecutive x2 g + c3, g = x4 // (K F3), and a run of chain c meets them once;
    - E4..E7: runs of f4, f5, 2 and F7 translated so that x4 reaches the tops x4 // F3 - o for
      every o < w^4 once, o = c5 + c6 w + c4 w^2 + c7 w^3.
    Tops have degree 2 w + w F7, above every x2 (2 w^3 + w^2), x5 (w (f4 + f5)) and x4 (2 w); x3
    has degree 1 + w F3, above the tops when f4 = f5 = 2 and below them when f5 = 8. With f4 past
    2 w^2 + w - f5, x5 ranks above x2 while x2's skeleton reach grows with F3."""
    k2, step = w * w, max(1, f5 // 2)
    f7 = -(-max(2 * k2 + w, f4 + f5 - 1) // step) * step
    f3 = 2 * f4 * f7 // f5
    sizes = [n, 2 * n, n // k2, n, f3 * n, f3 * n // f4, f3 * n * f5 // f4, f7 * n]
    span = range(w)
    rels = [
        {(((x1 // 2) + c * k2) % sizes[0], x1) for x1 in range(sizes[1]) for c in span},
        {(x1, ((x1 // (2 * k2)) + c * w) % sizes[2]) for x1 in range(sizes[1]) for c in span},
        {((x3 // k2) % sizes[2], x3) for x3 in range(sizes[3])},
        {(((x4 // f3) + c * k2) % sizes[3], x4) for x4 in range(sizes[4]) for c in span},
        {(x4, ((x4 // f4) - c * k2 * f3 // f4) % sizes[5]) for x4 in range(sizes[4])
         for c in span},
        {(((x6 // f5) + c * 2 * f7 // f5) % sizes[5], x6) for x6 in range(sizes[6])
         for c in span},
        {(x6, ((x6 // 2) - c * w * f7) % sizes[7]) for x6 in range(sizes[6]) for c in span},
        {(x7, ((x7 // f7) - c * w ** 3) % sizes[0]) for x7 in range(sizes[7]) for c in span}]
    return rels


def middle_split(w, n, f5, f4, rng, tops):
    """The residue's cycles from sampled tops split by Lemma E's dichotomy on their A-pair: with
    (x0, x1) in E0 chain c and (x1, x2) in E1 chain c', the pair is middle when x0's c-run lies
    strictly inside x2's c'-run, else extreme. Costs per top-keyed part: the diagonal (x0, x4)
    with junctions x2 and x5 on extreme cycles, and on middle cycles the same diagonal and the
    pairs (x0, x5) with junction x2, whose sum over keys counts the middle valley triangles."""
    rels = misaligned_instance(w, n, f5, f4)
    k2 = w * w
    size0, size2 = n, n // k2
    run0 = {(c, x1): ((x1 // 2) + c * k2) % size0 for x1 in range(2 * n) for c in range(w)}
    run1 = {(c, x1): ((x1 // (2 * k2)) + c * w) % size2 for x1 in range(2 * n) for c in range(w)}
    spans0, spans1 = collections.defaultdict(list), collections.defaultdict(list)
    for (c, x1), x0 in run0.items():
        spans0[(c, x0)].append(x1)
    for (c, x1), x2 in run1.items():
        spans1[(c, x2)].append(x1)

    def inside(a, b):
        return min(b) < min(a) and max(a) < max(b)

    k = len(rels)
    fwd = [collections.defaultdict(list) for _ in range(k)]
    rev = [collections.defaultdict(list) for _ in range(k)]
    deg = collections.Counter()
    for i, rel in enumerate(rels):
        for x, y in rel:
            fwd[i][x].append(y)
            rev[i][y].append(x)
            deg[(i, x)] += 1
            deg[((i + 1) % k, y)] += 1
    prio = {key: rng.random() for key in deg}

    def rank(i, x):
        return (deg[(i, x)], prio[(i, x)])

    cells = {name: collections.defaultdict(lambda: (set(), set()))
             for name in ('ext04', 'mid04', 'mid05')}
    count = collections.Counter()
    for v in tops:
        top = rank(0, v)
        back = collections.defaultdict(list)
        for x7 in rev[7].get(v, ()):
            for x6 in rev[6].get(x7, ()):
                for x5 in rev[5].get(x6, ()):
                    if rank(5, x5) < top:
                        for x4 in rev[4].get(x5, ()):
                            back[x4].append(x5)
        for c in range(w):
            for x1 in spans0.get((c, v), ()):
                for c2 in range(w):
                    x2 = run1[(c2, x1)]
                    if rank(2, x2) >= top:
                        continue
                    middle = inside(spans0[(c, v)], spans1[(c2, x2)])
                    for x3 in fwd[2].get(x2, ()):
                        for x4 in fwd[3].get(x3, ()):
                            if rank(4, x4) >= rank(2, x2):
                                continue
                            for x5 in back.get(x4, ()):
                                count['mid' if middle else 'ext'] += 1
                                if middle:
                                    cells['mid04'][(v, x4)][0].add(x2)
                                    cells['mid04'][(v, x4)][1].add(x5)
                                    cells['mid05'][(v, x5)][0].add(x2)
                                else:
                                    cells['ext04'][(v, x4)][0].add(x2)
                                    cells['ext04'][(v, x4)][1].add(x5)
    out = {'cycExt': count['ext'], 'cycMid': count['mid']}
    for name, cell in cells.items():
        out[f'keys_{name}'] = len(cell)
        out[f'cost_{name}'] = sum(len(a) + len(b) for a, b in cell.values())
    return sum(len(rel) for rel in rels), out


def mitm_costs(rels, rng, tops=None):
    """The plan costs of plan_costs, met in the middle at x4 without listing the cycles: each top's
    paths to x4 joined with the paths from x4 back to it, ranks as in residue_cycles. Given tops,
    only their cycles are costed, so only the counts keyed by a top (pairs04, half04, t024, t034,
    mix04, t025, t035) stand for the whole on a family invariant under shifting the tops."""
    k = len(rels)
    fwd = [collections.defaultdict(list) for _ in range(k)]
    deg = collections.Counter()
    for i, rel in enumerate(rels):
        for a, b in rel:
            fwd[i][a].append(b)
            deg[(i, a)] += 1
            deg[((i + 1) % k, b)] += 1
    prio = {key: rng.random() for key in deg}

    def rank(i, a):
        return (deg[(i, a)], prio[(i, a)])

    rev = [collections.defaultdict(list) for _ in range(k)]
    for i, rel in enumerate(rels):
        for a, b in rel:
            rev[i][b].append(a)

    def back_paths(v):
        """The paths x4, x5, x6, x7 back into v, grouped by x4."""
        out = collections.defaultdict(list)
        for x7 in rev[7].get(v, ()):
            for x6 in rev[6].get(x7, ()):
                for x5 in rev[5].get(x6, ()):
                    for x4 in rev[4].get(x5, ()):
                        out[x4].append((x5, x6, x7))
        return out
    cycles, pairs, t024, t034, mix = 0, 0, 0, 0, 0
    t025, t035 = set(), set()
    key14 = collections.defaultdict(lambda: (set(), set()))
    diag = {d: collections.defaultdict(lambda: ([set(), set(), set()], [set(), set(), set()]))
            for d in (15, 26, 37)}
    half04 = 0
    for v in (list(fwd[0]) if tops is None else tops):
        top = rank(0, v)
        ends = collections.defaultdict(list)
        for x1 in fwd[0][v]:
            for x2 in fwd[1].get(x1, ()):
                if rank(2, x2) >= top:
                    continue
                for x3 in fwd[2].get(x2, ()):
                    for x4 in fwd[3].get(x3, ()):
                        if rank(4, x4) < rank(2, x2):
                            ends[x4].append((x1, x2, x3))
        back = back_paths(v)
        for x4, lefts in ends.items():
            rights = [r for r in back.get(x4, ()) if rank(5, r[0]) < top]
            if not rights:
                continue
            cycles += len(lefts) * len(rights)
            pairs += 1
            x2s = {x2 for _, x2, _ in lefts}
            x3s = {x3 for _, _, x3 in lefts}
            t024 += len(x2s)
            t034 += len(x3s)
            mix += min(len(x2s), len(x3s))
            for x1, x2, x3 in lefts:
                key14[(x1, x4)][0].add(v)
                key14[(x1, x4)][1].add(x2)
                for x5, _, _ in rights:
                    t025.add((v, x2, x5))
                    t035.add((v, x3, x5))
            half04 += (min(len({p[j] for p in lefts}) for j in range(3))
                       + min(len({r[j] for r in rights}) for j in range(3)))
            if tops is not None:
                continue
            for d, at in ((15, 0), (26, 1), (37, 2)):
                for left in lefts:
                    for right in rights:
                        cycle = (v,) + left + (x4,) + right
                        sides = diag[d][(left[at], right[at])]
                        for j in range(3):
                            sides[0][j].add(cycle[at + 2 + j])
                            sides[1][j].add(cycle[(at + 6 + j) % 8])
    out = {
        'pairs04': pairs, 'half04': half04, 't024': t024, 't034': t034, 'mix04': mix,
        't025': len(t025), 't035': len(t035),
        'key14': sum(len(a) + len(b) for a, b in key14.values())}
    for d, cells in diag.items():
        out[f'pairs{d}'] = len(cells)
        out[f'half{d}'] = sum(min(map(len, a)) + min(map(len, b)) for a, b in cells.values())
    return cycles, out


def residue_costs(rels, w):
    k = len(rels)
    nxt = [collections.defaultdict(set) for _ in range(k)]
    deg = collections.Counter()
    for i, rel in enumerate(rels):
        for a, b in rel:
            nxt[i][a].add(b)
            deg[(i, a)] += 1
            deg[((i + 1) % k, b)] += 1
    n = sum(len(r) for r in rels)

    def below(i, a, j, b):
        return (deg[(i, a)], a) < (deg[(j, b)], b)

    pairs04, trip024, trip245, trip450 = set(), set(), set(), set()
    x4_of = collections.defaultdict(set)
    x5_of = collections.defaultdict(set)
    cycles = 0
    stack = [(0, (x0,)) for x0 in list(nxt[0])]
    while stack:
        i, path = stack.pop()
        if i == k:
            if path[-1] != path[0]:
                continue
            x = path
            if not (below(2, x[2], 0, x[0]) and below(5, x[5], 0, x[0])
                    and below(4, x[4], 2, x[2])):
                continue
            cycles += 1
            pairs04.add((x[0], x[4]))
            trip024.add((x[0], x[2], x[4]))
            trip245.add((x[2], x[4], x[5]))
            trip450.add((x[4], x[5], x[0]))
            x4_of[(x[0], x[2])].add(x[4])
            x5_of[(x[0], x[2])].add(x[5])
            continue
        for y in nxt[i].get(path[-1], ()):
            stack.append((i + 1, path + (y,)))
    peel = sum(min(len(x4_of[p]), len(x5_of[p])) for p in x4_of)
    scale = w ** 3 * n
    return n, cycles, {
        'pairs04': len(pairs04) / scale, 'trip024': len(trip024) / scale,
        'peel': peel / scale, 'cheap': (len(trip245) + len(trip450)) / scale}


def residue_cycles(rels, rng):
    """The residue's cycles, ranking a value by its degree, ties broken by a random priority."""
    k = len(rels)
    nxt = [collections.defaultdict(list) for _ in range(k)]
    deg = collections.Counter()
    for i, rel in enumerate(rels):
        for a, b in rel:
            nxt[i][a].append(b)
            deg[(i, a)] += 1
            deg[((i + 1) % k, b)] += 1
    prio = {key: rng.random() for key in deg}

    def rank(i, a):
        return (deg[(i, a)], prio[(i, a)])

    out = []
    stack = [(0, (x0,)) for x0 in list(nxt[0])]
    while stack:
        i, path = stack.pop()
        if i == k:
            x = path
            if (x[-1] == x[0] and rank(2, x[2]) < rank(0, x[0]) and rank(5, x[5]) < rank(0, x[0])
                    and rank(4, x[4]) < rank(2, x[2])):
                out.append(x[:k])
            continue
        for y in nxt[i].get(path[-1], ()):
            stack.append((i + 1, path + (y,)))
    return out


def plan_costs(cycles):
    """Costs of the pentagon plans on the residue's cycles: the expensive triangles (x0, x2, x4),
    (x0, x3, x4), (x0, x2, x5) and (x0, x3, x5); per diagonal pair (x0, x4) the cheaper of its x2 and
    x3 counts; and the plan keyed by (x1, x4), paying its x0 and its x2 counts per pair."""
    fib = collections.defaultdict(lambda: (set(), set()))
    key14 = collections.defaultdict(lambda: (set(), set()))
    t025, t035 = set(), set()
    for x in cycles:
        fib[(x[0], x[4])][0].add(x[2])
        fib[(x[0], x[4])][1].add(x[3])
        key14[(x[1], x[4])][0].add(x[0])
        key14[(x[1], x[4])][1].add(x[2])
        t025.add((x[0], x[2], x[5]))
        t035.add((x[0], x[3], x[5]))
    return {
        'pairs04': len(fib),
        't024': sum(len(a) for a, _ in fib.values()),
        't034': sum(len(b) for _, b in fib.values()),
        'mix04': sum(min(len(a), len(b)) for a, b in fib.values()),
        't025': len(t025), 't035': len(t035),
        'key14': sum(len(a) + len(b) for a, b in key14.values())}


def shift_main(rng, spread):
    print(f'res233a shift families ({"spread" if spread else "random"} shifts), costs over w^3 N')
    for w, n, r in ((2, 16, 4), (2, 32, 4), (3, 16, 6), (3, 32, 6), (4, 16, 8), (4, 32, 8)):
        rels = shift_instance(rng, w, n, r, spread)
        big_n = sum(len(rel) for rel in rels)
        cycles = residue_cycles(rels, rng)
        costs = plan_costs(cycles)
        scale = w ** 3 * big_n
        print(f'  w {w} n {n:>3} r {r} N {big_n:>7} cycles/w^3N {len(cycles) / scale:.3f} '
              + ' '.join(f'{name} {value / scale:.3f}' for name, value in costs.items()))


def hard_main(rng, aligned, cases):
    print(f'res233a hard design ({"aligned" if aligned else "misaligned"} connectors), '
          'costs over w^3 N')
    for w, n in cases:
        rels = design_instance(n, 2, hard_design(w, 2, aligned))
        big_n = sum(len(rel) for rel in rels)
        cycles = residue_cycles(rels, rng)
        costs = plan_costs(cycles)
        scale = w ** 3 * big_n
        print(f'  w {w} n {n:>5} N {big_n:>7} cycles/w^3N {len(cycles) / scale:.3f} '
              + ' '.join(f'{name} {value / scale:.3f}' for name, value in costs.items()))


def search_main(rng, w, n, trials, spread):
    """Random translation designs: each relation keeps 1 or w chains, translations drawn from
    [-spread, spread]. Ranked by the cheapest uniform plan, min(mix04, t025, t035, key14)."""
    plans = ('mix04', 't025', 't035', 'key14')
    best = []
    for _ in range(trials):
        qs = [sorted(rng.sample(range(-spread, spread + 1), rng.choice((1, w))))
              for _ in MARKS]
        rels = design_instance(n, 2, qs)
        big_n = sum(len(rel) for rel in rels)
        costs = plan_costs(residue_cycles(rels, rng))
        scale = w ** 3 * big_n
        best.append((min(costs[p] for p in plans) / scale, costs['pairs04'] / scale, qs))
    best.sort(reverse=True)
    print(f'w {w} n {n}: best designs by cheapest plan over w^3 N (pairs04 beside)')
    for cheapest, pairs, qs in best[:5]:
        print(f'  {cheapest:.4f} pairs04 {pairs:.4f} {qs}')


def runs_main(rng, run_max, cases):
    """Random chain unions with hub runs of 2..run_max, the residue's plans costed."""
    print(f'res233a random chain unions, runs 2..{run_max}, costs over w^3 N')
    for w, m in cases:
        rels = instance(rng, w, m, run_max)
        big_n = sum(len(rel) for rel in rels)
        cycles = residue_cycles(rels, rng)
        costs = plan_costs(cycles)
        scale = w ** 3 * big_n
        print(f'  w {w} m {m:>5} N {big_n:>7} cycles/w^3N {len(cycles) / scale:.3f} '
              + ' '.join(f'{name} {value / scale:.3f}' for name, value in costs.items()))


def misaligned_main(rng, cases):
    print('res233a misaligned family, costs over w^3 N (met at x4)')
    for case in cases:
        w, n, f5 = case if len(case) == 3 else case + (2,)
        rels = misaligned_instance(w, n, f5)
        big_n = sum(len(rel) for rel in rels)
        cycles, costs = mitm_costs(rels, rng)
        scale = w ** 3 * big_n
        print(f'  w {w} n {n:>5} f5 {f5} N {big_n:>8} cycles/w^3N {cycles / scale:.3f} '
              + ' '.join(f'{name} {value / scale:.3f}' for name, value in costs.items()))


def skeleton_split(rels, rng, tops=None, anchors2=None):
    """The residue's cycles split by the skeleton charge. The even skeleton (x0, x2, x4, x6) has
    edges A = (x0, x2) through x1, B' = (x2, x4) through x3 and S4 = (x6, x0) through x7; the
    skeleton rank t is t(x0) = deg_A + deg_S4, t(x2) = deg_A + deg_B', t(x4) = deg_B',
    t(x6) = deg_S4, ties broken at random. The diagonal (x0, x4) takes the cycles whose x2 is
    not the t-max of (x0, x2, x4), paying per key its x2 and its x5; the diagonal (x2, x6) takes
    the rest whose x5 ranks below x2 or x6 in degree, paying per key its x0 and its x5; F holds
    the remainder, costed like the second. Returns each part's cycles, keys and fan-ins, the
    parts named by their diagonals' positions (04, 26) and F. Given tops, only their
    cycles are split, and only the part cut at the diagonal (x0, x4), keyed by its top, stands
    for the whole."""
    k = len(rels)
    fwd = [collections.defaultdict(list) for _ in range(k)]
    rev = [collections.defaultdict(list) for _ in range(k)]
    deg = collections.Counter()
    for i, rel in enumerate(rels):
        for x, y in rel:
            fwd[i][x].append(y)
            rev[i][y].append(x)
            deg[(i, x)] += 1
            deg[((i + 1) % k, y)] += 1
    prio = {key: rng.random() for key in deg}

    def rank(i, x):
        return (deg[(i, x)], prio[(i, x)])

    def reach(i, x, table, step):
        """The values two steps from x at position i, forward or backward."""
        first = (i if step > 0 else i - 1) % k
        second = (i + 1 if step > 0 else i - 2) % k
        return {z for y in table[first].get(x, ()) for z in table[second].get(y, ())}

    def skel(i, x):
        if i == 0:
            return len(reach(0, x, fwd, 1)) + len(reach(0, x, rev, -1))
        if i == 2:
            return len(reach(2, x, rev, -1)) + len(reach(2, x, fwd, 1))
        if i == 4:
            return len(reach(4, x, rev, -1))
        return len(reach(6, x, fwd, 1))

    memo = {}

    def t(i, x):
        if (i, x) not in memo:
            memo[(i, x)] = (skel(i, x), prio[(i, x)])
        return memo[(i, x)]

    parts = {name: collections.defaultdict(lambda: (set(), set())) for name in ('04', '26', 'F')}
    count = collections.Counter()

    def record(v, x2, x4, x5, x6):
        if not (t(2, x2) > t(0, v) and t(2, x2) > t(4, x4)):
            name, key, a, b = '04', (v, x4), x2, x5
        elif rank(5, x5) < rank(2, x2) or rank(5, x5) < rank(6, x6):
            name, key, a, b = '26', (x2, x6), v, x5
        else:
            name, key, a, b = 'F', (x2, x6), v, x5
        count[name] += 1
        parts[name][key][0].add(a)
        parts[name][key][1].add(b)

    for x2 in (anchors2 or ()):
        meet = collections.defaultdict(lambda: ([], []))
        for x3 in fwd[2].get(x2, ()):
            for x4 in fwd[3].get(x3, ()):
                if rank(4, x4) < rank(2, x2):
                    for x5 in fwd[4].get(x4, ()):
                        for x6 in fwd[5].get(x5, ()):
                            meet[x6][0].append((x4, x5))
        for x1 in rev[1].get(x2, ()):
            for v in rev[0].get(x1, ()):
                if rank(2, x2) < rank(0, v):
                    for x7 in rev[7].get(v, ()):
                        for x6 in rev[6].get(x7, ()):
                            meet[x6][1].append(v)
        for x6, (rights, lefts) in meet.items():
            for x4, x5 in rights:
                for v in lefts:
                    if rank(5, x5) < rank(0, v):
                        record(v, x2, x4, x5, x6)
    if anchors2 is not None:
        return {f'{kind}{name}': value for name in ('26', 'F')
                for kind, value in (('cyc', count[name]), ('keys', len(parts[name])),
                                    ('cost', sum(len(a) + len(b)
                                                 for a, b in parts[name].values())),
                                    ('far', sum(len(b) for _, b in parts[name].values())))}
    for v in (list(fwd[0]) if tops is None else tops):
        top = rank(0, v)
        ends = collections.defaultdict(list)
        for x1 in fwd[0][v]:
            for x2 in fwd[1].get(x1, ()):
                if rank(2, x2) >= top:
                    continue
                for x3 in fwd[2].get(x2, ()):
                    for x4 in fwd[3].get(x3, ()):
                        if rank(4, x4) < rank(2, x2):
                            ends[x4].append((x1, x2, x3))
        back = collections.defaultdict(list)
        for x7 in rev[7].get(v, ()):
            for x6 in rev[6].get(x7, ()):
                for x5 in rev[5].get(x6, ()):
                    if rank(5, x5) < top:
                        for x4 in rev[4].get(x5, ()):
                            back[x4].append((x5, x6, x7))
        for x4, lefts in ends.items():
            for _, x2, _ in lefts:
                for x5, x6, _ in back.get(x4, ()):
                    record(v, x2, x4, x5, x6)
    out = {}
    for name, cells in parts.items():
        out[f'cyc{name}'] = count[name]
        out[f'keys{name}'] = len(cells)
        out[f'cost{name}'] = sum(len(a) + len(b) for a, b in cells.values())
    return out


def diag_sampled(rels, rng, a, anchors):
    """A balanced diagonal's cost from sampled anchors x_a: each anchor's paths four steps on and
    four steps back met at x_(a+4), the residue's ranks checked on the joined cycle, and per key
    (x_a, x_(a+4)) the cheapest junction's fan-in on each half, as halfDD in mitm_costs. Returns
    the keys and that cost, summed over the anchors."""
    k = len(rels)
    fwd = [collections.defaultdict(list) for _ in range(k)]
    rev = [collections.defaultdict(list) for _ in range(k)]
    deg = collections.Counter()
    for i, rel in enumerate(rels):
        for x, y in rel:
            fwd[i][x].append(y)
            rev[i][y].append(x)
            deg[(i, x)] += 1
            deg[((i + 1) % k, y)] += 1
    prio = {key: rng.random() for key in deg}

    def rank(i, x):
        return (deg[(i, x)], prio[(i, x)])

    def walk(start, pos, step, table):
        paths = [(start,)]
        for s in range(4):
            i = (pos + s) % k if step > 0 else (pos - 1 - s) % k
            paths = [p + (y,) for p in paths for y in table[i].get(p[-1], ())]
        return paths

    keys, cost = 0, 0
    for anchor in anchors:
        meet = collections.defaultdict(lambda: ([], []))
        for p in walk(anchor, a, 1, fwd):
            meet[p[-1]][0].append(p)
        for p in walk(anchor, a, -1, rev):
            meet[p[-1]][1].append(p)
        for end, (lefts, rights) in meet.items():
            sides = ([set(), set(), set()], [set(), set(), set()])
            for left in lefts:
                for right in rights:
                    cycle = [None] * k
                    for j, x in enumerate(left):
                        cycle[(a + j) % k] = x
                    for j, x in enumerate(right):
                        cycle[(a - j) % k] = x
                    if not (rank(2, cycle[2]) < rank(0, cycle[0])
                            and rank(5, cycle[5]) < rank(0, cycle[0])
                            and rank(4, cycle[4]) < rank(2, cycle[2])):
                        continue
                    for j in range(3):
                        sides[0][j].add(left[1 + j])
                        sides[1][j].add(right[3 - j])
            if sides[0][0]:
                keys += 1
                cost += min(map(len, sides[0])) + min(map(len, sides[1]))
    return keys, cost


def diag_main(rng, cases):
    """The diagonals (x1, x5), (x2, x6) and (x3, x7) on the misaligned family from S anchors at
    the key's first position,
    a window whole periods long, scaled by the domain size over S."""
    print('res233a misaligned family, diagonals from sampled anchors, over w^3 N')
    for w, n, f5, s in cases:
        rels = misaligned_instance(w, n, f5)
        big_n = sum(len(rel) for rel in rels)
        sizes = [len({x for x, _ in rel}) for rel in rels]
        cells = []
        for a, period in ((1, 2 * w * w), (2, 1), (3, w * w)):
            count = min(max(s // period, 1), sizes[a] // period) * period
            keys, cost = diag_sampled(rels, rng, a, range(count))
            scale = w ** 3 * big_n * count / sizes[a]
            cells.append(f'pairs{a}{a + 4} {keys / scale:.3f} half{a}{a + 4} {cost / scale:.3f}')
        print(f'  w {w} n {n:>5} f5 {f5} N {big_n:>8} ' + ' '.join(cells))


def sampled_main(rng, cases):
    """The misaligned family's top-keyed costs from S consecutive tops in the middle of the
    domain, scaled by n / S: the family is invariant under shifting the tops by K."""
    print('res233a misaligned family, top-keyed costs from sampled tops, over w^3 N')
    keyed = ('pairs04', 'half04', 't024', 't034', 'mix04', 't025', 't035')
    for w, n, f5, s in cases:
        rels = misaligned_instance(w, n, f5)
        big_n = sum(len(rel) for rel in rels)
        start = (n // 2) // (w * w) * (w * w)
        cycles, costs = mitm_costs(rels, rng, list(range(start, start + s)))
        scale = w ** 3 * big_n * s / n
        print(f'  w {w} n {n:>5} f5 {f5} tops {s} N {big_n:>8} cycles/w^3N '
              f'{cycles / scale:.3f} '
              + ' '.join(f'{name} {costs[name] / scale:.3f}' for name in keyed))


def skeleton_main(rng, cases):
    print('res233a misaligned family split by the skeleton charge, over w^3 N')
    for case in cases:
        w, n, f5, f4, s = (case + (2, 2, 0)[len(case) - 2:])[:5]
        rels = misaligned_instance(w, n, f5, f4)
        big_n = sum(len(rel) for rel in rels)
        scale = w ** 3 * big_n
        if s:
            start = (n // 2) // (w * w) * (w * w)
            out = skeleton_split(rels, rng, list(range(start, start + s)))
            out = {name: value for name, value in out.items() if name.endswith('04')}
            scale = scale * s / n
        else:
            out = skeleton_split(rels, rng)
        print(f'  w {w} n {n:>5} f5 {f5} f4 {f4} N {big_n:>8} '
              + ' '.join(f'{name} {value / scale:.3f}' for name, value in out.items()))


def skeleton2_main(rng, cases):
    """The skeleton split's parts keyed by x2, from S anchors x2, scaled by n / (K S): the
    family is invariant under shifting x2 by one."""
    print('res233a misaligned family, skeleton parts keyed by x2 from sampled x2, over w^3 N')
    for w, n, f5, f4, s in cases:
        rels = misaligned_instance(w, n, f5, f4)
        big_n = sum(len(rel) for rel in rels)
        count = min(s, n // (w * w))
        out = skeleton_split(rels, rng, anchors2=range(count))
        scale = w ** 3 * big_n * count / (n // (w * w))
        print(f'  w {w} n {n:>5} f5 {f5} f4 {f4} N {big_n:>8} '
              + ' '.join(f'{name} {value / scale:.3f}' for name, value in out.items()
                         if not name.startswith('cyc')))


def middle_main(rng, cases):
    print('res233a misaligned family, extreme and middle A-pairs from sampled tops, over w^3 N')
    for w, n, f5, f4, s in cases:
        start = (n // 2) // (w * w) * (w * w)
        big_n, out = middle_split(w, n, f5, f4, rng, range(start, start + s))
        scale = w ** 3 * big_n * s / n
        print(f'  w {w} n {n:>5} f5 {f5} f4 {f4} N {big_n:>8} '
              + ' '.join(f'{name} {value / scale:.3f}' for name, value in out.items()))


def main():
    if len(sys.argv) > 1 and sys.argv[1] == 'middle':
        cases = [tuple(int(v) for v in case.split(':')) for case in sys.argv[3:]]
        middle_main(random.Random(int(sys.argv[2])), cases)
        return
    if len(sys.argv) > 1 and sys.argv[1] == 'skeleton2':
        cases = [tuple(int(v) for v in case.split(':')) for case in sys.argv[3:]]
        skeleton2_main(random.Random(int(sys.argv[2])), cases)
        return
    if len(sys.argv) > 1 and sys.argv[1] == 'skeleton':
        cases = [tuple(int(v) for v in case.split(':')) for case in sys.argv[3:]]
        skeleton_main(random.Random(int(sys.argv[2])), cases)
        return
    if len(sys.argv) > 1 and sys.argv[1] == 'diagonals':
        cases = [tuple(int(v) for v in case.split(':')) for case in sys.argv[3:]]
        diag_main(random.Random(int(sys.argv[2])), cases)
        return
    if len(sys.argv) > 1 and sys.argv[1] == 'sampled':
        cases = [tuple(int(v) for v in case.split(':')) for case in sys.argv[3:]]
        sampled_main(random.Random(int(sys.argv[2])), cases)
        return
    if len(sys.argv) > 1 and sys.argv[1] == 'misaligned':
        cases = [tuple(int(v) for v in case.split(':')) for case in sys.argv[3:]]
        misaligned_main(random.Random(int(sys.argv[2])), cases)
        return
    if len(sys.argv) > 1 and sys.argv[1] == 'runs':
        cases = [tuple(int(v) for v in case.split(':')) for case in sys.argv[4:]]
        runs_main(random.Random(int(sys.argv[2])), int(sys.argv[3]), cases)
        return
    if len(sys.argv) > 1 and sys.argv[1] == 'search':
        w, n, trials, spread = (int(v) for v in sys.argv[3:7])
        search_main(random.Random(int(sys.argv[2])), w, n, trials, spread)
        return
    if len(sys.argv) > 1 and sys.argv[1] in ('hard', 'aligned'):
        cases = [tuple(int(v) for v in case.split(':')) for case in sys.argv[3:]]
        hard_main(random.Random(int(sys.argv[2])), sys.argv[1] == 'aligned', cases)
        return
    if len(sys.argv) > 1 and sys.argv[1] in ('spread', 'shift'):
        shift_main(random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 8),
                   sys.argv[1] == 'spread')
        return
    rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 8)
    print('res233a residue, costs over w^3 N')
    for w in (2, 3, 4):
        for m in (24, 48):
            n, cycles, costs = residue_costs(instance(rng, w, m, 4), w)
            print(f'  w {w} m {m:>3} N {n:>6} cycles {cycles:>8} '
                  + ' '.join(f'{name} {value:.4f}' for name, value in costs.items()))


if __name__ == '__main__':
    main()
