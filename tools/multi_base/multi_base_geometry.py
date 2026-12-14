"""Checks of the geometry formed by several synchronized tracks inside one
base monoid lattice.

1. Subsystem cube. k tracks share only a clock letter T. For each set S of
   tracks, the kernel of the projection onto those tracks (the clock for
   the empty set) is computed on a complete finite slice of inputs and the
   predicted identities are tested: meet(S, U) = S | U, join(S, U) = S & U.
2. Local to global. Tracks are letter sets and each track's word is a
   permutation of its letters. Pairwise agreement on shared letters is
   compared with the existence of one global order, for sharing patterns
   labelled acyclic or cyclic by GYO reduction.
3. Cut types. Joint readings over a set of tracks are tested against the
   Cut law on the consistent cuts aligned on each set of tracks.
"""
import collections
import itertools
import random

TICK = 'T'


# 1. Subsystem cube.
def words_with_ticks(alpha, ticks, max_run):
    runs = [''.join(p) for n in range(max_run + 1)
            for p in itertools.product(alpha, repeat=n)]
    for parts in itertools.product(runs, repeat=ticks + 1):
        yield TICK.join(parts)


def slice_inputs(alphas, max_ticks, max_run):
    out = []
    for c in range(max_ticks + 1):
        per_track = [list(words_with_ticks(a, c, max_run)) for a in alphas]
        out += list(itertools.product(*per_track))
    return out


def partition(inputs, key):
    classes = collections.defaultdict(list)
    for x in inputs:
        classes[key(x)].append(x)
    return frozenset(frozenset(c) for c in classes.values())


def kernel(inputs, tracks):
    order = sorted(tracks)
    return partition(inputs, lambda x: (x[0].count(TICK),
                                        tuple(x[i] for i in order)))


def meet(p, q):
    index_q = {x: i for i, c in enumerate(q) for x in c}
    classes = collections.defaultdict(list)
    for i, c in enumerate(p):
        for x in c:
            classes[(i, index_q[x])].append(x)
    return frozenset(frozenset(c) for c in classes.values())


def join(p, q):
    parent = {}

    def find(x):
        root = x
        while parent.get(root, root) != root:
            root = parent[root]
        while parent.get(x, x) != root:
            parent[x], x = root, parent[x]
        return root

    for part in (p, q):
        for c in part:
            first = next(iter(c))
            for x in c:
                ra, rb = find(first), find(x)
                if ra != rb:
                    parent[rb] = ra
    classes = collections.defaultdict(list)
    for c in p:
        for x in c:
            classes[find(x)].append(x)
    return frozenset(frozenset(c) for c in classes.values())


def check_cube(alphas, max_ticks, max_run):
    inputs = slice_inputs(alphas, max_ticks, max_run)
    k = len(alphas)
    subsets = [frozenset(s) for n in range(k + 1)
               for s in itertools.combinations(range(k), n)]
    kern = {s: kernel(inputs, s) for s in subsets}
    distinct = len(set(kern.values()))
    meet_bad = join_bad = 0
    for s, u in itertools.product(subsets, repeat=2):
        if meet(kern[s], kern[u]) != kern[s | u]:
            meet_bad += 1
        if join(kern[s], kern[u]) != kern[s & u]:
            join_bad += 1
    return len(inputs), len(subsets), distinct, meet_bad, join_bad


# 2. Local to global.
def gyo_acyclic(edges):
    edges = [set(e) for e in edges]
    changed = True
    while changed and len(edges) > 1:
        changed = False
        counts = collections.Counter(v for e in edges for v in e)
        for e in edges:
            lone = {v for v in e if counts[v] == 1}
            if lone:
                e -= lone
                changed = True
        kept = []
        for i, e in enumerate(edges):
            covered = any(i != j and e <= f and (e != f or i > j)
                          for j, f in enumerate(edges))
            if not e or covered:
                changed = True
            else:
                kept.append(e)
        edges = kept
    return len(edges) <= 1


def pairwise_ok(tracks, words):
    for (t1, w1), (t2, w2) in itertools.combinations(zip(tracks, words), 2):
        shared = t1 & t2
        if [c for c in w1 if c in shared] != [c for c in w2 if c in shared]:
            return False
    return True


def glues(tracks, words):
    letters = sorted(set().union(*tracks))
    for order in itertools.permutations(letters):
        if all([c for c in order if c in t] == list(w)
               for t, w in zip(tracks, words)):
            return True
    return False


def check_local_to_global(patterns):
    rows = []
    for name, spec in patterns:
        tracks = [frozenset(t) for t in spec]
        choices = [[''.join(p) for p in itertools.permutations(sorted(t))]
                   for t in tracks]
        local = glued = 0
        for words in itertools.product(*choices):
            if pairwise_ok(tracks, words):
                local += 1
                glued += glues(tracks, words)
        rows.append((name, ' '.join(spec), gyo_acyclic(tracks), local, glued))
    return rows


# 3. Cut types.
def random_track(rng, alpha, ticks):
    parts = [''.join(rng.choice(alpha) for _ in range(rng.randint(0, 2)))
             for _ in range(ticks + 1)]
    return TICK.join(parts)


def consistent_cuts(ws):
    prefix = [[w[:i].count(TICK) for i in range(len(w) + 1)] for w in ws]
    ranges = [range(len(w) + 1) for w in ws]
    return [cut for cut in itertools.product(*ranges)
            if len({prefix[t][i] for t, i in enumerate(cut)}) == 1]


def aligned(ws, cut, tracks):
    if not tracks:
        return True
    at_start = all(cut[t] == 0 or ws[t][cut[t] - 1] == TICK for t in tracks)
    at_end = all(cut[t] == len(ws[t]) for t in tracks)
    return at_start or at_end


def cross(sets):
    return frozenset(itertools.product(*sets))


def joint_naive(tracks):
    def of(ws):
        segs = [ws[t].split(TICK) for t in tracks]
        return frozenset(tup for interval in zip(*segs)
                         for tup in itertools.product(*interval))
    return of, lambda a, b: a | b


def joint_edges(tracks):
    def of(ws):
        segs = [ws[t].split(TICK) for t in tracks]
        if len(segs[0]) == 1:
            return ('open', tuple(frozenset(s[0]) for s in segs))
        closed = frozenset(tup for interval in zip(*(s[1:-1] for s in segs))
                           for tup in itertools.product(*interval))
        return ('ticked', tuple(frozenset(s[0]) for s in segs), closed,
                tuple(frozenset(s[-1]) for s in segs))

    def join_v(left, right):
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
    return of, join_v


def law_holds(of, join_v, ws, cuts):
    whole = of(ws)
    for cut in cuts:
        left = tuple(w[:i] for w, i in zip(ws, cut))
        right = tuple(w[i:] for w, i in zip(ws, cut))
        if join_v(of(left), of(right)) != whole:
            return False
    return True


def check_cut_types(rng, trials):
    alphas = ('xy', 'pq', 'uv')
    k = len(alphas)
    families = [frozenset(s) for n in range(k + 1)
                for s in itertools.combinations(range(k), n)]
    readings = {'joint on {0,1}': (0, 1), 'joint on {0,1,2}': (0, 1, 2)}
    fails = {(r, f): 0 for r in readings for f in families}
    edge_fails = {r: 0 for r in readings}
    inputs = []
    for _ in range(trials):
        ticks = rng.randint(0, 3)
        inputs.append(tuple(random_track(rng, a, ticks) for a in alphas))
    for ws in inputs:
        cuts = consistent_cuts(ws)
        for rname, tracks in readings.items():
            of, jn = joint_naive(tracks)
            for fam in families:
                fam_cuts = [c for c in cuts if aligned(ws, c, fam)]
                if not law_holds(of, jn, ws, fam_cuts):
                    fails[(rname, fam)] += 1
            of_e, jn_e = joint_edges(tracks)
            if not law_holds(of_e, jn_e, ws, cuts):
                edge_fails[rname] += 1
    return families, readings, fails, edge_fails


def fmt(s):
    return '{' + ','.join(str(i) for i in sorted(s)) + '}'


def main():
    print('1. Subsystem cube, tracks sharing only a clock (complete slice):')
    for alphas in (('xy', 'pq', 'uv'), ('x', 'p', 'u', 'm')):
        n, subsets, distinct, mb, jb = check_cube(alphas, 1, 1)
        print(f'  k={len(alphas)}: {n} inputs, {subsets} subsystems, '
              f'{distinct} distinct kernels; meet = union fails {mb}, '
              f'join = intersection fails {jb} of {subsets * subsets} pairs')

    print('\n2. Pairwise agreement against one global order:')
    patterns = [
        ('chain', ['ab', 'bc', 'cd']),
        ('star', ['abc', 'ad', 'be']),
        ('wide path', ['abc', 'bcd', 'cde']),
        ('triangle', ['ab', 'bc', 'ca']),
        ('filled triangle', ['abz', 'bcz', 'caz']),
        ('square', ['ab', 'bc', 'cd', 'da']),
    ]
    for name, spec, acyclic, local, glued in check_local_to_global(patterns):
        kind = 'acyclic' if acyclic else 'cyclic '
        print(f'  {name:<16} {spec:<16} {kind}  pairwise-consistent {local:>4}, '
              f'globally glued {glued:>4}, stuck {local - glued}')

    print('\n3. Cut types, 3 tracks with a clock, 300 random inputs:')
    families, readings, fails, edge_fails = check_cut_types(random.Random(7), 300)
    header = '  cuts aligned on: ' + ' '.join(f'{fmt(f):>9}' for f in families)
    print(header)
    for rname in readings:
        cells = ' '.join(f'{("pass" if fails[(rname, f)] == 0 else str(fails[(rname, f)]) + " bad"):>9}'
                         for f in families)
        print(f'  {rname:<16} {cells}')
    for rname in readings:
        verdict = 'passes' if edge_fails[rname] == 0 else f'FAILS on {edge_fails[rname]}'
        print(f'  {rname} with edges, every consistent cut: {verdict}')


if __name__ == '__main__':
    main()
