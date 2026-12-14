"""Random-cut checks for a lattice over several synchronized base monoids.

Model: two tracks, each with its own alphabet, synchronized by a shared
tick letter T. An input is a pair of words whose tick counts agree, which
is an element of the trace monoid over the distributed alphabet
({x, y, T}, {P, Q, T}): letters of different tracks commute, T is shared.
A consistent cut splits track 1 at i and track 2 at j where both prefixes
hold the same number of ticks.

Each reading is a pair (of, join). `of` evaluates a piece directly from
its content; the Cut law holds when join(of(left), of(right)) == of(whole)
at every cut tested.
"""
import itertools
import random
from fractions import Fraction

TICK = 'T'
ALPHA_1 = 'xy'
ALPHA_2 = 'PQ'


def random_track(rng, alpha, ticks):
    out = []
    for k in range(ticks + 1):
        out += [rng.choice(alpha) for _ in range(rng.randint(0, 3))]
        if k < ticks:
            out.append(TICK)
    return ''.join(out)


def consistent_cuts(w1, w2):
    t1 = [w1[:i].count(TICK) for i in range(len(w1) + 1)]
    t2 = [w2[:j].count(TICK) for j in range(len(w2) + 1)]
    return [(i, j) for i in range(len(w1) + 1) for j in range(len(w2) + 1)
            if t1[i] == t2[j]]


def tick_cuts(w1, w2):
    """Consistent cuts that sit at the start of an interval in both tracks."""
    def starts(w):
        return [i for i in range(len(w) + 1) if i == 0 or w[i - 1] == TICK]
    s1, s2 = starts(w1), starts(w2)
    return list(zip(s1, s2)) + [(len(w1), len(w2))]


def first_broken_cut(of, join, w1, w2, cuts):
    whole = of(w1, w2)
    for i, j in cuts:
        if join(of(w1[:i], w2[:j]), of(w1[i:], w2[j:])) != whole:
            return (i, j)
    return None


# Readings of one track, pulled back to the pair.
def count_x(w1, w2):
    return w1.count('x')


def present_2(w1, w2):
    return frozenset(c for c in w2 if c != TICK)


def ticks_seen_by_both(w1, w2):
    a, b = w1.count(TICK), w2.count(TICK)
    assert a == b, 'a consistent piece holds the same ticks on both tracks'
    return a


# A joint reading: letter pairs that share an interval.
def cooccur_naive(w1, w2):
    segs1, segs2 = w1.split(TICK), w2.split(TICK)
    return frozenset((a, b) for s1, s2 in zip(segs1, segs2)
                     for a in s1 for b in s2)


# The same reading with its value extended by the open interval at each
# edge, so a cut inside an interval can be glued back together.
def cooccur_edges(w1, w2):
    segs1, segs2 = w1.split(TICK), w2.split(TICK)
    if len(segs1) == 1:
        return ('open', frozenset(segs1[0]), frozenset(segs2[0]))
    closed = frozenset((a, b) for s1, s2 in zip(segs1[1:-1], segs2[1:-1])
                       for a in s1 for b in s2)
    return ('ticked', frozenset(segs1[0]), frozenset(segs2[0]), closed,
            frozenset(segs1[-1]), frozenset(segs2[-1]))


def cross(s1, s2):
    return frozenset((a, b) for a in s1 for b in s2)


def cooccur_edges_join(left, right):
    if left[0] == 'open' and right[0] == 'open':
        return ('open', left[1] | right[1], left[2] | right[2])
    if left[0] == 'open':
        _, l1, l2, closed, t1, t2 = right
        return ('ticked', left[1] | l1, left[2] | l2, closed, t1, t2)
    if right[0] == 'open':
        _, l1, l2, closed, t1, t2 = left
        return ('ticked', l1, l2, closed, t1 | right[1], t2 | right[2])
    _, la1, la2, ca, ta1, ta2 = left
    _, lb1, lb2, cb, tb1, tb2 = right
    middle = cross(ta1 | lb1, ta2 | lb2)
    return ('ticked', la1, la2, ca | cb | middle, tb1, tb2)


def cooccur_readout(v):
    if v[0] == 'open':
        return cross(v[1], v[2])
    _, l1, l2, closed, t1, t2 = v
    return closed | cross(l1, l2) | cross(t1, t2)


def check_two_tracks(rng, trials):
    tally = {}

    def record(name, broken):
        ok, bad = tally.get(name, (0, 0))
        tally[name] = (ok + (broken is None), bad + (broken is not None))

    for _ in range(trials):
        ticks = rng.randint(0, 4)
        w1 = random_track(rng, ALPHA_1, ticks)
        w2 = random_track(rng, ALPHA_2, ticks)
        allc = consistent_cuts(w1, w2)
        tickc = tick_cuts(w1, w2)
        add = lambda a, b: a + b
        union = lambda a, b: a | b
        record('track 1 count_x, all consistent cuts',
               first_broken_cut(count_x, add, w1, w2, allc))
        record('track 2 presence, all consistent cuts',
               first_broken_cut(present_2, union, w1, w2, allc))
        record('shared tick count, all consistent cuts',
               first_broken_cut(ticks_seen_by_both, add, w1, w2, allc))
        record('joint co-occurrence, tick cuts only',
               first_broken_cut(cooccur_naive, union, w1, w2, tickc))
        record('joint co-occurrence, all consistent cuts',
               first_broken_cut(cooccur_naive, union, w1, w2, allc))
        record('joint co-occurrence with edges, all consistent cuts',
               first_broken_cut(cooccur_edges, cooccur_edges_join,
                                w1, w2, allc))
        readout_ok = cooccur_readout(cooccur_edges(w1, w2)) == \
            cooccur_naive(w1, w2)
        record('edge read-out equals co-occurrence of the whole',
               None if readout_ok else 'mismatch')
    return tally


def check_strictly_finer():
    """Equal per-track presence on both tracks, different co-occurrence."""
    def present_1(w1, w2):
        return frozenset(c for c in w1 if c != TICK)
    a, b = ('xTy', 'PTQ'), ('yTx', 'PTQ')
    same_pair = (present_1(*a), present_2(*a)) == (present_1(*b), present_2(*b))
    differ = cooccur_naive(*a) != cooccur_naive(*b)
    return same_pair, differ, sorted(cooccur_naive(*a)), sorted(cooccur_naive(*b))


def check_acting_track(rng, trials):
    """Track M carries multipliers a_t, track N carries inputs b_t, zipped
    step by step; the joint state is h_t = a_t h_(t-1) + b_t from h = 0."""
    def state(word):
        h = Fraction(0)
        for a, b in word:
            h = a * h + b
        return h

    def prod_a(word):
        p = Fraction(1)
        for a, _ in word:
            p *= a
        return p

    def sum_b(word):
        return sum((b for _, b in word), Fraction(0))

    def affine(word):
        return (prod_a(word), state(word))

    def affine_join(l, r):
        return (l[0] * r[0], r[0] * l[1] + r[1])

    tally = {'state alone, join +': 0, 'affine (semidirect) join': 0,
             'track M product alone': 0, 'trials': trials}
    for _ in range(trials):
        n = rng.randint(1, 7)
        word = [(Fraction(rng.randint(-3, 3), rng.randint(1, 3)),
                 Fraction(rng.randint(-5, 5), rng.randint(1, 4)))
                for _ in range(n)]
        for k in range(n + 1):
            l, r = word[:k], word[k:]
            if state(l) + state(r) != state(word):
                tally['state alone, join +'] += 1
                break
        for k in range(n + 1):
            l, r = word[:k], word[k:]
            if affine_join(affine(l), affine(r)) != affine(word):
                tally['affine (semidirect) join'] += 1
                break
        for k in range(n + 1):
            l, r = word[:k], word[k:]
            if prod_a(l) * prod_a(r) != prod_a(word):
                tally['track M product alone'] += 1
                break
    u = [(Fraction(2), Fraction(1)), (Fraction(1), Fraction(1))]
    v = [(Fraction(1), Fraction(1)), (Fraction(2), Fraction(1))]
    pair_equal = (prod_a(u), sum_b(u)) == (prod_a(v), sum_b(v))
    state_differs = state(u) != state(v)
    return tally, pair_equal, state_differs, state(u), state(v)


def check_three_track_cycle():
    """Tracks {a,b}, {b,c}, {c,a}: pairwise agreement on shared letters
    with no global order that projects onto all three."""
    tracks = [('ab', 'ab'), ('bc', 'bc'), ('ca', 'ca')]
    pairwise = True
    for (w1, s1), (w2, s2) in itertools.combinations(tracks, 2):
        shared = set(s1) & set(s2)
        if [c for c in w1 if c in shared] != [c for c in w2 if c in shared]:
            pairwise = False
    globals_found = []
    for order in itertools.permutations('abc'):
        g = ''.join(order)
        if all([c for c in g if c in s] == list(w) for w, s in tracks):
            globals_found.append(g)
    return pairwise, globals_found


def main():
    rng = random.Random(564)
    print('Two tracks synchronized by a shared tick, 400 random inputs:')
    for name, (ok, bad) in check_two_tracks(rng, 400).items():
        verdict = 'passes' if bad == 0 else f'FAILS on {bad} inputs'
        print(f'  {name:<55} {verdict}')

    same_pair, differ, ca, cb = check_strictly_finer()
    print('\nxTy|PTQ against yTx|PTQ:')
    print(f'  per-track presence pairs equal: {same_pair}')
    print(f'  co-occurrence differs: {differ}  {ca} vs {cb}')

    tally, pair_equal, state_differs, su, sv = check_acting_track(rng, 400)
    print(f'\nOne track acting on another, {tally["trials"]} random words:')
    for key in ('state alone, join +', 'affine (semidirect) join',
                'track M product alone'):
        bad = tally[key]
        verdict = 'passes' if bad == 0 else f'FAILS on {bad} words'
        print(f'  {key:<55} {verdict}')
    print(f'  direct pair (prod a, sum b) equal for two words: {pair_equal}; '
          f'their states differ: {state_differs} ({su} vs {sv})')

    pairwise, found = check_three_track_cycle()
    print('\nThree tracks {a,b} {b,c} {c,a} holding ab, bc, ca:')
    print(f'  pairwise agreement on shared letters: {pairwise}')
    print(f'  global orders projecting onto all three: {found or "none"}')


if __name__ == '__main__':
    main()
