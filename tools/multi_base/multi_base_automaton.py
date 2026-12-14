"""Joint readings over one ordered input as a weighted automaton.

A pattern is a list of relations; relation i is the letter i carrying a
tuple of channels. A joint tuple gives every channel an interval index so
that each relation has an event of its letter in the cell its channels'
intervals cut out. The sweep keeps, per state, which relations are placed
and which relations have already seen an event in their current cell. A
tick of channel c kills any state in which some but not all relations
carrying c are placed, and clears the cell flags of those relations. A
relation is placed only at the first event of its cell, so each distinct
joint tuple is one accepted run.

  sweep     counts against a relational join, and sweep work against input
            length, for six sharing patterns and two schedules.
  pyramid   transfer matrices kept per chunk in a Pyramid: span counts in
            logarithmically many products against direct relational counts,
            and node products against matrices stepped over the whole span.
  factor    the same automaton over unions and products of event atoms, so
            each state carries a factorized set of partial matches: size
            against the flat set, expansion against the relational set, and
            the Cut law as a union over the states at a cut of left partial
            matches times right completions.
"""
import collections
import math
import random
import sys

import numpy as np

PATTERNS = {
    'path': [(0, 1), (1, 2), (2, 3)],
    'triangle': [(0, 1), (1, 2), (2, 0)],
    'square': [(0, 1), (1, 2), (2, 3), (3, 0)],
    'pentagon': [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)],
    'three-way channel': [(0, 1), (0, 2), (0, 3), (1, 2, 3)],
    'K4 edges': [(0, 1, 2), (0, 3, 4), (1, 3, 5), (2, 4, 5)],
}


def channels_of(pattern):
    return sorted({c for chs in pattern for c in chs})


def carry_masks(pattern):
    carry = collections.defaultdict(int)
    for i, chs in enumerate(pattern):
        for c in chs:
            carry[c] |= 1 << i
    return carry


def uniform(step, n, count):
    return [1] * count


def rotating_idle(step, n, count):
    w = [3] * count
    w[(step // max(1, n // 8)) % count] = 0
    return w


def alternating_pairs(step, n, count):
    w = [3] * count
    phase = (step // max(1, n // 8)) % 4
    if phase == 0:
        w[0] = w[2 % count] = 0
    elif phase == 2:
        w[1 % count] = w[3 % count] = 0
    return w


def gen_events(rng, pattern, n, schedule):
    k = len(pattern)
    chans = channels_of(pattern)
    out = []
    for step in range(n):
        weights = [1] * k + list(schedule(step, n, len(chans)))
        j = rng.choices(range(k + len(chans)), weights=weights)[0]
        out.append(('L', j) if j < k else ('T', chans[j - k]))
    return out


def sweep(pattern, events):
    carry = carry_masks(pattern)
    states = {(0, 0): 1}
    work = 0
    for kind, x in events:
        new = collections.defaultdict(int)
        if kind == 'T':
            m = carry[x]
            for (pl, us), cnt in states.items():
                work += 1
                p = pl & m
                if p and p != m:
                    continue
                new[(pl, us & ~m)] += cnt
        else:
            bit = 1 << x
            for (pl, us), cnt in states.items():
                work += 1
                new[(pl, us | bit)] += cnt
                if not pl & bit and not us & bit:
                    new[(pl | bit, us | bit)] += cnt
        states = new
    full = (1 << len(pattern)) - 1
    return sum(c for (pl, _), c in states.items() if pl == full), work


def relations_of(pattern, events):
    counters = collections.defaultdict(int)
    rels = [set() for _ in pattern]
    for kind, x in events:
        if kind == 'T':
            counters[x] += 1
        else:
            rels[x].add(tuple(counters[c] for c in pattern[x]))
    return rels


def relational(pattern, rels, collect=False):
    """Distinct channel assignments consistent with every relation."""
    remaining = set(range(len(pattern)))
    bound, seq = set(), []
    while remaining:
        nxt = max(remaining, key=lambda i: (len(set(pattern[i]) & bound),
                                            -len(rels[i])))
        remaining.remove(nxt)
        keys = tuple(c for c in pattern[nxt] if c in bound)
        idx = collections.defaultdict(list)
        for tup in rels[nxt]:
            idx[tuple(v for c, v in zip(pattern[nxt], tup) if c in bound)].append(tup)
        seq.append((nxt, keys, idx))
        bound |= set(pattern[nxt])
    chans = channels_of(pattern)
    found = [] if collect else None

    def rec(pos, binding):
        if pos == len(seq):
            if collect:
                found.append(tuple(binding[c] for c in chans))
            return 1
        i, keys, idx = seq[pos]
        total = 0
        for tup in idx.get(tuple(binding[c] for c in keys), ()):
            nb = dict(binding)
            for c, v in zip(pattern[i], tup):
                nb[c] = v
            total += rec(pos + 1, nb)
        return total

    count = rec(0, {})
    return (count, set(found)) if collect else count


def slope(xs, ys):
    lx = [math.log(x) for x in xs]
    ly = [math.log(max(1, y)) for y in ys]
    mx, my = sum(lx) / len(lx), sum(ly) / len(ly)
    return sum((a - mx) * (b - my) for a, b in zip(lx, ly)) / \
        sum((a - mx) ** 2 for a in lx)


def part_sweep():
    rng = random.Random(53)
    print('Sweep against relational join; work in state visits.')
    for name, pattern in PATTERNS.items():
        for sname, sched in (('uniform', uniform), ('rotating idle', rotating_idle)):
            agree = True
            for _ in range(3):
                ev = gen_events(rng, pattern, 2048, sched)
                agree = agree and sweep(pattern, ev)[0] == \
                    relational(pattern, relations_of(pattern, ev))
            sizes, works, counts = (2048, 8192, 32768), [], []
            for n in sizes:
                ev = gen_events(rng, pattern, n, sched)
                count, work = sweep(pattern, ev)
                works.append(work)
                counts.append(count)
            print(f'  {name:<18} {sname:<14} agree {agree!s:<5} '
                  f'work {works} exponent {slope(sizes, works):.2f} '
                  f'tuples {counts}')


# Transfer matrices over every (placed, used) state.
def state_space(k):
    states = [(pl, us) for pl in range(1 << k) for us in range(1 << k)]
    return states, {s: j for j, s in enumerate(states)}


def symbol_maps(pattern, states, index):
    carry = carry_masks(pattern)
    maps = {}
    for c in channels_of(pattern):
        m, src, dst = carry[c], [], []
        for j, (pl, us) in enumerate(states):
            p = pl & m
            if p and p != m:
                continue
            src.append(j)
            dst.append(index[(pl, us & ~m)])
        maps[('T', c)] = (np.array(src), np.array(dst))
    for i in range(len(pattern)):
        bit, src, dst = 1 << i, [], []
        for j, (pl, us) in enumerate(states):
            src.append(j)
            dst.append(index[(pl, us | bit)])
            if not pl & bit and not us & bit:
                src.append(j)
                dst.append(index[(pl | bit, us | bit)])
        maps[('L', i)] = (np.array(src), np.array(dst))
    return maps


def step_rows(m, src, dst):
    out = np.zeros_like(m)
    np.add.at(out, dst, m[src])
    return out


def chunk_matrix(events, maps, size):
    mt = np.eye(size, dtype=np.int64)
    for ev in events:
        mt = step_rows(mt, *maps[ev])
    return mt


def part_pyramid():
    rng = random.Random(59)
    print('Pyramid of transfer matrices: span counts against relational join.')
    for name, n, chunk in (('triangle', 32768, 256), ('square', 8192, 256)):
        pattern = PATTERNS[name]
        k = len(pattern)
        states, index = state_space(k)
        size = len(states)
        maps = symbol_maps(pattern, states, index)
        full = [j for j, (pl, _) in enumerate(states) if pl == (1 << k) - 1]
        ev = gen_events(rng, pattern, n, alternating_pairs)
        leaves = [chunk_matrix(ev[i:i + chunk], maps, size)
                  for i in range(0, n, chunk)]
        cap = 1
        while cap < len(leaves):
            cap *= 2
        tree = [np.eye(size, dtype=np.int64)] * (2 * cap)
        for i, leaf in enumerate(leaves):
            tree[cap + i] = leaf
        for i in range(cap - 1, 0, -1):
            tree[i] = tree[2 * i + 1] @ tree[2 * i]
        node_ok = True
        for _ in range(3):
            lo = rng.randrange(len(leaves))
            hi = rng.randrange(lo + 1, len(leaves) + 1)
            whole = chunk_matrix(ev[lo * chunk:hi * chunk], maps, size)
            prod = np.eye(size, dtype=np.int64)
            for i in range(lo, hi):
                prod = leaves[i] @ prod
            node_ok = node_ok and np.array_equal(whole, prod)
        wrong, products, spans = 0, [], 0
        start = index[(0, 0)]
        for _ in range(40):
            a = rng.randrange(n)
            b = rng.randrange(a + 1, n + 1)
            v = np.zeros(size, dtype=np.int64)
            v[start] = 1
            ca, cb = -(-a // chunk), b // chunk
            used = 0
            if ca >= cb:
                for e in ev[a:b]:
                    v = step_rows(v, *maps[e])
            else:
                for e in ev[a:ca * chunk]:
                    v = step_rows(v, *maps[e])
                left, right = [], []
                lo, hi = ca + cap, cb + cap
                while lo < hi:
                    if lo & 1:
                        left.append(tree[lo])
                        lo += 1
                    if hi & 1:
                        hi -= 1
                        right.append(tree[hi])
                    lo >>= 1
                    hi >>= 1
                for m in left + right[::-1]:
                    v = m @ v
                    used += 1
                for e in ev[cb * chunk:b]:
                    v = step_rows(v, *maps[e])
            got = int(v[full].sum())
            want = relational(pattern, relations_of(pattern, ev[a:b]))
            wrong += got != want
            products.append(used)
            spans += 1
        print(f'  {name:<9} {n} events, {len(leaves)} chunks of {chunk}: '
              f'node products equal stepped matrices {node_ok}; '
              f'{spans} spans, wrong {wrong}, mean node products '
              f'{sum(products) / len(products):.1f}, max {max(products)}')


# Factorized values: the automaton over unions and products of atoms.
class DRep:
    def __init__(self):
        self.nodes = 0

    def atom(self, e):
        self.nodes += 1
        return ('a', e)

    def union(self, xs):
        if len(xs) == 1:
            return xs[0]
        self.nodes += 1
        return ('u', tuple(xs))

    def prod(self, x, y):
        self.nodes += 1
        return ('p', x, y)


ONE = ('1',)


def drep_sweep(pattern, events, start, dr, offset=0):
    carry = carry_masks(pattern)
    v = dict(start)
    for pos, (kind, x) in enumerate(events):
        acc = collections.defaultdict(list)
        if kind == 'T':
            m = carry[x]
            for (pl, us), node in v.items():
                p = pl & m
                if p and p != m:
                    continue
                acc[(pl, us & ~m)].append(node)
        else:
            bit, atom = 1 << x, None
            for (pl, us), node in v.items():
                acc[(pl, us | bit)].append(node)
                if not pl & bit and not us & bit:
                    if atom is None:
                        atom = dr.atom(offset + pos)
                    acc[(pl | bit, us | bit)].append(dr.prod(node, atom))
        v = {s: dr.union(xs) for s, xs in acc.items()}
    return v


def expand(node, memo):
    key = id(node)
    if key in memo:
        return memo[key]
    kind = node[0]
    if kind == '1':
        out = {frozenset()}
    elif kind == 'a':
        out = {frozenset([node[1]])}
    elif kind == 'u':
        out = set()
        for child in node[1]:
            out |= expand(child, memo)
    else:
        left, right = expand(node[1], memo), expand(node[2], memo)
        out = {x | y for x in left for y in right}
    memo[key] = out
    return out


def witnesses_to_tuples(pattern, events, witnesses):
    counters = collections.defaultdict(int)
    at = {}
    for pos, (kind, x) in enumerate(events):
        if kind == 'T':
            counters[x] += 1
        else:
            at[pos] = (x, tuple(counters[c] for c in pattern[x]))
    chans = channels_of(pattern)
    out = set()
    for w in witnesses:
        assign = {}
        for e in w:
            i, vals = at[e]
            for c, val in zip(pattern[i], vals):
                assign[c] = val
        out.add(tuple(assign[c] for c in chans))
    return out


def final_node(pattern, v, dr):
    full = (1 << len(pattern)) - 1
    parts = [node for (pl, _), node in v.items() if pl == full]
    return dr.union(parts) if parts else None


def part_factor():
    rng = random.Random(61)
    pattern = PATTERNS['square']
    print('Square, factorized value from the automaton over unions and products.')
    for sname, sched in (('uniform', uniform), ('alternating pairs', alternating_pairs)):
        sizes, nodes, flats, exact = (4096, 8192, 16384), [], [], True
        for n in sizes:
            ev = gen_events(rng, pattern, n, sched)
            dr = DRep()
            v = drep_sweep(pattern, ev, {(0, 0): ONE}, dr)
            count, rel_set = relational(pattern, relations_of(pattern, ev), collect=True)
            nodes.append(dr.nodes)
            flats.append(4 * count)
            if n <= 8192:
                fin = final_node(pattern, v, dr)
                got = witnesses_to_tuples(pattern, ev, expand(fin, {})) if fin else set()
                exact = exact and got == rel_set
        print(f'  {sname:<18} expansion equals relational set {exact}; '
              f'nodes {nodes} exponent {slope(sizes, nodes):.2f}; '
              f'flat values {flats} exponent {slope(sizes, flats):.2f}')

    print('Cut law for the factorized value: union over states at the cut of '
          'left partial matches times right completions.')
    ev = gen_events(rng, pattern, 2048, alternating_pairs)
    dr = DRep()
    whole = drep_sweep(pattern, ev, {(0, 0): ONE}, dr)
    fin = final_node(pattern, whole, dr)
    whole_set = expand(fin, {}) if fin else set()
    ok, states_at_cut = True, []
    for _ in range(5):
        p = rng.randrange(1, len(ev))
        left = drep_sweep(pattern, ev[:p], {(0, 0): ONE}, dr)
        blocks = []
        for state, lnode in left.items():
            right = drep_sweep(pattern, ev[p:], {state: ONE}, dr, offset=p)
            comp = final_node(pattern, right, dr)
            if comp is not None:
                blocks.append(dr.prod(lnode, comp))
        joined = expand(dr.union(blocks), {}) if blocks else set()
        ok = ok and joined == whole_set
        states_at_cut.append(len(left))
    print(f'  2048 events, 5 random cuts: joined equals whole {ok}; '
          f'states at each cut {states_at_cut}; tuples {len(whole_set)}')


def part_commute():
    """Symbols on tracks that share nothing must have commuting matrices for
    the automaton to be a reading of the trace monoid, not of one order."""
    print('Independent symbols commute (trace-monoid reading):')
    for name, pattern in PATTERNS.items():
        k = len(pattern)
        states, index = state_space(k)
        size = len(states)
        maps = symbol_maps(pattern, states, index)
        dense = {}
        for sym, (src, dst) in maps.items():
            m = np.zeros((size, size), dtype=np.int64)
            np.add.at(m, (dst, src), 1)
            dense[sym] = m
        tracks_of = {}
        for i, chs in enumerate(pattern):
            tracks_of[('L', i)] = {i}
        for c in channels_of(pattern):
            tracks_of[('T', c)] = {i for i, chs in enumerate(pattern) if c in chs}
        pairs = bad = dependent_differ = 0
        syms = list(dense)
        for a in range(len(syms)):
            for b in range(a + 1, len(syms)):
                x, y = syms[a], syms[b]
                commute = np.array_equal(dense[x] @ dense[y], dense[y] @ dense[x])
                if tracks_of[x] & tracks_of[y]:
                    dependent_differ += not commute
                else:
                    pairs += 1
                    bad += not commute
        print(f'  {name:<18} independent pairs {pairs}, non-commuting {bad}; '
              f'dependent pairs that do not commute {dependent_differ}')


if __name__ == '__main__':
    part = sys.argv[1] if len(sys.argv) > 1 else 'sweep'
    {'sweep': part_sweep, 'pyramid': part_pyramid, 'factor': part_factor,
     'commute': part_commute}[part]()
