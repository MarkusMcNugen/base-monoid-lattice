"""The joint value with Theorem M's rest class keyed by its start. In degree
order each value v takes the fat-thin order's two products as the joint
value does, but the backward starts thin at v and fat at their own end
(Theorem M's rest starts) are kept apart: for each value z after a forward
two-step value and each rest start x5, a node R(z, x5) lists the x4 between
them joined thin at x4, hash-consed by content, so every value with x5 as
a rest start shares it; the node U(z) holds the entries of the other
starts and of the rest starts' predecessors joined fat at x4, plus one
entry per rest start z reaches through an R node. Thin forward starts fat
at their own end are kept apart the mirror way. Cycles held are checked
against closed walks, beside the joint value.
"""
import collections
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multi_base_frontier import degree_order, dilworth_width  # noqa: E402
from multi_base_hexagon_joint import cases, joint_value, routed_value  # noqa: E402
from multi_base_hexagon_opposite import Shared, walk2  # noqa: E402
from multi_base_hexagon_split import fanin_instance, thinthin_instance  # noqa: E402
from multi_base_hexagon_tight import OFF, tight_instance  # noqa: E402
from multi_base_k_cycle import k_cycle_value  # noqa: E402
from multi_base_square_proof import chain_partition  # noqa: E402
from multi_base_width_cycles import cycle_count  # noqa: E402


def split_frontier(shared, others, rests, adj, mid_run, dom, tag):
    """The two-step values next to the starts: those reached from the other
    starts, or from a rest start by a tuple fat at the two-step value, each
    mapped to (the node of the starts it reaches that way, how many); and,
    per rest start, its two-step values joined thin at their own end.
    mid_run(u, s) is the run, at the two-step value u, of the tuple joining
    it to the start s."""
    reach, rest_in = collections.defaultdict(set), {}
    for s in others:
        for u in adj.get(s, ()):
            reach[u].add(s)
    for s in rests:
        rest_in[s] = set()
        for u in adj.get(s, ()):
            if mid_run(u, s) >= 2:
                reach[u].add(s)
            else:
                rest_in[s].add(u)
    front = {u: (shared.node((tag + 'P', dom, u, frozenset(ss)), len(ss)), len(ss)) for u, ss in reach.items()}
    return front, rest_in


def q_tally(q, side, z, traces):
    """O2's F2 part at one value and meeting value z, keyed per predecessor:
    each x4 after z whose tuple from z is fat at x4 and thin at z gets a
    node Q(x4, trace) of the rest starts it reaches thin at x4, and the
    union holds one reference per such x4. Tallies the Q contents, the
    references, those beyond the first per occurrence, and those in
    distinct unions, keyed by content alone and with z; collects each
    x4's traces."""
    refs = frozenset((u, frozenset(ss)) for u, ss in traces.items())
    t = q['tally']
    for u, ss in refs:
        if (side, u, ss) not in q['nodes']:
            q['nodes'].add((side, u, ss))
            t['q_size'] += len(ss)
        q['traces'][(side, u)].add(ss)
    n = len(refs)
    t['refs'] += n
    t['extra'] += max(0, n - 1)
    t['multi'] += n >= 2
    if n >= 2 and (side, refs) not in q['unions']:
        q['unions'].add((side, refs))
        t['extra_distinct'] += n - 1
    if n >= 2 and (side, z, refs) not in q['unions_z']:
        q['unions_z'].add((side, z, refs))
        t['extra_distinct_z'] += n - 1


def rest_tree(shared, tag, mid_dom, items, lo=0, hi=64):
    """The node of a rest map, items a list of (chain, R node) with one
    entry per chain below hi, as a compressed binary trie over the chain
    indices lo .. hi - 1: a single entry is its R node, and an internal
    node, keyed by its range and its two children, exists only where both
    halves hold entries. Equal maps share every node; maps that differ in
    one chain share all but the internal nodes above it."""
    if len(items) == 1:
        return items[0][1]
    mid = (lo + hi) // 2
    left = [it for it in items if it[0] < mid]
    right = [it for it in items if it[0] >= mid]
    if not left:
        return rest_tree(shared, tag, mid_dom, right, mid, hi)
    if not right:
        return rest_tree(shared, tag, mid_dom, left, lo, mid)
    return shared.node((tag + 'K', mid_dom, lo, hi, rest_tree(shared, tag, mid_dom, left, lo, mid),
                        rest_tree(shared, tag, mid_dom, right, mid, hi)), 2)


NEVER = float('inf')


class DeathOrder:
    """What death_b reads at one value's turn on one side: pos, each (domain, value)'s position
    in the processing order; now, the turn's position; u_dom and s_dom, the domains of the values
    joined thin to the rest starts and of the rest starts; near_fat(far, z), whether the tuple
    between the two-step value and z is fat at the two-step value and at z; mid_fat(z, u),
    whether the tuple between z and u is fat at z and at u; built, each list's last version,
    shared by every turn."""

    def __init__(self, pos, now, u_dom, s_dom, near_fat, mid_fat, built):
        self.pos, self.now, self.u_dom, self.s_dom = pos, now, u_dom, s_dom
        self.near_fat, self.mid_fat, self.built = near_fat, mid_fat, built


def death_b(shared, tag, mid_dom, far_key, start, zs, order):
    """The node B(y2, x5) of the pairs keyed opposite, kept as lists whose every version is a
    suffix or a stack top of lists built once. zs holds (z, hits): the meeting values z after
    the two-step value y2 (far_key, (value, domain)) with the values hits between z and the rest
    start x5 (start). R_F, the hits whose tuple from z is thin at the hit or whose turn comes
    after x5's, loses values before x5's turn only at z's turn, so it is fixed before that turn
    and again after it. Three kinds of list:
    - F-pre: the entries (z, R_F) of unprocessed z, each present until z's turn, or y2's if
      (y2, z) is fat at y2; ordered by that death, the live ones are a suffix;
    - F-post: the entries of processed z, each born at z's turn and dying at y2's if (y2, z) is
      fat at y2; two stacks, thin and fat at y2, pushed in birth order;
    - S: a cell (z, x4) per hit x4 outside R_F, its tuple from z fat at x4 and its turn before
      x5's, present until x4's turn,
      z's if either tuple through z is fat at z, and y2's if (y2, z) is fat at y2; ordered by
      that death, the live ones are a suffix.
    Asserts each version is a suffix, or for a stack an extension, of the one before. Returns
    the head of the one nonempty list, or a node of the heads."""
    far, far_dom = far_key
    t_far = order.pos[(far_dom, far)]
    t_start = order.pos[(order.s_dom, start)]
    pre, post_thin, post_fat, cells = [], [], [], []
    for z, hits in zs:
        t_z = order.pos[(mid_dom, z)]
        far_fat, z_fat = order.near_fat(far, z)
        d_far = t_far if far_fat else NEVER
        fat_u = {u for u in hits if order.mid_fat(z, u)[1] and order.pos[(order.u_dom, u)] < t_start}
        thin = frozenset(hits - fat_u)
        if thin:
            r = shared.node((tag + 'R', mid_dom, thin), len(thin))
            if t_z > order.now:
                pre.append((min(t_z, d_far), z, r))
            elif d_far == NEVER:
                post_thin.append((t_z, z, r))
            else:
                post_fat.append((t_z, z, r))
        for u in fat_u:
            d = min(order.pos[(order.u_dom, u)], d_far)
            if z_fat or order.mid_fat(z, u)[0]:
                d = min(d, t_z)
            cells.append((d, z, u))
    heads = []
    for kind, items, by_death in (('Bpre', pre, True), ('Bpt', post_thin, False),
                                  ('Bpf', post_fat, False), ('Bs', cells, True)):
        if not items:
            continue
        items.sort()
        key = (tag, kind, mid_dom, far_key, start)
        last = order.built.get(key)
        if by_death:
            if last is not None and items != last[len(last) - len(items):]:
                raise AssertionError(f'{key}: live entries are not a suffix of the last version')
            fold = reversed(items)
        else:
            if last is not None and items[:len(last)] != last:
                raise AssertionError(f'{key}: stack does not extend the last version')
            fold = items
        order.built[key] = items
        head = None
        for item in fold:
            head = shared.node((tag + kind, mid_dom, item[1:], head), 1 if head is None else 2)
        heads.append((kind, head))
    if len(heads) == 1:
        return heads[0][1]
    return shared.node((tag + 'Bu', mid_dom, frozenset(heads)), len(heads))


def keyed_join(shared, near, mid_adj, front, rest_in, mid_dom, far_key, tag, tally, r_seen, q=None, inside=None,
               mode='start', done=None, near_chain=None, start_chain=None, death=None):
    """The node G of the live paths from one two-step value to the starts:
    each z in near gets a node U(z) of its entries on the frontier. In mode
    'start', U(z) also holds one entry per rest start z reaches, through a
    node R(z, start) of the values between them. In mode 'starttree' those
    R nodes hang instead from one entry, the root of rest_tree over the
    rest starts' chains at the querying value (start_chain gives each
    start's chain), and a U(z) holding nothing else is that root itself.
    In mode 'opposite', G
    holds instead one entry per rest start, a node B of the pairs (z, R)
    with R the values between z and that start, every R and B hash-consed
    by content alone. Mode 'opposite2' splits each B by the chain from the
    two-step value to z: one node C per chain, and above two or more of
    them a node T of the chains' C nodes; mode 'opposite2tree' puts
    rest_tree over the chains' C nodes in T's place. A dict as mode keys each rest
    start on its own, 'start' or 'opposite'. Returns whether any path exists
    and the paths' count;
    tally counts the rest entries and those beyond the first per z, in
    distinct U contents in mode 'start' and per distinct G content in mode
    'opposite', and r_seen collects each R node's contents over its
    versions. With q, the rest entries through x4 with inside(z, x4) are
    also keyed per x4 (q_tally). With done, the processed values, tally
    splits each new B content's entries: z processed (b_proc), the only
    entry (b_single), every z reached through one chain from the two-step
    value, near_chain(z) giving that chain (b_onechain), or none of these
    (b_open). With death, a DeathOrder, the pairs keyed opposite get their
    B node from death_b."""
    entries, count = [], 0
    rest_b = collections.defaultdict(list)
    rest_raw = collections.defaultdict(list)
    for z in near:
        mids = mid_adj.get(z, ())
        content = [('o', u, front[u][0]) for u in mids if u in front]
        count += sum(front[u][1] for u in mids if u in front)
        refs = 0
        traces = collections.defaultdict(set)
        tree_items = []
        for start, ins in rest_in.items():
            hits = frozenset(u for u in mids if u in ins)
            if hits:
                r_seen[(tag, z, start)].add(hits)
                if isinstance(mode, PairKeying):
                    kind = mode.get((tag, mid_dom, z, start), 'start')
                else:
                    kind = mode.get(start, 'start') if isinstance(mode, dict) else mode
                if kind == 'starttree':
                    tree_items.append((start_chain(start),
                                       shared.node((tag + 'R', mid_dom, z, start, hits), len(hits))))
                elif kind != 'start' and death is not None:
                    rest_raw[start].append((z, hits))
                elif kind != 'start':
                    rest_b[start].append((z, shared.node((tag + 'R', mid_dom, hits), len(hits))))
                else:
                    content.append(('r', start, shared.node((tag + 'R', mid_dom, z, start, hits), len(hits))))
                count += len(hits)
                refs += 1
                if q is not None:
                    for u in hits:
                        if inside(z, u):
                            traces[u].add(start)
        if tree_items:
            content.append(('rt', rest_tree(shared, tag, mid_dom, sorted(tree_items))))
        if q is not None:
            q_tally(q, (tag, mid_dom), z, traces)
        tally['refs'] += refs
        tally['extra'] += max(0, refs - 1)
        if len(content) == 1 and content[0][0] == 'rt':
            entries.append((z, content[0][1]))
        elif content:
            key = (tag + 'U', mid_dom, z, frozenset(content))
            if mode == 'start' and key not in shared.ids:
                tally['extra_distinct'] += max(0, refs - 1)
            entries.append((z, shared.node(key, len(content))))
    for start, zs in rest_raw.items():
        entries.append(('rest', start, death_b(shared, tag, mid_dom, far_key, start, zs, death)))
    for start, pairs in rest_b.items():
        r_seen[('B', tag, mid_dom, far_key, start)].add(frozenset(pairs))
        if mode in ('opposite2', 'opposite2tree'):
            by_chain = collections.defaultdict(list)
            for z, r in pairs:
                by_chain[near_chain(z)].append((z, r))
            cuts = {b: shared.node((tag + 'C', mid_dom, frozenset(ps)), len(ps)) for b, ps in by_chain.items()}
            if len(cuts) == 1:
                entries.append(('rest', start, next(iter(cuts.values()))))
            elif mode == 'opposite2tree':
                entries.append(('rest', start, rest_tree(shared, tag, mid_dom, sorted(cuts.items()))))
            else:
                top = frozenset(cuts.items())
                entries.append(('rest', start, shared.node((tag + 'T', mid_dom, top), len(top))))
            continue
        b_key = (tag + 'B', mid_dom, frozenset(pairs))
        if done is not None and b_key not in shared.ids:
            cuts = collections.Counter(near_chain(z) for z, _r in pairs)
            one_chain = len(cuts) == 1
            for z, _r in pairs:
                kind = ('b_proc' if (mid_dom, z) in done else 'b_single' if len(pairs) == 1
                        else 'b_onechain' if one_chain else 'b_open')
                tally[kind] += 1
                if kind == 'b_open':
                    tally['b_open_cut' if max(cuts.values()) >= 2 else 'b_open_trans'] += 1
                    tally['b_open_in_big' if cuts[near_chain(z)] >= 2 else 'b_open_in_single'] += 1
        entries.append(('rest', start, shared.node(b_key, len(pairs))))
    if entries:
        key = (tag + 'G', far_key, frozenset(entries))
        if mode != 'start' and key not in shared.ids:
            tally['extra_distinct'] += max(0, len(rest_b) - 1)
        shared.node(key, len(entries))
    return bool(entries), count


class Counting(Shared):
    """Shared that counts, in refs, the distinct querying values (current,
    set by the caller) that reference each content, and numbers each
    content by the intern table it is given, so stores that share the
    table give one content the same number, and contents that name their
    entries' nodes match across them."""

    def __init__(self, intern):
        super().__init__()
        self.intern = intern
        self.refs = collections.Counter()
        self.last = {}
        self.current = None

    def node(self, content, entries):
        if self.last.get(content, ()) != self.current:
            self.last[content] = self.current
            self.refs[content] += 1
        key = self.intern.setdefault(content, len(self.intern))
        if content not in self.ids:
            self.ids[content] = key
            self.size += 1 + 2 * entries
            self.by_kind[content[0]] += 1 + 2 * entries
        return key


class Trial:
    """Shared's nodes priced on top of a base Shared without changing it:
    a content already in the base costs nothing, a new one costs one plus
    two per entry, numbered after the base's nodes or by the base's intern
    table when it has one. With refs, a Counter of references per
    content, a new content's cost is divided by its references there, at
    least one."""

    def __init__(self, base, refs=None):
        self.base = base
        self.local = {}
        self.size = 0
        self.ids = self
        self.refs = refs

    def __contains__(self, content):
        return content in self.base.ids or content in self.local

    def node(self, content, entries):
        key = self.base.ids.get(content)
        if key is None:
            key = self.local.get(content)
            if key is None:
                intern = getattr(self.base, 'intern', None)
                key = self.local[content] = (len(self.base.ids) + len(self.local) if intern is None
                                             else intern.setdefault(content, len(intern)))
                cost = 1 + 2 * entries
                self.size += cost if self.refs is None else cost / max(1, self.refs[content])
        return key


def cheaper_keying(shared, run, refs=None, modes=('start', 'opposite', 'joint')):
    """Whichever keying of modes adds the fewer node costs to shared when
    run(shared, mode, tally, r_seen) joins one value's two-step values,
    frontier included, priced on Trial copies with throwaway tallies, the
    first on a tie; with refs, a dict from each keying to the references
    per content of its uniform run, each new node priced over its
    references there."""
    costs = {}
    for mode in modes:
        trial = Trial(shared, None if refs is None else refs[mode])
        run(trial, mode, collections.Counter(), collections.defaultdict(set))
        costs[mode] = trial.size
    return min(costs, key=costs.get)


class PairKeying(dict):
    """A keying per pair: (side tag, the meeting value's domain, meeting value, rest start) to
    'start' or 'opposite'; pairs it does not name are start-keyed. With death set, the opposite
    pairs' B nodes are kept as death-ordered lists (death_b)."""

    death = False


def kept_and_keying(md, rest):
    """The rest starts kept apart from the frontier, and the mode passed to
    keyed_join, for one value's keying md: 'joint' keeps none and joins
    as 'start'; a PairKeying keeps every rest start and keys each pair as it
    says; a dict from rest start to 'joint', 'start' or 'opposite'
    keeps those not 'joint', each keyed as its entry says; any other mode
    keeps every rest start and keys them all by md."""
    if isinstance(md, PairKeying):
        return rest, md
    if isinstance(md, dict):
        keyed = {s: k for s, k in md.items() if k != 'joint'}
        return set(keyed), keyed
    if md == 'joint':
        return set(), 'start'
    return rest, md


def cheaper_assignment(shared, run, rest):
    """A keying per rest start of one value and side, 'joint', 'start' or
    'opposite', as a dict: from the cheapest of the three uniform
    keyings, each rest start in turn, in value order, takes whichever
    keying adds the fewest node costs with the others fixed, priced on
    Trial copies as in cheaper_keying. Without rest starts, 'start'."""
    if not rest:
        return 'start'

    def price(assign):
        trial = Trial(shared)
        run(trial, assign, collections.Counter(), collections.defaultdict(set))
        return trial.size

    order = sorted(rest)
    best, cost = None, None
    for kind in ('start', 'opposite', 'joint'):
        assign = {s: kind for s in order}
        size = price(assign)
        if cost is None or size < cost:
            best, cost = assign, size
    for s in order:
        for kind in ('start', 'opposite', 'joint'):
            if kind != best[s]:
                assign = dict(best)
                assign[s] = kind
                size = price(assign)
                if size < cost:
                    best, cost = assign, size
    return best


def new_q():
    """The accumulator q_tally and q_segments fill."""
    return {'nodes': set(), 'unions': set(), 'unions_z': set(), 'traces': collections.defaultdict(set),
            'tally': collections.Counter(), 'worst': 0.0}


def q_segments(rels, chain_of, out_run, in_run, q):
    """Per x4 with a Q node, its distinct traces against the segments of X0
    cut by the fat runs of its thin neighbours on the start side, one plus
    twice their number. Sets the sums of both, the x4 with more traces than
    segments, and the largest ratio."""
    fat_out = [collections.Counter(x for (x, _c), k in out_run[r].items() if k >= 2) for r in range(6)]
    fat_in = [collections.Counter(y for (y, _c), k in in_run[r].items() if k >= 2) for r in range(6)]
    thin_out = [collections.defaultdict(list) for _ in range(6)]
    thin_in = [collections.defaultdict(list) for _ in range(6)]
    for r, rel in enumerate(rels):
        for x, y in rel:
            c = chain_of[r][(x, y)]
            if out_run[r][(x, c)] == 1:
                thin_out[r][x].append(y)
            if in_run[r][(y, c)] == 1:
                thin_in[r][y].append(x)
    t = q['tally']
    for ((tag, zd), u), traces in q['traces'].items():
        if tag == 'b':
            runs = sum(fat_out[(zd + 2) % 6][s] for s in thin_out[(zd + 1) % 6][u])
        else:
            runs = sum(fat_in[(zd + 3) % 6][s] for s in thin_in[(zd + 4) % 6][u])
        segments = 1 + 2 * runs
        t['traces'] += len(traces)
        t['segments'] += segments
        t['over'] += len(traces) > segments
        q['worst'] = max(q['worst'], len(traces) / segments)


def startkey_value(rels, parts=None, q=None, mode='start', store=None, users=None, covers=None):
    """Returns the size of the value and the hexagons it holds; mode 'start'
    is the start-keyed value, mode 'starttree' the same with each U node's
    rest entries kept as one rest_tree, mode 'opposite' the opposite-rest value, which
    keys the rest starts per forward two-step value, mode 'opposite2' the
    same with each B split by chain (keyed_join), mode 'joint' the
    start-keyed value with no rest starts kept apart, mode 'mixed' takes,
    at each value and side, whichever of 'start', 'opposite' and 'joint'
    adds the fewer node costs (cheaper_keying), mode 'mixedtree' the same
    with 'starttree' and 'opposite2tree' after them, mode 'amortized' does the
    same with each new node priced over its references in that keying's
    uniform run, mode 'perstart' keys each rest start on its own
    (cheaper_assignment), and mode 'mult' keys a rest start start-wise
    when at most W querying values hold it (counted in an opposite-rest
    pre-pass) and opposite-rest otherwise. A PairKeying keys each rest pair as it says, and
    with its death set keeps the opposite pairs' B nodes as death-ordered lists (death_b,
    positions from the degree order). With store, its nodes go there (a Counting
    store tallies their references). With a defaultdict(set) as users,
    adds each querying value under ('b', domain, x5) or ('f', domain, y)
    for every rest start it holds on that side, and parts also gets r_seen. With
    parts, sets the sizes of the per-value joins, the shared nodes (also by
    kind) and the all-thin remainder. With q (new_q()), also keys O2's F2
    part per predecessor (q_tally) and sets q_segments (q_segments). covers, when given, holds a
    chain cover per relation (None for the greedy one)."""
    chain_of = [{} for _ in range(6)]
    for i, rel in enumerate(rels):
        for c, chain in enumerate(covers[i] if covers and covers[i] is not None else chain_partition(rel)):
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
    deg = {}
    for i in range(6):
        for x in set(nxt[i]) | set(prv[i]):
            deg[(i, x)] = len(nxt[i][x]) + len(prv[i][x])
    refs = None
    if mode == 'amortized':
        intern, refs = {}, {}
        for kind in ('start', 'opposite', 'joint'):
            counting = Counting(intern)
            startkey_value(rels, mode=kind, store=counting, covers=covers)
            refs[kind] = counting.refs
        store = Counting(intern)
    shared = Shared() if store is None else store
    local, held = 0, 0
    done = set()
    tally = collections.Counter()
    r_seen = collections.defaultdict(set)

    held_by = None
    if mode == 'mult':
        held_by = collections.defaultdict(set)
        startkey_value(rels, mode='opposite', users=held_by, covers=covers)
        limit = max(dilworth_width(rel) for rel in rels)

    def choose(run, rest_starts, side):
        if mode in ('mixed', 'amortized'):
            return cheaper_keying(shared, run, refs)
        if mode == 'mixedtree':
            return cheaper_keying(shared, run, modes=('start', 'opposite', 'joint', 'starttree', 'opposite2tree'))
        if mode == 'perstart':
            return cheaper_assignment(shared, run, rest_starts)
        if mode == 'mult':
            return {s: 'start' if len(held_by[side + (s,)]) <= limit else 'opposite' for s in rest_starts} or 'start'
        return mode

    order = degree_order(deg)
    pos = {v: k for k, v in enumerate(order)}
    built = {} if getattr(mode, 'death', False) else None

    def fat_ends(r, a, b):
        c = chain_of[r % 6][(a, b)]
        return out_run[r % 6][(a, c)] >= 2, in_run[r % 6][(b, c)] >= 2

    for v in order:
        i, x = v
        shared.current = v
        back, back2, ahead = (i - 1) % 6, (i - 2) % 6, (i + 1) % 6
        fwd_all = set(nxt[i].get(x, ()))
        bwd_all = set(prv[i].get(x, ()))
        fwd_fat = {y for y in fwd_all if out_run[i][(x, chain_of[i][(x, y)])] >= 2}
        bwd_fat = {u for u in bwd_all if in_run[back][(x, chain_of[back][(u, x)])] >= 2}
        if fwd_fat and bwd_all:
            rest = {u for u in bwd_all - bwd_fat if out_run[back][(u, chain_of[back][(u, x)])] >= 2}
            if users is not None:
                for s in rest:
                    users[('b', back, s)].add(v)
            f1, f2 = walk2(nxt, i, fwd_fat, 1)
            m = (i + 3) % 6
            inside = (lambda z, u, m=m: in_run[m][(u, chain_of[m][(z, u)])] >= 2
                      and out_run[m][(z, chain_of[m][(z, u)])] == 1)

            dorder = None if built is None else DeathOrder(
                pos, pos[v], (i + 4) % 6, back, lambda y2, z, i=i: fat_ends(i + 2, y2, z),
                lambda z, u, i=i: fat_ends(i + 3, z, u), built)

            def run_b(sh, md, tl, rs, qq=None, f2=f2, inside=inside, i=i, starts=bwd_all, rest=rest,
                      back=back, back2=back2, dorder=dorder):
                kept, md = kept_and_keying(md, rest)
                front, rest_in = split_frontier(
                    sh, starts - kept, kept, prv[back],
                    lambda u, s: out_run[back2][(u, chain_of[back2][(u, s)])], (i + 4) % 6, 'b')
                found_count, add = 0, 0
                for y2, (paths, _preds) in f2.items():
                    found, count = keyed_join(sh, nxt[(i + 2) % 6].get(y2, ()), nxt[(i + 3) % 6], front, rest_in,
                                              (i + 3) % 6, (y2, (i + 2) % 6), 'b', tl, rs, qq, inside, md, done,
                                              lambda z, y2=y2, m=(i + 2) % 6: chain_of[m][(y2, z)],
                                              lambda s, back=back, x=x: chain_of[back][(s, x)], dorder)
                    if found:
                        found_count += 1
                        add += paths * count
                return found_count, add
            products, add = run_b(shared, choose(run_b, rest, ('b', back)), tally, r_seen, q)
            held += add
            if products:
                local += 2 + 2 * products + sum(1 + preds for level in (f1, f2) for _paths, preds in level.values())
        thin_fwd = fwd_all - fwd_fat
        if thin_fwd and bwd_fat:
            rest = {y for y in thin_fwd if in_run[i][(y, chain_of[i][(x, y)])] >= 2}
            if users is not None:
                for s in rest:
                    users[('f', ahead, s)].add(v)
            b1, b2 = walk2(prv, i, bwd_fat, -1)
            m = (i + 2) % 6
            inside = (lambda z, u, m=m: out_run[m][(u, chain_of[m][(u, z)])] >= 2
                      and in_run[m][(z, chain_of[m][(u, z)])] == 1)

            dorder = None if built is None else DeathOrder(
                pos, pos[v], (i + 2) % 6, ahead, lambda x4, z, i=i: fat_ends(i + 3, z, x4)[::-1],
                lambda z, y2, i=i: fat_ends(i + 2, y2, z)[::-1], built)

            def run_f(sh, md, tl, rs, qq=None, b2=b2, inside=inside, i=i, starts=thin_fwd, rest=rest,
                      ahead=ahead, dorder=dorder):
                kept, md = kept_and_keying(md, rest)
                front, rest_in = split_frontier(
                    sh, starts - kept, kept, nxt[ahead],
                    lambda u, s: in_run[ahead][(u, chain_of[ahead][(s, u)])], (i + 2) % 6, 'f')
                found_count, add = 0, 0
                for x4, (paths, _preds) in b2.items():
                    found, count = keyed_join(sh, prv[(i + 4) % 6].get(x4, ()), prv[(i + 3) % 6], front, rest_in,
                                              (i + 3) % 6, (x4, (i + 4) % 6), 'f', tl, rs, qq, inside, md, done,
                                              lambda z, x4=x4, m=(i + 3) % 6: chain_of[m][(z, x4)],
                                              lambda s, i=i, x=x: chain_of[i][(x, s)], dorder)
                    if found:
                        found_count += 1
                        add += paths * count
                return found_count, add
            products, add = run_f(shared, choose(run_f, rest, ('f', ahead)), tally, r_seen, q)
            held += add
            if products:
                local += 2 + 2 * products + sum(1 + preds for level in (b1, b2) for _paths, preds in level.values())
        for y in fwd_fat:
            nxt[i][x].discard(y)
            prv[(i + 1) % 6][y].discard(x)
        for u in bwd_fat:
            prv[i][x].discard(u)
            nxt[back][u].discard(x)
        done.add(v)
    if q is not None:
        q_segments(rels, chain_of, out_run, in_run, q)
    rest_rels = [{(x, y) for x, ys in nxt[i].items() for y in ys} for i in range(6)]
    s, h, _min_sum = k_cycle_value(rest_rels)
    if parts is not None:
        r_sets = [vs for k, vs in r_seen.items() if k[0] != 'B']
        b_sets = [vs for k, vs in r_seen.items() if k[0] == 'B']
        parts.update(local=local, shared=shared.size, rest=s, kinds=dict(shared.by_kind), refs=tally['refs'],
                     extra=tally['extra'], extra_distinct=tally['extra_distinct'],
                     r_triples=sum(len(frozenset().union(*vs)) for vs in r_sets),
                     r_versions=sum(len(vs) for vs in r_sets), r_nodes=len(r_sets),
                     b_keys=len(b_sets), b_largest=sum(max(len(c) for c in vs) for vs in b_sets),
                     b_all_versions=sum(len(c) for vs in b_sets for c in vs),
                     b_versions=sum(len(vs) for vs in b_sets), b_proc=tally['b_proc'],
                     b_single=tally['b_single'], b_onechain=tally['b_onechain'], b_open=tally['b_open'],
                     b_open_cut=tally['b_open_cut'], b_open_trans=tally['b_open_trans'],
                     b_open_in_big=tally['b_open_in_big'], b_open_in_single=tally['b_open_in_single'])
        if users is not None:
            parts['r_seen'] = r_seen
    return local + shared.size + s, held + h


def closers_instance(w, alphas=None, run=None):
    """The tight family with w closers in place of x5 = 0: every backward
    hub feeds every closer and every closer feeds every alpha, one chain per
    closer, so each alpha has w rest starts and each meeting value reaches
    it through all of them."""
    rels = tight_instance(w, alphas, run)
    alpha_set = {v for _x5, v in rels[5] if _x5 == 0}
    hubs = {bh for bh, x5 in rels[4] if x5 == 0}
    rels[4] = {(bh, x5) for bh, x5 in rels[4] if x5 != 0} | {(bh, j) for bh in hubs for j in range(w)}
    rels[5] = {(x5, v) for x5, v in rels[5] if x5 != 0} | {(j, v) for j in range(w) for v in alpha_set}
    return rels


def stagger_instance(w, closers, alphas=None, run=None):
    """The tight family's forward side and blocks, with `closers` closers per
    chain in place of x5 = 0: in chain j, closer k takes the backward hubs
    of window k and feeds the alphas of window k, both windows shifted by
    j / w of their width, so each backward hub feeds one closer per chain
    (thin at the hub) and each alpha takes one closer per chain (thin at
    the alpha, fat at the closer), and nearby alphas see different closer
    combinations. One closer per chain is the closers family; many give
    closers of in-degree w R from w staircases with runs R. Private
    hexagons lift the alphas above every hub."""
    m = w ** 3 if alphas is None else alphas
    run = 2 * w ** 3 if run is None else run
    hubs, bhs = w * w, w ** 3
    bw, g = -(-bhs // closers), -(-m // closers)
    private = (m + run) // 2 + 2
    off_c, off_p = 10 ** 8, 10 ** 9
    rels = [set() for _ in range(6)]
    for a in range(m):
        for c in range(w):
            x1 = (c * m + a) * 2
            rels[0].update({(a, x1), (a, x1 + 1)})
            for c2 in range(w):
                rels[1].add((x1, c * w + c2))
        for j in range(w):
            k = (a + g - j * g // w) // g
            rels[5].add((off_c + j * (closers + 1) + k, a))
        for t in range(private):
            y = off_p + a * private + t
            rels[0].add((a, y))
            for i in range(1, 5):
                rels[i].add((y, y))
            rels[5].add((y, a))
    for h in range(hubs):
        for t in range(run):
            z = h * run + t
            rels[2].add((h, z))
            for c3 in range(w):
                rels[3].add((z, h * w + c3))
    for bh in range(bhs):
        for j in range(w):
            k = (bh + bw - j * bw // w) // bw
            rels[4].add((bh, off_c + j * (closers + 1) + k))
    return rels


def subsets_instance(w, alphas=None, run=None):
    """The closers family with closer j feeding alpha v < M only when bit j
    of (v mod (2^w - 1)) + 1 is set, M alphas (default w^3), so the alphas'
    rest-start sets run through every nonempty subset of the w closers and
    alphas with different sets share no U content at a meeting value. The
    w sentinel alphas M + k each take closer w - 1 - k alone, so closer j's
    last alpha falls as j rises and the chain cover keeps one chain per
    closer; each sentinel's own tuples make its closer fat at it."""
    m = w ** 3 if alphas is None else alphas
    rels = closers_instance(w, m + w, run)
    mask = (1 << w) - 1
    rels[5] = {(x5, v) for x5, v in rels[5] if x5 >= w}
    rels[5] |= {(j, v) for v in range(m) for j in range(w) if ((v % mask) + 1) >> j & 1}
    rels[5] |= {(w - 1 - k, m + k) for k in range(w)}
    return rels


def cross_instance(w, sub=None, alphas=None, run=None):
    """The subset family with each block's backward hubs cut into runs of
    `sub` (default 2 w^2, w runs per block) values per chain, chain c's runs
    shifted by c / w of their length, and each backward hub feeding only
    the closer of its own chain: a meeting value's x4 set changes every
    sub / w values of its block, and the rest-class edges at a value and a
    meeting value form a matching, one x4 per closer in the value's subset.
    Shorter runs give each closer more in-tuples than an alpha's degree,
    so the closers are processed first and no rest start survives."""
    r = 2 * w * w if sub is None else sub
    rels = subsets_instance(w, alphas, run)
    run = 2 * w ** 3 if run is None else run
    nsub = run // r + 2
    rels[3] = {(z, x4) for z, x4 in rels[3] if z >= OFF}
    rels[4] = {(x4, x5) for x4, x5 in rels[4] if x4 >= OFF}
    for h in range(w * w):
        for t in range(run):
            for c in range(w):
                x4 = ((h * nsub + (t + c * r // w) // r) * w) + c
                rels[3].add((h * run + t, x4))
                rels[4].add((x4, c))
    return rels


def rows_instance(w, groups=None, pad=None):
    """O5's open quantity at its per-value ceiling: w segments of two-step
    values, one per set of two or more of w chains in each segment, each
    meeting its segment's meeting value in every chain of its set (z = b w
    + s for chain b, segment s); `groups` values (default w) reach every
    two-step value through one shared y1 each, padded with dead ends to
    lie above every y1 and meeting value in degree, and hold w private
    rest starts; each rest start has one x4 per chain of R2, joined thin
    at x4 and taking all w meeting values of that chain. So every value's
    B contents are every set of every segment at each of its rest starts:
    groups w^2 (w 2^(w-1) - w) entries."""
    g_count = w if groups is None else groups
    sets = [p for p in range(1 << w) if bin(p).count('1') >= 2]
    starts = g_count * w
    pad = max(w * len(sets) + 1, (1 << (w - 1)) - 1 + starts) if pad is None else pad
    stride = 2 + pad
    rels = [set() for _ in range(6)]
    for g in range(g_count):
        v = g * (w + 1)
        rels[0].update((v, g * stride + t) for t in range(stride))
        for i in range(w):
            rels[5].update({(g * w + i, v), (g * w + i, v + w - i)})
    for s in range(w):
        for idx, p in enumerate(sets):
            y2 = s * len(sets) + idx
            rels[1].update((g * stride, y2) for g in range(g_count))
            rels[2].update((y2, b * w + s) for b in range(w) if p >> b & 1)
    for j in range(w):
        for x5 in range(starts):
            x4 = j * starts + x5
            rels[4].add((x4, x5))
            rels[3].update((j * w + s, x4) for s in range(w))
    return rels


def cluster_instance(w, groups=None):
    """rows_instance with its two-step values shared by `groups` values
    (default w^2): value m takes y1 m to m + 2 w - 3, a band in which each
    y1 serves up to 2 (w - 1) values, and y1 k reaches the (k mod 2 (w - 1))-th
    of 2 (w - 1) equal blocks of the two-step values, so every value reaches
    them all; each value is padded with dead ends above every y1 and
    meeting value in degree and holds w private rest starts as in
    rows_instance. With every band tuple fat at its value, the B contents
    are groups w^2 (w 2^(w-1) - w) entries."""
    g_count = w * w if groups is None else groups
    band = 2 * (w - 1)
    sets = [p for p in range(1 << w) if bin(p).count('1') >= 2]
    k_count = w * len(sets)
    starts = g_count * w
    part = -(-k_count // band)
    pad = max((1 << (w - 1)) - 1 + starts, band + part) + 1 - band - w
    y1_count = g_count + band - 1
    rels = [set() for _ in range(6)]
    for m in range(g_count):
        v = m * (w + 1)
        rels[0].update((v, k) for k in range(m, m + band))
        rels[0].update((v, y1_count + m * pad + t) for t in range(pad))
        for i in range(w):
            rels[5].update({(m * w + i, v), (m * w + i, v + w - i)})
    for k in range(y1_count):
        lo = (k % band) * part
        rels[1].update((k, y2) for y2 in range(lo, min(lo + part, k_count)))
    for s in range(w):
        for idx, p in enumerate(sets):
            y2 = s * len(sets) + idx
            rels[2].update((y2, b * w + s) for b in range(w) if p >> b & 1)
    for j in range(w):
        for x5 in range(starts):
            x4 = j * starts + x5
            rels[4].add((x4, x5))
            rels[3].update((j * w + s, x4) for s in range(w))
    return rels


def part_subsets(make=subsets_instance, label='subsets'):
    """The subset family, or another built from it: the start-keyed excess
    in distinct U contents against |Z| (w 2^(w-1) - 2^w + 1), its count when
    every nonempty subset is some alpha's and every meeting value reaches
    every closer, the per-pair unions of Q references keyed by content
    alone, and every value."""
    print(f'{label}: start-keyed excess against its count, content-keyed unions, size / (W^2 N)', flush=True)
    widths = (2, 3, 4, 5)
    for step, w in enumerate(widths, 1):
        rels = make(w)
        n = sum(len(r) for r in rels)
        width = max(dilworth_width(r) for r in rels)
        parts, q = {}, new_q()
        key, held = startkey_value(rels, parts, q)
        _size, routed_held, _name, sizes = routed_value(rels)
        if (held, routed_held) != (cycle_count(rels),) * 2:
            raise AssertionError(f'subsets w={w}: wrong hexagon count')
        sizes['start-keyed'] = key
        name = min(sizes, key=sizes.get)
        predicted = w * w * 2 * w ** 3 * (w * 2 ** (w - 1) - 2 ** w + 1)
        ww = width * width * n
        t = q['tally']
        cells = ' '.join(f'{k} {v / ww:6.3f}' for k, v in sorted(sizes.items()))
        print(f'[{step}/{len(widths)} done] {label} w={w} W {width} N {n:>7} | excess in distinct U '
              f'{parts["extra_distinct"]} (count {predicted}) = {parts["extra_distinct"] / ww:7.4f} W^2N | '
              f'content-keyed unions {t["extra_distinct"] / ww:7.4f}, Q size {t["q_size"] / ww:7.4f} | {cells} | '
              f'cheapest {name} {sizes[name] / ww:6.3f}', flush=True)


def part_stagger():
    """The staggered-closers family on all five values and the start-keyed
    value's excess, for closers per chain from one up to short windows."""
    rows = []
    for w in (3, 4, 5):
        for closers in sorted({1, w, w * w, max(1, w ** 3 // (2 * w))}):
            rows.append((f'stagger w={w} K={closers}', lambda w=w, k=closers: stagger_instance(w, k)))
    print('Staggered closers: every value and the start-keyed excess, size / (W^2 N)', flush=True)
    for step, (label, make) in enumerate(rows, 1):
        rels = make()
        n = sum(len(r) for r in rels)
        w = max(dilworth_width(r) for r in rels)
        parts = {}
        key, key_held = startkey_value(rels, parts)
        _size, held, _name, sizes = routed_value(rels)
        if (key_held, held) != (cycle_count(rels),) * 2:
            raise AssertionError(f'{label}: wrong hexagon count')
        sizes['start-keyed'] = key
        name = min(sizes, key=sizes.get)
        ww = w * w * n
        cells = ' '.join(f'{k} {v / ww:6.3f}' for k, v in sorted(sizes.items()))
        print(f'[{step}/{len(rows)} done] {label:<20} W {w} N {n:>7} | {cells} | cheapest {name} '
              f'{sizes[name] / ww:6.3f} | excess per occurrence {parts["extra"] / ww:6.3f}, in distinct U '
              f'{parts["extra_distinct"] / ww:6.3f} W^2N', flush=True)


def main():
    if sys.argv[1:2] == ['stagger']:
        part_stagger()
        return
    if sys.argv[1:2] == ['subsets']:
        part_subsets()
        return
    if sys.argv[1:2] == ['cross']:
        part_subsets(cross_instance, 'cross')
        return
    rows = [(f'closers w={w}', lambda w=w: closers_instance(w)) for w in (2, 3, 4, 5)]
    rows += [(label, make) for label, make in cases((2, 3, 4, 5))]
    rows += [(f'tight low w={w}', lambda w=w: tight_instance(w, private=4 * (w + 1))) for w in (3, 4, 5)]
    rows += [(f'thinthin w={w}', lambda w=w: thinthin_instance(w)) for w in (4, 5)]
    rows += [(f'fan-in fat k={k}', lambda k=k: fanin_instance(k, 8, fat=True)) for k in (64, 256)]
    print('Start-keyed joint value against the joint value and the cheapest of four, size / (W^2 N)', flush=True)
    for step, (label, make) in enumerate(rows, 1):
        rels = make()
        n = sum(len(r) for r in rels)
        w = max(dilworth_width(r) for r in rels)
        parts = {}
        size, held = startkey_value(rels, parts)
        joint, joint_held = joint_value(rels)
        cheapest, routed_held, name, _sizes = routed_value(rels)
        want = cycle_count(rels)
        if (held, joint_held, routed_held) != (want,) * 3:
            raise AssertionError(f'{label}: held {held}, {joint_held}, {routed_held} of {want}')
        ww = w * w * n
        r_nodes = parts['kinds'].get('bR', 0) + parts['kinds'].get('fR', 0)
        print(f'[{step}/{len(rows)} done] {label:<16} W {w} N {n:>7} | start-keyed {size / ww:6.3f} (R nodes '
              f'{r_nodes / ww:6.3f}, rest entries {parts["refs"] / ww:6.3f}, beyond one per z '
              f'{parts["extra"] / ww:6.3f}, in distinct U {parts["extra_distinct"] / ww:6.3f}) joint '
              f'{joint / ww:6.3f} | cheapest of four {name} {cheapest / ww:6.3f} '
              f'W^2N | R triples {parts["r_triples"] / (w * n):6.3f} W N, {parts["r_versions"]} versions of '
              f'{parts["r_nodes"]} R keys', flush=True)


if __name__ == '__main__':
    main()
