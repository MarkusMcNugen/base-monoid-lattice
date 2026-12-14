"""The hexagon's value in two phases. Phase 1 takes, in wedge order, every
hexagon whose largest wedge has local degree at least T = 4w. Phase 2 keeps
the rest, whose wedges are all low, in the fat-thin order, and its all-thin
remainder in the plain degree order. Phase 2 tracks a walk's incoming chain
only at mixed values (values with a high wedge), checks that every wedge it
passes is low, and splits by chain pair only at a mixed v or a mixed
meeting value, so a part with no high wedge is kept as the fat-thin order
keeps it. Size and cycles held are checked against closed walks, beside
the wedge and fat-thin values.
"""
import collections
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multi_base_frontier import band, chain_union, dilworth_width  # noqa: E402
from multi_base_hexagon_fat import fat_thin_value  # noqa: E402
from multi_base_hexagon_grid import grid_instance  # noqa: E402
from multi_base_hexagon_nested import (  # noqa: E402
    combined_instance, hub_diagonal_instance, pair_explosion_instance)
from multi_base_hexagon_wedge import half, half_edges, wedge_value  # noqa: E402
from multi_base_k_cycle import hexagon_hub_instance  # noqa: E402
from multi_base_square_proof import chain_partition  # noqa: E402
from multi_base_width_cycles import cycle_count  # noqa: E402


def meet(fwd, bwd, zdom, skip, mixed, split_all, detail=None, share=None, by_state=False, merge=False,
         conts=None, group=False, zs=None, third=None):
    """Size and hexagons of the products at the meeting values. A meeting
    value is keyed by chain pair when split_all is set or it is mixed, and
    once otherwise; wedges in skip are left out. With a Counter as detail,
    adds the products, the meeting values, the forward and backward
    meeting states (fstates, bstates), the two-step states of both
    halves and the third-step tuples paid into the meeting states. With a
    set as share, each half is keyed by the content it pays for, and a
    half already in share costs one reference instead; with by_state, a
    half's first two levels form one such node and each of its states at
    the meeting values another, so wedges whose meeting values differ
    still share what they have in common; with by_state 'cont' and conts
    from continuations() per side, a half pays its first level and one
    node per continuation, keyed by the value and the chains allowed
    there, so heads entering one value by different chains share its
    continuation. With group and by_state, a half's two or more states at
    one meeting value form one node, keyed by the head and their contents,
    so a wedge that walks a stored half pays one reference per meeting
    value rather than per state. With by_state 'g' and third(x4, e), the
    allowed third steps (z, chain) back from a backward two-step state,
    the products are keyed at the backward two-step values instead: each
    (x4, e) gets one node G of its meeting values, each pointing at the
    forward half's states at that value that pair with its chain, G and
    those state groups hash-consed by content, so a wedge pays its two
    heads and one reference per G node and nothing per meeting value.
    The state groups and G are keyed by the forward head, whose levels
    fix the paths they stand for. With a set as zs,
    adds the meeting values that hold a product. With merge, a meeting
    value is
    split by chain pair only when one of its pairs is in skip, and kept
    as one product otherwise."""
    f_by, b_by = collections.defaultdict(dict), collections.defaultdict(dict)
    for (z, c), slot in fwd[-1].items():
        f_by[z][c] = slot
    for (z, c), slot in bwd[-1].items():
        b_by[z][c] = slot
    products, held = 0, 0
    need_f, need_b = set(), set()
    for z, fs in f_by.items():
        bs = b_by.get(z)
        if not bs:
            continue
        split = split_all or (zdom, z) in mixed
        if split and merge:
            split = any((zdom, z, c_in, c_out) in skip for c_in in fs for c_out in bs)
        if split:
            for c_in, (fp, _f) in fs.items():
                for c_out, (bp, _b) in bs.items():
                    if (zdom, z, c_in, c_out) in skip:
                        continue
                    products += 1
                    held += fp * bp
                    need_f.add((z, c_in))
                    need_b.add((z, c_out))
        else:
            products += 1
            held += sum(fp for fp, _f in fs.values()) * sum(bp for bp, _b in bs.values())
            need_f.update((z, c) for c in fs)
            need_b.update((z, c) for c in bs)
    if not products:
        return 0, 0
    if zs is not None:
        zs.update(z for z, _c in need_f)
    keyed = 0
    if by_state == 'g':
        size = 1
        heads, fresh = [], []
        for tag, levels in (('f', fwd), ('b', bwd)):
            key = (tag, zdom, tuple(frozenset((s, tuple(v)) for s, v in level.items()) for level in levels[:-1]))
            size += 1 if key in share else sum(1 + preds for level in levels[:-1] for _paths, preds in level.values())
            fresh.append(key not in share)
            share.add(key)
            heads.append(key)
        for x4, e in bwd[1]:
            entries = []
            for z, c_out in third(x4, e):
                fs = f_by.get(z)
                allowed = [c for c in fs if (zdom, z, c, c_out) not in skip] if fs else []
                if not allowed:
                    continue
                gkey = (heads[0], z, frozenset((c, tuple(fs[c])) for c in allowed))
                if gkey not in share:
                    size += 1 + sum(1 + fs[c][1] for c in allowed)
                    share.add(gkey)
                entries.append((z, c_out, gkey))
            if entries:
                key = ('G', zdom, x4, e, heads[0], frozenset(entries))
                if detail is not None and key not in share:
                    detail['g fresh head' if fresh[0] else 'g shared head'] += len(entries)
                size += 1 if key in share else 1 + 2 * len(entries)
                share.add(key)
        keyed = size
    size = 0
    for tag, levels, need in (('f', fwd, need_f), ('b', bwd, need_b)) if not keyed else ():
        head = sum(1 + preds for level in levels[:-1] for _paths, preds in level.values())
        tails = {k: 1 + levels[-1][k][1] for k in need}
        if share is None:
            size += head + sum(tails.values())
            continue
        if by_state == 'cont':
            keys = {st: (tag, zdom, st[0], conts[tag][st][0]) for st in levels[0]}
            head_key = (tag, zdom, frozenset((s, tuple(v), keys[s]) for s, v in levels[0].items()))
            if head_key in share:
                size += 1
            else:
                size += sum(1 + preds for _paths, preds in levels[0].values())
                for st, key in keys.items():
                    size += 1 if key in share else conts[tag][st][1]
                    share.add(key)
                share.add(head_key)
        else:
            head_key = (tag, zdom, tuple(frozenset((s, tuple(v)) for s, v in level.items())
                                         for level in levels[:-1]))
            if not by_state:
                key = (head_key, frozenset((k, tuple(levels[-1][k])) for k in need))
                size += 1 if key in share else head + sum(tails.values())
                share.add(key)
                continue
            size += 1 if head_key in share else head
            share.add(head_key)
        if group:
            by_z = collections.defaultdict(list)
            for k in tails:
                by_z[k[0]].append(k)
            for z, states in by_z.items():
                if len(states) == 1:
                    key = (head_key, states[0], tuple(levels[-1][states[0]]))
                    size += 1 if key in share else tails[states[0]]
                else:
                    key = (head_key, z, frozenset((k, tuple(levels[-1][k])) for k in states))
                    size += 1 if key in share else 1 + sum(tails[k] for k in states)
                share.add(key)
            continue
        for k, cost in tails.items():
            key = (head_key, k, tuple(levels[-1][k]))
            size += 1 if key in share else cost
            share.add(key)
    if detail is not None:
        detail['products'] += products
        detail['meeting'] += len({z for z, _c in need_f})
        detail['fstates'] += len(need_f)
        detail['bstates'] += len(need_b)
        detail['two-step'] += len(fwd[1]) + len(bwd[1])
        detail['third'] += sum(fwd[-1][k][1] for k in need_f) + sum(bwd[-1][k][1] for k in need_b)
    if keyed:
        return keyed, held
    return size + 4 * products + 1, held


def continuations(adj, j, level0, sign, done):
    """For each first-step state (u, c_near) of a half walk from domain j:
    the chains its walk may leave u by (its wedge there not in done), and
    the cost of storing that continuation once, one plus two per state."""
    dom = (j + sign) % 6
    out = {}
    for u, c_near in level0:
        nexts = [(y, c) for y, c in adj[dom].get(u, ())
                 if ((dom, u, c_near, c) if sign > 0 else (dom, u, c, c_near)) not in done]
        out[(u, c_near)] = (frozenset(c for _y, c in nexts), 1 + 2 * len(nexts))
    return out


def useful_two_step(nxt, prv, j, fwd, bwd, done):
    """How many two-step states of a high wedge's walks (forward plus
    backward) have a third step into one of its meeting values."""
    zdom = (j + 3) % 6
    f_by, b_by = collections.defaultdict(set), collections.defaultdict(set)
    for z, c in fwd[-1]:
        f_by[z].add(c)
    for z, c in bwd[-1]:
        b_by[z].add(c)
    meeting = {z for z, cs in f_by.items()
               if any((zdom, z, ci, co) not in done for ci in cs for co in b_by.get(z, ()))}
    useful = 0
    for adj, level, dom, sign in ((nxt, fwd[1], (j + 2) % 6, 1), (prv, bwd[1], (j - 2) % 6, -1)):
        for u, c_near in level:
            for y, c_far in adj[dom].get(u, ()):
                key = (dom, u, c_near, c_far) if sign > 0 else (dom, u, c_far, c_near)
                if key not in done and y in meeting:
                    useful += 1
                    break
    return useful


def low_walk(nxt, prv, j, starts, sign, high, mixed, alive, dead):
    """Levels 1 to 3 of live paths through low wedges from the given first
    tuples (value, chain). A state keeps its chain toward the walk's start
    only at a mixed value; elsewhere the chain is None and paths merge."""
    adj = nxt if sign > 0 else prv
    dom = (j + sign) % 6
    level = {}
    for y, c in starts:
        if (dom, y) in dead:
            continue
        slot = level.setdefault((y, c if (dom, y) in mixed else None), [0, 0])
        slot[0] += 1
        slot[1] += 1
    levels = [level]
    for _ in range(2):
        nxt_dom = (dom + sign) % 6
        grown = {}
        for (u, c_near), (paths, _p) in level.items():
            for y, c_far in adj[dom].get(u, ()):
                tup = (dom, u, y, c_far) if sign > 0 else (nxt_dom, y, u, c_far)
                if tup not in alive or (nxt_dom, y) in dead:
                    continue
                if c_near is not None:
                    wedge = (dom, u, c_near, c_far) if sign > 0 else (dom, u, c_far, c_near)
                    if wedge in high:
                        continue
                slot = grown.setdefault((y, c_far if (nxt_dom, y) in mixed else None), [0, 0])
                slot[0] += paths
                slot[1] += 1
        levels.append(grown)
        level = grown
        dom = nxt_dom
    return levels


def low_pass(nxt, prv, alive, out_len, in_len, high, mixed, fat, group_pairs=False):
    """One pass in degree order over the low hexagons. With fat set, the
    fat-thin order: two pieces at v, then v's fat tuples die. Without it,
    the plain degree order on what is alive: v dies after its turn. At a
    mixed v the products are split by chain pair; with group_pairs, the
    in-chains that allow the same out-chains share one product instead."""
    deg = collections.Counter()
    for (j, x, y, _c) in alive:
        deg[(j, x)] += 1
        deg[((j + 1) % 6, y)] += 1
    dead = set()
    size, held = 0, 0
    for v in sorted(deg, key=lambda key: (-deg[key], key)):
        j, x = v
        back = (j - 1) % 6
        outs = [(y, c) for y, c in nxt[j].get(x, ()) if (j, x, y, c) in alive]
        ins = [(u, c) for u, c in prv[j].get(x, ()) if (back, u, x, c) in alive]
        fat_out = {c for _y, c in outs if out_len[(j, x, c)] >= 2} if fat else set()
        fat_in = {c for _u, c in ins if in_len[(j, x, c)] >= 2} if fat else set()
        if v in mixed and group_pairs:
            allowed = collections.defaultdict(set)
            out_chains = sorted({c for _y, c in outs})
            for a in {c for _u, c in ins}:
                allowed[tuple(b for b in out_chains if (j, x, a, b) not in high)].add(a)
            pairs = [(a_set, set(b_key)) for b_key, a_set in allowed.items() if b_key]
        elif v in mixed:
            pairs = [({a}, {b}) for a in {c for _u, c in ins} for b in {c for _y, c in outs}
                     if (j, x, a, b) not in high]
        else:
            pairs = [(None, None)]
        for a, b in pairs:
            o = [t for t in outs if b is None or t[1] in b]
            i = [t for t in ins if a is None or t[1] in a]
            if fat:
                pieces = (([t for t in o if t[1] in fat_out], i),
                          ([t for t in o if t[1] not in fat_out], [t for t in i if t[1] in fat_in]))
            else:
                pieces = ((o, i),)
            for fwd_start, bwd_start in pieces:
                if not fwd_start or not bwd_start:
                    continue
                fwd = low_walk(nxt, prv, j, fwd_start, 1, high, mixed, alive, dead)
                bwd = low_walk(nxt, prv, j, bwd_start, -1, high, mixed, alive, dead)
                s, h = meet(fwd, bwd, (j + 3) % 6, high, mixed, False)
                size += s
                held += h
        if fat:
            for y, c in outs:
                if c in fat_out:
                    alive.discard((j, x, y, c))
            for u, c in ins:
                if c in fat_in:
                    alive.discard((back, u, x, c))
        else:
            dead.add(v)
    return size, held


def hybrid_value(rels, threshold, parts=None, wedge_stats=None, listings=None, third=None, detail=None,
                 per_wedge=None, share_halves=False, merge_products=False, group_values=False,
                 meeting_sets=None, group_pairs=False):
    """Returns the size of the two-phase value and the hexagons it holds.
    With parts, appends the size and hexagons of each phase; with
    wedge_stats, appends (local degree, product size) for each high wedge
    whose product is not empty; with a Counter as listings, counts for each
    tuple the high wedges whose product pays for it, the third steps of
    their walks in the Counter third when one is given; with a Counter as
    detail, sums meet()'s detail over the wedge phase, and under 'useful'
    the two-step states with a third step into a meeting value; each sum is
    also kept under (key, band), band the wedge's local degree over the
    threshold, capped at 8. With detail and a list as per_wedge, appends
    (local degree, useful two-step states) for each high wedge whose
    product is not empty. With share_halves, the wedge phase stores each
    half once by the content it pays for, and a wedge that walks a stored
    half pays one reference (meet's share); with share_halves 'state',
    by its first two levels and by each state at the meeting values
    (meet's by_state). With merge_products, the wedge phase splits a
    meeting value by chain pair only where one of its pairs is done
    (meet's merge). With group_values and share_halves 'state' or 'cont',
    a half's states at each meeting value are stored as one node (meet's
    group). With share_halves 'g', products are keyed at the backward
    two-step values (meet's by_state 'g'). With a list as meeting_sets,
    appends (local degree, meeting domain, meeting values holding a
    product) for each high wedge whose product is not empty. With
    group_pairs, the low pass groups a mixed value's chain pairs
    (low_pass)."""
    chain_of = [{} for _ in range(6)]
    for i, rel in enumerate(rels):
        for c, chain in enumerate(chain_partition(rel)):
            for t in chain:
                chain_of[i][t] = c
    out_len, in_len = collections.Counter(), collections.Counter()
    nxt = [collections.defaultdict(list) for _ in range(6)]
    prv = [collections.defaultdict(list) for _ in range(6)]
    alive = set()
    for i, rel in enumerate(rels):
        j = (i + 1) % 6
        for x, y in rel:
            c = chain_of[i][(x, y)]
            out_len[(i, x, c)] += 1
            in_len[(j, y, c)] += 1
            nxt[i][x].append((y, c))
            prv[j][y].append((x, c))
            alive.add((i, x, y, c))
    local = {}
    for j in range(6):
        for x in set(nxt[j]) & set(prv[j]):
            for a in {c for _u, c in prv[j][x]}:
                for b in {c for _y, c in nxt[j][x]}:
                    local[(j, x, a, b)] = in_len[(j, x, a)] + out_len[(j, x, b)]
    high = {k for k, d in local.items() if d >= threshold}
    mixed = {(k[0], k[1]) for k in high}
    size, held = 0, 0
    done = set()
    share = set() if share_halves else None
    for wedge in sorted(high, key=lambda key: (-local[key], key)):
        j, x, a, b = wedge
        fwd = half(nxt, j, x, b, 1, done)
        bwd = half(prv, j, x, a, -1, done)
        one = collections.Counter() if detail is not None else None
        conts = None
        if share_halves == 'cont':
            conts = {'f': continuations(nxt, j, fwd[0], 1, done), 'b': continuations(prv, j, bwd[0], -1, done)}
        mode = share_halves if share_halves in ('state', 'cont', 'g') else False
        zs = set() if meeting_sets is not None else None
        back_third = None
        if share_halves == 'g':
            dom4 = (j - 2) % 6

            def back_third(x4, e, dom4=dom4):
                return [(z, c) for z, c in prv[dom4].get(x4, ()) if (dom4, x4, c, e) not in done]
        s, h = meet(fwd, bwd, (j + 3) % 6, done, mixed, True, one, share, mode, merge_products, conts,
                    group_values, zs, back_third)
        if zs:
            meeting_sets.append((local[wedge], (j + 3) % 6, frozenset(zs)))
        size += s
        held += h
        if detail is not None and s:
            one['useful'] += useful_two_step(nxt, prv, j, fwd, bwd, done)
            if per_wedge is not None:
                per_wedge.append((local[wedge], one['useful']))
            band = min(local[wedge] // threshold, 8)
            for key, count in one.items():
                detail[key] += count
                detail[(key, band)] += count
        if listings is not None and s:
            f_paid, f_third = half_edges(nxt, j, x, b, 1, done)
            b_paid, b_third = half_edges(prv, j, x, a, -1, done)
            for t in f_paid + b_paid:
                listings[t] += 1
            last = third if third is not None else listings
            for z in set(f_third) & set(b_third):
                for t in f_third[z] + b_third[z]:
                    last[t] += 1
        done.add(wedge)
        if wedge_stats is not None and s:
            wedge_stats.append((local[wedge], s))
    if parts is not None:
        parts.append((size, held))
    for fat in (True, False):
        s, h = low_pass(nxt, prv, alive, out_len, in_len, high, mixed, fat, group_pairs)
        size += s
        held += h
    if parts is not None:
        parts.append((size - parts[-1][0], held - parts[-1][1]))
    return size, held


def main():
    rng = random.Random(59)
    cases = [('hub d=32', hexagon_hub_instance(32)),
             ('pair explosion d=32', pair_explosion_instance(32, 32)),
             ('hub with diagonal d=32', hub_diagonal_instance(32, 32)),
             ('combined d=32', combined_instance(32)),
             ('grid w=2', grid_instance(2)),
             ('grid w=4', grid_instance(4)),
             ('grid w=6', grid_instance(6)),
             ('band w=1', [band(256, 1) for _ in range(6)]),
             ('band w=2', [band(256, 2) for _ in range(6)]),
             ('band w=4', [band(256, 4) for _ in range(6)]),
             ('chains w=2', [chain_union(rng, 512, 2) for _ in range(6)]),
             ('chains w=4', [chain_union(rng, 512, 4) for _ in range(6)])]
    print('Two-phase hexagon value against the wedge and fat-thin orders: size / N', flush=True)
    for step, (label, rels) in enumerate(cases, 1):
        n = sum(len(rel) for rel in rels)
        w = max(dilworth_width(rel) for rel in rels)
        size, held = hybrid_value(rels, 4 * w)
        wedge, wedge_held = wedge_value(rels)
        fat, fat_held = fat_thin_value(rels)
        want = cycle_count(rels)
        if (held, wedge_held, fat_held) != (want, want, want):
            raise AssertionError(f'{label}: held {held}, {wedge_held}, {fat_held} of {want}')
        print(f'[{step}/{len(cases)} done] {label:<22} w {w} N {n:>7} hexagons {want:>11} '
              f'| two-phase {size / n:7.2f} wedge {wedge / n:7.2f} fat-thin {fat / n:7.2f}', flush=True)


if __name__ == '__main__':
    main()
