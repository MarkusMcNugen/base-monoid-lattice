"""The hexagon's degree-ordered value in one hash-consed DAG. Values are taken
in non-increasing degree and each value v takes its live hexagons, keyed by
the value opposite v. Every path set, product and union is a node of one
store in which identical contents get one node, and a union is a crit-bit
tree over its children's ids, so two unions that differ in k children share
all but O(k log) of their nodes. The size is the store's nodes plus edges;
the cycles it holds are checked against closed-walk counts.
"""
import bisect
import collections
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from multi_base_frontier import band, chain_union, dilworth_width, slope  # noqa: E402
from multi_base_hexagon_nested import (  # noqa: E402
    combined_instance, hub_diagonal_instance, pair_explosion_instance)
from multi_base_k_cycle import hexagon_hub_instance  # noqa: E402
from multi_base_width_cycles import cycle_count  # noqa: E402


class Store:
    """Hash-consed nodes with their cycle counts; size is nodes plus edges."""

    def __init__(self):
        self.ids = {}
        self.count = []
        self.size = 0
        self.unit = self.node(('unit',), 1, 0)

    def node(self, key, count, edges):
        found = self.ids.get(key)
        if found is not None:
            return found
        nid = len(self.count)
        self.ids[key] = nid
        self.count.append(count)
        self.size += 1 + edges
        return nid

    def leaf(self, dom, value):
        return self.node(('leaf', dom, value), 1, 0)

    def product(self, kids):
        count = 1
        for kid in kids:
            count *= self.count[kid]
        return self.node(('product',) + tuple(kids), count, len(kids))

    def union(self, kids):
        """The union of disjoint child nodes, as a crit-bit tree over ids."""
        return self._split(sorted(set(kids)))

    def _split(self, ids):
        if len(ids) == 1:
            return ids[0]
        bit = (ids[0] ^ ids[-1]).bit_length() - 1
        cut = bisect.bisect_left(ids, (ids[-1] >> bit) << bit)
        left, right = self._split(ids[:cut]), self._split(ids[cut:])
        return self.node(('union', left, right), self.count[left] + self.count[right], 2)


def path_nodes(store, adj, i, x, sign, dead):
    """For each live value z three steps from x along adj, the node of the
    live paths from x to z, without x and z."""
    dom = (i + sign) % 6
    level = {y: store.unit for y in adj[i].get(x, ()) if (dom, y) not in dead}
    for _ in range(2):
        nxt_dom = (dom + sign) % 6
        kids = collections.defaultdict(list)
        for u, prefix in level.items():
            step = store.product((store.leaf(dom, u), prefix))
            for y in adj[dom].get(u, ()):
                if (nxt_dom, y) not in dead:
                    kids[y].append(step)
        level = {y: store.union(ks) for y, ks in kids.items()}
        dom = nxt_dom
    return level


def hexagon_shared(rels):
    """Returns the DAG size and the cycles it holds."""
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
    store = Store()
    dead = set()
    tops = []
    for v in sorted(deg, key=lambda key: -deg[key]):
        i, x = v
        fwd = path_nodes(store, nxt, i, x, 1, dead)
        bwd = path_nodes(store, prv, i, x, -1, dead)
        zdom = (i + 3) % 6
        prods = [store.product((store.leaf(zdom, z), fwd[z], bwd[z])) for z in fwd if z in bwd]
        if prods:
            tops.append(store.product((store.leaf(i, x), store.union(prods))))
        dead.add(v)
    held = store.count[store.union(tops)] if tops else 0
    return store.size, held


def measure(step, total, label, rels):
    n = sum(len(rel) for rel in rels)
    w = max(dilworth_width(rel) for rel in rels)
    size, held = hexagon_shared(rels)
    want = cycle_count(rels)
    if held != want:
        raise AssertionError(f'{label}: held {held} of {want} cycles')
    print(f'[{step}/{total} done] {label:<22} w {w} N {n:>7} cycles {want:>10} '
          f'shared size/N {size / n:7.2f}', flush=True)
    return n, size


def banded_hubs(rng, m, w, hubs, run):
    """band(m, w) plus `hubs` runs of length `run` at random places, half
    vertical (one x, consecutive y) and half horizontal."""
    rel = set(band(m, w))
    for h in range(hubs):
        at = rng.randrange(m)
        start = max(0, min(m - run, at - run // 2))
        for t in range(run):
            rel.add((at, start + t) if h % 2 else (start + t, at))
    return rel


def part_hubs():
    """Banded hexagons with planted hubs whose degree grows as sqrt(m)."""
    rng = random.Random(53)
    ladder = (256, 512, 1024, 2048)
    ns, sizes = [], []
    print('Banded hexagons with planted hubs of degree ~ sqrt(m)', flush=True)
    for step, m in enumerate(ladder, 1):
        run = int(2 * m ** 0.5)
        rels = [banded_hubs(rng, m, 2, m // 32, run) for _ in range(6)]
        n, size = measure(step, len(ladder), f'm={m} run={run}', rels)
        ns.append(n)
        sizes.append(size)
    print(f'  slope of size against N {slope(ns, sizes):.2f}', flush=True)


def main():
    if sys.argv[1:] == ['hubs']:
        part_hubs()
        return
    rng = random.Random(29)
    ladder = (8, 16, 32, 64)
    sweeps = [('hub', hexagon_hub_instance),
              ('pair explosion', lambda d: pair_explosion_instance(d, d)),
              ('hub with diagonal', lambda d: hub_diagonal_instance(d, d)),
              ('combined', combined_instance)]
    singles = [('band w=1', [band(256, 1) for _ in range(6)]),
               ('band w=2', [band(256, 2) for _ in range(6)]),
               ('band w=4', [band(256, 4) for _ in range(6)]),
               ('chains w=2', [chain_union(rng, 512, 2) for _ in range(6)]),
               ('chains w=4', [chain_union(rng, 512, 4) for _ in range(6)])]
    total = len(sweeps) * len(ladder) + len(singles)
    step = 0
    print('Hexagon value in one hash-consed DAG: size against N', flush=True)
    for name, build in sweeps:
        ns, sizes = [], []
        for d in ladder:
            step += 1
            n, size = measure(step, total, f'{name} d={d}', build(d))
            ns.append(n)
            sizes.append(size)
        print(f'  {name}: slope of size against N {slope(ns, sizes):.2f}', flush=True)
    for label, rels in singles:
        step += 1
        measure(step, total, label, rels)


if __name__ == '__main__':
    main()
