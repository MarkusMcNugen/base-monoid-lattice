+++
title = "The hexagon appendix"
weight = 7
+++

The appendix of [`docs/MULTI_BASE_LATTICE.md`](https://github.com/MarkusMcNugen/base-monoid-lattice/blob/main/docs/MULTI_BASE_LATTICE.md)
studies the hexagon: the 6-cycles through six relations, each a set of pairs between two of six
domains, the last domain joined back to the first. N is the number of tuples and w the largest
width, the least number of monotone chains that cover a relation ([Joint readings](Joint-Readings.md)).
The question is how small a factorized value of the hexagons can be, a structure of disjoint unions
and products that lists every hexagon exactly once, and how fast the hexagons can be counted.

## The main results

- The per-pair keyed value has size at most 59 w^2 N + 18 w N on each side (Theorem V), and the
  same order counts the 6-cycles in O(w^2 N) time (Theorem W). Both are proved in Lean.
- The fat-thin value alone is O(w^3 N), and the tight family reaches that rate.
- Lemmas A to G, P, S and T, Corollaries G1, H and R, Theorems G, I, K, L, M, N, Q, V and W, and
  Propositions J and O are the steps of these bounds; [`formal/README.md`](https://github.com/MarkusMcNugen/base-monoid-lattice/blob/main/formal/README.md)
  lists the Lean file that proves each one.
- Candidate bounds that fail are refuted by explicit families of relations (R1 to R16, among them the
  spike, the hub grid, the fan-in hub and the shift lattice), each proved in Lean to exceed the bound
  for large enough parameters.

## Measured values

Beside the proofs, the appendix measures each value's size against W^2 N on families of relations,
with the [Checkers](Checkers.md). For example, the count of 6-cycles agrees with the closed walks on all
36 families run, and its work on the tight family falls with w: 0.62, 0.42, 0.33 and 0.28 W^2 N for
w = 2 to 5.
