+++
title = "Joint readings"
weight = 5
+++

A joint question is about several tracks at once, such as how many tuples of k relations close a
cycle through their shared values. How much it costs depends on whether the input is ordered.

## One ordered input: automata

In one ordered input, the distinct joint tuples of a pattern of k relations are the accepting runs
of a weighted automaton whose state is the set of relations already placed. A relation is placed
only at the first event of its cell, so each joint tuple has exactly one run.

- Counts and existence are readings: a span's value is its transfer matrix, the cut law is matrix
  multiplication, and the Pyramid stores the matrices.
- The cost is linear in the input for every pattern, cyclic or not. The pattern enters only through
  at most 2^k states, and that bound is reached.
- Matrices of symbols on tracks that share nothing commute, so the automaton is a reading of the
  trace monoid itself, and the k-track Pyramid can store it at every consistent cut.

## Relations with no order: width

Relations with no order of their own, such as identities across a collection, cost more: the
exponent of N, the number of tuples, is set by the pattern, and worst-case inputs reach the
fractional edge cover bound, N^(k/2) for a k-cycle.

The width w of a relation is the least number of monotone chains that cover it in its domains'
orders (its Dilworth width). It measures how much order a collection supplies: 1 for the relations
of one ordered input, about 1.3 sqrt(N) for uniformly random ones. The document's cost results are
stated in N and w:

- A triangle costs at most `|R1| + w(R1) (2|R0| + |R2|)`, and bands show this is tight.
- A factorized value of the k-cycles (disjoint unions and products of tuples) is linear in N at each
  fixed width, for every k. The exponent ceil((k-2)/2) of w is reached for every k, and is proved as
  an upper bound for k up to 9 and for several classes of 10-cycles.
- The square of width-w relations has a factorized value of size at most 16 N w.
- The hexagon, the 6-cycle, has a value of size O(w^2 N) and is counted in O(w^2 N) time; see
  [The hexagon appendix](The-Hexagon-Appendix.md).

The full text, with every bound's proof and its Lean file, is the "Cost of joint readings" section
of [`docs/MULTI_BASE_LATTICE.md`](https://github.com/MarkusMcNugen/base-monoid-lattice/blob/main/docs/MULTI_BASE_LATTICE.md).
