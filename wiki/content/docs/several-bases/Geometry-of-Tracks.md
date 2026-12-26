+++
title = "Geometry of tracks"
weight = 4
+++

With one track, readings form a lattice and cuts form a line. With several, both acquire shape: the
subsystems of a machine form a cube, a cut has a type that says which subsystems it respects, and a
store can be built that answers any span of any subsystem in logarithmic time. This chapter works
out that shape for the case every machine has, a shared clock, and then for stored values.

## With only a clock shared: an exact cube

Suppose every track carries a clock tick \(t\), every other letter lies in one track only, and each
track has at least one letter of its own. For a set \(S\) of tracks, look at the kernel of the
projection onto the clock and the tracks of \(S\): two inputs are related when those tracks see the
same words.

- These kernels form an exact Boolean \(k\)-cube for \(k\) tracks. The meet of two vertices is the
  vertex of the union of their sets, and the join is the vertex of the intersection.
- The vertex of the empty set is not "everything is related". It is the clock's kernel: two inputs
  with the same number of ticks. Two disjoint sets of tracks still have the tick count in common.
- Each vertex carries its subsystem's whole lattice of readings, and each face of the cube is a
  subsystem.
- A new track doubles the cube and leaves every old vertex, and so every reading already measured,
  where it was.

Every machine a system models is such a cube of subsystems, read off one combined base.

## Cut types

At a consistent cut, a track may be cut just after a tick or somewhere between ticks. A cut has two
**types**: the set of tracks cut just after the tick below it, and the set cut just before the tick
above it. It is **aligned** on a set \(S\) of tracks when one of its types contains \(S\), and then
it is aligned on every subset of \(S\).

**Theorem.** A joint reading over the tracks \(S\) obeys the cut law at every cut aligned on \(S\).
At every cut not aligned on \(S\), some joint reading over \(S\) fails: the count of pairs of letters
of tracks of \(S\), from two of them or from one, between the same two ticks.

So the cuts at which every joint reading over \(S\) obeys the law are exactly the cuts aligned on
\(S\). Readings and cut types sit on the same cube: the face \(S\) owns its joint readings and the
cuts aligned on it.

## The edges of a face

Cutting a joint reading at a cut that is not aligned needs only a little more: the single tracks'
readings of the partial intervals at that cut. A joint value extended by its open intervals keeps,
at each edge, the content of the interval that is still open, and those contents are the single
tracks' own readings of their parts of the interval. So the edge data of a face are readings of its
vertices.

## The k-track Pyramid

A **k-track Pyramid** stores, for each face that has joint readings, a **spine** of joint values over
the cuts aligned on that face, and each track's own Pyramid for the edge data. A span then costs
\(O(\log n)\) joins on the spine plus the edge queries: at most \(2 \lceil \log_2 n \rceil\) stored
spine values, and at each edge the single tracks' readings of the partial interval, each answered by
that track's own Pyramid in at most \(2 \lceil \log_2 n \rceil\) pieces.

## Results and their Lean theorems

| Result | Lean |
|---|---|
| With only a clock shared, the kernels form an exact Boolean cube, meet union and join intersection. | `ClockCube.lean`, `K_union`, `K_inter`, `K_le_iff`, `K_injective`. |
| Each vertex carries its subsystem's lattice, faces are subsystems, a new track doubles the cube. | `ClockCube.lean`, `vertex_base`, `vertex_lattice`, `face_le`, `card_double`, `new_track`. |
| A cut aligned on \(S\) is aligned on every subset of \(S\). | `CutTypes.lean`, `aligned_iff`, `Aligned.mono`. |
| Joint readings over \(S\) obey the cut law at aligned cuts, and some fails at every other cut. | `CutTypes.lean`, `cut_law_aligned`, `not_aligned_fails`, `read_mul_iff`. |
| The edges of a face are the single tracks' readings of the partial intervals. | `EdgeExtension.lean`, `ext_left`, `ext_right`, `trackContent_prod`, `trackContent_comm`, `joint_map`. |
| The spine obeys the cut law, and any span is \(O(\log n)\) spine values plus the edge queries. | `TrackPyramid.lean`, `spine_cut`, `spine_route`, `span_ext`, `span_cost`. |

## Relation to known work

The cube of subsystems is the data cube of online analytical processing, here as a cube of kernels
of one base rather than of aggregates over one table. The k-track Pyramid generalizes the segment
tree from one sequence to synchronized ones.
