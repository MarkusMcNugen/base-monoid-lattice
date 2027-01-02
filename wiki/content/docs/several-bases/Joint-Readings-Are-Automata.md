+++
title = "Joint readings are automata"
weight = 5
aliases = ["/docs/joint-readings/"]
+++

A joint question asks about several tracks at once: how many times did a processor and a device
both act within one frame, how many tuples of relations close a pattern through their shared
channels. Over one ordered input every such question has the same answer shape: a finite automaton
whose runs are the answers, computed in time linear in the input for every pattern. This chapter
builds that automaton and shows what follows from it. The [Collections](../../collections/) part
treats the same questions when the data has no order, where the cost is very different.

## Patterns, channels and joint tuples

A **pattern** is a set of \(k\) relations. Each relation is a track's letter and carries some shared
**channels**: clocks whose ticks cut the input into intervals. A **joint tuple** gives every channel
one of its intervals, so that each relation has an event of its letter in the **cell** its channels'
intervals cut out.

Take two relations, \(x\) and \(y\), both carrying one channel \(c\). A joint tuple picks one
interval of \(c\) that contains an \(x\) and a \(y\). On the input

$$
x \; c \; y \; x \; c \; x \; y \; c
$$

the intervals of \(c\) are \(x\), then \(y\,x\), then \(x\,y\), then the empty one after the last
tick. Two of them contain both letters, so there are two joint tuples.

## The automaton

The automaton's state is the set of relations already placed, together with a record of which
relations' current cells have already seen their letter.

- At an event of its letter, a relation may be placed, but only at the first event of its current
  cell. So each joint tuple has exactly one run: the one that places each relation at the first
  event of its chosen cell.
- A tick of channel \(c\) kills a state in which some but not all of the relations carrying \(c\)
  are placed, since their events would fall in different intervals of \(c\). If none are placed,
  the tick moves their cell on.
- A run accepts when every relation is placed.

On the example, the run for the second interval places \(y\) at its first event and \(x\) at the
\(x\) after it; the run for the third places \(x\) and then \(y\). A run that placed \(x\) in the first
interval dies at the next tick, with \(y\) unplaced. Two accepting runs, two joint tuples.

Whether a cell has already seen its letter is a function of the input, the same in every run. So the
states reachable after a prefix differ only in their placed relations: at most \(2^k\) of them.

## What follows

- Counts are readings. A span's value is its transfer matrix, which counts the ways the span
  takes each state to each other state. The cut law is matrix multiplication, and the
  [Pyramid](../../one-base/storing-and-routing/) stores the matrices. Existence is read off the
  matrices' supports, which compose as well.
- The cost is linear in the input for every pattern, cyclic or not. The pattern enters only
  through at most \(2^k\) states, and that bound is attained for every pattern: on the input with each
  relation's letter once, all \(2^k\) states are reached. The work of a sweep is at most \(2^k\) times
  the input's length.
- The factorized joint value. Built over unions and products of event atoms, the same automaton
  produces the set of joint tuples itself, each once. At any cut that set is the disjoint union, over
  the states the automaton can be in there, of the left partial matches times the right
  completions: the closed blocks and the open edge data of a joint reading.
- It reads the trace monoid. Two symbols that no track carries together step the automaton
  independently, so their matrices commute. The transfer matrix therefore takes one value on every
  rearrangement of the input that keeps its projections, and it is the product of its values on the
  two sides of every consistent cut. The k-track Pyramid can store it at every consistent cut.

## Results and their Lean theorems

| Result | Lean |
|---|---|
| The accepting runs from the empty state are exactly the joint tuples, one run each. | `AutomatonRuns.lean`, `runs_eq`, `one_run_per_tuple`. |
| Every run carries the same seen-letter record, so at most \(2^k\) states, attained for every pattern. | `AutomatonStates.lean`, `reach_flags`, `card_states_le`, `states_attained`. |
| A sweep's work is at most \(2^k\) times the input's length. | `AutomatonStates.lean`, `states_snoc`, `work_le`. |
| Counts are transfer-matrix entries, the cut law is matrix multiplication, existence composes. | `AutomatonMatrices.lean`, `runs_eq_T`, `T_append`, `T_append_ne_zero`, `runs_ne_zero_iff`. |
| The Pyramid stores the matrices, and every span is a product of at most \(2 \lceil \log_2 n \rceil\) of them. | `AutomatonMatrices.lean`, `pyramid_matrices`. |
| The value is one witness per joint tuple, and at a cut a disjoint union over states of left times right. | `AutomatonFactor.lean`, `fam_cons`, `card_fam_joint`, `fam_cut`, `fam_cut_disjoint`. |
| Independent symbols' matrices commute, so the automaton reads the trace monoid and splits at every consistent cut. | `AutomatonMatrices.lean`, `step_comm`, `M_comm`, `T_trace`, `T_cut`. |

## Relation to known work

Joint readings as automata are weighted automata, and their spans' values are transfer matrices, as
in statistical physics and in the counting of automaton runs. Weighted automata over trace monoids,
where independent letters' values must agree in either order, are due to Droste and Gastin. Building
an automaton's answers as a circuit of unions and products, and keeping them under updates with
balanced decompositions, is the work of Amarilli, Bourhis, Jachiet and Mengel, of Losemann and
Martens, and of Niewerth, which overlaps the Pyramid of joint readings. Zielonka's asynchronous automata
compute finite-state questions over a trace monoid with local states, one per track. The point here
is the contrast with collections: over one ordered input every pattern costs linear time, while over
relations with no order the exponent of the input size depends on the pattern.
