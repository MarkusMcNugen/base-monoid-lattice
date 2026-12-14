# The base monoid lattice

The base monoid lattice is a way to build a system from a base monoid and the
homomorphisms out of it. Everything the system computes about its input is a
reading: a homomorphism from words of the base into another monoid, which must
satisfy one law. Homomorphisms compose and pair, so new readings can be built
from existing ones without limit: a reading of a reading is a reading, any two
readings meet in their pair, and every point reached this way connects to
every other. The result is a lattice with no fixed list of dimensions and no
predefined edges.

This document covers one base. [MULTI_BASE_LATTICE.md](MULTI_BASE_LATTICE.md)
extends it to several synchronized bases, read together through their trace
monoid. The base monoid lattice is the two together.

This document states the idea in general terms. Three kinds of system built on
it serve as examples: a text search engine, a binary translator with a video
engine, and a quantum circuit builder.

## The law

```text
of(u ++ v) == join(of(u), of(v))      for every word and every cut of it
of(empty)  == identity
```

`++` is concatenation in the base and `join` is the operation of the monoid
the reading takes its values in. This is the Cut law. It says that `of` is a
monoid homomorphism, and it is the acceptance test for every reading: a
summary that passes it at every cut is a reading, and a summary that fails at
one cut is not.

In code a reading is two small traits, here in Rust:

```rust
pub trait Monoid {
    type Value: Clone + PartialEq + Debug;
    fn empty(&self) -> Self::Value;
    fn join(&self, left: &Self::Value, right: &Self::Value) -> Self::Value;
}

pub trait Reading<Letter>: Monoid {
    fn of(&self, letter: &Letter) -> Self::Value;
}
```

A reading gives a value to one letter. The value of a word is the join of its
letters' values in order.

## What the law gives

- One pass serves every question. A pair of readings is a reading, so one
  pass computes every reading wanted, each once, shared by every operation
  that needs it.
- Any span comes from stored pieces. With a reading stored for each chunk and
  each power-of-two run of chunks, the reading of any span is a few joins.
- Work splits anywhere. The reading of a word is the join of the readings of
  its parts however the word is cut, so lanes of a vector register, cores,
  devices and machines can each compute a part.
- What cannot matter is skipped. A reading whose join is a union can show
  that a chunk contains nothing a question needs, and the chunk is never read.
- The route is free. Every bracketing of the joins gives the same value, so
  the order of work is chosen for speed alone, by measurement.
- Change is local. An append adds chunks, and an edit changes the stored
  values on one path of the tree.

## A worked example

Take the bytes of a text file under concatenation as the base.

| Reading | Value | Join | What it determines |
|---|---|---|---|
| lines | the number of newline bytes | addition | how many lines a span contains |
| present | the set of byte values seen | union | whether a span can contain a given byte |
| quote | whether the span flips the state "inside a quoted string" | composition | where a token may begin |
| edges | the incomplete character at each end of the span | gluing the ends | whether a cut splits a character |

All four pass the Cut law. Their tuple is one reading, computed in one pass.

"Does this span contain a newline" is `lines` followed by the map `n > 0`,
which sends addition to logical or. That map is a homomorphism of the values,
so the result is a reading too, one rung coarser, and it is computed from the
stored values of `lines` without reading the bytes again.

The length of the longest line fails the law: a line can cross the cut, so
the results of the two halves do not determine the result of the whole. The
remedy is to extend the value, not to give up the law. Store four values for
a span: whether it contains a newline, the length before its first newline,
the longest complete line inside it, and the length after its last newline.
Two such values join by gluing the end of the left one to the start of the
right one. That value passes the law, and the longest line of the whole file
is read from it at the end. A question that is not a reading is computed by a
read-out of a reading that is.

## Readings

A reading is a homomorphism out of the base. The words it cannot tell apart
form a congruence: words with equal readings are interchangeable for
everything that reading determines.

There are two kinds, and the difference matters.

- Semilattice readings have a join that is idempotent and commutative: set
  union, maximum, logical or. Presence sets are the main case. They are what
  makes skipping sound: a test used for skipping must accept the join of any
  values one of which it accepts. They merge in any order, so they can be
  combined across a collection of inputs, not only within one input.
- General monoid readings are counts (addition), transitions (composition)
  and edge states. The ones that do not commute join in sequence and stop at
  the boundary of an ordered input.

Some summaries look as if they need the whole input: the state of a lexer, a
running decay, a carry. They become readings as transitions: the value of a
span is the function from the state before it to the state after it, and
functions compose. Quote parity, character edges, an exponential decay (an
affine map) and carry propagation (generate, propagate) all have this form.

What is not finite-state is not a reading: a pattern with back-references, a
query with memory. Those are queries over the lattice. They use readings to
skip and to start, and run in sequence over what is left.

## Building readings from readings

Five constructions take readings to readings. Each one is a homomorphism
attached to something already in the lattice, which is why the lattice has no
end.

1. Then. A reading followed by a homomorphism of its values is a reading, one
   rung coarser, computed from the stored values of the finer one. The
   target of any reading is a monoid, so it is a base with readings of its
   own.
2. Pair. The tuple of two readings is a reading whose join works component
   by component. It is the coarsest reading that determines everything either of
   the two determines. Any two readings can be paired, so any two points of the
   lattice connect.
3. Expand. A level of description whose letters each expand into a word of
   the level below (a stage into operations, an operation into gates, a token
   into bytes) is joined to it by a homomorphism of free monoids. Every
   reading of the lower level is then a reading of the upper one: the reading
   of a letter is the reading of what it expands to.
4. Lens. A decoder turns one base into another: bytes into code units,
   cells, samples or tokens. A reading of the decoded base, composed with the
   lens, is a reading of the original wherever the lens respects the cut,
   which is at the boundaries of its units. Lenses compose, so over one input
   they form a tree of ladders.
5. Narrow. A value stored at one width or precision maps to a narrower one:
   128, 64, 32, 18 bits; exact, rounded, approximate. Where the map is a
   homomorphism on the values that occur, the narrow rung is exact and
   cheaper. Where it is not, it is a sound approximation or it is not used.
   The narrowest exact rung is taken for each input and widened on demand.

A ladder is a chain made by repeating one construction: the cuts of a text
(bytes, spans, lines, tokens, supertokens), the widths of a vector unit, a
tower of fields, the levels of a description, the rungs of fidelity. Each
rung is a monoid, each step is a homomorphism, and no ladder has a last rung
fixed in advance.

```text
                        expand: a coarser level
                                  ^
                                  |
  narrow: a smaller width <-- a reading --> lens: a decoded base
                                  |
                                  v
                        then: a map of its values

  Every arrow is a homomorphism. Every arrowhead is a reading with arrows of
  its own, and any two readings meet in their pair.
```

## A lattice without fixed dimensions

Order the readings of one base by "is a homomorphic image of". The result is
a lattice: the meet of two readings is their pair, and their join is what
both map onto. In the terms of universal algebra it is the lattice of
congruences of the base.

Each point is a monoid, so this is a lattice of monoids. The whole tuple of
readings of an input joins component by component when inputs are
concatenated, so the tuples form a monoid of lattices. Both hold at once for
one reason: every reading is a homomorphism out of the same base, so all of
them compose along one axis, concatenation. A lattice of unrelated monoids
would have no such property.

A grid appears when ladders cross: one coordinate for each ladder a question
can move along. In a text search engine built this way, the coordinates are
the lens, the cut of the data, the level of the pattern, the cut of the
result, the version of the input and the fidelity, with one more coordinate
for how the work is executed. These coordinates are not the definition of the
lattice. They are the ladders that system has attached. The design is
dimensionless in this sense: it names no number of dimensions and needs none.
It is a multi-dimensional lattice with no predefined edges, where a new point
is added when needed by extending one monoid ladder.

What follows for design:

- A new dimension is not a redesign. Attaching a homomorphism to a point
  makes the rung, and every point already measured stays valid.
- A design question is not "A or B" where both can exist. It is "which
  homomorphisms connect where, and what does the router measure". Forms that
  can coexist are both built, each when first needed, and each question is
  routed to the faster one.
- Only what is stored is finite: the readings built and the costs measured.

## Storing readings: the Pyramid

For one input and one reading, store the value of every chunk (a fixed number
of letters) and of every run of 2, 4, 8 and more chunks. The reading of any
span is then a partial chunk at each end and at most two stored values a
level between them (`Pyramid`).

- A reading is built when first needed and then stored under a key made from
  the content, so every later operation on the same content reuses it.
- All readings of an input share one chunk grid, so a tuple of readings has
  one set of boundaries.
- A budget bounds what is stored, and the least recently used is removed
  first.
- An append extends the lowest level. An edit recomputes one path to the top.

## Executing: every schedule is a bracketing

A fold over the letters can be bracketed in many ways: left to right, in the
lanes of a vector register, in chunks across cores, as a tree, on another
device. Associativity makes all of them equal. So the hardware is one
coordinate of the grid that changes cost and never the answer: device, vector
width, cores, cache level, memory tier.

A scheduler needs three facts about a reading: that its join is associative,
which always holds; whether it commutes, in which case parts may merge in any
order; and what it costs.

## Questions: exactness and translation

A question is computed at a point: this reading, at this cut, through this
lens, at this fidelity.

- A reading determines a question exactly when words the reading cannot tell
  apart are words the question does not tell apart. The smallest reading that
  determines a regular pattern is the pattern's syntactic monoid. Byte presence
  determines which bytes occur. Presence of runs of `k` bytes, stored with the two
  ends of the span, determines a literal of `k` bytes and filters longer ones.
  Counts determine questions that ignore order.
- A reading coarser than the question still helps when it is sound, meaning
  that it never drops a true answer. It filters, and a finer reading confirms
  what passes.
- A question asked at one level is computed at another only where the two
  are proven equal. Between a finer and a coarser cut the proof has one
  shape. Every result at the fine cut is on the coarse cut, where the coarse
  level gives it alone; or inside one coarse unit, which is then searched; or
  across a joint, which is then checked. Translation is used only where this
  split is proved, and then only where it is measured faster.
- The result has a cut of its own: yes or no, which input, which line, which
  span, how many. The gap between the cut that is read and the cut of the
  result is what early stopping uses.

## The router

Among routes proven to give the same result, the one that measures fastest is
used. The router stores a table for each host of what each route cost for a
question on a content, times the routes not taken while the machine is idle,
and switches from the route in use only to one that has been faster in
repeated paired rounds.

Nothing in the lattice assumes which reader, width or device wins. The claim
is narrower: all of them read the same base, so the readings they make are
shared, and the choice among them is free.

## Pricing: a geometry on the grid

When the moves on the grid are priced in one unit, the grid has exchange
rates and a search can follow them: take the move that returns the most for
its price, and stop where the rates agree. A text search engine prices
readings in bits, since a reading is a sufficient statistic for the questions
it determines. A quantum circuit builder prices its error budget in gates: one
more bit of margin, one qubit and one rotation each have a measured price in
the same unit. Pricing is the least developed part of the design.

## Building as well as measuring

Measuring reads a given word. Building is the inverse problem: find the word
whose meaning is the task's and whose cost is least. The same structure
serves both.

- The levels of description (task, stages, operations on registers, gadgets,
  instructions) are free monoids joined by expansions.
- Each expansion is proved to commute with meaning before it is used, so a
  question is computed at the coarsest level proved equal, and the finer
  level confirms.
- A design is a point: a width for each register, a variant for each
  operation, a schedule, an encoding, a fidelity. Readings are stored for
  each part, so a neighboring design is read again only where it differs.
- Certification runs the cheapest check first and ends at an authority
  outside the system: an exact model, one sweep, many random draws, a proof
  over every branch, the official verifier.

## What must be proved

| Thing | Obligation | Check |
|---|---|---|
| a reading | the Cut law | split words at random cuts and compare, reporting the first cut that breaks it |
| a map after a reading | it is a homomorphism of the values | compare on the prefixes of a word, reporting the first that breaks it |
| an expansion | it commutes with meaning | every input, or an exact sweep |
| a translation between levels | equal answers | the split by the cut, proved for each shape |
| an approximate reading | it never drops a true answer | by construction, and against the exact reading |
| a route | the same output as the reference | a verifying build, or an outside verifier whose result is final |

## Extending the lattice

- A reading: give `empty`, `join` and `of`; pass the Cut law test; say
  whether the join commutes and whether it is idempotent; say what it determines
  or filters.
- A rung: give the map from the rung above and test that it is a
  homomorphism; where it is not, mark the rung approximate and show that it
  is sound.
- A level: give the expansion to the level below and prove that it commutes
  with meaning.
- A lens: give the decoder and say where it respects the cut; readings of
  the decoded base are stored under the lens's own path.
- A route: prove it equal to a route already there, then let the router time
  it.

A reading is named by its path: base, chain of lenses, homomorphism, width.
Stored values are keyed by content and path.

The lattice over several synchronized base monoids, read together at
consistent cuts, with the cost laws of its joint readings, is described in
[MULTI_BASE_LATTICE.md](MULTI_BASE_LATTICE.md).

## Where the law does not reach

- A summary that fails the Cut law is not a reading. Its value is extended
  until it passes, or it is a query that runs over readings.
- A reading is worth storing only where something reuses it or it rules work
  out. The law makes sharing possible; measurement shows where it helps.
- Ordered readings do not cross an unordered collection. Commutative ones do.
- An approximate reading only filters. Every hit it passes needs an exact
  check.
- Equal answers are proved, never assumed. A route that is only plausible is
  not in the table.

## Three example systems

| System | Base | Readings | Ladders | Chosen by measurement |
|---|---|---|---|---|
| a text search engine | bytes | byte and token presence, counts, character edges, lexer restart state | cut, lens (encodings, tables, trees, archives), pattern level, vector width, device | the reader and route for a query on a host |
| a binary translator with a video engine | the micro-operations of a translated block; the lines of a block move | flags wanted and set, stack effects | vector width, raster operation, pixel width, backend | the kernel for an operation |
| a quantum circuit builder | circuit instructions | meaning on bits and phase, gate counts, qubits in use, error margin | description levels, phase precision, field tower, fidelity, input ranges | the design with the best score |

## Relation to known work

Every part is classical. Readings are list homomorphisms. The lattice of
readings is a congruence lattice. The exactness of a reading for a pattern is
Eilenberg's correspondence between varieties of languages and monoids. The
split by the cut is a Galois connection, as in abstract interpretation.
Lenses index a fibration. Schedules are the bracketings of the Tamari
lattice. Stored values in a tree are the cached monoid summaries of ropes and
segment trees, skipping by stored summaries is the zone map, and choosing among
equal programs by timing is the autotuner. The design is their combination
under one law, with one set of readings serving pruning, routing, pricing and
proof.

On the name: the design is called the base monoid lattice because every
reading is a homomorphism out of a base monoid, one free monoid here or the
trace monoid of several synchronized bases in
[MULTI_BASE_LATTICE.md](MULTI_BASE_LATTICE.md). "Interval monoid", another
name it could have had, already names an object of Garside theory.

## Vocabulary

| Term | Meaning |
|---|---|
| base | the free monoid the system reads: letters under concatenation |
| reading | a homomorphism out of the base that satisfies the Cut law |
| Cut law | `of(u ++ v) == join(of(u), of(v))` at every cut |
| read-out | a last map on a reading's value that need not be a homomorphism |
| rung | one monoid on a ladder |
| ladder | a chain of rungs joined by homomorphisms, with no fixed last rung |
| cut | a grouping of letters into units; cuts are ordered by refinement |
| lens | a decoder from one base to another |
| Pyramid | a reading stored for each chunk and each power-of-two run of chunks |
| point | one rung on every ladder a question uses |
| route | a way to compute an answer; routes proven equal are chosen by time |
| router | the table of measured costs and the rule that picks a route from it |
