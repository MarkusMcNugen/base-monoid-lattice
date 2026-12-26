+++
title = "Storing and routing"
weight = 3
aliases = ["/docs/storing-and-routing/"]
+++

The cut law means a reading never has to be computed twice for the same data, and never has to be
computed in one particular order. This chapter turns those two facts into a design: a store from
which any span's reading is a few joins, a scheduler that may split the work any way it likes, and
a router that picks, among routes proved to agree, the one that measures fastest.

## The Pyramid

Cut the input into chunks of a fixed number of letters. For one reading, store the value of every
chunk, of every aligned pair of chunks, every aligned run of four, eight and so on. That is the
**Pyramid**: level 0 holds the chunks, level \(j\) the runs \([m 2^j, (m+1) 2^j)\).

The reading of any span is then a partial chunk at each end and, between them, at most two stored
values per level. Take 16 chunks and the span from the start of chunk 3 to the end of chunk 12:

```text
level 2   [ 0 .. 3 ][ 4 .. 7 ][ 8 .. 11][12 .. 15]
level 1   [0 1][2 3][4 5][6 7][8 9][10 11][12 13][14 15]
level 0    0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15

span                3 [ 4 .. 7 ][ 8 .. 11] 12
```

Four stored values cover it: chunk 3, the run 4 to 7, the run 8 to 11, and chunk 12. Their join is
the span's reading, by the cut law. Over \(n\) chunks every span needs at most
\(2 \lceil \log_2 n \rceil\) stored values, plus the partial chunks at its ends.

- A reading is built when first needed and then stored under a key made from the content, so every
  later operation on the same content reuses it.
- All readings of an input share one chunk grid, so a tuple of readings has one set of boundaries.
- A budget bounds what is stored, and the least recently used is removed first.
- An append extends the lowest level. An edit recomputes one path from the changed chunk to the top.

## Any stored span is a piece

The Pyramid's runs are not the only reusable pieces. Any span whose value has been stored, at any
extent, can stand in for its letters, because every tiling of a span gives the same value. So
answering a span is a shortest-path problem: find the fewest stored pieces that tile it. The
Pyramid's dyadic pieces guarantee a route of at most \(2 \lceil \log_2 n \rceil\) pieces, and every
extra stored span can only shorten the best route.

Precisely, for a homomorphism \(f\) out of any monoid and any two lists of pieces with the same
product:

$$
f(t_1 t_2 \cdots t_m) = f(t_1) f(t_2) \cdots f(t_m), \qquad
t_1 \cdots t_m = s_1 \cdots s_p \implies f(t_1) \cdots f(t_m) = f(s_1) \cdots f(s_p).
$$

| Result | Lean |
|---|---|
| A span tiled by pieces reads as the join of the pieces' values. | `TilingInvariance.lean`, `value_tiling`. |
| Two tilings of one span give the same value. | `TilingInvariance.lean`, `tilings_agree`. |
| Splitting a tiling anywhere and joining the two parts gives the same value. | `TilingInvariance.lean`, `value_tiling_bracket`. |
| Every route through stored pieces reads the span's value. | `QueryRoute.lean`, `routeVal_eq`. |
| The shortest route is at most \(2 \lceil \log_2 n \rceil\) pieces over \(n\) chunks. | `QueryRoute.lean`, `dyadic_route`, `shortest_le_log`. |
| Storing more spans never lengthens the shortest route, and a stored span is one piece. | `QueryRoute.lean`, `shortest_mono`, `shortest_kept`. |

These are stated for any base monoid, so they hold equally for one track and for several tracks read
together ([Several bases](../../several-bases/)).

## Every schedule is a bracketing

A fold over the letters can be bracketed in many ways: left to right, in the lanes of a vector
register, in chunks across cores, as a tree, on another device. Associativity makes all of them
equal. So the hardware is a coordinate of the work that changes its cost and never its answer:
device, vector width, cores, cache level, memory tier.

A scheduler needs three facts about a reading:

- That its join is associative, which always holds.
- Whether it commutes, in which case partial results may merge in any order, such as whichever core
  finishes first.
- What it costs.

## Questions: exact, sound, or translated

A question is computed at a point: this reading, at this cut, through this lens, at this fidelity.

- A reading determines a question exactly when words the reading cannot tell apart are words the
  question does not tell apart. The smallest reading that determines a regular pattern is the
  pattern's syntactic monoid. Byte presence determines which bytes occur. Presence of runs of \(k\)
  bytes, stored with the two ends of the span, determines a literal of \(k\) bytes and filters
  longer ones.
- A coarser reading still helps when it is sound, meaning that it never drops a true answer. It
  filters, and a finer reading confirms what passes.
- A question asked at one level is computed at another only where the two are proved equal. Between
  a finer and a coarser cut the proof has one shape: every result at the fine cut either lies on the
  coarse cut, where the coarse level gives it alone, or inside one coarse unit, which is then
  searched, or across a joint, which is then checked.
- The result has a cut of its own: yes or no, which input, which line, which span, how many. The gap
  between the cut that is read and the cut of the result is what lets a search stop early.

## The router

Among routes proved to give the same result, the router uses the one that measures fastest. It keeps
a table, for each host, of what each route cost for a question on a content. It times the routes not
taken while the machine is idle, and it switches from the route in use only to one that has been
faster in repeated paired rounds.

Nothing in this design assumes which reader, width or device wins. The claim is narrower: all of
them read the same base, so the readings they make are shared, and the choice among them is free.

## Pricing and building

When the moves on the grid of ladders are priced in one unit, the grid has exchange rates, and a
search can follow them: take the move that returns the most for its price, and stop where the rates
agree. A text search engine prices readings in bits, since a reading is a sufficient statistic for
the questions it determines. A quantum circuit builder prices its error budget in gates: one more
bit of margin, one qubit and one rotation each have a measured price in the same unit.

Building is the inverse of measuring: find the word whose meaning is the task's and whose cost is
least. The same structure serves both.

- The levels of description (task, stages, operations on registers, gadgets, instructions) are free
  monoids joined by expansions.
- Each expansion is proved to commute with meaning before it is used, so a question is computed at
  the coarsest level proved equal, and the finer level confirms.
- A design is a point: a width for each register, a variant for each operation, a schedule, an
  encoding, a fidelity. Readings are stored for each part, so a neighboring design is read again
  only where it differs.
- Certification runs the cheapest check first and ends at an authority outside the system: an exact
  model, one sweep, many random draws, a proof over every branch, the official verifier.

## What must be proved

| Thing | Obligation | Check |
|---|---|---|
| A reading. | The cut law. | Split words at random cuts and compare, reporting the first cut that breaks it. |
| A map after a reading. | It is a homomorphism of the values. | Compare on the prefixes of a word, reporting the first that breaks it. |
| An expansion. | It commutes with meaning. | Every input, or an exact sweep. |
| A translation between levels. | Equal answers. | The split by the cut, proved for each shape. |
| An approximate reading. | It never drops a true answer. | By construction, and against the exact reading. |
| A route. | The same output as the reference. | A verifying build, or an outside verifier whose result is final. |

## Where the law does not reach

- A summary that fails the cut law is not a reading. Its value is extended until it passes, or it is
  a query that runs over readings.
- A reading is worth storing only where something reuses it or it rules work out. The law makes
  sharing possible; measurement shows where it helps.
- Ordered readings do not cross an unordered collection. Commutative ones do.
- An approximate reading only filters. Every hit it passes needs an exact check.
- Equal answers are proved, never assumed. A route that is only plausible is not in the table.

## Relation to known work

Stored values in a tree are the cached monoid summaries of ropes and segment trees, and skipping by
stored summaries is the zone map of database storage. The bracketings of a fold are the elements of
the Tamari lattice. The split by the cut is a Galois connection, as in abstract interpretation.
Choosing among equal programs by timing is autotuning. The design is their combination under one
law, with one set of readings serving pruning, routing, pricing and proof.
