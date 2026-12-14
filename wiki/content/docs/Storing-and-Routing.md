+++
title = "Storing and routing"
weight = 3
+++

## The Pyramid

For one input and one reading, store the value of every chunk (a fixed number of letters) and of
every run of 2, 4, 8 and more chunks. The reading of any span is then a partial chunk at each end
and at most two stored values a level between them.

- A reading is built when first needed and stored under a key made from the content, so every later
  operation on the same content reuses it.
- All readings of an input share one chunk grid.
- A budget bounds what is stored, and the least recently used is removed first.
- An append extends the lowest level, and an edit recomputes one path to the top.

## Every schedule is a bracketing

A fold over the letters can be bracketed in many ways: left to right, in the lanes of a vector
register, in chunks across cores, as a tree, on another device. Associativity makes all of them
equal, so the hardware changes the cost and never the result. A scheduler needs three facts about a
reading: that its join is associative, which always holds; whether it commutes, in which case parts
may merge in any order; and what it costs.

## Questions

A question is computed at a point: a reading, at a cut, through a lens, at a fidelity.

- A reading determines a question exactly when words the reading cannot tell apart are words the
  question does not tell apart. The smallest reading that determines a regular pattern is the
  pattern's syntactic monoid.
- A coarser reading still helps when it is sound, meaning it never drops a true result: it filters,
  and a finer reading confirms what passes.
- A question asked at one level is computed at another only where the two are proven equal.

## The router

Among routes proven to give the same result, the one that measures fastest is used. The router
stores a table, for each host, of what each route cost for a question on a content, times the routes
not taken while the machine is idle, and switches from the route in use only to one that has been
faster in repeated paired rounds.

## What must be proved

| Thing | Obligation | Check |
|---|---|---|
| a reading | the cut law | split words at random cuts and compare |
| a map after a reading | it is a homomorphism of the values | compare on the prefixes of a word |
| an expansion | it agrees with what the lower level means | every input, or an exact sweep |
| an approximate reading | it never drops a true result | by construction, and against the exact reading |
| a route | the same output as the reference | a verifying build, or an outside verifier |

The full text is [`docs/MONOID_LATTICE.md`](https://github.com/MarkusMcNugen/base-monoid-lattice/blob/main/docs/MONOID_LATTICE.md).
