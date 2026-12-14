+++
title = "Base monoid lattice"
toc = false
+++

The base monoid lattice is a way to build a system that computes summaries of its input. Every
summary is a reading: a monoid homomorphism out of a base monoid, such as the bytes of a file or
the events of a machine. A reading of an input cut in two is the join of the readings of the two
parts, so work can be split, stored and reused, and any two readings combine into a finer one.
Several synchronized bases are read together through their trace monoid.

The repository has three documents, Lean 4 proofs of their results, and the checkers behind their
measured values: [MarkusMcNugen/base-monoid-lattice](https://github.com/MarkusMcNugen/base-monoid-lattice).

## Where to start

| To | Read |
|---|---|
| learn what a reading is | [The cut law](The-Cut-Law.md) |
| see how readings build on each other | [Building readings](Building-Readings.md) |
| see how a system stores and routes them | [Storing and routing](Storing-and-Routing.md) |
| read several inputs at once | [Several bases](Several-Bases.md) and [Joint readings](Joint-Readings.md) |
| apply it to an emulator | [Emulation](Emulation.md) |
| check the proofs | [Proofs](Proofs.md) |
| run the checkers | [Checkers](Checkers.md) |
| read the hexagon results | [The hexagon appendix](The-Hexagon-Appendix.md) |
| find an answer | [FAQ](FAQ.md) |

## Terms used on every page

| Term | Meaning |
|---|---|
| base | the free monoid a system reads: letters joined by concatenation |
| reading | a homomorphism out of the base that satisfies the cut law |
| join | the operation of the monoid a reading takes its values in |
| rung | one monoid on a ladder |
| ladder | a chain of rungs joined by homomorphisms, with no fixed last rung |
| track | one base among several synchronized ones, with its own alphabet |
| shared letter | a letter in more than one track's alphabet; tracks synchronize on it |
| consistent cut | a cut in every track with each shared letter on the same side in all of them |
