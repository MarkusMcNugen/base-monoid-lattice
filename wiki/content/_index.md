+++
title = "Base monoid lattice"
toc = false
+++

The base monoid lattice is a theory of data, ordered and unordered, and of systems built from it.
Everything a system computes about a stream of data is a reading: a monoid homomorphism out of a base
monoid, such as the bytes of a file or the events of a processor. A reading of an input cut in two is
the join of the readings of the two parts, so work can be split, stored and reused, and any two
readings combine into a finer one. Several streams, each ordered on its own and synced through shared
letters, are read together through their trace monoid, and collections with no order of their own are
priced by the width of their relations.

The [manual](docs/) teaches it from the beginning, with every result proved in Lean 4 and every
measured value reproducible with the repository's checkers:
[MarkusMcNugen/base-monoid-lattice](https://github.com/MarkusMcNugen/base-monoid-lattice).

## Where to start

| To | Read |
|---|---|
| Learn what a reading is. | [The cut law](docs/one-base/the-cut-law/). |
| See how readings build on each other. | [Building readings](docs/one-base/building-readings/). |
| See how a system stores and routes them. | [Storing and routing](docs/one-base/storing-and-routing/). |
| Read several streams at once. | [Tracks and the combined base](docs/several-bases/tracks-and-the-combined-base/). |
| Apply it to an emulator. | [Emulation](docs/several-bases/emulation/). |
| Price joins of unordered relations. | [Width and factorized values](docs/collections/width-and-factorized-values/). |
| Read the hexagon results. | [The hexagon](docs/collections/the-hexagon/). |
| Read the cycle bounds for every length. | [Cycles of every length](docs/collections/cycles-of-every-length/). |
| Check the proofs. | [Proofs](docs/checking/proofs/). |
| Look up a term. | [Vocabulary](docs/vocabulary/). |
