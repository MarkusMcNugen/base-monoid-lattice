+++
title = "FAQ"
weight = 6
+++

### What kind of data does the theory apply to?

Data in general, ordered and unordered. A sequence, such as a file's bytes, a processor's
instructions or a device's events, is a word of a base monoid, and everything a system computes about
it is a reading. Several sequences that meet at shared letters are tracks of one combined base. A
collection with no order of its own, such as relations joined on shared values, is read by readings
that commute, and its joint questions are priced by width. The same structure describes a text
search engine reading one file through many lenses, an emulator syncing many processors, and a
circuit builder working across levels of description.

### Why "base monoid lattice"?

Every reading is a homomorphism out of a base monoid: one free monoid for a single stream, or the
trace monoid of several synchronized ones. The readings of a base, ordered by "is a homomorphic image
of", form a lattice, and each point of it is itself a monoid.

### Is any of this new?

Each part of the one-base and several-base framework is classical: list homomorphisms, congruence
lattices, trace monoids, acyclic schemas, wreath products, weighted automata, d-representations. Each
chapter's last section names its sources. What the documents add is their combination under one law,
the duality of readings and cut types on one cube, and the cost law split between ordered inputs and
orderless collections.

The width results are where new mathematics may lie. Linear time at fixed width already follows from
known theory through bounded twin-width, but with no control of the constants as functions of \(w\).
The results here are explicit and polynomial in \(w\): a hexagon value of at most
\(59 w^2 N + 18 w N\) per side, counting in \(O(w^2 N)\) time, and the exact exponent of \(w\) for
\(k\)-cycles, from below for every \(k\) and from above through \(k = 9\). No source found bounds a
join's factorized size or counting time by the Dilworth width of its relations; that a search found
none is evidence, not proof, and a specialist's reading would settle it. The closest precedents
found are the fixed-order edge coloring of Dujmović, Pór and Wood's track layouts, which is the width
problem itself; the degeneracy dichotomy of Bera, Pashanasangi and Seshadhri, which width escapes;
and triangle counting in time polynomial in twin-width. Two tools used here already have names: a
track cycle is a hypergraph cycle in the sense of Brault-Baron's survey of acyclicity, where having
none is cycle-freedom, and the lower bound for
cycles uses the rectangle method of knowledge compilation (Bova, Capelli, Mengel and Slivovsky). The
[References](../references/) page lists
every work the manual names.

### What is proved, and what is open?

The table on the [manual's first page](../#what-is-proved) lists every main result. Everything in it
is a Lean theorem except one part of the \(k\)-cycle claim: the upper bound
\(O(N w^{\lceil (k-2)/2 \rceil})\) is proved through \(k = 9\), for \(k = 10\) outside two classes, and
for every \(k\) on cycles with at most one valley or two balanced ones. Beyond that it is open
([Cycles of every length](../collections/cycles-of-every-length/)).

### Do I need Lean to use the ideas?

No. The chapters state every result in prose and mathematics. The Lean proofs check them, and
[Proofs](../checking/proofs/) shows how to confirm that.

### How long does the proof build take?

With Mathlib's compiled files fetched by `lake exe cache get`, `lake build` compiles the 255 files of
the library itself, 18,762 jobs in all; the time depends on the machine.

### How do I add a reading to a system built this way?

Give its monoid, `empty` and `join`, and its value on each letter. Pass the cut law test: split words
at random cuts and compare. Say whether its join commutes and whether it is idempotent, and what it
determines or filters. A new rung needs the map from the rung above, tested to be a homomorphism; a
new level needs its expansion, proved to commute with meaning; a new route needs a proof that it
equals a route already there, after which the router times it.

### What uses it?

[PS2Web](https://github.com/MarkusMcNugen/PS2Web), a PlayStation 2 emulator for the browser, reads
the PS2 as tracks and uses containment, global consistency, coupled tracks and tiling to decide what
it may change for speed and what it must check. [TREX](https://wiki.variablyconstant.com/trex/), a
search tool, keeps every reading of an input, through every lens it is read by, on one chunk grid
under the cut law.
