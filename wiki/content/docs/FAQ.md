+++
title = "FAQ"
weight = 10
+++

### Why "base monoid lattice"?

Every reading is a homomorphism out of a base monoid: one free monoid for a single input, or the
trace monoid of several synchronized inputs. The readings of a base, ordered by "is a homomorphic
image of", form a lattice.

### Is any of this new mathematics?

Each part is classical: readings are list homomorphisms, the lattice of readings is a congruence
lattice, the combined base is a trace monoid, and local agreement implying global agreement on
acyclic hypergraphs is the acyclic-schema theorem. The documents' "Relation to known work" sections
name the sources. What the documents add is their combination under the cut law, and the cost
results for joint readings.

### Do I need Lean to use the ideas?

No. The documents state every result in prose. The Lean proofs check them.

### How long does the proof build take?

With Mathlib's compiled files fetched by `lake exe cache get`, `lake build` compiles the 255 files of
the library itself; the time depends on the machine.

### What uses it?

[PS2Web](https://github.com/MarkusMcNugen/PS2Web), a PlayStation 2 emulator for the browser, reads
the PS2 as tracks and uses containment, global consistency, coupled tracks and tiling to determine
what it may change for speed and what it must check.
