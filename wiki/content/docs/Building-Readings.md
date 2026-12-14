+++
title = "Building readings"
weight = 2
+++

Five constructions turn readings into new readings. Each is a homomorphism attached to something
already in the lattice, so the lattice has no last point.

| Construction | What it builds |
|---|---|
| Then | a reading followed by a homomorphism of its values: a coarser reading, computed from the stored values of the finer one |
| Pair | the tuple of two readings, joined component by component: the coarsest reading that determines everything either one determines |
| Expand | a level of description whose letters each expand into a word of the level below; every reading of the lower level is then a reading of the upper one |
| Lens | a decoder from one base to another (bytes to code units, samples or tokens); a reading of the decoded base is a reading of the original where the lens respects the cut |
| Narrow | a value stored at one width or precision mapped to a narrower one; exact where the map is a homomorphism on the values that occur, otherwise an approximation or not used |

For example, "does this span contain a newline" is the `lines` count followed by the map `n > 0`,
which sends addition to logical or. The result is a reading too, one rung coarser, computed from the
stored counts without reading the bytes again.

## Ladders

A ladder is a chain made by repeating one construction: the cuts of a text (bytes, spans, lines,
tokens), the widths of a vector unit, the levels of a description, the rungs of fidelity. Each rung
is a monoid, each step is a homomorphism, and no ladder has a last rung fixed in advance. A system
has, for each part, a ladder of routes: a reference and faster rungs proven equal to it.

## A lattice without fixed dimensions

Order the readings of one base by "is a homomorphic image of". The result is a lattice: the meet of
two readings is their pair, and their join is what both map onto. In the terms of universal algebra
it is the lattice of congruences of the base.

A grid appears where ladders cross, one coordinate for each ladder a question can move along. The
coordinates are not the definition of the lattice; they are the ladders a system has attached so
far. A new dimension is not a redesign: attaching a homomorphism to a point makes the rung, and
every point already measured stays valid. Where two forms can both exist, both are built when first
needed, and each question is routed to the faster one.

The full text is [`docs/MONOID_LATTICE.md`](https://github.com/MarkusMcNugen/base-monoid-lattice/blob/main/docs/MONOID_LATTICE.md).
