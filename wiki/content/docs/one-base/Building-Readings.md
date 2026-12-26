+++
title = "Building readings"
weight = 2
aliases = ["/docs/building-readings/"]
+++

A system rarely needs just one reading. It needs coarser ones for quick tests, finer ones for exact
answers, readings of decoded content, readings at several levels of description. This chapter shows
that every one of them can be built from readings already in hand, by five constructions, and that
the readings of one base form a lattice that has no fixed list of dimensions.

## Five constructions

Each construction takes readings to a reading. Each one is a homomorphism attached to something
already there, which is why there is no last reading.

### Then: a map of the values

A reading followed by a homomorphism of its values is a reading. If \(\mathrm{of} : A^* \to M\) is
a reading and \(f : M \to M'\) is a monoid homomorphism, then \(f \circ \mathrm{of}\) obeys the cut
law, since

$$
f(\mathrm{of}(u \cdot v)) = f(\mathrm{join}(\mathrm{of}(u), \mathrm{of}(v))) =
\mathrm{join}'(f(\mathrm{of}(u)), f(\mathrm{of}(v))).
$$

The new reading is one rung coarser, and it is computed from the stored values of the finer one,
with no second pass over the data.

Example: "does this span contain a newline" is `lines` followed by \(n \mapsto (n > 0)\). That map
sends addition to logical or: \(a + b > 0\) exactly when \(a > 0\) or \(b > 0\). So it is a
homomorphism, and the answer is a reading. "Does this span contain at least two newlines" is not:
two spans with one newline each join to two, but neither has two, so no join on the yes-or-no
answers can be right. It is a read-out of `lines`, applied at the end.

### Pair: two readings at once

The tuple of two readings is a reading, joined component by component:

$$
(\mathrm{of}_1, \mathrm{of}_2)(u \cdot v) = \bigl(\mathrm{join}_1(\mathrm{of}_1(u), \mathrm{of}_1(v)),\;
\mathrm{join}_2(\mathrm{of}_2(u), \mathrm{of}_2(v))\bigr).
$$

The pair determines everything either reading determines, and it is the coarsest reading that does.
Any two readings can be paired, so any two points of the lattice below meet.

### Expand: a coarser level of description

Suppose each letter of an upper level expands into a word of a lower level: a token into its bytes,
a stage of a program into its operations, an operation into its gates. The expansion
\(h : B^* \to A^*\) is a homomorphism of free monoids, so every reading of the lower level gives a
reading of the upper one, \(\mathrm{of} \circ h\). The reading of a token is the reading of the bytes
it stands for. This is why a question can be computed at the coarsest level where it is proved equal,
and confirmed at a finer one.

### Lens: a decoded base

A decoder turns one base into another: bytes into characters, code units, samples, pixels, tokens.
A reading of the decoded base, composed with the decoder, is a reading of the original wherever the
decoder respects the cut, which is at the boundaries of its units. A cut through the middle of a
three-byte UTF-8 character is not a cut of the decoded text; a cut between characters is. The
`edges` reading of [the cut law](../the-cut-law/) is exactly what tells the two apart.

Lenses compose, so over one input they form a tree of views. [TREX](https://wiki.variablyconstant.com/trex/reference/records/)
is built this way. A cut lens turns bytes into tokens, and an unwrap lens turns bytes into the bytes
they decode to, such as `base64`, `gzip` or `text`. A lens expression chains them: `base64? compress`
decodes an optional base64 layer and then cuts what it holds. TREX keeps the whole reading through
each lens expression asked for, on the same 2 KB chunk grid as the input's other readings, so a
second question through the same lens decodes nothing again.

### Narrow: a smaller width

A value stored at one width or precision maps to a narrower one: 128, 64, 32 or 18 bits; exact,
rounded or approximate. Where the map is a homomorphism on the values that actually occur, the
narrow rung is exact and cheaper: a count kept in 64 bits narrows to 32 bits exactly on every input
with fewer than \(2^{32}\) of the counted letters. Where it is not, the narrow rung is used only as a
sound approximation, one that never drops a true answer, or not at all. The narrowest exact rung is
taken for each input and widened when a value outgrows it.

## Ladders

A **ladder** is a chain made by repeating one construction: the cuts of a text (bytes, spans,
lines, tokens, supertokens), the widths of a vector unit, a tower of fields, the levels of a
description, the rungs of fidelity. Each rung is a monoid and each step is a homomorphism. No ladder
has a last rung fixed in advance: a new rung is one more homomorphism.

```text
                        expand: a coarser level
                                  ^
                                  |
  narrow: a smaller width <-- a reading --> lens: a decoded base
                                  |
                                  v
                        then: a map of its values
```

Every arrow is a homomorphism. Every arrowhead is a reading with arrows of its own, and any two
readings meet in their pair.

## The lattice of readings

Order the readings of one base by "is a homomorphic image of". A reading \(g\) is coarser than a
reading \(f\) when \(g\) can be computed from \(f\)'s values, which happens exactly when every two
words \(f\) cannot tell apart are words \(g\) cannot tell apart either. In terms of kernels,
\(\ker f \subseteq \ker g\). Write \(f \le g\) for this, so finer readings sit lower and the
reading that tells every two words apart, the identity of the base, is the bottom.

- The meet of two readings is their pair. Its kernel is \(\ker f \cap \ker g\): two words look the
  same to the pair only when they look the same to both.
- The join of two readings is the finest reading both map onto. Its kernel is the congruence
  generated by \(\ker f \cup \ker g\).

So the readings of a base, up to renaming their values, are the congruences of the base, and they
form its congruence lattice. Every point of that lattice is itself a monoid, the quotient of the base
by the congruence, with readings of its own.

The tuple of all of an input's readings joins component by component when inputs are joined, so the
tuples form a monoid as well. Both structures exist for one reason: every reading is a homomorphism
out of the same base, so all of them compose along one operation, joining words. A collection of
unrelated monoids would have neither.

## A grid with no fixed dimensions

A grid appears where ladders cross, one coordinate for each ladder a question can move along. In a
text search engine built this way, the coordinates are the lens, the cut of the data, the level of
the pattern, the cut of the result, the version of the input, the fidelity, and how the work is
executed. These coordinates are not the definition of the lattice. They are the ladders that one
system has attached so far.

What follows for design:

- A new dimension is not a redesign. Attaching a homomorphism to a point makes the rung, and every
  point already measured stays valid.
- A choice between two forms that can both exist is not a choice. Both are built, each when first
  needed, and each question is routed to the faster one by measurement.
- Only what is stored is finite: the readings built and the costs measured.

## Relation to known work

The lattice of readings is the congruence lattice of universal algebra. When a reading determines a
regular language, the smallest such reading is the language's syntactic monoid, and Eilenberg's
correspondence relates varieties of languages to varieties of monoids. Lenses index a fibration of
bases over the original input. The constructions themselves are elementary; the point of collecting
them is that together they reach every reading a system needs from the ones it already has, with
the cut law checked once per construction rather than once per summary.
