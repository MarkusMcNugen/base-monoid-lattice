---
title: Manual
toc: true
sidebar:
  open: true
---

This manual teaches the base monoid lattice from the beginning: what it is, why it works, what has
been proved about it, and how each proof goes. Every result it states is a Lean 4 theorem in the
repository's `formal/` library, named where it is used. Measured values are marked as measured, with
the checker that produces them.

## What the theory is about

The theory is about data, ordered and unordered, and about systems built from several streams of it.

- **Ordered data** is a sequence: the bytes of a file, the instructions a processor executes, the
  events of a device. A sequence is a word of a base monoid, its letters joined end to end.
- **A reading** is anything a system computes about a word, written as a monoid homomorphism. One
  law, the cut law, says that the reading of a word cut in two is the join of the readings of the two
  pieces. That single law is what lets work be split, stored, reused and combined.
- **Several streams** are several bases, called tracks. Each is ordered on its own. Tracks meet at
  shared letters: a clock tick, an interrupt, a write one processor makes and another reads. Synced
  through those letters, their readings all lie in one larger lattice.
- **Unordered data** is a collection with no order of its own, such as relations joined on shared
  values. There the cost of a joint question depends on how much order the collection still has,
  which the theory measures by a relation's width.

The same structure describes very different systems:

- [TREX](https://wiki.variablyconstant.com/trex/) reads one file through lenses: as bytes, as text,
  as decompressed or decoded content, as audio samples, pixels or machine instructions. Each view is
  a reading of the same bytes, and all of them are kept on one chunk grid under the cut law.
- [PS2Web](https://github.com/MarkusMcNugen/PS2Web) runs a PlayStation 2 in a browser. Each
  processor and device is a track, and the results on tracks decide what the emulator may change
  freely for speed and what it must check against a reference.

## How to read it

The chapters build on each other. A reader new to the subject can read them in order: each starts
from examples and states every definition before using it. A reader who wants the results can go
straight to the table below. Every chapter states its results precisely, names their Lean theorems,
and ends with how they relate to known work.

{{< cards >}}
  {{< card link="one-base/" title="One base" subtitle="Readings, the cut law, the constructions that build readings from readings, and how a system stores and routes them." icon="academic-cap" >}}
  {{< card link="several-bases/" title="Several bases" subtitle="Tracks synced through shared letters, consistent cuts, global agreement, coupled tracks, joint readings as automata, and an emulator read as tracks." icon="collection" >}}
  {{< card link="collections/" title="Collections" subtitle="Unordered relations, their width, factorized values, and the cost of cycles from triangles to every length." icon="chart-bar" >}}
  {{< card link="checking/" title="Checking it" subtitle="Building the Lean proofs, auditing their axioms, and running the checkers behind the measured values." icon="document-text" >}}
  {{< card link="vocabulary/" title="Vocabulary" subtitle="Every term the manual uses, with its meaning." icon="book-open" >}}
  {{< card link="faq/" title="FAQ" subtitle="Short answers to common questions." icon="question-mark-circle" >}}
  {{< card link="references/" title="References" subtitle="Every work the manual names, with its venue and a link, each checked against its own record." icon="book-open" >}}
{{< /cards >}}

## What is proved

Every row is a theorem of the `formal/` library, which builds with no errors and no warnings. Its
18,033 theorems depend on no axioms beyond Lean's standard three, `propext`, `Classical.choice` and
`Quot.sound` ([Checking it](checking/proofs/)).

| Result | Status | Chapter |
|---|---|---|
| Every bracketing of a word's joins gives the same value, so any split of the work is correct. | Proved. | [Storing and routing](one-base/storing-and-routing/) |
| A reading of one track is a reading of the combined base, so machinery sharing no letter with a track cannot change it. | Proved. | [Tracks and the combined base](several-bases/tracks-and-the-combined-base/) |
| Agreement on every pair of tracks is one global agreement exactly when the sharing has no track cycle. | Proved. | [Agreement across tracks](several-bases/agreement-across-tracks/) |
| A track that acts on another combines with it by a semidirect product. | Proved. | [Coupled tracks](several-bases/coupled-tracks/) |
| A joint question over one ordered input is an automaton with at most \(2^k\) states, linear in the input. | Proved. | [Joint readings are automata](several-bases/joint-readings-are-automata/) |
| A uniformly random relation has width about \(\tfrac{4}{3}\sqrt{N}\). | Proved. | [Width and factorized values](collections/width-and-factorized-values/) |
| Triangles, squares and pentagons of width-\(w\) relations have values of size \(O(wN)\), \(O(wN)\) and \(O(w^2 N)\). | Proved. | [Short cycles](collections/short-cycles/) |
| The 6-cycles have a value of size \(O(w^2 N)\) and are counted in \(O(w^2 N)\) time. | Proved. | [The hexagon](collections/the-hexagon/) |
| For every \(k\), the \(k\)-cycles have a value linear in \(N\) at each fixed width. | Proved. | [Cycles of every length](collections/cycles-of-every-length/) |
| For every \(k\), a family of width \(2w\) needs \(N w^{\lceil (k-2)/2 \rceil} / (4k)\) nodes in every value. | Proved. | [Cycles of every length](collections/cycles-of-every-length/) |
| A matching upper bound \(O(N w^{\lceil (k-2)/2 \rceil})\). | Proved for \(k \le 9\), for \(k = 10\) outside two classes, and for every \(k\) on cycles with at most one valley or two balanced ones. Open beyond that. | [Cycles of every length](collections/cycles-of-every-length/) |
| Nineteen candidate bounds on hexagon values fail, each on an explicit family. | Proved. | [What fails](collections/what-fails/) |

## Notation

| Symbol | Meaning |
|---|---|
| \(u \cdot v\) | The word \(u\) followed by the word \(v\). |
| \(\varepsilon\) | The empty word. |
| \(\mathrm{of}(u)\) | The value a reading gives the word \(u\). |
| \(N\) | The number of tuples in a collection of relations. |
| \(w\) | The width of a relation: the fewest monotone chains that cover it. |
| \(k\) | The number of relations in a cycle, or of tracks in a system. |
