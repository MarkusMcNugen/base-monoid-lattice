# Changelog

What changed in each version. Each version ships as one commit on top of the version before it, so
the commit log has one commit per version, and this file records what each version changed.

## 0.2.0

The documentation site is a manual.

- Four parts, one base, several bases, collections and checking it, with a vocabulary and an FAQ.
  Each result is stated precisely, worked on an example, given its proof idea, and tied to its Lean
  theorems; the math is rendered with KaTeX.
- New chapters: agreement across tracks, coupled tracks, geometry of tracks, joint readings as
  automata, width and factorized values, short cycles, the hexagon, cycles of every length, and what
  fails, with the candidate bounds R1 to R19 and the questions O1 to O6.
- The scope is stated as data in general, ordered and unordered, with TREX's lenses and PS2Web's
  processors as examples.
- The proofs chapter shows how to audit the axioms behind all 18,033 theorems.
- The pages' old addresses redirect to their new places.
- The README is a front door to the manual, with the main results and their status.

## 0.1.0

The first public release.

- One base: readings and the cut law they satisfy, the constructions that build new readings from
  old ones, stored values, ladders of routes, the router and certification.
- Several synchronized bases: tracks, shared letters, the trace monoid, consistent cuts and joint
  readings, with the hexagon appendix.
- An emulated machine and its host machinery read as tracks.
- Lean 4 proofs over Mathlib, the library `BaseMonoidLattice`: containment, global consistency,
  coupled tracks, tiling invariance, and the hexagon appendix's lemmas, theorems and refutations.
- The Python checkers behind the hexagon appendix's measured values, and a Rust port of its hexagon
  values for larger instances.
- A documentation site, built from `wiki/` with Hugo and the Hextra theme and published to GitHub
  Pages.
