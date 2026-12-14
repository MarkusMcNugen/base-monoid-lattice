# Changelog

What changed in each version. Each version ships as one commit on top of the version before it, so
the commit log has one commit per version, and this file records what each version changed.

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
