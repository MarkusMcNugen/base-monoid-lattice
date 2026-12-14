+++
title = "Proofs"
weight = 8
+++

`formal/` in the repository is a Lean 4 project over Mathlib: the library `BaseMonoidLattice`, 255
files and a root module that imports them all.

## Checking them

Install Lean with [elan](https://github.com/leanprover/elan), then:

```bash
cd formal
lake exe cache get   # Mathlib's compiled files
lake build
```

`lean-toolchain` pins Lean v4.36.0, and `lakefile.toml` pins Mathlib at the tag v4.36.0. The build
runs 18,762 jobs and reports 0 errors and 0 warnings. Every file starts with Mathlib's copyright
header and builds under Mathlib's standard linters.

## What they prove

| Area | Files |
|---|---|
| tracks and consistent cuts | `ProjectionLemma.lean`, `Containment.lean`, `ConsistentCuts.lean`, `SharedReadings.lean`, `JointReadings.lean`, `SynchronizedCuts.lean`, `EdgeExtension.lean` |
| agreement between tracks | `TrackConsistency.lean`, `TrackCycles.lean`, `GYOCycles.lean` |
| coupled tracks and two directions | `CoupledTracks.lean`, `TwoDimensions.lean` |
| storing and tiling | `ClockCube.lean`, `CutTypes.lean`, `TrackPyramid.lean`, `TilingInvariance.lean`, `Pyramid.lean` |
| joint readings as automata | `AutomatonStates.lean`, `AutomatonRuns.lean`, `AutomatonMatrices.lean`, `AutomatonFactor.lean`, `ReadsTrace.lean` |
| width and cycle values | `RandomWidth*.lean`, `BandCycles.lean`, `UniformCycles.lean`, `FlatCycles.lean`, `LinearValue.lean`, `DigitBound.lean`, and the k-cycle files up to `TenCycles*.lean` |
| the hexagon appendix | the lemmas, theorems and refuting families listed on [The hexagon appendix](The-Hexagon-Appendix.md) |

[`formal/README.md`](https://github.com/MarkusMcNugen/base-monoid-lattice/blob/main/formal/README.md)
lists every file and what it proves.
