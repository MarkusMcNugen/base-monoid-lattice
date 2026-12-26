+++
title = "Proofs"
weight = 1
aliases = ["/docs/proofs/"]
+++

`formal/` in the repository is a Lean 4 project over Mathlib: the library `BaseMonoidLattice`, 255
files and a root module that imports them all, 112,647 lines in total. This page shows how to build
it, how to confirm that nothing in it is assumed, and how to find the theorem behind any claim in
this manual.

## Building

Install Lean with [elan](https://github.com/leanprover/elan), then:

```bash
cd formal
lake exe cache get   # Mathlib's compiled files
lake build
```

`lean-toolchain` pins Lean v4.36.0, and `lakefile.toml` pins Mathlib at the tag v4.36.0. The build
runs 18,762 jobs and reports `Build completed successfully` with no errors and no warnings. Every file
starts with Mathlib's copyright header and builds under Mathlib's standard linters.

## What the proofs assume

A Lean proof can only assume what its axioms allow. No file contains `sorry`, an `axiom` declaration
or `native_decide`. To confirm that the theorems rest on nothing beyond Lean's standard axioms, save
this file as `AxiomAudit.lean` in `formal/`:

```lean
import BaseMonoidLattice
open Lean Elab Command

#eval show CommandElabM Unit from do
  let env ← getEnv
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count := 0
  let mut union : NameSet := {}
  let mut other : Array Name := #[]
  for (n, ci) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? n then
      let mod := env.header.moduleNames[idx.toNat]!
      if (`BaseMonoidLattice).isPrefixOf mod then
        if ci matches .thmInfo _ then
          count := count + 1
          let axs ← liftCoreM (collectAxioms n)
          for a in axs do union := union.insert a
          if axs.any (fun a => !std.contains a) then other := other.push n
  logInfo m!"theorems: {count}; union of their axioms: {union.toList}; outside the three: {other}"
```

and run it with `lake env lean AxiomAudit.lean`. It reports:

```text
theorems: 18033; union of their axioms: [Quot.sound, Classical.choice, propext]; outside the three: []
```

The count includes the auxiliary lemmas Lean generates. Every one of the 18,033 theorems depends only
on `propext`, `Classical.choice` and `Quot.sound`, the axioms of ordinary mathematics in Lean. A
single theorem is checked the same way with `#print axioms`, for example
`#print axioms BaseMonoidLattice.CutValue.exists_nine_cycles_value`.

## Finding the theorem behind a claim

Every chapter of this manual names the file and the theorems behind each result. Inside the library:

- Each file opens with a docstring that names the section of `docs/MULTI_BASE_LATTICE.md` it proves,
  states the result in words, and names its theorems in the order the argument uses them.
- [`formal/README.md`](https://github.com/MarkusMcNugen/base-monoid-lattice/blob/main/formal/README.md)
  lists every file with what it proves, and gives the longer files a section each.
- The names follow the documents' terms. The hexagon's setting is the structure `ChainGraph`, a
  factorized value is the inductive type `FVal`, and theorems about the \(k\)-cycles live in the
  namespace `BaseMonoidLattice.CutValue`.

| Part of this manual | Files |
|---|---|
| [One base](../../one-base/) | `TilingInvariance.lean`, `QueryRoute.lean`, `Pyramid.lean`. |
| [Several bases](../../several-bases/) | `ProjectionLemma.lean`, `Containment.lean`, `ConsistentCuts.lean`, `SynchronizedCuts.lean`, `SharedReadings.lean`, `JointReadings.lean`, `EdgeExtension.lean`, `TrackConsistency.lean`, `TrackCycles.lean`, `GYOCycles.lean`, `CoupledTracks.lean`, `TwoDimensions.lean`, `ClockCube.lean`, `CutTypes.lean`, `TrackPyramid.lean`, `ReadsTrace.lean`, `Automaton*.lean`. |
| [Width and factorized values](../../collections/width-and-factorized-values/) | `LemmaA.lean`, `BipartiteWidth.lean`, `RandomWidth*.lean`, `FVal.lean`, `FlatCycles.lean`, `BandCycles.lean`, `UniformCycles.lean`. |
| [Short cycles](../../collections/short-cycles/) | `Triangle.lean`, `Triangles.lean`, `Square*.lean`, `Pentagon.lean`, `DegreeOrder.lean`, `HubDegree.lean`, `HubProduct.lean`. |
| [The hexagon](../../collections/the-hexagon/) | `FatThin.lean`, `Lemma*.lean`, `Theorem*.lean`, `Corollary*.lean`, `PropositionO.lean`, `TakenOnce.lean`, `CountW2*.lean`, `ValueSets*.lean`, `ValueSizeW1.lean`, `WidthFacts.lean`. |
| [Cycles of every length](../../collections/cycles-of-every-length/) | `CutValue.lean`, `LinearValue.lean`, `DigitBound.lean`, and the class and cycle files from `NoExitClasses.lean` to `TenCyclesRuns.lean`. |
| [What fails](../../collections/what-fails/) | The family files, from `Grid.lean` and `Spike.lean` to `LockIn.lean` and `MultKeying.lean`. |

## What a theorem does and does not say

Lean checks that each theorem follows from its definitions. It does not check that a definition says
what the prose means by a word, so the definitions are the place to read closely. Two consequences
are worth knowing:

- Where a result is proved in parts, the manual says so. The hexagon values of Theorem V and
  Corollary W1 are each proved as a bound on the counts of the value's parts and, separately, as the
  exactness of the same construction at the level of sets.
- Measured values are not proofs. They come from the [checkers](../checkers/), and the manual marks
  them as measured.
