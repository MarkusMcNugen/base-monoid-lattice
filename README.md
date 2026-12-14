<div align="center">

# Base monoid lattice

**Build a system from readings: monoid homomorphisms out of a base monoid, combined without limit and checked by one law.**

[![License: Apache-2.0](https://img.shields.io/badge/license-Apache--2.0-blue?style=flat-square)](https://github.com/MarkusMcNugen/base-monoid-lattice/blob/main/LICENSE)
[![Lean 4 v4.36.0](https://img.shields.io/badge/Lean-v4.36.0-0507e5?style=flat-square)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![Mathlib v4.36.0](https://img.shields.io/badge/Mathlib-v4.36.0-7e57c2?style=flat-square)](https://github.com/leanprover-community/mathlib4)

[Documentation](https://markusmcnugen.github.io/base-monoid-lattice/) | [One base](docs/MONOID_LATTICE.md) | [Several bases](docs/MULTI_BASE_LATTICE.md) | [Emulation](docs/EMULATION_LATTICE.md) | [Proofs](formal/README.md) | [Changelog](CHANGELOG.md)

Everything a system computes about its input is a reading: a homomorphism from words of a base monoid into another monoid. A reading of a cut input is the join of the readings of its parts, so work can be split, stored and reused, and any two readings combine into a finer one.

</div>

---

<details>
<summary><b>Table of contents</b></summary>

- [Features](#features)
- [Quick start](#quick-start)
- [The cut law](#the-cut-law)
- [Documents](#documents)
- [Proofs](#proofs)
- [Checkers](#checkers)
- [Used by](#used-by)
- [Repository layout](#repository-layout)
- [Use of AI tools](#use-of-ai-tools)
- [License](#license)

</details>

---

## Features

<details open>
<summary><b>What is in it</b></summary>

- [One base](docs/MONOID_LATTICE.md): readings, the cut law they satisfy, the constructions that build new readings from old ones, and ladders of faster routes chosen by measurement.
- [Several bases](docs/MULTI_BASE_LATTICE.md): tracks with shared letters, their trace monoid, consistent cuts, and when agreement on every pair of tracks is global agreement.
- [Emulation](docs/EMULATION_LATTICE.md): an emulated machine and the host machinery that runs it, read as tracks.
- [Lean 4 proofs over Mathlib](formal/README.md) of the results the documents state, in 255 files.
- [Python checkers and a Rust port](#checkers) that compute every measured value the documents cite.

</details>

## Quick start

Read [`docs/MONOID_LATTICE.md`](docs/MONOID_LATTICE.md) first; the other two documents build on it. The [documentation site](https://markusmcnugen.github.io/base-monoid-lattice/) explains the ideas step by step.

To check the proofs, install Lean with [elan](https://github.com/leanprover/elan), then:

```bash
cd formal
lake exe cache get   # Mathlib's compiled files
lake build
```

`lean-toolchain` pins Lean v4.36.0 and `lakefile.toml` pins Mathlib at the same tag. The build reports 0 errors and 0 warnings.

## The cut law

A reading maps words of a base monoid, such as bytes, instructions or a machine's events, into another monoid, and satisfies this law at every cut:

```text
of(u ++ v) == join(of(u), of(v))
```

New readings are built from old ones in five ways: a map of a reading's values, the pair of two readings, a level of description that expands into the one below, a decoder from one base to another, and a narrower width. These connect every reading to every other, so the readings form a lattice with no fixed list of dimensions. A system built this way has, for each part, a ladder of routes: a reference and faster rungs proven equal to it, chosen by measurement. Several synchronized bases are read together through their trace monoid; the base monoid lattice is the single-base theory and that extension together.

## Documents

| Document | Subject |
|---|---|
| [`docs/MONOID_LATTICE.md`](docs/MONOID_LATTICE.md) | one base: the cut law, readings and the constructions between them, stored values, ladders, the router, certification |
| [`docs/MULTI_BASE_LATTICE.md`](docs/MULTI_BASE_LATTICE.md) | several synchronized bases: tracks, shared letters, consistent cuts, joint readings, and the hexagon appendix |
| [`docs/EMULATION_LATTICE.md`](docs/EMULATION_LATTICE.md) | an emulated machine and the host machinery that runs it, as tracks |

## Proofs

`formal/` is a Lean 4 project over Mathlib, the library `BaseMonoidLattice`. These results are the ones an emulator relies on:

<details open>
<summary><b>Results for emulation</b></summary>

| Result | File |
|---|---|
| Containment: every reading of a track is a reading of the combined base, so machinery that shares no letter with a track cannot change what the track computes | [`Containment.lean`](formal/BaseMonoidLattice/Containment.lean) |
| Global consistency: agreement on every pair of tracks is one global agreement exactly when the tracks' sharing is acyclic | [`TrackConsistency.lean`](formal/BaseMonoidLattice/TrackConsistency.lean), [`TrackCycles.lean`](formal/BaseMonoidLattice/TrackCycles.lean), [`GYOCycles.lean`](formal/BaseMonoidLattice/GYOCycles.lean) |
| Coupled tracks: a track that acts on another combines with it by semidirect product | [`CoupledTracks.lean`](formal/BaseMonoidLattice/CoupledTracks.lean) |
| Tilings: every bracketing of the joins gives the same value | [`TilingInvariance.lean`](formal/BaseMonoidLattice/TilingInvariance.lean) |

</details>

The rest prove the hexagon appendix of [`docs/MULTI_BASE_LATTICE.md`](docs/MULTI_BASE_LATTICE.md): its lemmas and theorems, and the families that refute the bounds it rules out. [`formal/README.md`](formal/README.md) lists every file and what it proves.

## Checkers

The measured values in [`docs/MULTI_BASE_LATTICE.md`](docs/MULTI_BASE_LATTICE.md) come from the Python checkers in `tools/multi_base/`, cited in the document by script and command, such as `multi_base_hexagon_probe.py classes`. Each script takes a command as its first argument and imports the others from its own folder:

```bash
python tools/multi_base/multi_base_hexagon_w2count.py         # the count against the closed walks on 36 families
python tools/multi_base/multi_base_hexagon_probe.py rustcheck  # the Python values against the Rust port's
```

They need Python 3 and its standard library; `multi_base_automaton.py` also needs NumPy. For instances too large for Python, `crates/multi-base-hexagon` ports the fat-thin, joint and start-keyed values. `cargo build --release` builds it into `target/release/multi-base-hexagon`, where the probe's `rustcheck`, `rustcluster` and `rustshift` commands run it, or set `MULTI_BASE_HEXAGON_BIN` to its path. The port needs Rust with edition 2024.

## Used by

[PS2Web](https://github.com/MarkusMcNugen/PS2Web), PlayStation 2 games in a browser tab, is built on the base monoid lattice: each part of the PS2 is a track, and the four results above determine what it may change freely for speed and what it checks against PCSX2's interpreters.

## Repository layout

| Path | Contents |
|---|---|
| `docs/` | the three documents |
| `formal/` | the Lean project: `BaseMonoidLattice/`, its root module, `lakefile.toml`, `lean-toolchain` and the index of the proofs |
| `tools/multi_base/` | the Python checkers |
| `crates/multi-base-hexagon/` | the Rust port of the hexagon values |
| `wiki/` | the documentation site, built with Hugo and the Hextra theme and published to GitHub Pages by `.github/workflows/wiki-deploy.yml` |

## Use of AI tools

The author used Claude (Anthropic) via the Claude Code CLI for proof development assistance and documentation drafting during the preparation of this repository. All design decisions and the final content were determined by the author, and every proof is checked by Lean.

## License

Apache-2.0; see [LICENSE](LICENSE).
