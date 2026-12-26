<div align="center">

# Base monoid lattice

**A theory of data, ordered and unordered, and of the systems built from it, with Lean 4 proofs of its results.**

[![License: Apache-2.0](https://img.shields.io/badge/license-Apache--2.0-blue?style=flat-square)](https://github.com/MarkusMcNugen/base-monoid-lattice/blob/main/LICENSE)
[![Lean 4 v4.36.0](https://img.shields.io/badge/Lean-v4.36.0-0507e5?style=flat-square)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![Mathlib v4.36.0](https://img.shields.io/badge/Mathlib-v4.36.0-7e57c2?style=flat-square)](https://github.com/leanprover-community/mathlib4)
[![Docs](https://github.com/MarkusMcNugen/base-monoid-lattice/actions/workflows/wiki-deploy.yml/badge.svg)](https://markusmcnugen.github.io/base-monoid-lattice/docs/)

[Manual](https://markusmcnugen.github.io/base-monoid-lattice/docs/) | [Proofs](formal/README.md) | [Documents](#documents) | [Changelog](CHANGELOG.md)

Everything a system computes about a stream of data is a reading, a monoid homomorphism out of a base monoid, so work can be split, stored and reused. Synced streams form one base; unordered collections are priced by the width of their relations.

</div>

---

<details>
<summary><b>Table of contents</b></summary>

- [Features](#features)
- [Quick start](#quick-start)
- [Why](#why)
- [What is proved](#what-is-proved)
- [Documents](#documents)
- [Used by](#used-by)
- [Repository layout](#repository-layout)
- [Use of AI tools](#use-of-ai-tools)
- [License](#license)

</details>

---

## Features

<details open>
<summary><b>What is in it</b></summary>

- A [manual](https://markusmcnugen.github.io/base-monoid-lattice/docs/) that teaches the theory with worked examples and the proof idea of every result.
- [One base](https://markusmcnugen.github.io/base-monoid-lattice/docs/one-base/): readings, the cut law, the Pyramid and the router.
- [Several bases](https://markusmcnugen.github.io/base-monoid-lattice/docs/several-bases/): tracks, consistent cuts, global agreement, coupled tracks, joint readings as automata.
- [Collections](https://markusmcnugen.github.io/base-monoid-lattice/docs/collections/): width, factorized values, and the cost of cycles of every length.
- [Lean 4 proofs over Mathlib](formal/README.md): 255 files and 18,033 theorems, resting on no axioms beyond Lean's standard three.
- [39 Python checkers and a Rust port](https://markusmcnugen.github.io/base-monoid-lattice/docs/checking/checkers/) that compute every measured value.

</details>

## Quick start

Read the manual, starting with [The cut law](https://markusmcnugen.github.io/base-monoid-lattice/docs/one-base/the-cut-law/). To check the proofs, install Lean with [elan](https://github.com/leanprover/elan), then:

```bash
cd formal
lake exe cache get   # Mathlib's compiled files
lake build
```

`lean-toolchain` pins Lean v4.36.0 and `lakefile.toml` pins Mathlib at the same tag. The build runs 18,762 jobs and reports no errors and no warnings. [Proofs](https://markusmcnugen.github.io/base-monoid-lattice/docs/checking/proofs/) shows how to confirm which axioms the theorems rest on.

## Why

A system that reads data spends most of its effort computing summaries of it. When every summary obeys one law, that the summary of a whole is the join of the summaries of its parts, the system gains a great deal at once: one pass serves every question, any span is a few stored pieces, work splits across lanes, cores and machines with the same answer, and the fastest route can be chosen by measurement with correctness never in doubt.

The same structure reaches past one stream. The processors of a machine, the threads of a program and the views of one file are streams that are each ordered on their own and meet at shared letters, and together they form one base with the same law. Collections with no order at all are where joint questions get expensive, and there the theory measures how much order a collection still has, by the width of its relations, and prices the questions exactly.

## What is proved

| Result | Status |
|---|---|
| Every bracketing of a word's joins gives the same value, so any split of the work is correct. | Proved. |
| A reading of one track is a reading of the combined base, so machinery sharing no letter with it cannot change it. | Proved. |
| Agreement on every pair of tracks is one global agreement exactly when the sharing has no track cycle. | Proved. |
| A joint question over one ordered input is an automaton with at most $2^k$ states, linear in the input. | Proved. |
| The 6-cycles of relations of width $w$ have a value of size $O(w^2 N)$ and are counted in $O(w^2 N)$ time. | Proved. |
| For every $k$, the $k$-cycles have a value linear in $N$ at fixed width, and a family of width $2w$ needs $N w^{\lceil (k-2)/2 \rceil} / (4k)$. | Proved. |
| A matching upper bound $O(N w^{\lceil (k-2)/2 \rceil})$. | Proved for $k \le 9$ and for $k = 10$ outside two classes; open beyond. |

The [manual's first page](https://markusmcnugen.github.io/base-monoid-lattice/docs/#what-is-proved) lists every result with its chapter, and each chapter names the Lean theorems.

## Documents

The manual teaches; these three documents are the complete reference, with every measured value and the route to every theorem.

| Document | Subject |
|---|---|
| [`docs/MONOID_LATTICE.md`](docs/MONOID_LATTICE.md) | One base: the cut law, readings and the constructions between them, stored values, ladders, the router, certification. |
| [`docs/MULTI_BASE_LATTICE.md`](docs/MULTI_BASE_LATTICE.md) | Several synchronized bases, the cost of joint readings, and the hexagon appendix. |
| [`docs/EMULATION_LATTICE.md`](docs/EMULATION_LATTICE.md) | An emulated machine and the host machinery that runs it, read as tracks. |

## Used by

- [PS2Web](https://github.com/MarkusMcNugen/PS2Web) runs PlayStation 2 games in a browser tab. Each part of the PS2 is a track, and the results on tracks decide what it may change freely for speed and what it checks against PCSX2's interpreters.
- [TREX](https://wiki.variablyconstant.com/trex/) keeps every reading of an input, through every lens it is read by, on one chunk grid under the cut law.

## Repository layout

| Path | Contents |
|---|---|
| `docs/` | The three reference documents. |
| `formal/` | The Lean project: `BaseMonoidLattice/`, its root module, `lakefile.toml`, `lean-toolchain` and the index of the proofs. |
| `tools/multi_base/` | The Python checkers. |
| `crates/multi-base-hexagon/` | The Rust port of the hexagon values. |
| `wiki/` | The manual, built with Hugo and the Hextra theme and published to GitHub Pages by `.github/workflows/wiki-deploy.yml`. |

## Use of AI tools

The author used Claude (Anthropic) via the Claude Code CLI for proof development assistance and documentation drafting during the preparation of this repository. All design decisions and the final content were determined by the author, and every proof is checked by Lean.

## License

Apache-2.0; see [LICENSE](LICENSE).
