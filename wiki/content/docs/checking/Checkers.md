+++
title = "Checkers"
weight = 2
aliases = ["/docs/checkers/"]
+++

The proofs say what is true for every instance. The checkers say what happens on particular ones: how
large each value is on a family of relations, whether a construction contains every cycle it should,
where a candidate bound starts to break. Every measured value in this manual and in the documents
comes from one of them, cited by script and command, such as `multi_base_hexagon_probe.py classes`.

## What the checkers are

`tools/multi_base/` holds 39 Python checkers. They build the families of relations the documents use,
compute every value the hexagon chapter describes, and compare each value's expansion with the cycles
it should contain. They show where a candidate bound fails on a concrete family, and they confirm, on
instances large enough to see the rates, that each construction behaves as its proof says.

## Running a checker

Each script takes a command as its first argument and imports the others from its own folder, so it
runs from any directory:

```bash
python tools/multi_base/multi_base_hexagon_w2count.py         # the count against the closed walks on 36 families
python tools/multi_base/multi_base_hexagon_probe.py rustcheck  # the Python values against the Rust port's
```

The checkers need Python 3 and its standard library; `multi_base_automaton.py` also needs NumPy.

## The Rust port

For instances too large for Python, `crates/multi-base-hexagon` ports the fat-thin, joint and
start-keyed values. Build it with Rust, edition 2024:

```bash
cargo build --release
```

The binary is `target/release/multi-base-hexagon`. The probe's `rustcheck`, `rustcluster` and
`rustshift` commands run it; set `MULTI_BASE_HEXAGON_BIN` to use another path. It reads an instance
file of `r x y` lines and prints the tuple count, each relation's width, the closed walks, and one line
per value with its size, the number of hexagons it lists and the seconds it took.

`rustcheck` compares the two implementations on every family below a limit of tuples, 30,000 unless
given. `rustcheck 60000` checks the 24 families below 60,000, and all of them agree.

## Reading a measured value

A measured value is a size divided by \(W^2 N\), with \(W\) the width of the family's chain cover, on
one family at one width and size. Two cautions keep such numbers honest:

- A ratio that changes with \(w\) is not a rate until it has been checked along the other axis too:
  regrown at fixed \(w\), and scaled in \(w\) at a fixed recipe.
- A measured ratio bounds nothing. The proved bounds are the ones in the chapters, with their Lean
  theorems.
