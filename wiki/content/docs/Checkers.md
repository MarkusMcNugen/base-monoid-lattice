+++
title = "Checkers"
weight = 9
+++

The measured values in the many-bases document come from 39 Python checkers in `tools/multi_base/`.
The document cites each value by script and command, such as `multi_base_hexagon_probe.py classes`.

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
start-keyed values. Build it with Rust (edition 2024):

```bash
cargo build --release
```

The binary is `target/release/multi-base-hexagon`, where the probe's `rustcheck`, `rustcluster` and
`rustshift` commands run it; set `MULTI_BASE_HEXAGON_BIN` to use another path. It reads an instance
file of `r x y` lines and prints the tuple count, each relation's width, the closed walks, and one
line per value with its size, the number of hexagons it lists and the seconds it took.

`rustcheck` compares the two on every family below a limit of tuples, 30,000 unless given:
`rustcheck 60000` checks the 24 families below 60,000, and all of them agree.
