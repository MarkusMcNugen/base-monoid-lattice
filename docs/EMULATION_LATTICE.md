# Machine emulation on the base monoid lattice

This document reads an emulated machine as the several synchronized bases of
[MULTI_BASE_LATTICE.md](MULTI_BASE_LATTICE.md): tracks, shared letters,
consistent cuts and joint readings as defined there. It covers the guest
machine, the host machinery that runs it (interpreter, recompilers, caches,
renderer threads), and what each must satisfy for an optimization to leave
the emulation unchanged. The measurements cited are from MAME 0.289's Model 3
driver (Virtua Fighter 3 and the Step 1.5/2.x sets), built natively for x64
and for the browser.

## Tracks of a machine

| Track | Letters | Shared with |
|---|---|---|
| Each guest CPU (PowerPC, SHARC, 68000, SH-4, ...) | executed instructions, memory accesses | other tracks at the letters below |
| Each guest device (timers, DMA engines, video and sound chips) | register writes, DMA transfers, raster events | the CPUs that program them |
| The scheduler's clock | timeslice ticks | every track |
| Interrupt lines | raise and acknowledge | the device that raises and the CPU that takes them |
| Shared memory | a write to an address another track reads | every track that reads it |

The machine is the trace monoid over these letters. Two events commute exactly
when no track has both letters, which is the scheduling model of an emulator that
runs each device for a timeslice and synchronizes at the boundary. A consistent
cut is a set of per-track positions with every shared letter on the same side:
timeslice boundaries and save states are consistent cuts, and they form a
lattice, not a line.

Readings are what the comparisons below measure: a work-RAM page hash, a
register file, a frame hash. Two builds are equivalent when their readings agree
at the same consistent cuts.

## Host tracks must share no letters

The host machinery that runs the guest is a second set of tracks: the
recompiler's compiles and code-cache flushes, its translation cache (vtlb), the
renderer's worker threads. They exist for speed and have no meaning to the
guest, so the design rule is that they share no letter with any guest track.
Then their events commute with the whole machine, every guest reading is
independent of them (Containment), and any change to them (a larger cache, a
faster accessor, more threads) leaves the emulation identical by construction:
a new rung that leaves every result already measured valid.

Measured violations, and what they share:

| Host track | Shared letter | Measurement |
|---|---|---|
| Code-cache flushes | where a block starts determines where interrupts are taken | A native vf3 run with a 128 MB cache parts from the same binary with a 1536 MB cache right after its first full flush (frame 1551 to 1560). A change that only grows generated code (the PowerPC fast-RAM accessors) moves the flushes and so moves the game; with a cache that never fills, it matches page for page. |
| Translation cache size | each eviction of a fetchable entry forces a recompile, which feeds the row above | 0.289's 128 dynamic vtlb entries thrash under vf3: 100 TLB mismatches and 63 recompiles per frame; with 1024 entries 3.6 of each. |
| Renderer worker threads | a snapshot taken while threads still draw | Binaries with identical work RAM differ in one snapshot; the snapshot was not a cut at which the renderer had synchronized with the CPU. |

What each row calls for: base interrupt checks on guest instruction count,
independent of block layout, so compiles and flushes share no letter
with the CPU track; size host caches so they do not thrash; take renderer
readings only at cuts after the frame's work has completed.

The browser build shows the rule holding where the letter is absent: there the
same fast-RAM change left vf3, GTI Club, Scud Race, Daytona USA 2 and Sega
Rally 2 frame-identical over 600 to 720 s.

## Interpreter and recompilers

The interpreter and each recompiler back end (C, x64, WebAssembly) are
implementations of one guest track. The global consistency result of
[MULTI_BASE_LATTICE.md](MULTI_BASE_LATTICE.md) shows that pairwise agreement
implies one global agreement exactly when the sharing hypergraph is acyclic. Verifying every back end
against the interpreter (the reference) is a star, which is acyclic, so
pairwise verification against the reference suffices. Comparing back ends in a
ring does not.

## The renderer is a coupled track

The CPU writes display lists and texture uploads that the renderer consumes:
the CPU track acts on the renderer track. They combine by semidirect product,
not as a pair, and a renderer reading lifts to the machine only when it
respects that action, that is, when it is taken at a cut where the renderer
has consumed everything the CPU produced before it. The renderer's own ladder
(software rungs, frame-RAM rungs, a GPU pass) is a lattice of its own inside the
machine's, which is why the machine point is a pair of the recompiler route
and the renderer rung.

## Threads

The trace monoid shows what may run in parallel: events whose letters no
other track has. A threaded core splits work along those lines (rasterizer
tiles, independent devices within a timeslice) and synchronizes at shared
letters; the k-track Pyramid's consistent cuts are its synchronization points.
A host thread that changes when a guest track observes a shared letter breaks
the host rule above, the same way a cache flush does.

## What follows for an emulator

- An optimization is accepted by comparing readings at consistent cuts with
  the host tracks fixed (for example a cache that never fills), not by frame
  hashes against a build with different host tracks.
- Interrupt checks that do not depend on block layout make recompiler changes
  frame-exact by construction; without them, native comparisons across
  code-size changes test flush timing as much as correctness.
- Verification stays a star around the interpreter.
- Renderer readings are taken after the renderer has synchronized.
