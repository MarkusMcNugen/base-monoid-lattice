+++
title = "Emulation"
weight = 6
aliases = ["/docs/emulation/"]
+++

An emulator is the clearest case of several synced bases. A game console or arcade board is a set of
processors and devices, each running its own ordered stream of events, meeting at interrupts, memory
writes and a shared clock. The emulator adds machinery of its own to run them fast: recompilers,
caches, render threads. This chapter reads both as tracks and shows what each result of this part
says an emulator may change freely and what it must check. The measurements are from MAME 0.289's
Model 3 driver (Virtua Fighter 3 and the Step 1.5 and 2.x sets), built natively for x64 and for the
browser.

## The machine as tracks

| Track | Letters | Shared with |
|---|---|---|
| Each guest processor, such as a PowerPC, a SHARC, a 68000 or an SH-4. | Executed instructions and memory accesses. | The other tracks, at the letters below. |
| Each guest device: timers, DMA engines, video and sound chips. | Register writes, DMA transfers, raster events. | The processors that program it. |
| The scheduler's clock. | Timeslice ticks. | Every track. |
| Interrupt lines. | Raise and acknowledge. | The device that raises and the processor that takes them. |
| Shared memory. | A write to an address another track reads. | Every track that reads it. |

The machine is the trace monoid over these letters ([Tracks and the combined base](../tracks-and-the-combined-base/)).
Two events commute exactly when no track has both letters, which is the scheduling model of an
emulator that runs each device for a timeslice and synchronizes at the boundary. Timeslice
boundaries and save states are consistent cuts, and they form a lattice, not a line.

Readings are what an emulator's checks compare: a work-RAM page hash, a register file, a frame hash.
Two builds are equivalent when their readings agree at the same consistent cuts.

## Host machinery must share no letter

The machinery that runs the guest is a second set of tracks: the recompiler's compiles and
code-cache flushes, its translation cache, the renderer's worker threads. They exist for speed and
mean nothing to the guest, so the design rule is that they share no letter with any guest track.
Then their events commute with the whole machine, every guest reading is independent of them by
[containment](../tracks-and-the-combined-base/#containment), and any change to them, a larger cache,
a faster accessor, more threads, leaves the emulation identical by construction.

Each violation found by measurement was a shared letter:

| Host track | Shared letter | Measurement |
|---|---|---|
| Code-cache flushes. | Where a block starts determines where interrupts are taken. | A native Virtua Fighter 3 run with a 128 MB cache parts from the same binary with a 1536 MB cache right after its first full flush, frame 1551 to 1560. With a cache that never fills, a change that only grows generated code matches page for page. |
| Translation cache size. | Each eviction of a fetchable entry forces a recompile, which feeds the row above. | With 128 entries, Virtua Fighter 3 has 100 mismatches and 63 recompiles per frame; with 1024 entries, 3.6 of each. |
| Renderer worker threads. | A snapshot taken while threads still draw. | Builds with identical work RAM differ in one snapshot, taken at a cut where the renderer had not synchronized with the processor. |

Each row calls for one change: base interrupt checks on the guest instruction count, independent of
block layout, so compiles and flushes share no letter with the processor track; size host caches so
they do not thrash; and take renderer readings only at cuts after the frame's work has completed.

Where the letter is absent the rule holds as predicted. In the browser build the same fast-RAM change
left Virtua Fighter 3, GTI Club, Scud Race, Daytona USA 2 and Sega Rally 2 frame-identical over 600
to 720 seconds.

## Interpreter and recompilers

The interpreter and each recompiler back end, C, x64 or WebAssembly, implement one guest track. By
[agreement across tracks](../agreement-across-tracks/), pairwise agreement implies one global
agreement exactly when the sharing has no track cycle. Verifying every back end against the
interpreter is a star, which has none, so pairwise verification against the reference is enough.
Comparing back ends in a ring is not.

## The renderer is a coupled track

The processor writes display lists and texture uploads that the renderer consumes: the processor's
track acts on the renderer's. They combine by a semidirect product, not as a pair
([Coupled tracks](../coupled-tracks/)), and a renderer reading lifts to the machine only when it is
taken at a cut where the renderer has consumed everything the processor produced before it. The
renderer's own ladder, from software rungs to a GPU pass, is a lattice of its own inside the
machine's, so a point of the machine is a pair: a recompiler route and a renderer rung.

## Threads

The trace monoid shows what may run in parallel: events whose letters no other track has. A threaded
emulator splits work along those lines, such as rasterizer tiles or independent devices within a
timeslice, and synchronizes at shared letters. A host thread that changes when a guest track observes
a shared letter breaks the host rule, the same way a cache flush does.

## What follows for an emulator

- An optimization is accepted by comparing readings at consistent cuts with the host tracks fixed,
  for example with a cache that never fills, not by frame hashes against a build with different host
  tracks.
- Interrupt checks that do not depend on block layout make recompiler changes frame-exact by
  construction.
- Verification stays a star around the interpreter.
- Renderer readings are taken after the renderer has synchronized.

[PS2Web](https://github.com/MarkusMcNugen/PS2Web) applies these rules to a PlayStation 2 emulator
for the browser: each part of the PS2 is a track, and the results above decide what it may change
freely for speed and what it checks against PCSX2's interpreters.
