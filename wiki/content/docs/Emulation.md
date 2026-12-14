+++
title = "Emulation"
weight = 6
+++

An emulated machine is several synchronized bases. Each guest CPU and device is a track, and the
events where they meet (interrupts, DMA transfers, register writes, shared memory) are shared
letters. The machine is the trace monoid over these letters, and save states and timeslice
boundaries are consistent cuts. Two builds of an emulator are equivalent when their readings (a
memory hash, a register file, a frame hash) agree at the same consistent cuts.

## Host machinery shares no letter

The host machinery that runs the guest, such as the recompiler's compiles and cache flushes, its
translation cache and the renderer's worker threads, is a second set of tracks. They exist for speed
and have no meaning to the guest, so the design rule is that they share no letter with any guest
track. Then every guest reading is independent of them (Containment), and any change to them (a
larger cache, a faster accessor, more threads) leaves the emulation identical by construction.

Measured on MAME's Model 3 driver, built natively and for the browser, each violation is a shared
letter:

| Host track | Shared letter | What was measured |
|---|---|---|
| code-cache flushes | where a block starts determines where interrupts are taken | a run with a 128 MB cache and one with a 1536 MB cache part right after the first full flush |
| translation cache size | each eviction of a fetchable entry forces a recompile | 128 entries thrash under Virtua Fighter 3: 100 mismatches and 63 recompiles a frame; 1024 entries: 3.6 of each |
| renderer worker threads | a snapshot taken while threads still draw | builds with identical work RAM differ in one snapshot |

## Interpreter, recompilers and renderer

- The interpreter and each recompiler are implementations of one guest track. By global consistency,
  checking every recompiler against the interpreter, a star, is enough; comparing them in a ring is
  not.
- The renderer is a coupled track: the CPU writes display lists and textures that the renderer
  consumes. A renderer reading is a reading of the machine only when it is taken after the renderer
  has consumed everything the CPU produced before it.
- Threads may split work along letters no other track has, and synchronize at shared letters.

[PS2Web](https://github.com/MarkusMcNugen/PS2Web) applies these rules to a PlayStation 2 emulator.

The full text is [`docs/EMULATION_LATTICE.md`](https://github.com/MarkusMcNugen/base-monoid-lattice/blob/main/docs/EMULATION_LATTICE.md).
