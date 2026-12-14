+++
title = "Several bases"
weight = 4
+++

A system can read several inputs that are synchronized: the processors of a machine, or the
relations of a database. Each is a track.

## Tracks and the combined base

A track is a free monoid over its own alphabet. A letter in more than one track's alphabet is a
shared letter, and the tracks synchronize on it; a clock tick in every track is the simplest case.
The combined base is the trace monoid over all the letters: two letters commute exactly when no
track has both. An input is determined by its tracks, so the combined base embeds in the product of
the tracks' free monoids.

A cut of a combined input is a consistent cut: one cut in every track, with every shared letter on
the same side in each. The consistent cuts of an input form a distributive lattice, not a line.

## Results

Each result is proved in Lean; the [Proofs](Proofs.md) page shows how to check them.

| Result | Statement | Lean file |
|---|---|---|
| Containment | every reading of a track, with all its rungs, is a reading of the combined base | `Containment.lean` |
| Shared readings | for two tracks, the readings both can make are exactly the readings of their shared letters | `SharedReadings.lean` |
| Joint readings | some readings of the combined base factor through no single track and can be finer than the pair of the tracks' readings | `JointReadings.lean` |
| Synchronized cut law | a reading of the combined base satisfies the cut law at every consistent cut | `SynchronizedCuts.lean`, `EdgeExtension.lean` |
| Global consistency | agreement on every pair of tracks is one global agreement exactly when the tracks' sharing has no track cycle; an acyclic sharing hypergraph has none | `TrackConsistency.lean`, `TrackCycles.lean`, `GYOCycles.lean` |
| Coupled tracks | a track that acts on another combines with it by semidirect product, and a reading of the acted-on track is a reading of the pair only when it respects the action | `CoupledTracks.lean` |
| Tilings | every tiling of a span gives the same value | `TilingInvariance.lean` |

With three tracks whose words are `ab`, `bc` and `ca`, every pair of tracks agrees, but no single order of the
letters fits all three. So synchronization is checked globally, never pair by pair.

## Storing readings across tracks

A k-track Pyramid stores, for each set of tracks that has joint readings, the joint values at the
cuts aligned on that set, and each track's own Pyramid for the data at the ends. A span costs
O(log n) joins plus the single tracks' readings of the partial intervals at its ends. Since every
tiling of a span gives the same value, planning a query is a shortest path through the stored
pieces.

The full text is [`docs/MULTI_BASE_LATTICE.md`](https://github.com/MarkusMcNugen/base-monoid-lattice/blob/main/docs/MULTI_BASE_LATTICE.md).
