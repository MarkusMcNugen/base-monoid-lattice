+++
title = "Tracks and the combined base"
weight = 1
+++

A processor and the device it programs each produce a stream of events. Each stream is ordered, but
nothing orders an event of one against an event of the other, except where they meet: an interrupt,
a write one makes and the other reads, a tick of a shared clock. This chapter makes that precise.
Several streams synced through shared letters form one base monoid, the combined base, and
everything in [One base](../../one-base/) applies to it.

## Tracks and shared letters

A **track** is a free monoid over its own alphabet. A letter in more than one track's alphabet is a
**shared letter**, and the tracks synchronize on it. A clock tick carried by every track is the
simplest case.

Take two tracks. The processor track has the letters \(p\) (an instruction) and \(t\) (a tick); the
device track has \(d\) (a device step) and the same \(t\). A combined input is a word over all three
letters, such as

$$
u = p \; d \; t \; p \; t \; d .
$$

## Letters that commute

Two letters **commute** when no track carries both. Here \(p\) and \(d\) commute: no track sees both,
so whether the processor's instruction came before or after the device's step is not a fact about
either stream. But \(p\) and \(t\) do not commute, and neither do \(d\) and \(t\): the processor
sees whether its instruction came before the tick.

The **combined base** is the set of combined words up to swapping adjacent letters that commute.
This is the **trace monoid** over the tracks. So \(p\,d\,t\) and \(d\,p\,t\) are one element of
it, while \(p\,t\) and \(t\,p\) are two.

## An input is its tuple of track words

Each track sees its own **projection** of a combined word, the word with every other letter
deleted. For the input \(u\) above:

$$
\pi_{\text{proc}}(u) = p \; t \; p \; t, \qquad \pi_{\text{dev}}(u) = d \; t \; t \; d .
$$

The projection lemma says that two combined words are the same element of the trace monoid exactly
when every track sees the same projection. A swap of commuting letters changes no projection.
Conversely, if two words have the same projections, the first letter of one occurs in the other
after only letters it commutes with, so swaps move it to the front, and induction does the rest.
So a combined input is nothing more than its tuple of track words, and the combined base embeds in
the product of the tracks' free monoids.

## Consistent cuts

A cut of a combined input is a **consistent cut**: one cut in every track, with every shared letter
on the same side in all of them. Write a cut as \((a, b)\), the number of letters before it in the
processor's word and in the device's.

In the example the first tick is the processor's 2nd letter and the device's 2nd, and the second
tick is the processor's 4th and the device's 3rd. A cut is consistent when both ticks fall on the
same side in both tracks. That leaves eight consistent cuts:

| Processor cut \(a\) | Device cut \(b\) | Ticks below the cut |
|---|---|---|
| 0 or 1. | 0 or 1. | None. |
| 2 or 3. | 2. | The first. |
| 4. | 3 or 4. | Both. |

The cuts \((0, 1)\) and \((1, 0)\) are both consistent, and neither comes before the other. Cuts are
no longer a line. They are closed under taking the smaller or the larger cut in each track, so they
form a distributive lattice inside \(\mathbb{N}^k\) for \(k\) tracks, with the empty cut at the
bottom and the full cut at the top.

The consistent cuts are exactly the factorizations of the combined input: cutting at one splits the
input into two combined words whose product, in the trace monoid, is the input, and the first part
of any factorization ends at a consistent cut. So the cut law of a reading of the combined base
holds at every consistent cut, and only there is it a question at all:

$$
\mathrm{of}(u_1 \cdot u_2) = \mathrm{join}(\mathrm{of}(u_1), \mathrm{of}(u_2)) \quad \text{at every
consistent cut}.
$$

## Containment

The first thing a system needs to know about several tracks is that adding tracks breaks nothing.

**Containment.** Every reading of one track, with all its rungs, is a reading of the combined base.
The lattice of a track's readings is the part of the combined base's lattice above the kernel of the
projection onto that track.

So machinery that shares no letter with a track cannot change any reading of that track. That is the
rule behind host machinery in an emulator ([Emulation](../emulation/)): a cache, a compile queue or
a thread pool built to share no letter with the guest leaves every guest reading as it was, by
construction.

## What two tracks have in common

**Shared readings.** For two tracks, the readings that lie in both tracks' lattices are exactly the
readings of the shared letters alone. What the tracks have in common is their synchronization and
nothing more.

The proof turns on merging: two track words that agree on their shared letters come from one
combined word. Emit a letter private to one track first; when both tracks' next letters are shared,
agreement makes them the same letter.

## Joint readings

A **joint reading** is a reading of the combined base that factors through no single track. Every
reading of the combined base is a function of the tuple of projections, since that tuple is the
input. But a joint reading can see what no track's reading sees alone.

Take a clock \(0\) shared by two tracks; track 1 has a letter \(1\), and track 2 a letter \(2\). Count
the pairs of a \(1\) and a \(2\) that fall between the same two ticks. On the words

$$
0 \; 1 \; 0 \; 2 \; 0 \qquad \text{and} \qquad 0 \; 1 \; 2 \; 0 \; 0
$$

the count is 0 and 1. Restricted to either track, the count is 0 on both words, since no single
track holds both letters. Jointly the words differ. This count is finer than the pair of its own
readings of the two tracks.

Such a count obeys the cut law at cuts on a shared letter but not between ticks: a pair can straddle
a cut inside an interval. The repair is the one from [The cut law](../../one-base/the-cut-law/):
keep the open interval at each edge of a span. The extended value obeys the law at every consistent
cut, and the count is read off it.

## Results and their Lean theorems

| Result | Lean |
|---|---|
| A swap of commuting letters keeps every projection, and words with equal projections are trace-equivalent. | `ProjectionLemma.lean`, `swap_proj`, `equiv_iff_proj`. |
| The combined base embeds in the product of the tracks' free monoids. | `Containment.lean`, `toProduct_injective`. |
| Consistent cuts are closed under meet and join and form a distributive lattice in \(\mathbb{N}^k\). | `ConsistentCuts.lean`, `Consistent.inf`, `Consistent.sup`, `cuts_distrib`. |
| Consistent cuts are exactly the factorizations, and a reading obeys the cut law at each. | `SynchronizedCuts.lean`, `cut_factor`, `factor_cut`, `consistent_iff`, `cut_law`. |
| Each track's lattice is the filter above its projection's kernel. | `Containment.lean`, `containment`, `track_containment`, `ker_le_lift`, `lift_comp`. |
| Readings in both of two tracks' lattices are the readings of the shared letters. | `SharedReadings.lean`, `merge`, `sup_ker`, `both_filters_iff`, `factors_iff`. |
| A reading whose independent letters' values commute is a reading of the combined base. | `ReadsTrace.lean`, `reads_trace`, `reads_combined_base`. |
| The pair count above is a joint reading, factors through neither track, and is finer than its own track readings. | `JointReadings.lean`, `J_trace`, `J_not_track0`, `J_not_track1`, `J_finer`. |
| A joint reading extended by its edge intervals obeys the cut law at every consistent cut. | `EdgeExtension.lean`, `joint_eq`, `joint_fails`, `ext_cut_law`, `ext_consistent`. |

## Relation to known work

The combined base is the trace monoid of Mazurkiewicz and of Cartier and Foata, and the projection
lemma is its standard characterization. Consistent cuts are the consistent global states of
distributed computing (Chandy and Lamport), where they are known to form a lattice (Mattern).
Containment is the correspondence theorem of universal algebra applied to a
track's projection. What is particular here is reading every stream of a system as a track of one
base, so that the same cut law, Pyramid and router serve a single file and a whole machine.
