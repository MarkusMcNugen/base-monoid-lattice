+++
title = "Vocabulary"
weight = 5
+++

Every term the manual uses, with the chapter that introduces it.

## One base

| Term | Meaning |
|---|---|
| Base | The free monoid a system reads: words of letters, joined end to end. |
| Word | A finite sequence of letters. |
| Reading | A homomorphism out of the base, a summary that obeys the cut law ([The cut law](../one-base/the-cut-law/)). |
| Cut law | The rule that the reading of a word cut in two is the join of the readings of its two pieces. |
| Join | The operation of the monoid a reading takes its values in. |
| Read-out | A last map applied to a reading's value, which need not obey any law. |
| Kernel | The relation between words that a reading cannot tell apart, always a congruence. |
| Rung | One monoid on a ladder ([Building readings](../one-base/building-readings/)). |
| Ladder | A chain of rungs joined by homomorphisms, with no fixed last rung. |
| Lens | A decoder from one base to another, a reading wherever it respects the cut. |
| Cut | A grouping of letters into units; cuts are ordered by refinement. |
| Point | One rung on every ladder a question uses. |
| Pyramid | A reading stored for each chunk and each power-of-two run of chunks ([Storing and routing](../one-base/storing-and-routing/)). |
| Route | A way to compute an answer; routes proved equal are chosen by time. |
| Router | The table of measured costs and the rule that picks a route from it. |

## Several bases

| Term | Meaning |
|---|---|
| Track | One free monoid among several bases, over its own alphabet ([Tracks and the combined base](../several-bases/tracks-and-the-combined-base/)). |
| Shared letter | A letter carried by more than one track; the tracks synchronize on it. |
| Combined base | The trace monoid of the tracks: combined words up to swapping letters no track carries together. |
| Projection | A track's view of a combined word, every other track's letters deleted. |
| Consistent cut | A cut in every track with each shared letter on the same side in all of them. |
| Joint reading | A reading of the combined base that factors through no single track. |
| Track cycle | Three or more letters in a cyclic order, each two consecutive ones in a common track, no track holding more than two of them or two that are not consecutive ([Agreement across tracks](../several-bases/agreement-across-tracks/)). |
| Coupled tracks | Two tracks of which one acts on the other, combined by a semidirect product ([Coupled tracks](../several-bases/coupled-tracks/)). |
| Cut type | The set of tracks aligned at a cut ([Geometry of tracks](../several-bases/geometry-of-tracks/)). |
| Joint tuple | A choice of one interval per channel, with each relation's letter in its cell ([Joint readings are automata](../several-bases/joint-readings-are-automata/)). |

## Collections

| Term | Meaning |
|---|---|
| \(k\)-cycle | One value per domain of a cycle of \(k\) relations, each consecutive pair a tuple ([Width and factorized values](../collections/width-and-factorized-values/)). |
| Chain | A set of pairs of a relation that are pairwise comparable in the product order. |
| Width | The least number of chains that cover a relation, its Dilworth width. |
| Chain graph | Relations with a chain cover: every tuple labeled with its relation and its chain. |
| Factorized value | A term of unions and products over tuples that lists a set of answers. |
| Valid | Said of a factorized value whose unions are disjoint and whose products join different relations. |
| Size | A factorized value's number of distinct subterms, each shared subterm counted once. |
| Run | A value's out-neighbors, or in-neighbors, within one chain ([The hexagon](../collections/the-hexagon/)). |
| Fat, thin | A tuple is fat at a value whose run in the tuple's chain has two or more values, and thin there otherwise. |
| Degree order | Processing values in non-increasing degree, each taking the cycles still through it ([Short cycles](../collections/short-cycles/)). |
| Fat-thin order | The degree order that takes, at each value, the cycles through its fat tuples. |
| Rest class | The heavy backward meeting edges joined thin at their end to a start joined fat at its own, where the fat-thin value's excess lies. |
| Death-ordered list | A list of entries in the order they leave, so the entries live at any time are a suffix. |
| Entry, exit | A tuple into a heavy value, thin at its first value and fat at its second; an exit is the mirror ([Cycles of every length](../collections/cycles-of-every-length/)). |
| Valley | A value entered by an entry and left by an exit. |
| Window | The stretch of a cycle between two consecutive valleys. |
| Top | A cycle's highest-ranked valley, where its value is charged. |
| Residue | The cycles a top's charges cannot pay for under a given rank. |
| Plan rank | A rank of values by degree plus their center pairs over a family of cut plans, summing to \(O(N)\). |
