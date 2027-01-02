+++
title = "Agreement across tracks"
weight = 2
+++

Each track of a system keeps its own record: a processor's trace, a device's log, one back end's
output. A common question is whether those records fit together: is there one combined history
whose projections are exactly the tracks' records? Checking every pair of tracks is the obvious way
to answer it. This chapter shows when that is enough, when it is not, and gives the exact boundary
between the two.

## Agreement in pairs is not agreement

Take three tracks over the letters \(a\), \(b\) and \(c\): the first carries \(a\) and \(b\), the
second \(b\) and \(c\), the third \(c\) and \(a\). Their records are

$$
a\,b, \qquad b\,c, \qquad c\,a .
$$

Every pair agrees. The first two share only \(b\), and the combined word \(a\,b\,c\) projects onto
both records. The last two share \(c\) and \(b\,c\,a\) projects onto both; the first and the last
share \(a\) and \(c\,a\,b\) projects onto both. Yet no single word projects onto all three. Such a
word would put \(a\) before \(b\), \(b\) before \(c\) and \(c\) before \(a\), a cycle in time.

So synchronization is checked globally, never pair by pair, unless the structure of the sharing
rules this out. Adding more tracks does not help: with any number of further tracks, every pair still
agrees and still no word fits all of them.

## Track cycles

What went wrong is that the letters go around a cycle with each step inside one track. That is the
whole obstruction.

A **track cycle** is a list of three or more distinct letters, each two consecutive ones (counting
the last and the first as consecutive) in a common track, with no track holding more than two of
them, nor two that are not consecutive.

**Theorem.** Pairwise agreement implies one global synchronization for every input exactly when the
hypergraph of shared letters, with one edge per track's alphabet, has no track cycle.

- With a track cycle, the counterexample is built as above: each letter of the cycle once, in the
  cycle's order on every track, but reversed on the track that closes the cycle. Every pair agrees,
  and a combined word would have to order the letters around the cycle.
- Without one, agreeing records can always be merged into one combined word.

## Acyclic sharing

A familiar sufficient condition is acyclicity in the sense of GYO reduction. Repeatedly delete a
letter that only one track carries, a track whose letters all lie in another track, or an empty
track. If everything disappears, the hypergraph is **acyclic**.

- Each step keeps every track cycle: a letter of a cycle lies in two tracks, so it is never deleted,
  and a track inside another hands its pairs to the larger one. So an acyclic hypergraph has no track
  cycle, and its agreeing tracks always synchronize.
- The converse fails. The four tracks of three letters each on four letters admit no GYO step, so
  they are cyclic, yet they have no track cycle: any three letters lie in one track. Their agreeing
  records always synchronize.
- A letter shared by all three tracks of a triangle does not remove the triangle's track cycle, so it
  does not make the hypergraph acyclic, and agreement still fails to synchronize it.

So the track-cycle condition, not acyclicity, is the exact boundary.

## What it means for a system

An emulator has one reference implementation of each processor, its interpreter, and several faster
ones: a C back end, an x64 recompiler, a WebAssembly recompiler. Comparing each fast back end with
the interpreter is a star: every comparison shares the interpreter, and a star is acyclic. So
pairwise verification against the reference is enough. Comparing back ends with each other in a
ring is not: a ring of three or more is a track cycle.

## Results and their Lean theorems

| Result | Lean |
|---|---|
| The tracks \(\{a, b\}\), \(\{b, c\}\), \(\{c, a\}\) with \(ab\), \(bc\), \(ca\) agree on every pair and have no global word, with any number of further tracks. | `TrackConsistency.lean`, `pairwise_ok`, `no_global`, `pairwise_more`, `no_global_more`. |
| A track cycle gives agreeing records with no synchronization. | `TrackCycles.lean`, `no_global_of_cycle`. |
| Without a track cycle, agreeing records synchronize, and the two conditions are equivalent. | `TrackCycles.lean`, `global_of_no_cycle`, `agree_global_iff`. |
| An acyclic hypergraph has no track cycle, so its agreeing tracks synchronize. | `GYOCycles.lean`, `acyclic_no_cycle`, `acyclic_global`. |
| The four three-letter tracks on four letters are cyclic but have no track cycle, and synchronize. | `GYOCycles.lean`, `k4_not_acyclic`, `k4_no_cycle`, `k4_global`. |
| A letter shared by a triangle's three tracks keeps its track cycle. | `GYOCycles.lean`, `tri_cycle`, `tri_not_acyclic`, `tri_no_global`. |

## Relation to known work

Local agreement implying global agreement on acyclic hypergraphs is the acyclic-schema theorem of
Beeri, Fagin, Maier and Yannakakis, and Vorob'ev's theorem plays the same role for marginal
distributions. GYO reduction is due to Graham and to Yu and Özsoyoğlu. Those results concern
relations and distributions. Here the objects are words, synchronized through shared letters, and
the exact boundary is the track cycle, which acyclicity implies but does not equal.

In hypergraph terms the track cycle is already known. It is a cycle in the sense of Brault-Baron's
survey, and having none is his cycle-freedom. Fagin's pure cycle is the same shape one level up: three
or more distinct sets in a cyclic order, each meeting exactly its two neighbors, and with nothing
common to all three when there are three. The sets of tracks holding the letters of a track cycle
form a pure cycle, and every pure cycle of such sets comes from a track cycle, so track cycles are the
pure cycles of the dual hypergraph. The tracks themselves need not form one: the triangle with a
letter in all three tracks has a track cycle, but its three tracks share that letter. Alpha
acyclicity, the acyclicity GYO reduction tests, is cycle-freedom together with conformality: every
set of letters that pairwise share a track lies in one track. So the gap between
the two conditions is conformality. The four three-letter tracks on four letters are the survey's
tetrahedron, cycle-free but not conformal. The theorem above says that for words, cycle-freedom alone
decides whether agreement synchronizes.
