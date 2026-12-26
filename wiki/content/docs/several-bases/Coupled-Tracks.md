+++
title = "Coupled tracks"
weight = 3
+++

Tracks that only synchronize leave each other's letters alone. Some tracks do more: a processor
writes the display lists a renderer then consumes, a scale changes the meaning of every offset after
it. One track acts on another. This chapter shows how such tracks combine, which readings survive
the combination, and what happens when values compose in two directions with no shared order at
all.

## A track that acts on another

Take the maps \(x \mapsto a x + c\) that a running value goes through: the exponential decay of
[The cut law](../../one-base/the-cut-law/). Split them into two kinds of letter, a scale \(\times a\)
and an offset \(+c\), and write the product of two maps as their composition, the right one applied
first. Moving a scale past an offset changes the offset:

$$
(\times a) \cdot (+c) = (+\,a c) \cdot (\times a).
$$

Applied to \(x\), both sides give \(a x + a c\). So the two kinds of letter do not commute, and they
do not merely synchronize either: passing a scale rescales the offset. The offsets form one track,
the scales another, and the scales act on the offsets.

Two such tracks do not combine as a pair. A pair would let the letters commute. They combine by the
**semidirect product**: in \(N \rtimes_\varphi G\), with \(G\) acting on \(N\) through \(\varphi\), a
letter \(g\) of \(G\) moved past a letter \(n\) of \(N\) becomes \(\varphi_g(n)\):

$$
g \cdot n = \varphi_g(n) \cdot g .
$$

## Which readings lift

A reading of the acted-on track lifts to the coupled system, reading nothing of the acting track,
exactly when it ignores the action:

$$
f(\varphi_g(n)) = f(n) \quad \text{for every } g \text{ and } n .
$$

Restrict the scales to \(\pm 1\): a walker on a line who takes integer steps and may turn around.
Moving a turn past a step negates the step. The total displacement does not lift, since a turn
changes the steps after it. Its parity does: the displacement mod 2 is a reading of the steps, under
addition mod 2, and a step and its negation have the same parity. With every nonzero scale allowed,
no reading of the offsets but the trivial one survives: a reading invariant under all scales takes
one value on every nonzero offset, and that value must then be the identity.

The same condition governs an emulator's renderer. The processor writes display lists and texture
uploads that the renderer consumes, so the processor's track acts on the renderer's. A renderer
reading is a reading of the whole machine only when it is taken at a cut where the renderer has
consumed everything the processor produced before it ([Emulation](../emulation/)).

## Two directions with no shared order

Suppose there is no shared order at all, and values compose in two directions, across and down,
each with its own join and identity. If the two joins satisfy the interchange law

$$
(a \,\mathrm{across}\, b) \,\mathrm{down}\, (c \,\mathrm{across}\, d) =
(a \,\mathrm{down}\, c) \,\mathrm{across}\, (b \,\mathrm{down}\, d),
$$

the Eckmann-Hilton argument forces them to be the same operation, with the same identity, and that
operation to commute. So a commutative reading composes in two directions with its own join, and
commutative readings of two tracks that share nothing extend freely to their product. An
order-sensitive reading admits no second direction: it needs values typed by their boundaries, a
category, which is a monoid with many objects.

## Results and their Lean theorems

The coupled-track results are proved for groups acting by automorphisms, Mathlib's semidirect product
of groups.

| Result | Lean |
|---|---|
| In the coupled base, a letter of \(G\) moved past a letter of \(N\) acts on it. | `CoupledTracks.lean`, `inr_mul_inl`. |
| A reading of \(N\) lifts, reading nothing of \(G\), exactly when it is invariant under the action. | `CoupledTracks.lean`, `lifts_iff`. |
| Two unital joins satisfying the interchange law coincide, with equal identities, and commute. | `TwoDimensions.lean`, `joins_eq`, `ids_eq`, `join_comm`. |
| A reading whose join does not commute admits no second direction. | `TwoDimensions.lean`, `no_second_direction`. |
| A commutative reading composes in two directions, and commutative readings extend freely to a product. | `TwoDimensions.lean`, `comm_two_directions`, `extend_comm`. |

## Relation to known work

Coupled tracks are the wreath and semidirect products of Krohn and Rhodes, whose decomposition
theorem builds every finite automaton from simple pieces combined this way. The two-direction result
is the Eckmann-Hilton argument of algebraic topology. Here they mark the two ways streams can be
more than synchronized: one acting on another, or values with no common order.
