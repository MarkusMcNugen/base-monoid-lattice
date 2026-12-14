/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.ValueSets

/-!
# Theorem V's value stands for exactly the hexagons, each once

`docs/MULTI_BASE_LATTICE.md`, appendix, Theorem V (`startkey_value` and `keyed_join` of
`tools/multi_base/multi_base_hexagon_startkey.py`, with a `PairKeying`). Each node of the keyed
value stands for a set of partial paths, for any keying `opp` of the rest pairs (start-wise
everywhere for the start-keyed value, opposite-wise everywhere for the opposite-rest value, and
`Opp` for the per-pair keyed value):
- `P(x4)` for the kept backward starts joined from `x4` outside the rest route (`pSet`);
- `R(z, x5)` for the values joining `z` to `x5` thin at themselves (`rIn`);
- `U(z)` for `x4` times `P(x4)` over the values joined from `z` (`uPlain`) and `x5` times
  `R(z, x5)` over the rest starts whose pair with `z` is keyed start-wise (`uStart`);
- `B(y2, x5)` for the pairs `(z, x4)` of the pairs keyed opposite-wise (`bSet`), at each turn
  exactly the live paths its death-ordered lists hold (`bSet_liveAt`, with `bPaths_eq`), the
  lists' entries disjoint (`card_bPaths`);
- the keyed join `G(y2)` for `z` times `U(z)` over the meeting values joined from `y2` (`joinU`)
  and `x5` times `B(y2, x5)` over the rest starts (`joinB`);
- the root for the first steps of each two-step value `y2` times its keyed join (`keyedRoot`).

The root stands for exactly the product's paths (`keyedRoot_eq`). Every union is disjoint, so
each node's size is the sum over its entries of the product of its children's sizes
(`card_uPlain`, `card_uStart`, `card_uSet`, `card_joinU`, `card_joinB`, `card_joinSet`,
`card_keyedRoot`): a path lies in exactly one entry at every node it passes. Keyed by `Opp` on
both sides, with the all-thin remainder's value, the roots over every value are the x4-joined
value's (`keyedRootAt_eq`), so read as hexagons they are exactly the hexagons, each once
(`keyedRoots_bijOn`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

variable {V : Type*} [LinearOrder V] [Fintype V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

open Classical in
/-- `P(x4)`: the kept backward starts `x5` of `v` joined from `x4`, outside the rest route: `x5`
not a rest start, or `(x4, x5)` fat at `x4`. -/
noncomputable def pSet (A : Finset (V × V)) (v x4 : V) (keep : V → Prop) : Finset V :=
  Finset.univ.filter (fun x5 => (x4, x5) ∈ A ∧ ((x5, v) ∈ A ∧ keep x5) ∧
    ¬ (G.RestStart A v keep x5 ∧ ¬ G.FatOut (x4, x5)))

open Classical in
/-- `U(z)`'s plain entries: `x4` times `P(x4)` over the values joined from `z`, as `(x5, x4)`. -/
noncomputable def uPlain (A : Finset (V × V)) (v z : V) (keep : V → Prop) : Finset (V × V) :=
  (Finset.univ.filter (fun x4 => (z, x4) ∈ A)).biUnion
    (fun x4 => (G.pSet A v x4 keep).image (fun x5 => (x5, x4)))

open Classical in
/-- `U(z)`'s R entries: `x5` times `R(z, x5)` over the rest starts whose pair with `z` is keyed
start-wise, as `(x5, x4)`. -/
noncomputable def uStart (A : Finset (V × V)) (v z : V) (keep : V → Prop) (opp : V → V → Prop) :
    Finset (V × V) :=
  (Finset.univ.filter (fun x5 => G.RestStart A v keep x5 ∧ ¬ opp z x5)).biUnion
    (fun x5 => (G.rIn A z x5).image (fun x4 => (x5, x4)))

/-- `U(z)`: its plain entries and its R entries. -/
noncomputable def uSet (A : Finset (V × V)) (v z : V) (keep : V → Prop) (opp : V → V → Prop) :
    Finset (V × V) :=
  G.uPlain A v z keep ∪ G.uStart A v z keep opp

open Classical in
/-- `B(y2, x5)`: the pairs `(z, x4)` with `z` joined from `y2`, the pair `(z, x5)` keyed
opposite-wise, and `x4` in `R(z, x5)`. -/
noncomputable def bSet (A : Finset (V × V)) (y2 x5 : V) (opp : V → V → Prop) :
    Finset (V × V) :=
  Finset.univ.filter (fun q => (y2, q.1) ∈ A ∧ opp q.1 x5 ∧ q.2 ∈ G.rIn A q.1 x5)

open Classical in
/-- The keyed join's meeting entries: `z` times `U(z)` over the meeting values joined from
`y2`, as `(x5, x4, z)`. -/
noncomputable def joinU (A : Finset (V × V)) (v y2 : V) (keep : V → Prop) (opp : V → V → Prop) :
    Finset (V × V × V) :=
  (Finset.univ.filter (fun z => (y2, z) ∈ A)).biUnion
    (fun z => (G.uSet A v z keep opp).image (fun q => (q.1, q.2, z)))

open Classical in
/-- The keyed join's rest entries: `x5` times `B(y2, x5)` over the rest starts, as
`(x5, x4, z)`. -/
noncomputable def joinB (A : Finset (V × V)) (v y2 : V) (keep : V → Prop) (opp : V → V → Prop) :
    Finset (V × V × V) :=
  (Finset.univ.filter (fun x5 => G.RestStart A v keep x5)).biUnion
    (fun x5 => (G.bSet A y2 x5 opp).image (fun q => (x5, q.2, q.1)))

/-- The keyed join at `y2` (`G(y2)` of Theorems N, Q and V): its meeting and rest entries. -/
noncomputable def joinSet (A : Finset (V × V)) (v y2 : V) (keep : V → Prop)
    (opp : V → V → Prop) : Finset (V × V × V) :=
  G.joinU A v y2 keep opp ∪ G.joinB A v y2 keep opp

/-- The keyed value's root at `v`: per two-step value `y2`, its first steps times its keyed
join, as five values, last first. -/
noncomputable def keyedRoot (A : Finset (V × V)) (v : V) (keep : V → Prop)
    (opp : V → V → Prop) : Finset (V × V × V × V × V) :=
  Finset.univ.biUnion (fun y2 => ((G.gSet A v y2) ×ˢ (G.joinSet A v y2 keep opp)).image
    (fun r => (r.2.1, r.2.2.1, r.2.2.2, y2, r.1)))

lemma mem_pSet {A : Finset (V × V)} {v x4 x5 : V} {keep : V → Prop} :
    x5 ∈ G.pSet A v x4 keep ↔ (x4, x5) ∈ A ∧ ((x5, v) ∈ A ∧ keep x5) ∧
      ¬ (G.RestStart A v keep x5 ∧ ¬ G.FatOut (x4, x5)) := by
  classical
  unfold pSet
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma mem_uPlain {A : Finset (V × V)} {v z : V} {keep : V → Prop} {q : V × V} :
    q ∈ G.uPlain A v z keep ↔ (z, q.2) ∈ A ∧ q.1 ∈ G.pSet A v q.2 keep := by
  classical
  unfold uPlain
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨x4, hx4, hq⟩
    obtain ⟨x5, hx5, rfl⟩ := Finset.mem_image.mp hq
    exact ⟨(Finset.mem_filter.mp hx4).2, hx5⟩
  · rintro ⟨h1, h2⟩
    exact ⟨q.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
      Finset.mem_image.mpr ⟨q.1, h2, rfl⟩⟩

lemma mem_uStart {A : Finset (V × V)} {v z : V} {keep : V → Prop} {opp : V → V → Prop}
    {q : V × V} :
    q ∈ G.uStart A v z keep opp ↔ (G.RestStart A v keep q.1 ∧ ¬ opp z q.1) ∧
      q.2 ∈ G.rIn A z q.1 := by
  classical
  unfold uStart
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨x5, hx5, hq⟩
    obtain ⟨x4, hx4, rfl⟩ := Finset.mem_image.mp hq
    exact ⟨(Finset.mem_filter.mp hx5).2, hx4⟩
  · rintro ⟨h1, h2⟩
    exact ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
      Finset.mem_image.mpr ⟨q.2, h2, rfl⟩⟩

lemma mem_bSet {A : Finset (V × V)} {y2 x5 : V} {opp : V → V → Prop} {q : V × V} :
    q ∈ G.bSet A y2 x5 opp ↔ (y2, q.1) ∈ A ∧ opp q.1 x5 ∧ q.2 ∈ G.rIn A q.1 x5 := by
  classical
  unfold bSet
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma mem_joinU {A : Finset (V × V)} {v y2 : V} {keep : V → Prop} {opp : V → V → Prop}
    {q : V × V × V} :
    q ∈ G.joinU A v y2 keep opp ↔
      (y2, q.2.2) ∈ A ∧ (q.1, q.2.1) ∈ G.uSet A v q.2.2 keep opp := by
  classical
  unfold joinU
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨z, hz, hq⟩
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
    exact ⟨(Finset.mem_filter.mp hz).2, hr⟩
  · rintro ⟨h1, h2⟩
    exact ⟨q.2.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
      Finset.mem_image.mpr ⟨(q.1, q.2.1), h2, rfl⟩⟩

lemma mem_joinB {A : Finset (V × V)} {v y2 : V} {keep : V → Prop} {opp : V → V → Prop}
    {q : V × V × V} :
    q ∈ G.joinB A v y2 keep opp ↔
      G.RestStart A v keep q.1 ∧ (q.2.2, q.2.1) ∈ G.bSet A y2 q.1 opp := by
  classical
  unfold joinB
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨x5, hx5, hq⟩
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
    exact ⟨(Finset.mem_filter.mp hx5).2, hr⟩
  · rintro ⟨h1, h2⟩
    exact ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
      Finset.mem_image.mpr ⟨(q.2.2, q.2.1), h2, rfl⟩⟩

lemma mem_keyedRoot {A : Finset (V × V)} {v : V} {keep : V → Prop} {opp : V → V → Prop}
    {p : V × V × V × V × V} :
    p ∈ G.keyedRoot A v keep opp ↔ p.2.2.2.2 ∈ G.gSet A v p.2.2.2.1 ∧
      (p.1, p.2.1, p.2.2.1) ∈ G.joinSet A v p.2.2.2.1 keep opp := by
  unfold keyedRoot
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨y2, -, hp⟩
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mp hr
  · rintro ⟨h1, h2⟩
    exact ⟨p.2.2.2.1, Finset.mem_univ _, Finset.mem_image.mpr
      ⟨(p.2.2.2.2, (p.1, p.2.1, p.2.2.1)), Finset.mem_product.mpr ⟨h1, h2⟩, rfl⟩⟩

/-- The keyed value's root stands for exactly the product's paths at `v`, over any tuples `A`,
any filter `keep` on the backward starts and any keying `opp` of the rest pairs: a path takes
the plain route through `P(x4)` unless its backward start is a rest start joined thin at `x4`,
and then the start-wise route through `R(z, x5)` in `U(z)` or the opposite-wise one through
`B(y2, x5)`, as its pair is keyed. -/
theorem keyedRoot_eq (A : Finset (V × V)) (v : V) (keep : V → Prop) (opp : V → V → Prop) :
    G.keyedRoot A v keep opp = G.pathsFat A v keep := by
  ext p
  simp only [G.mem_keyedRoot, joinSet, uSet, Finset.mem_union, G.mem_joinU, G.mem_joinB,
    G.mem_uPlain, G.mem_uStart, G.mem_bSet, G.mem_pSet, G.mem_pathsFat, G.mem_gSet, G.mem_rIn,
    RestStart]
  tauto

/-- `U(z)`'s plain entries differ in `x4`: their number is the sum of the `P(x4)`. -/
theorem card_uPlain (A : Finset (V × V)) (v z : V) (keep : V → Prop) :
    (G.uPlain A v z keep).card =
      ∑ x4, (if (z, x4) ∈ A then (G.pSet A v x4 keep).card else 0) := by
  unfold uPlain
  rw [Finset.card_biUnion, Finset.sum_filter]
  · apply Finset.sum_congr rfl
    intro x4 _
    rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  · exact pairwiseDisjoint_of_key _ _ Prod.snd (fun x4 q hq => by
      obtain ⟨x5, -, rfl⟩ := Finset.mem_image.mp hq
      rfl)

open Classical in
/-- `U(z)`'s R entries differ in `x5`: their number is the sum of the `R(z, x5)`. -/
theorem card_uStart (A : Finset (V × V)) (v z : V) (keep : V → Prop) (opp : V → V → Prop) :
    (G.uStart A v z keep opp).card =
      ∑ x5, (if G.RestStart A v keep x5 ∧ ¬ opp z x5 then (G.rIn A z x5).card else 0) := by
  unfold uStart
  rw [Finset.card_biUnion, Finset.sum_filter]
  · apply Finset.sum_congr rfl
    intro x5 _
    rw [Finset.card_image_of_injective _ (mk_injective x5)]
  · exact pairwiseDisjoint_of_key _ _ Prod.fst (fun x5 q hq => by
      obtain ⟨x4, -, rfl⟩ := Finset.mem_image.mp hq
      rfl)

/-- A plain entry and an R entry of `U(z)` never hold the same pair: the plain route excludes a
rest start joined thin at `x4`, which the R route requires. -/
theorem disjoint_uPlain_uStart (A : Finset (V × V)) (v z : V) (keep : V → Prop)
    (opp : V → V → Prop) : Disjoint (G.uPlain A v z keep) (G.uStart A v z keep opp) := by
  rw [Finset.disjoint_left]
  intro q h1 h2
  obtain ⟨-, hp⟩ := G.mem_uPlain.mp h1
  obtain ⟨⟨hR, -⟩, hr⟩ := G.mem_uStart.mp h2
  obtain ⟨-, -, hnot⟩ := G.mem_pSet.mp hp
  exact hnot ⟨hR, (G.mem_rIn.mp hr).2.2⟩

/-- `U(z)` is a disjoint union of its plain entries and its R entries. -/
theorem card_uSet (A : Finset (V × V)) (v z : V) (keep : V → Prop) (opp : V → V → Prop) :
    (G.uSet A v z keep opp).card = (G.uPlain A v z keep).card + (G.uStart A v z keep opp).card :=
  Finset.card_union_of_disjoint (G.disjoint_uPlain_uStart A v z keep opp)

/-- The keyed join's meeting entries differ in `z`: their number is the sum of the `U(z)`. -/
theorem card_joinU (A : Finset (V × V)) (v y2 : V) (keep : V → Prop) (opp : V → V → Prop) :
    (G.joinU A v y2 keep opp).card =
      ∑ z, (if (y2, z) ∈ A then (G.uSet A v z keep opp).card else 0) := by
  unfold joinU
  rw [Finset.card_biUnion, Finset.sum_filter]
  · apply Finset.sum_congr rfl
    intro z _
    rw [Finset.card_image_of_injective _ (fun _ _ h =>
      congrArg (fun r : V × V × V => (r.1, r.2.1)) h)]
  · exact pairwiseDisjoint_of_key _ _ (fun r => r.2.2) (fun z q hq => by
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hq
      rfl)

open Classical in
/-- The keyed join's rest entries differ in `x5`: their number is the sum of the `B(y2, x5)`. -/
theorem card_joinB (A : Finset (V × V)) (v y2 : V) (keep : V → Prop) (opp : V → V → Prop) :
    (G.joinB A v y2 keep opp).card =
      ∑ x5, (if G.RestStart A v keep x5 then (G.bSet A y2 x5 opp).card else 0) := by
  unfold joinB
  rw [Finset.card_biUnion, Finset.sum_filter]
  · apply Finset.sum_congr rfl
    intro x5 _
    rw [Finset.card_image_of_injective _ (fun _ _ h =>
      congrArg (fun r : V × V × V => (r.2.2, r.2.1)) h)]
  · exact pairwiseDisjoint_of_key _ _ Prod.fst (fun x5 q hq => by
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hq
      rfl)

/-- A meeting entry and a rest entry of the keyed join never hold the same path: the rest entry
requires a rest start joined thin at `x4` and its pair keyed opposite-wise, which neither route
through `U(z)` allows. -/
theorem disjoint_joinU_joinB (A : Finset (V × V)) (v y2 : V) (keep : V → Prop)
    (opp : V → V → Prop) : Disjoint (G.joinU A v y2 keep opp) (G.joinB A v y2 keep opp) := by
  rw [Finset.disjoint_left]
  intro q h1 h2
  obtain ⟨-, hu⟩ := G.mem_joinU.mp h1
  obtain ⟨hR, hb⟩ := G.mem_joinB.mp h2
  obtain ⟨-, hopp, hr⟩ := G.mem_bSet.mp hb
  rcases Finset.mem_union.mp hu with hu | hu
  · obtain ⟨-, hp⟩ := G.mem_uPlain.mp hu
    obtain ⟨-, -, hnot⟩ := G.mem_pSet.mp hp
    exact hnot ⟨hR, (G.mem_rIn.mp hr).2.2⟩
  · obtain ⟨⟨-, hno⟩, -⟩ := G.mem_uStart.mp hu
    exact hno hopp

/-- The keyed join is a disjoint union of its meeting entries and its rest entries. -/
theorem card_joinSet (A : Finset (V × V)) (v y2 : V) (keep : V → Prop) (opp : V → V → Prop) :
    (G.joinSet A v y2 keep opp).card =
      (G.joinU A v y2 keep opp).card + (G.joinB A v y2 keep opp).card :=
  Finset.card_union_of_disjoint (G.disjoint_joinU_joinB A v y2 keep opp)

/-- The keyed value's root is a disjoint union over the two-step values: its size is the sum of
their first steps times their keyed joins. -/
theorem card_keyedRoot (A : Finset (V × V)) (v : V) (keep : V → Prop) (opp : V → V → Prop) :
    (G.keyedRoot A v keep opp).card =
      ∑ y2, (G.gSet A v y2).card * (G.joinSet A v y2 keep opp).card := by
  unfold keyedRoot
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro y2 _
    rw [Finset.card_image_of_injective _ (fun r r' h =>
        congrArg (fun p => (p.2.2.2.2, p.1, p.2.1, p.2.2.1)) h),
      Finset.card_product]
  · exact pairwiseDisjoint_of_key _ _ (fun p => p.2.2.2.1) (fun y2 c hc => by
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hc
      rfl)

/-- At each turn `B(y2, x5)`, keyed by `Opp`, stands for exactly the live paths its
death-ordered lists hold (`bPaths_eq`). -/
theorem bSet_liveAt (pos : V → ℕ) (t : ℕ) (y2 x5 : V) :
    G.bSet (G.liveAt pos t) y2 x5 G.Opp = G.bPaths pos t y2 x5 := by
  ext q
  rw [G.mem_bSet, G.mem_bPaths]

/-- The death-ordered lists of `B(y2, x5)` hold each live path once: the F-pre and F-post
entries differ in when `z` is processed, their `R_F` hold the `x4` that the S cells leave out,
and each F entry carries its `z`. -/
theorem card_bPaths (pos : V → ℕ) (t : ℕ) (y2 x5 : V) :
    (G.bPaths pos t y2 x5).card =
      ∑ z ∈ G.fPre pos t y2 x5 ∪ G.fPost pos t y2 x5, (G.rF pos t z x5).card +
        (G.sCells pos t y2 x5).card := by
  rw [G.bPaths_eq, Finset.card_union_of_disjoint, Finset.card_biUnion]
  · congr 1
    apply Finset.sum_congr rfl
    intro z _
    rw [Finset.card_image_of_injective _ (mk_injective z)]
  · exact pairwiseDisjoint_of_key _ _ Prod.fst (fun z q hq => by
      obtain ⟨x4, -, rfl⟩ := Finset.mem_image.mp hq
      rfl)
  · rw [Finset.disjoint_left]
    intro q h1 h2
    obtain ⟨z, -, hq⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨x4, hx4, rfl⟩ := Finset.mem_image.mp hq
    exact (G.mem_rF.mp hx4).2 (G.mem_sCells.mp h2).2.2.2

/-- F-pre and F-post never share an entry: one holds the `z` not yet processed, the other those
processed. -/
theorem disjoint_fPre_fPost (pos : V → ℕ) (t : ℕ) (y2 x5 : V) :
    Disjoint (G.fPre pos t y2 x5) (G.fPost pos t y2 x5) := by
  rw [Finset.disjoint_left]
  intro z h1 h2
  exact absurd (G.mem_fPre.mp h1).2.2.1 (not_le.mpr (G.mem_fPost.mp h2).2.2.1)

/-- The keyed value's root at `v` under a tag, keyed by `Opp`: the fat-forward product's root
over the tuples live at `v`'s turn (tag 0), the thin-forward product's root on the relations
read backward with the backward starts thin at `v` (tag 1), and the all-thin remainder's root in
its own order `ord` (tag 2). -/
noncomputable def keyedRootAt (pos ord : V → ℕ) (vk : V × Fin 3) : Finset (V × V × V × V × V) :=
  if vk.2 = 0 then G.keyedRoot (G.liveAt pos (pos vk.1)) vk.1 (fun _ => True) G.Opp
  else if vk.2 = 1 then G.reverse.keyedRoot (G.reverse.liveAt pos (pos vk.1)) vk.1
    (fun x5 => ¬ G.reverse.FatIn (x5, vk.1)) G.reverse.Opp
  else remRoot G.thinTuples ord vk.1

/-- The per-pair keyed value's roots at every value and tag, as one disjoint union. -/
noncomputable def keyedRoots (pos ord : V → ℕ) : Finset (Σ _ : V × Fin 3, V × V × V × V × V) :=
  Finset.univ.sigma (G.keyedRootAt pos ord)

/-- The per-pair keyed value's roots stand for the same paths as the x4-joined value's. -/
theorem keyedRootAt_eq (pos ord : V → ℕ) : G.keyedRootAt pos ord = G.rootAt pos ord := by
  funext vk
  unfold keyedRootAt rootAt
  rw [G.keyedRoot_eq, G.reverse.keyedRoot_eq, G.rootSet_eq, G.reverse.rootSet_eq]

/-- Theorem V's value stands for exactly the hexagons, each once: read as hexagons through
`ofTail`, the entries of its roots at every value and tag, the two products' keyed per pair and
the all-thin remainder's, are the hexagons, and no two entries are the same hexagon. -/
theorem keyedRoots_bijOn (pos : V → ℕ) (hpos : Function.Injective pos) (dom : V → ZMod 6)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (ord : V → ℕ) (hord : Function.Injective ord) :
    Set.BijOn (decode dom) (G.keyedRoots pos ord : Set (Σ _ : V × Fin 3, V × V × V × V × V))
      (G.hexagons dom : Set (ZMod 6 → V)) := by
  have h : G.keyedRoots pos ord = G.roots pos ord := by
    unfold keyedRoots roots
    rw [G.keyedRootAt_eq]
  rw [h]
  exact G.roots_bijOn pos hpos dom hdom ord hord

end ChainGraph

end BaseMonoidLattice
