/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.ValueSets

/-!
# Corollary W1: the x4-joined value costs at most three times Theorem W's work

`docs/MULTI_BASE_LATTICE.md`, appendix, Corollary W1 (`x4_value` of
`tools/multi_base/multi_base_hexagon_w2count.py`). At each value `v` the x4-joined value's nodes
hold these entries (`x4Entries`), each one a step of Theorem W's counter:
- `G(y2)` its first steps, at most the forward 2-paths from `v` (`sum_gSet_le`);
- `F(z)` the two-step values with a `G` node, at most the forward meeting edges
  (`sum_fEntries_le`);
- `X(x4)` read in full by a 2-path outside the rest class: such an `x4` lies behind a fat
  backward start, or is joined fat at its own end to a thin backward start, or is joined thin
  to a start thin at both ends (`full_read_cases`), so its reads are the counter's full reads
  (`sum_xFull_le`); read by a rest 2-path, at most `w` in-tuples thin at `x4`
  (`card_xEntries_thin_le`, `sum_xThin_le`);
- the root, a product per backward 2-path with reads (`card_twoPaths_le`) and one per S read
  (`card_rootSEntries_le`).
So one product's entries, with two per cell of the S lists, are at most its work
(`sum_x4Entries_le`), and the whole value's, with the all-thin remainder's paths, at most the
counter's (`x4ValueEntries_le_countW2`). Every node holds an entry (`x4Nodes_le`), so priced as
the checker prices a node, one plus two per entry, the value costs at most three times
Theorem W's work (`x4ValueSize_le`), at most `18 N + 66 w N + 168 w^2 N` (`corollaryW1`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

variable {V : Type*} [LinearOrder V] [Fintype V]

/-- Summed over the tuples of `A` out of `v`, a function of their second value is its sum over
the values `A` reaches from `v`. -/
lemma sum_out_eq (A : Finset (V × V)) (v : V) (f : V → ℕ) :
    ∑ e ∈ A.filter (fun e => e.1 = v), f e.2 = ∑ y, (if (v, y) ∈ A then f y else 0) := by
  have himg : (A.filter (fun e => e.1 = v)).image Prod.snd =
      Finset.univ.filter (fun y => (v, y) ∈ A) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e, ⟨he, h1⟩, rfl⟩
      have h : (v, e.2) = e := Prod.ext h1.symm rfl
      rw [h]
      exact he
    · intro h
      exact ⟨(v, y), ⟨h, rfl⟩, rfl⟩
  rw [← Finset.sum_filter, ← himg, Finset.sum_image]
  intro a ha b hb hab
  exact Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) hab

/-- Summed over the tuples of `A` into `v`, a function of their first value is its sum over the
values `A` joins to `v`. -/
lemma sum_in_eq (A : Finset (V × V)) (v : V) (f : V → ℕ) :
    ∑ e ∈ A.filter (fun e => e.2 = v), f e.1 = ∑ x, (if (x, v) ∈ A then f x else 0) := by
  have himg : (A.filter (fun e => e.2 = v)).image Prod.fst =
      Finset.univ.filter (fun x => (x, v) ∈ A) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨e, ⟨he, h1⟩, rfl⟩
      have h : (e.1, v) = e := Prod.ext rfl h1.symm
      rw [h]
      exact he
    · intro h
      exact ⟨(x, v), ⟨h, rfl⟩, rfl⟩
  rw [← Finset.sum_filter, ← himg, Finset.sum_image]
  intro a ha b hb hab
  exact Prod.ext hab ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)

lemma card_out_eq (A : Finset (V × V)) (y : V) :
    (A.filter (fun e => e.1 = y)).card = (Finset.univ.filter (fun z => (y, z) ∈ A)).card := by
  rw [Finset.card_eq_sum_ones, Finset.card_filter]
  exact sum_out_eq A y (fun _ => 1)

lemma card_in_eq (A : Finset (V × V)) (x : V) :
    (A.filter (fun e => e.2 = x)).card = (Finset.univ.filter (fun z => (z, x) ∈ A)).card := by
  rw [Finset.card_eq_sum_ones, Finset.card_filter]
  exact sum_in_eq A x (fun _ => 1)

omit [LinearOrder V] [Fintype V] in
/-- The members of `s` with a nonempty set number at most the sets' total size. -/
lemma card_filter_nonempty_le {β : Type*} (s : Finset V) (t : V → Finset β) :
    (s.filter (fun a => (t a).Nonempty)).card ≤ ∑ a ∈ s, (t a).card := by
  rw [Finset.card_filter]
  apply Finset.sum_le_sum
  intro a _
  split_ifs with h
  · exact Finset.card_pos.mpr h
  · exact Nat.zero_le _

omit [LinearOrder V] [Fintype V] in
lemma sum_union_le_add [DecidableEq V] (s t : Finset V) (f : V → ℕ) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  rw [← Finset.sum_union_inter]
  exact Nat.le_add_right _ _

variable {w : ℕ} (G : ChainGraph V (ZMod 6) w)

open Classical in
/-- `F(z)`'s entries at `v` over `A`: the two-step values joined to `z` whose `G` node has an
entry. -/
noncomputable def fEntries (A : Finset (V × V)) (v z : V) : Finset V :=
  Finset.univ.filter (fun y2 => (y2, z) ∈ A ∧ (G.gSet A v y2).Nonempty)

open Classical in
/-- `X(x4)`'s entries at `v` over `A`, reading only in-tuples thin at `x4` when `R`: the values
`z` read whose `F` node has an entry. -/
noncomputable def xEntries (A : Finset (V × V)) (v x4 : V) (R : Prop) : Finset V :=
  Finset.univ.filter (fun z => ((z, x4) ∈ A ∧ (R → ¬ G.FatIn (z, x4))) ∧
    (G.fEntries A v z).Nonempty)

/-- The backward 2-path `(x5, x4)` of `v` is in the rest class: `x5` a rest start, `(x4, x5)`
thin at `x4`. -/
def RestPath (A : Finset (V × V)) (v : V) (keep : V → Prop) (x5 x4 : V) : Prop :=
  G.RestStart A v keep x5 ∧ ¬ G.FatOut (x4, x5)

open Classical in
/-- The values `x4` a backward 2-path outside the rest class reads in full. -/
noncomputable def xFull (A : Finset (V × V)) (v : V) (keep : V → Prop) : Finset V :=
  Finset.univ.filter (fun x4 => ∃ x5, (x5, x4) ∈ twoPaths A v keep ∧ ¬ G.RestPath A v keep x5 x4)

open Classical in
/-- The values `x4` a rest 2-path reads thin. -/
noncomputable def xThin (A : Finset (V × V)) (v : V) (keep : V → Prop) : Finset V :=
  Finset.univ.filter (fun x4 => ∃ x5, (x5, x4) ∈ twoPaths A v keep ∧ G.RestPath A v keep x5 x4)

open Classical in
/-- The root's 2-path entries: the backward 2-paths whose `X` node has an entry. -/
noncomputable def rootPathEntries (A : Finset (V × V)) (v : V) (keep : V → Prop) :
    Finset (V × V) :=
  (twoPaths A v keep).filter (fun p => (G.xEntries A v p.2 (G.RestPath A v keep p.1 p.2)).Nonempty)

open Classical in
/-- The root's S reads: a rest start `x5` and a two-step value `y2` with a `G` node and a live S
path, as `(x5, y2)`. -/
noncomputable def rootSEntries (A : Finset (V × V)) (v : V) (keep : V → Prop) :
    Finset (V × V) :=
  Finset.univ.filter (fun q => G.RestStart A v keep q.1 ∧ (G.gSet A v q.2).Nonempty ∧
    (G.sSet A q.2 q.1).Nonempty)

/-- The x4-joined value's entries at `v` over `A`: its `G` nodes' first steps, its `F` nodes'
two-step values, its `X` nodes' reads, one node per value read in full and one per value read
thin, and its root's products. -/
noncomputable def x4Entries (A : Finset (V × V)) (v : V) (keep : V → Prop) : ℕ :=
  (∑ y2, (G.gSet A v y2).card) + (∑ z, (G.fEntries A v z).card)
  + (∑ x4 ∈ G.xFull A v keep, (G.xEntries A v x4 False).card)
  + (∑ x4 ∈ G.xThin A v keep, (G.xEntries A v x4 True).card)
  + (G.rootPathEntries A v keep).card + (G.rootSEntries A v keep).card

/-- The x4-joined value's nodes at `v` over `A`: those with an entry. -/
noncomputable def x4Nodes (A : Finset (V × V)) (v : V) (keep : V → Prop) : ℕ :=
  (Finset.univ.filter (fun y2 => (G.gSet A v y2).Nonempty)).card
  + (Finset.univ.filter (fun z => (G.fEntries A v z).Nonempty)).card
  + ((G.xFull A v keep).filter (fun x4 => (G.xEntries A v x4 False).Nonempty)).card
  + ((G.xThin A v keep).filter (fun x4 => (G.xEntries A v x4 True).Nonempty)).card
  + (if (G.rootPathEntries A v keep).Nonempty ∨ (G.rootSEntries A v keep).Nonempty then 1
    else 0)

lemma mem_fEntries {A : Finset (V × V)} {v z y2 : V} :
    y2 ∈ G.fEntries A v z ↔ (y2, z) ∈ A ∧ (G.gSet A v y2).Nonempty := by
  classical
  unfold fEntries
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma mem_xEntries {A : Finset (V × V)} {v x4 z : V} {R : Prop} :
    z ∈ G.xEntries A v x4 R ↔
      ((z, x4) ∈ A ∧ (R → ¬ G.FatIn (z, x4))) ∧ (G.fEntries A v z).Nonempty := by
  classical
  unfold xEntries
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma mem_xFull {A : Finset (V × V)} {v x4 : V} {keep : V → Prop} :
    x4 ∈ G.xFull A v keep ↔
      ∃ x5, (x5, x4) ∈ twoPaths A v keep ∧ ¬ G.RestPath A v keep x5 x4 := by
  classical
  unfold xFull
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma mem_xThin {A : Finset (V × V)} {v x4 : V} {keep : V → Prop} :
    x4 ∈ G.xThin A v keep ↔ ∃ x5, (x5, x4) ∈ twoPaths A v keep ∧ G.RestPath A v keep x5 x4 := by
  classical
  unfold xThin
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma mem_rootSEntries {A : Finset (V × V)} {v : V} {keep : V → Prop} {q : V × V} :
    q ∈ G.rootSEntries A v keep ↔ G.RestStart A v keep q.1 ∧ (G.gSet A v q.2).Nonempty ∧
      (G.sSet A q.2 q.1).Nonempty := by
  classical
  unfold rootSEntries
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- `G(y2)`'s first steps, over the two-step values, are at most the forward 2-paths from `v`. -/
theorem sum_gSet_le (A : Finset (V × V)) (v : V) :
    ∑ y2, (G.gSet A v y2).card ≤
      ∑ e ∈ A.filter (fun e => e.1 = v), (A.filter (fun e' => e'.1 = e.2)).card := by
  have h1 : ∀ y2, (G.gSet A v y2).card ≤
      ∑ y1, (if (v, y1) ∈ A ∧ (y1, y2) ∈ A then 1 else 0) := by
    intro y2
    rw [← Finset.card_filter]
    apply Finset.card_le_card
    intro y1 hy1
    obtain ⟨⟨h1, -⟩, h2⟩ := G.mem_gSet.mp hy1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
  have h3 : ∀ y1, ∑ y2, (if (v, y1) ∈ A ∧ (y1, y2) ∈ A then 1 else 0)
      = if (v, y1) ∈ A then (A.filter (fun e' => e'.1 = y1)).card else 0 := by
    intro y1
    by_cases h : (v, y1) ∈ A
    · simp only [h, true_and, ↓reduceIte]
      rw [card_out_eq, Finset.card_filter]
    · simp only [h, false_and, ↓reduceIte, Finset.sum_const_zero]
  calc ∑ y2, (G.gSet A v y2).card
      ≤ ∑ y2, ∑ y1, (if (v, y1) ∈ A ∧ (y1, y2) ∈ A then 1 else 0) :=
        Finset.sum_le_sum (fun y2 _ => h1 y2)
    _ = ∑ y1, ∑ y2, (if (v, y1) ∈ A ∧ (y1, y2) ∈ A then 1 else 0) := Finset.sum_comm
    _ = ∑ y1, (if (v, y1) ∈ A then (A.filter (fun e' => e'.1 = y1)).card else 0) :=
        Finset.sum_congr rfl (fun y1 _ => h3 y1)
    _ = ∑ e ∈ A.filter (fun e => e.1 = v), (A.filter (fun e' => e'.1 = e.2)).card :=
        (sum_out_eq A v (fun y1 => (A.filter (fun e' => e'.1 = y1)).card)).symm

/-- `F(z)`'s two-step values, over the meeting values, are at most the forward meeting edges out
of `v`'s fat forward two-step values. -/
theorem sum_fEntries_le (pos : V → ℕ) (v : V) :
    ∑ z, (G.fEntries (G.live pos v) v z).card ≤
      ∑ y2 ∈ G.FF2 pos v, ((G.live pos v).filter (fun e => e.1 = y2)).card := by
  have hFF : ∀ y2, (G.gSet (G.live pos v) v y2).Nonempty → y2 ∈ G.FF2 pos v := by
    rintro y2 ⟨y1, hy1⟩
    obtain ⟨⟨h1, hf⟩, h2⟩ := G.mem_gSet.mp hy1
    exact G.mem_FF2.mpr ⟨y1, h1, hf, h2⟩
  have h1 : ∀ z, (G.fEntries (G.live pos v) v z).card ≤
      ∑ y2, (if y2 ∈ G.FF2 pos v ∧ (y2, z) ∈ G.live pos v then 1 else 0) := by
    intro z
    rw [← Finset.card_filter]
    apply Finset.card_le_card
    intro y2 hy2
    obtain ⟨h1, h2⟩ := G.mem_fEntries.mp hy2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFF y2 h2, h1⟩
  have h3 : ∀ y2, ∑ z, (if y2 ∈ G.FF2 pos v ∧ (y2, z) ∈ G.live pos v then 1 else 0)
      = if y2 ∈ G.FF2 pos v then ((G.live pos v).filter (fun e => e.1 = y2)).card else 0 := by
    intro y2
    by_cases h : y2 ∈ G.FF2 pos v
    · simp only [h, true_and, ↓reduceIte]
      rw [card_out_eq, Finset.card_filter]
    · simp only [h, false_and, ↓reduceIte, Finset.sum_const_zero]
  calc ∑ z, (G.fEntries (G.live pos v) v z).card
      ≤ ∑ z, ∑ y2, (if y2 ∈ G.FF2 pos v ∧ (y2, z) ∈ G.live pos v then 1 else 0) :=
        Finset.sum_le_sum (fun z _ => h1 z)
    _ = ∑ y2, ∑ z, (if y2 ∈ G.FF2 pos v ∧ (y2, z) ∈ G.live pos v then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ y2, (if y2 ∈ G.FF2 pos v then ((G.live pos v).filter (fun e => e.1 = y2)).card
        else 0) := Finset.sum_congr rfl (fun y2 _ => h3 y2)
    _ = ∑ y2 ∈ G.FF2 pos v, ((G.live pos v).filter (fun e => e.1 = y2)).card := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- A value read in full by a backward 2-path outside the rest class lies behind a fat backward
start, is joined fat at its own end to a thin backward start, or is joined thin at its own end to
a start thin at both ends: the counter's three classes of full reads. -/
theorem full_read_cases {pos : V → ℕ} {v x4 : V} {keep : V → Prop}
    (h : x4 ∈ G.xFull (G.live pos v) v keep) :
    x4 ∈ G.BF2 pos v ∨ x4 ∈ G.endReads pos v ∨ x4 ∈ G.thinReads v := by
  classical
  obtain ⟨x5, hp, hnot⟩ := G.mem_xFull.mp h
  obtain ⟨h45, h5v, hk⟩ := mem_twoPaths.mp hp
  by_cases hfi : G.FatIn (x5, v)
  · exact Or.inl (G.mem_BF2.mpr ⟨x5, h5v, hfi, h45⟩)
  · by_cases hfo : G.FatOut (x4, x5)
    · refine Or.inr (Or.inl ?_)
      unfold endReads
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (x5, v),
        G.mem_thinIn.mpr ⟨h5v, rfl, hfi⟩, h45, hfo⟩
    · refine Or.inr (Or.inr ?_)
      have hno : ¬ G.FatOut (x5, v) := by
        intro hf
        apply hnot
        unfold RestPath RestStart
        exact ⟨⟨⟨h5v, hk⟩, hfi, hf⟩, hfo⟩
      unfold thinReads
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x5, G.live_subset pos v h45, hfo,
        G.live_subset pos v h5v, hno⟩

/-- The `X` nodes read in full hold at most the counter's full reads. -/
theorem sum_xFull_le (pos : V → ℕ) (v : V) (keep : V → Prop) :
    ∑ x4 ∈ G.xFull (G.live pos v) v keep, (G.xEntries (G.live pos v) v x4 False).card ≤
      (∑ x4 ∈ G.BF2 pos v, ((G.live pos v).filter (fun e => e.2 = x4)).card)
      + (∑ x4 ∈ G.endReads pos v, ((G.live pos v).filter (fun e => e.2 = x4)).card)
      + (∑ x4 ∈ G.thinReads v, ((G.live pos v).filter (fun e => e.2 = x4)).card) := by
  have hx : ∀ x4, (G.xEntries (G.live pos v) v x4 False).card ≤
      ((G.live pos v).filter (fun e => e.2 = x4)).card := by
    intro x4
    rw [card_in_eq]
    apply Finset.card_le_card
    intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.mem_xEntries.mp hz).1.1⟩
  calc ∑ x4 ∈ G.xFull (G.live pos v) v keep, (G.xEntries (G.live pos v) v x4 False).card
      ≤ ∑ x4 ∈ G.xFull (G.live pos v) v keep, ((G.live pos v).filter (fun e => e.2 = x4)).card :=
        Finset.sum_le_sum (fun x4 _ => hx x4)
    _ ≤ ∑ x4 ∈ G.BF2 pos v ∪ G.endReads pos v ∪ G.thinReads v,
          ((G.live pos v).filter (fun e => e.2 = x4)).card := by
        apply Finset.sum_le_sum_of_subset
        intro x4 hx4
        rcases G.full_read_cases hx4 with h | h | h
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl h)))
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr h)))
        · exact Finset.mem_union.mpr (Or.inr h)
    _ ≤ (∑ x4 ∈ G.BF2 pos v ∪ G.endReads pos v,
            ((G.live pos v).filter (fun e => e.2 = x4)).card)
          + ∑ x4 ∈ G.thinReads v, ((G.live pos v).filter (fun e => e.2 = x4)).card :=
        sum_union_le_add _ _ _
    _ ≤ _ := Nat.add_le_add_right (sum_union_le_add _ _ _) _

/-- An `X` node read thin holds at most `w` values: a value has at most one in-tuple thin at it
per chain. -/
theorem card_xEntries_thin_le (A : Finset (V × V)) (hA : A ⊆ G.E) (v x4 : V) :
    (G.xEntries A v x4 True).card ≤ w := by
  apply G.reverse.card_thin_out_le x4
  intro z hz
  obtain ⟨⟨hzA, hthin⟩, -⟩ := G.mem_xEntries.mp hz
  exact ⟨G.mem_reverse_E.mpr (hA hzA), fun h => hthin trivial (G.reverse_fatOut.mp h)⟩

/-- The backward 2-paths kept are at most all of `v`'s backward 2-paths. -/
theorem card_twoPaths_le (A : Finset (V × V)) (v : V) (keep : V → Prop) :
    (twoPaths A v keep).card ≤
      ∑ e ∈ A.filter (fun e => e.2 = v), (A.filter (fun e' => e'.2 = e.1)).card := by
  have h1 : (twoPaths A v keep).card ≤
      ∑ x5, ∑ x4, (if (x5, v) ∈ A ∧ (x4, x5) ∈ A then 1 else 0) := by
    calc (twoPaths A v keep).card
        ≤ (Finset.univ.filter (fun p : V × V => (p.1, v) ∈ A ∧ (p.2, p.1) ∈ A)).card := by
          apply Finset.card_le_card
          intro p hp
          obtain ⟨h45, h5v, -⟩ := mem_twoPaths.mp hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h5v, h45⟩
      _ = ∑ x5, ∑ x4, (if (x5, v) ∈ A ∧ (x4, x5) ∈ A then 1 else 0) := by
          rw [Finset.card_filter, Fintype.sum_prod_type]
  have h3 : ∀ x5, ∑ x4, (if (x5, v) ∈ A ∧ (x4, x5) ∈ A then 1 else 0)
      = if (x5, v) ∈ A then (A.filter (fun e' => e'.2 = x5)).card else 0 := by
    intro x5
    by_cases h : (x5, v) ∈ A
    · simp only [h, true_and, ↓reduceIte]
      rw [card_in_eq, Finset.card_filter]
    · simp only [h, false_and, ↓reduceIte, Finset.sum_const_zero]
  calc (twoPaths A v keep).card
      ≤ ∑ x5, ∑ x4, (if (x5, v) ∈ A ∧ (x4, x5) ∈ A then 1 else 0) := h1
    _ = ∑ x5, (if (x5, v) ∈ A then (A.filter (fun e' => e'.2 = x5)).card else 0) :=
        Finset.sum_congr rfl (fun x5 _ => h3 x5)
    _ = ∑ e ∈ A.filter (fun e => e.2 = v), (A.filter (fun e' => e'.2 = e.1)).card :=
        (sum_in_eq A v (fun x5 => (A.filter (fun e' => e'.2 = x5)).card)).symm

/-- The `X` nodes read thin hold at most `w` per backward 2-path. -/
theorem sum_xThin_le (A : Finset (V × V)) (hA : A ⊆ G.E) (v : V) (keep : V → Prop) :
    ∑ x4 ∈ G.xThin A v keep, (G.xEntries A v x4 True).card ≤ w * (twoPaths A v keep).card := by
  calc ∑ x4 ∈ G.xThin A v keep, (G.xEntries A v x4 True).card
      ≤ ∑ _x4 ∈ G.xThin A v keep, w :=
        Finset.sum_le_sum (fun x4 _ => G.card_xEntries_thin_le A hA v x4)
    _ = (G.xThin A v keep).card * w := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (twoPaths A v keep).card * w := by
        apply Nat.mul_le_mul_right
        calc (G.xThin A v keep).card ≤ ((twoPaths A v keep).image Prod.snd).card := by
              apply Finset.card_le_card
              intro x4 hx4
              obtain ⟨x5, hp, -⟩ := G.mem_xThin.mp hx4
              exact Finset.mem_image.mpr ⟨(x5, x4), hp, rfl⟩
          _ ≤ (twoPaths A v keep).card := Finset.card_image_le
    _ = w * (twoPaths A v keep).card := Nat.mul_comm _ _

/-- The root's S reads are at most one per two-step value and thin backward start. -/
theorem card_rootSEntries_le (pos : V → ℕ) (v : V) (keep : V → Prop) :
    (G.rootSEntries (G.live pos v) v keep).card ≤ (G.F2 pos v).card * (G.thinIn pos v).card := by
  calc (G.rootSEntries (G.live pos v) v keep).card
      ≤ (((G.thinIn pos v).image Prod.fst) ×ˢ G.F2 pos v).card := by
        apply Finset.card_le_card
        intro q hq
        obtain ⟨hR, ⟨y1, hy1⟩, -⟩ := G.mem_rootSEntries.mp hq
        obtain ⟨⟨h5v, -⟩, hfi, -⟩ := hR
        obtain ⟨⟨h1, -⟩, h2⟩ := G.mem_gSet.mp hy1
        exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr
          ⟨(q.1, v), G.mem_thinIn.mpr ⟨h5v, rfl, hfi⟩, rfl⟩, G.mem_F2.mpr ⟨y1, h1, h2⟩⟩
    _ = ((G.thinIn pos v).image Prod.fst).card * (G.F2 pos v).card := Finset.card_product _ _
    _ ≤ (G.thinIn pos v).card * (G.F2 pos v).card :=
        Nat.mul_le_mul_right _ Finset.card_image_le
    _ = (G.F2 pos v).card * (G.thinIn pos v).card := Nat.mul_comm _ _

/-- At `v` the x4-joined value's entries are at most the counter's steps there: its forward
2-paths, its backward 2-paths with `w` thin reads each, its forward meeting edges, its full reads
and its S reads. -/
theorem x4Entries_le (pos : V → ℕ) (v : V) (keep : V → Prop) :
    G.x4Entries (G.live pos v) v keep ≤
      (∑ e ∈ (G.live pos v).filter (fun e => e.1 = v),
        ((G.live pos v).filter (fun e' => e'.1 = e.2)).card)
      + (w + 1) * (∑ e ∈ (G.live pos v).filter (fun e => e.2 = v),
        ((G.live pos v).filter (fun e' => e'.2 = e.1)).card)
      + (∑ y2 ∈ G.FF2 pos v, ((G.live pos v).filter (fun e => e.1 = y2)).card)
      + (∑ x4 ∈ G.BF2 pos v, ((G.live pos v).filter (fun e => e.2 = x4)).card)
      + (∑ x4 ∈ G.endReads pos v, ((G.live pos v).filter (fun e => e.2 = x4)).card)
      + (∑ x4 ∈ G.thinReads v, ((G.live pos v).filter (fun e => e.2 = x4)).card)
      + (G.F2 pos v).card * (G.thinIn pos v).card := by
  have hA : G.live pos v ⊆ G.E := G.live_subset pos v
  have a := G.sum_gSet_le (G.live pos v) v
  have b := G.sum_fEntries_le pos v
  have c := G.sum_xFull_le pos v keep
  have d := G.sum_xThin_le (G.live pos v) hA v keep
  have d2 := card_twoPaths_le (G.live pos v) v keep
  have d3 : (G.rootPathEntries (G.live pos v) v keep).card ≤
      (twoPaths (G.live pos v) v keep).card := Finset.card_filter_le _ _
  have d4 := Nat.mul_le_mul_left w d2
  have e := G.card_rootSEntries_le pos v keep
  unfold x4Entries
  nlinarith [a, b, c, d, d2, d3, d4, e]

/-- Every node of the x4-joined value holds an entry. -/
theorem x4Nodes_le (A : Finset (V × V)) (v : V) (keep : V → Prop) :
    G.x4Nodes A v keep ≤ G.x4Entries A v keep := by
  have h1 := card_filter_nonempty_le Finset.univ (fun y2 => G.gSet A v y2)
  have h2 := card_filter_nonempty_le Finset.univ (fun z => G.fEntries A v z)
  have h3 := card_filter_nonempty_le (G.xFull A v keep) (fun x4 => G.xEntries A v x4 False)
  have h4 := card_filter_nonempty_le (G.xThin A v keep) (fun x4 => G.xEntries A v x4 True)
  have h5 : (if (G.rootPathEntries A v keep).Nonempty ∨ (G.rootSEntries A v keep).Nonempty
      then 1 else 0) ≤ (G.rootPathEntries A v keep).card + (G.rootSEntries A v keep).card := by
    split_ifs with h
    · rcases h with h | h
      · have := Finset.card_pos.mpr h
        omega
      · have := Finset.card_pos.mpr h
        omega
    · exact Nat.zero_le _
  unfold x4Nodes x4Entries
  omega

/-- One product's entries over the run, with two per cell of the S lists, are at most its work
(`countSideW2`), for any filter on each value's backward starts. -/
theorem sum_x4Entries_le (pos : V → ℕ) (keep : V → V → Prop) :
    (∑ v, G.x4Entries (G.live pos v) v (keep v)) + 2 * (∑ y2, ∑ x5, (G.sInc y2 x5).card)
      ≤ G.countSideW2 pos := by
  have h := Finset.sum_le_sum (fun v (_ : v ∈ Finset.univ) => G.x4Entries_le pos v (keep v))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  unfold countSideW2
  omega

/-- The x4-joined value's entries over the run: at every value both products' nodes, two per
cell of both sides' S lists, and the all-thin remainder's paths. -/
noncomputable def x4ValueEntries (pos : V → ℕ) : ℕ :=
  (∑ v, G.x4Entries (G.live pos v) v (fun _ => True)) + 2 * (∑ y2, ∑ x5, (G.sInc y2 x5).card)
  + ((∑ v, G.reverse.x4Entries (G.reverse.live pos v) v (fun x5 => ¬ G.reverse.FatIn (x5, v)))
    + 2 * (∑ y2, ∑ x5, (G.reverse.sInc y2 x5).card))
  + G.thinPaths.card

/-- The x4-joined value's entries are at most Theorem W's steps. -/
theorem x4ValueEntries_le_countW2 (pos : V → ℕ) : G.x4ValueEntries pos ≤ G.countW2 pos := by
  have h1 := G.sum_x4Entries_le pos (fun _ _ => True)
  have h2 := G.reverse.sum_x4Entries_le pos (fun v x5 => ¬ G.reverse.FatIn (x5, v))
  beta_reduce at h1 h2
  unfold x4ValueEntries countW2
  omega

/-- The x4-joined value's size as the checker prices a node, one plus two per entry: its nodes
with entries at every value on both sides, each S cell with at most two entries, and the all-thin
remainder's paths. -/
noncomputable def x4ValueSize (pos : V → ℕ) : ℕ :=
  (∑ v, (G.x4Nodes (G.live pos v) v (fun _ => True)
    + 2 * G.x4Entries (G.live pos v) v (fun _ => True)))
  + 5 * (∑ y2, ∑ x5, (G.sInc y2 x5).card)
  + (∑ v, (G.reverse.x4Nodes (G.reverse.live pos v) v (fun x5 => ¬ G.reverse.FatIn (x5, v))
    + 2 * G.reverse.x4Entries (G.reverse.live pos v) v (fun x5 => ¬ G.reverse.FatIn (x5, v))))
  + 5 * (∑ y2, ∑ x5, (G.reverse.sInc y2 x5).card)
  + G.thinPaths.card

/-- Corollary W1's price: every node holding an entry, the x4-joined value costs at most three
times Theorem W's work. -/
theorem x4ValueSize_le (pos : V → ℕ) : G.x4ValueSize pos ≤ 3 * G.countW2 pos := by
  have hn1 : ∀ v ∈ Finset.univ, G.x4Nodes (G.live pos v) v (fun _ => True)
      + 2 * G.x4Entries (G.live pos v) v (fun _ => True)
      ≤ 3 * G.x4Entries (G.live pos v) v (fun _ => True) := by
    intro v _
    have := G.x4Nodes_le (G.live pos v) v (fun _ => True)
    omega
  have hn2 : ∀ v ∈ Finset.univ,
      G.reverse.x4Nodes (G.reverse.live pos v) v (fun x5 => ¬ G.reverse.FatIn (x5, v))
      + 2 * G.reverse.x4Entries (G.reverse.live pos v) v (fun x5 => ¬ G.reverse.FatIn (x5, v))
      ≤ 3 * G.reverse.x4Entries (G.reverse.live pos v) v
        (fun x5 => ¬ G.reverse.FatIn (x5, v)) := by
    intro v _
    have := G.reverse.x4Nodes_le (G.reverse.live pos v) v (fun x5 => ¬ G.reverse.FatIn (x5, v))
    omega
  have s1 := Finset.sum_le_sum hn1
  have s2 := Finset.sum_le_sum hn2
  rw [← Finset.mul_sum] at s1 s2
  have h := G.x4ValueEntries_le_countW2 pos
  unfold x4ValueEntries at h
  unfold x4ValueSize
  omega

/-- Corollary W1: the x4-joined value has size at most `18 N + 66 w N + 168 w^2 N`. -/
theorem corollaryW1 (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u) (hloop : ∀ e ∈ G.E, e.1 ≠ e.2)
    (dom : V → ZMod 6) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (hrel : ∀ e ∈ G.E, ∀ e' ∈ G.E, dom e.1 = dom e'.1 → G.rel e = G.rel e') :
    G.x4ValueSize pos ≤ 18 * G.E.card + 66 * w * G.E.card + 168 * w ^ 2 * G.E.card := by
  have h1 := G.x4ValueSize_le pos
  have h2 := G.countW2_le pos hpos hdeg hloop dom hdom hrel
  linarith

end ChainGraph

end BaseMonoidLattice
