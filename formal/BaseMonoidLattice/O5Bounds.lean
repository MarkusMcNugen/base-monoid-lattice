/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.ValueSizeW1

/-!
# O5's coarser bounds on the opposite-rest value's B contents

`docs/MULTI_BASE_LATTICE.md`, appendix, O5. Fix a rest start `x5` and let `Z(x5)` be the meeting
values reaching it through an `x4` joined thin at `x4` (`Zset`), at most `w N` over all `x5`
(`sum_card_Zset_le`). Each `B` entry for `x5` is a tuple `(y2, z)` into `Z(x5)`, all in one
relation, so from any two-step values `Y` the entries are at most `w (|Y| + |Z(x5)|)` by Lemma A
(`card_bTuples_le`). The pairs `(y2, x5)` the opposite-rest value uses, `y2` a fat forward
two-step value and `x5` a rest start of one value, number at most `5 w^2 N` (`sum_card_Yused_le`,
Theorem Q's count), so the first contents are `O(w^3 N)`: at most `5 w^3 N + w^2 N`
(`sum_bTuples_le`). Counted per occurrence, a use's entries are at most `y2`'s live out-degree, and
a value has at most `w` rest starts, so Lemma E bounds them by `4 w^3 N` (`sum_bLive_le`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

variable {V : Type*} [LinearOrder V] [Fintype V] {w : ℕ}
variable (G : ChainGraph V (ZMod 6) w)

/-- `Z(x5)`: the meeting values reaching `x5` through an `x4` joined thin at `x4`. -/
noncomputable def Zset (x5 : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun z => (G.Rbase z x5).Nonempty)

lemma mem_Zset {x5 z : V} : z ∈ G.Zset x5 ↔ (G.Rbase z x5).Nonempty := by
  classical
  unfold Zset
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- The `Z(x5)` total at most `w N`: each pair `(z, x5)` has a 2-path `z, x4, x5` joined thin at
`x4`. -/
theorem sum_card_Zset_le : ∑ x5, (G.Zset x5).card ≤ w * G.E.card := by
  classical
  calc ∑ x5, (G.Zset x5).card ≤ ∑ x5, ∑ z, (G.Rbase z x5).card := by
        apply Finset.sum_le_sum
        intro x5 _
        calc (G.Zset x5).card = ∑ z, (if (G.Rbase z x5).Nonempty then 1 else 0) := by
              rw [← Finset.card_filter]
              rfl
          _ ≤ ∑ z, (G.Rbase z x5).card := by
              apply Finset.sum_le_sum
              intro z _
              split_ifs with h
              · exact Finset.card_pos.mpr h
              · exact Nat.zero_le _
    _ = ∑ z, ∑ x5, (G.Rbase z x5).card := Finset.sum_comm
    _ ≤ w * G.E.card := G.sum_card_Rbase_le

/-- The `B` entries for `x5` from the two-step values `Y`: the tuples `(y2, z)` of the pass with
`y2 ∈ Y` and `z ∈ Z(x5)`. -/
noncomputable def bTuples (x5 : V) (Y : Finset V) : Finset (V × V) := by
  classical
  exact G.pass.filter (fun e => e.1 ∈ Y ∧ e.2 ∈ G.Zset x5)

lemma mem_bTuples {x5 : V} {Y : Finset V} {e : V × V} :
    e ∈ G.bTuples x5 Y ↔ e ∈ G.pass ∧ e.1 ∈ Y ∧ e.2 ∈ G.Zset x5 := by
  classical
  unfold bTuples
  rw [Finset.mem_filter]

/-- Lemma A on the `B` entries for `x5`: they lie in one relation between `Y` and `Z(x5)`, so
they number at most `w (|Y| + |Z(x5)|)`. -/
theorem card_bTuples_le (dom : V → ZMod 6) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (hrel : ∀ e ∈ G.E, ∀ e' ∈ G.E, dom e.1 = dom e'.1 → G.rel e = G.rel e') (x5 : V)
    (Y : Finset V) : (G.bTuples x5 Y).card ≤ w * (Y.card + (G.Zset x5).card) := by
  classical
  rcases (G.bTuples x5 Y).eq_empty_or_nonempty with h0 | ⟨e0, he0⟩
  · rw [h0, Finset.card_empty]
    exact Nat.zero_le _
  · have hdomT : ∀ e ∈ G.bTuples x5 Y, dom e.1 + 1 + 1 + 1 = dom x5 := by
      intro e he
      obtain ⟨hp, -, hz⟩ := G.mem_bTuples.mp he
      obtain ⟨x4, hx4⟩ := G.mem_Zset.mp hz
      obtain ⟨h1, h2, -⟩ := G.mem_Rbase_iff.mp hx4
      have d0 := hdom e (G.pass_subset hp)
      have d1 := hdom _ (G.pass_subset h1)
      have d2 := hdom _ (G.pass_subset h2)
      simp only at d1 d2
      rw [d2, d1, d0]
    have hsame : ∀ e ∈ G.bTuples x5 Y, G.rel e = G.rel e0 := by
      intro e he
      refine hrel _ (G.pass_subset (G.mem_bTuples.mp he).1) _
        (G.pass_subset (G.mem_bTuples.mp he0).1) ?_
      have h1 := hdomT e he
      have h2 := hdomT e0 he0
      linear_combination h1 - h2
    have hA := lemmaA Y (G.Zset x5) (G.bTuples x5 Y) (fun c => G.cls (G.rel e0) c)
      (by
        intro e he
        exact Finset.mem_biUnion.mpr ⟨G.chainOf e, Finset.mem_univ _,
          G.mem_cls.mpr ⟨G.pass_subset (G.mem_bTuples.mp he).1, hsame e he, rfl⟩⟩)
      (fun c => G.isChain (G.rel e0) c)
    have hfilt : (G.bTuples x5 Y).filter (fun t => t ∈ Y ×ˢ G.Zset x5) = G.bTuples x5 Y := by
      apply Finset.filter_true_of_mem
      intro t ht
      obtain ⟨-, h1, h2⟩ := G.mem_bTuples.mp ht
      exact Finset.mem_product.mpr ⟨h1, h2⟩
    rw [hfilt] at hA
    exact le_trans hA (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

/-- The two-step values the opposite-rest value pairs with `x5`: fat forward two-step values of
a value holding `x5` as a rest start, both over the tuples live at its turn. -/
noncomputable def Yused (pos : V → ℕ) (x5 : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun y2 => ∃ v, y2 ∈ G.FF2 pos v ∧ x5 ∈ G.restStarts (G.live pos v) v)

lemma mem_Yused {pos : V → ℕ} {x5 y2 : V} :
    y2 ∈ G.Yused pos x5 ↔ ∃ v, y2 ∈ G.FF2 pos v ∧ x5 ∈ G.restStarts (G.live pos v) v := by
  classical
  unfold Yused
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

omit [Fintype V] in
/-- A value's rest starts are among its thin backward starts. -/
lemma card_restStarts_le_thinIn (pos : V → ℕ) (v : V) :
    (G.restStarts (G.live pos v) v).card ≤ (G.thinIn pos v).card := by
  classical
  calc (G.restStarts (G.live pos v) v).card ≤ ((G.thinIn pos v).image Prod.fst).card := by
        apply Finset.card_le_card
        intro x5 hx5
        obtain ⟨hl, hfi, -⟩ := G.mem_restStarts.mp hx5
        exact Finset.mem_image.mpr ⟨(x5, v), G.mem_thinIn.mpr ⟨hl, rfl, hfi⟩, rfl⟩
    _ ≤ (G.thinIn pos v).card := Finset.card_image_le

/-- The pairs `(y2, x5)` the opposite-rest value uses number at most `5 w^2 N` (Theorem Q's
count). -/
theorem sum_card_Yused_le (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u) (hloop : ∀ e ∈ G.E, e.1 ≠ e.2) :
    ∑ x5, (G.Yused pos x5).card ≤ 5 * w ^ 2 * G.E.card := by
  classical
  set S := Finset.univ.biUnion (fun v => G.FF2 pos v ×ˢ G.restStarts (G.live pos v) v) with hS
  have hY : ∀ x5, G.Yused pos x5 = Finset.univ.filter (fun y2 => (y2, x5) ∈ S) := by
    intro x5
    ext y2
    rw [G.mem_Yused, Finset.mem_filter, hS, Finset.mem_biUnion]
    constructor
    · rintro ⟨v, h1, h2⟩
      exact ⟨Finset.mem_univ _, v, Finset.mem_univ _, Finset.mem_product.mpr ⟨h1, h2⟩⟩
    · rintro ⟨-, v, -, hp⟩
      exact ⟨v, (Finset.mem_product.mp hp).1, (Finset.mem_product.mp hp).2⟩
  calc ∑ x5, (G.Yused pos x5).card = ∑ x5, (S.filter (fun e => e.2 = x5)).card := by
        apply Finset.sum_congr rfl
        intro x5 _
        rw [hY x5, card_in_eq]
    _ = S.card := (Finset.card_eq_sum_card_fiberwise (f := Prod.snd)
        (fun _ _ => Finset.mem_univ _)).symm
    _ ≤ ∑ v, (G.FF2 pos v ×ˢ G.restStarts (G.live pos v) v).card := Finset.card_biUnion_le
    _ = ∑ v, (G.FF2 pos v).card * (G.restStarts (G.live pos v) v).card := by
        simp only [Finset.card_product]
    _ ≤ ∑ v, (G.F2 pos v).card * (G.thinIn pos v).card := by
        apply Finset.sum_le_sum
        intro v _
        apply Nat.mul_le_mul
        · apply Finset.card_le_card
          intro y2 hy2
          obtain ⟨y1, h1, -, h2⟩ := G.mem_FF2.mp hy2
          exact G.mem_F2.mpr ⟨y1, h1, h2⟩
        · exact G.card_restStarts_le_thinIn pos v
    _ ≤ 5 * w ^ 2 * G.E.card := G.theoremQ_rest_entries pos hpos hdeg hloop

/-- O5's first contents as they stand: the `B` entries over the pairs the value uses are at most
`5 w^3 N + w^2 N`. -/
theorem sum_bTuples_le (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u) (hloop : ∀ e ∈ G.E, e.1 ≠ e.2)
    (dom : V → ZMod 6) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (hrel : ∀ e ∈ G.E, ∀ e' ∈ G.E, dom e.1 = dom e'.1 → G.rel e = G.rel e') :
    ∑ x5, (G.bTuples x5 (G.Yused pos x5)).card ≤ 5 * w ^ 3 * G.E.card + w ^ 2 * G.E.card := by
  have h1 : ∑ x5, (G.bTuples x5 (G.Yused pos x5)).card
      ≤ w * ∑ x5, (G.Yused pos x5).card + w * ∑ x5, (G.Zset x5).card := by
    calc ∑ x5, (G.bTuples x5 (G.Yused pos x5)).card
        ≤ ∑ x5, w * ((G.Yused pos x5).card + (G.Zset x5).card) :=
          Finset.sum_le_sum (fun x5 _ => G.card_bTuples_le dom hdom hrel x5 _)
      _ = w * ∑ x5, (G.Yused pos x5).card + w * ∑ x5, (G.Zset x5).card := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Nat.mul_add]
  have h2 := Nat.mul_le_mul_left w (G.sum_card_Yused_le pos hpos hdeg hloop)
  have h3 := Nat.mul_le_mul_left w G.sum_card_Zset_le
  calc ∑ x5, (G.bTuples x5 (G.Yused pos x5)).card
      ≤ w * (5 * w ^ 2 * G.E.card) + w * (w * G.E.card) := by omega
    _ = 5 * w ^ 3 * G.E.card + w ^ 2 * G.E.card := by ring

/-- At `v`'s turn, `B(y2, x5)`'s entries: the meeting values joined live from `y2` whose
`R(z, x5)` is not empty. -/
noncomputable def bLive (pos : V → ℕ) (v y2 x5 : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun z => (y2, z) ∈ G.live pos v ∧ (G.rIn (G.live pos v) z x5).Nonempty)

/-- O5's entries counted per occurrence: each use's entries are at most `y2`'s live out-degree,
and a value has at most `w` rest starts, so Lemma E bounds them by `4 w^3 N`. -/
theorem sum_bLive_le (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u)
    (dom : V → ZMod 6) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (hrel : ∀ e ∈ G.E, ∀ e' ∈ G.E, dom e.1 = dom e'.1 → G.rel e = G.rel e') :
    ∑ v, ∑ y2 ∈ G.FF2 pos v, ∑ x5 ∈ G.restStarts (G.live pos v) v, (G.bLive pos v y2 x5).card
      ≤ 4 * w ^ 3 * G.E.card := by
  classical
  have hb : ∀ v y2 x5, (G.bLive pos v y2 x5).card ≤
      ((G.live pos v).filter (fun e => e.1 = y2)).card := by
    intro v y2 x5
    rw [card_out_eq]
    apply Finset.card_le_card
    intro z hz
    unfold bLive at hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.1⟩
  have hw : ∀ v, (G.restStarts (G.live pos v) v).card ≤ w :=
    fun v => le_trans (G.card_restStarts_le_thinIn pos v) (G.card_thinIn_le pos v)
  calc ∑ v, ∑ y2 ∈ G.FF2 pos v, ∑ x5 ∈ G.restStarts (G.live pos v) v,
        (G.bLive pos v y2 x5).card
      ≤ ∑ v, ∑ y2 ∈ G.FF2 pos v, ∑ _x5 ∈ G.restStarts (G.live pos v) v,
          ((G.live pos v).filter (fun e => e.1 = y2)).card :=
        Finset.sum_le_sum (fun v _ => Finset.sum_le_sum (fun y2 _ =>
          Finset.sum_le_sum (fun x5 _ => hb v y2 x5)))
    _ = ∑ v, ∑ y2 ∈ G.FF2 pos v, (G.restStarts (G.live pos v) v).card *
          ((G.live pos v).filter (fun e => e.1 = y2)).card := by
        simp only [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ v, ∑ y2 ∈ G.FF2 pos v, w * ((G.live pos v).filter (fun e => e.1 = y2)).card :=
        Finset.sum_le_sum (fun v _ => Finset.sum_le_sum (fun y2 _ =>
          Nat.mul_le_mul_right _ (hw v)))
    _ = w * ∑ v, ∑ y2 ∈ G.FF2 pos v, ((G.live pos v).filter (fun e => e.1 = y2)).card := by
        simp only [← Finset.mul_sum]
    _ ≤ w * (4 * w ^ 2 * G.E.card) :=
        Nat.mul_le_mul_left _ (G.lemmaE pos hpos hdeg dom hdom hrel)
    _ = 4 * w ^ 3 * G.E.card := by ring

end ChainGraph

end BaseMonoidLattice
