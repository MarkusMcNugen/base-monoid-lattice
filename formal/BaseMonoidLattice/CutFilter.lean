/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.LinearValue

/-!
# Cut values of a filtered set of center cycles

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`. A cycle projects to the center cycle of its values at the cuts. Gluing the arc
sets of a center cycle's pairs gives a cycle whose value at each cut is the first value of the arc
set leaving it, so the glued cycle projects back to that center cycle. Hence a value standing for
the center cycles that meet a predicate, with each center pair's fiber substituted, stands for the
cycles whose projection meets it (`exp_subst_fiber_filter`), at the cost of the unfiltered cut
value (`exists_cut_value_filter`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

variable {V : Type*} [DecidableEq V] [Fintype V] {k : ℕ} [NeZero k] {dom : V → ZMod k}
variable {m : ℕ} [NeZero m] (P : CutPlan k m) {A : Finset (V × V)}

/-- A value standing for the center cycles that meet `Q`, with the fibers substituted, stands for
the cycles whose values at the cuts meet `Q`. -/
theorem exp_subst_fiber_filter (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) {t' : FVal (V × V)}
    (ht' : t'.Valid (fun b : V × V => cdom dom P b.1)) (Q : (ZMod m → V) → Prop)
    [DecidablePred Q]
    (hexp : t'.exp = ((cycles (cdom dom P) (centerE dom P A)).filter Q).image tupleSet) :
    (FVal.subst (fiber dom P A) t').exp =
      ((cycles dom A).filter (fun x => Q (fun s => x (P.c s)))).image tupleSet := by
  have hdom' : ∀ b ∈ centerE dom P A, cdom dom P b.2 = cdom dom P b.1 + 1 :=
    fun b hb => cdom_centerE hA hb
  ext X
  rw [FVal.mem_exp_subst _ ht']
  constructor
  · rintro ⟨S, hS, c, hc, rfl⟩
    rw [hexp] at hS
    obtain ⟨y, hyQ, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨hy, hQ⟩ := Finset.mem_filter.mp hyQ
    have hyd := dom_of_mem_cycles hdom' hy
    set Y : ZMod m → Finset (V × V) := fun t => c (y t, y (t + 1)) with hYdef
    have hYa : ∀ t, IsArcFrom dom P A t (y t) (y (t + 1)) (Y t) := by
      intro t
      have h := hc (y t, y (t + 1)) (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)
      rw [exp_fiber, mem_arcSets] at h
      simp only at h
      rw [hyd t] at h
      exact h
    have hU : (tupleSet y).biUnion c = Finset.univ.biUnion Y := by
      unfold tupleSet
      rw [Finset.image_biUnion]
    have hcyc : IsCycSet dom A (Finset.univ.biUnion Y) := by
      apply isCycSet_biUnion P Y (fun t => (hYa t).1)
      intro t t' e he e' he' hee
      by_cases htt : t = t'
      · subst htt
        exact (hYa t).1.2.2.2 e he e' he' hee
      · have hw : dom e.1 ∈ P.window t := (hYa t).1.2.2.1 e he
        have hw' : dom e.1 + 1 ∈ P.window t' := hee ▸ (hYa t').1.2.2.1 e' he'
        obtain ⟨rfl, hcut⟩ := P.cross hw hw' htt
        obtain ⟨e₀, he₀, he₀d, he₀2⟩ := (hYa t).2.2
        obtain ⟨f₀, hf₀, hf₀d, hf₀1⟩ := (hYa (t + 1)).2.1
        have h1 : e = e₀ := injOn_dom_of_isArcSet (hYa t).1 he he₀
          (add_right_cancel (hcut.trans he₀d.symm))
        have h2 : e' = f₀ := injOn_dom_of_isArcSet (hYa (t + 1)).1 he' hf₀
          ((hee.trans hcut).trans hf₀d.symm)
        rw [h1, h2, he₀2, hf₀1]
    rw [hU]
    obtain ⟨x, hx, hxX⟩ := exists_of_isCycSet hcyc
    have hxd := dom_of_mem_cycles hA hx
    have hproj : (fun s => x (P.c s)) = y := by
      funext t
      have hmem : (x (P.c t), x (P.c t + 1)) ∈ Finset.univ.biUnion Y := by
        rw [← hxX]
        exact Finset.mem_image.mpr ⟨P.c t, Finset.mem_univ _, rfl⟩
      obtain ⟨t', _, he⟩ := Finset.mem_biUnion.mp hmem
      have hw : dom (x (P.c t)) ∈ P.window t' := (hYa t').1.2.2.1 _ he
      rw [hxd] at hw
      have htt : t' = t := by
        by_contra hne
        exact Finset.disjoint_left.mp (P.window_disjoint hne) hw (P.cut_mem_window t)
      rw [htt] at he
      obtain ⟨f₀, hf₀, hf₀d, hf₀1⟩ := (hYa t).2.1
      have hd : dom (x (P.c t)) = dom f₀.1 := by rw [hxd, hf₀d]
      have heq := injOn_dom_of_isArcSet (hYa t).1 he hf₀ hd
      have h1 := congrArg Prod.fst heq
      simp only at h1
      rw [h1, hf₀1]
    exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, by rw [hproj]; exact hQ⟩, hxX⟩
  · intro hX
    obtain ⟨x, hxQ, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨hx, hQ⟩ := Finset.mem_filter.mp hxQ
    have hxd := dom_of_mem_cycles hA hx
    set y : ZMod m → V := fun t => x (P.c t) with hydef
    have hcy : ∀ t, cdom dom P (y t) = t := fun t => cdom_eq (hxd (P.c t)).symm
    set Y : ZMod m → Finset (V × V) :=
      fun t => (tupleSet x).filter (fun e => dom e.1 ∈ P.window t) with hYdef
    have hYa : ∀ t, IsArcFrom dom P A t (y t) (y (t + 1)) (Y t) := by
      intro t
      refine ⟨isArcSet_restrict (isCycSet_tupleSet hA hx) _, ?_, ?_⟩
      · refine ⟨(x (P.c t), x (P.c t + 1)), Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨P.c t, Finset.mem_univ _, rfl⟩, ?_⟩, hxd _, rfl⟩
        rw [hxd]
        exact P.cut_mem_window t
      · refine ⟨(x (P.c (t + 1) - 1), x (P.c (t + 1) - 1 + 1)), Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨P.c (t + 1) - 1, Finset.mem_univ _, rfl⟩, ?_⟩, ?_, ?_⟩
        · rw [hxd]
          exact P.pred_cut_mem_window t
        · simp only
          rw [hxd]
          ring
        · change x (P.c (t + 1) - 1 + 1) = x (P.c (t + 1))
          rw [sub_add_cancel]
    have hy : y ∈ cycles (cdom dom P) (centerE dom P A) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcy 0, fun t => ?_⟩
      exact mem_centerE.mpr ⟨t, Y t, mem_arcSets.mpr (hYa t)⟩
    refine ⟨tupleSet y, by
        rw [hexp]
        exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hQ⟩, rfl⟩,
      fun b => (tupleSet x).filter (fun e => dom e.1 ∈ P.window (cdom dom P b.1)), ?_, ?_⟩
    · intro b hb
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hb
      rw [exp_fiber, mem_arcSets]
      simp only
      rw [hcy t]
      exact hYa t
    · unfold tupleSet
      rw [Finset.image_biUnion]
      ext e
      rw [Finset.mem_biUnion]
      constructor
      · intro he
        obtain ⟨t, ht⟩ := P.exists_window (dom e.1)
        refine ⟨t, Finset.mem_univ _, Finset.mem_filter.mpr ⟨he, ?_⟩⟩
        simp only
        rw [hcy t]
        exact ht
      · rintro ⟨t, _, he⟩
        exact (Finset.mem_filter.mp he).1

/-- A value of the center cycles that meet `Q` gives a value of the cycles whose values at the cuts
meet `Q`, at size at most twice the center value's plus `2 k + 2` per arc set over the windows. -/
theorem exists_cut_value_filter (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) {t' : FVal (V × V)}
    (ht' : t'.Valid (fun b : V × V => cdom dom P b.1)) (Q : (ZMod m → V) → Prop)
    [DecidablePred Q]
    (hexp : t'.exp = ((cycles (cdom dom P) (centerE dom P A)).filter Q).image tupleSet) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom A).filter (fun x => Q (fun s => x (P.c s)))).image tupleSet ∧
      t.size ≤ 2 * t'.size + (2 * k + 2) * ∑ s, (arcsOver dom P A s).card :=
  ⟨FVal.subst (fiber dom P A) t', valid_subst_fiber ht', exp_subst_fiber_filter P hA ht' Q hexp,
    (size_subst_fiber_le t').trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ sum_card_arcSets_le) _)⟩

end CutValue

end BaseMonoidLattice
