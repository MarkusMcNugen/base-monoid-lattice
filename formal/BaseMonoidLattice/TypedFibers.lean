/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.CutFilter

/-!
# Cut values with a predicate on each window's arc set

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`. A predicate `φ t` on the arc sets over each window `t` keeps those arc sets
only (`arcSetsF`); the center pairs joined by a kept arc set (`centerF`) form the center cycles, and
each pair's kept arc sets its fiber (`fiberF`). A cycle's arc set over a window is its tuples there
(`arcOf`). A value standing for the center cycles over the kept pairs that meet a predicate `Q`,
with the kept fibers substituted, stands for the cycles whose values at the cuts meet `Q` and whose
arc set over every window `φ` keeps (`exp_subst_fiberF_filter`), at the cost of the unfiltered cut
value (`exists_cut_value_filterF`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

variable {V : Type*} {k : ℕ} {dom : V → ZMod k} {m : ℕ} (P : CutPlan k m) {A : Finset (V × V)}
variable (φ : ZMod m → Finset (V × V) → Prop) [∀ t, DecidablePred (φ t)]

variable (dom A) in
/-- The arc sets over window `t` from `u` to `u'` that `φ t` keeps. -/
noncomputable def arcSetsF (t : ZMod m) (u u' : V) : Finset (Finset (V × V)) :=
  (arcSets dom P A t u u').filter (φ t)

variable (dom A) in
open Classical in
/-- The center pairs joined by a kept arc set over some window. -/
noncomputable def centerF [Fintype V] : Finset (V × V) :=
  Finset.univ.filter (fun b => ∃ t, (arcSetsF dom P A φ t b.1 b.2).Nonempty)

variable (dom A) in
/-- The node of the kept arc sets from `b.1` to `b.2` over the window of `b.1`. -/
noncomputable def fiberF [DecidableEq V] (b : V × V) : FVal (V × V) :=
  FVal.sumOver (arcSetsF dom P A φ (cdom dom P b.1) b.1 b.2)
    (fun X => FVal.prodList (X.toList.map FVal.leaf))

variable (dom) in
/-- A cycle's tuples over window `t`. -/
def arcOf [DecidableEq V] [NeZero k] (x : ZMod k → V) (t : ZMod m) : Finset (V × V) :=
  (tupleSet x).filter (fun e => dom e.1 ∈ P.window t)

variable {P φ}

lemma mem_arcSetsF {t : ZMod m} {u u' : V} {X : Finset (V × V)} :
    X ∈ arcSetsF dom P A φ t u u' ↔ IsArcFrom dom P A t u u' X ∧ φ t X := by
  unfold arcSetsF
  rw [Finset.mem_filter, mem_arcSets]

lemma mem_centerF [Fintype V] {b : V × V} :
    b ∈ centerF dom P A φ ↔ ∃ t, (arcSetsF dom P A φ t b.1 b.2).Nonempty := by
  classical
  unfold centerF
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma centerF_subset [Fintype V] : centerF dom P A φ ⊆ centerE dom P A := by
  intro b hb
  obtain ⟨t, X, hX⟩ := mem_centerF.mp hb
  exact mem_centerE.mpr ⟨t, X, mem_arcSets.mpr (mem_arcSetsF.mp hX).1⟩

/-- A kept center pair steps from one cut's window to the next. -/
lemma cdom_centerF [Fintype V] (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) {b : V × V}
    (hb : b ∈ centerF dom P A φ) : cdom dom P b.2 = cdom dom P b.1 + 1 :=
  cdom_centerE hA (centerF_subset hb)

lemma exp_fiberF [DecidableEq V] (b : V × V) :
    (fiberF dom P A φ b).exp = arcSetsF dom P A φ (cdom dom P b.1) b.1 b.2 := by
  ext X
  unfold fiberF
  rw [FVal.mem_exp_sumOver]
  constructor
  · rintro ⟨Y, hY, hX⟩
    rw [FVal.exp_prodList_leaf, Finset.toList_toFinset, Finset.mem_singleton] at hX
    rw [hX]
    exact hY
  · intro hX
    refine ⟨X, hX, ?_⟩
    rw [FVal.exp_prodList_leaf, Finset.toList_toFinset, Finset.mem_singleton]

lemma valid_fiberF [DecidableEq V] (b : V × V) :
    (fiberF dom P A φ b).Valid (fun e : V × V => dom e.1) := by
  unfold fiberF
  apply FVal.valid_sumOver
  · intro X hX
    apply FVal.valid_prodList_leaf
    have hinj := injOn_dom_of_isArcSet (mem_arcSetsF.mp hX).1.1
    exact List.Nodup.map_on (fun e he e' he' h => hinj (Finset.mem_toList.mp he)
      (Finset.mem_toList.mp he') h) X.nodup_toList
  · intro X _ Y _ hXY
    rw [FVal.exp_prodList_leaf, FVal.exp_prodList_leaf, Finset.toList_toFinset,
      Finset.toList_toFinset, Finset.disjoint_singleton]
    exact hXY

/-- Values standing for each pair's kept arc sets, each valid, substituted into a valid value over
pairs give a valid value. -/
lemma valid_subst_of_exp [DecidableEq V] {f : V × V → FVal (V × V)}
    (hf : ∀ b, (f b).exp = arcSetsF dom P A φ (cdom dom P b.1) b.1 b.2)
    (hfv : ∀ b, (f b).Valid (fun e : V × V => dom e.1)) {t' : FVal (V × V)}
    (ht' : t'.Valid (fun b : V × V => cdom dom P b.1)) :
    (FVal.subst f t').Valid (fun e : V × V => dom e.1) := by
  apply FVal.valid_subst P.window hfv
  · intro b X hX
    rw [hf, mem_arcSetsF] at hX
    intro i hi
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi
    exact hX.1.1.2.2.1 e he
  · intro i j hij
    exact P.window_disjoint hij
  · intro b b' hbb X hX hX'
    rw [hf, mem_arcSetsF] at hX hX'
    rw [hbb] at hX
    obtain ⟨h1, h2⟩ := eq_of_isArcFrom hX.1 hX'.1
    exact Prod.ext h1 h2
  · intro b X hX
    rw [hf, mem_arcSetsF] at hX
    exact nonempty_of_isArcSet hX.1.1
  · exact ht'

/-- The kept fibers substituted into a valid value over pairs give a valid value. -/
lemma valid_subst_fiberF [DecidableEq V] {t' : FVal (V × V)}
    (ht' : t'.Valid (fun b : V × V => cdom dom P b.1)) :
    (FVal.subst (fiberF dom P A φ) t').Valid (fun e : V × V => dom e.1) :=
  valid_subst_of_exp exp_fiberF valid_fiberF ht'

/-- Arc sets over the windows, glued, keep over each window exactly that window's arc set. -/
lemma arc_eq_of_biUnion [DecidableEq V] [NeZero m] {Y : ZMod m → Finset (V × V)}
    (hY : ∀ t, IsArcSet dom A (P.window t) (Y t)) (t : ZMod m) :
    (Finset.univ.biUnion Y).filter (fun e => dom e.1 ∈ P.window t) = Y t := by
  ext e
  rw [Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨t', _, he⟩, hw⟩
    have hw' := (hY t').2.2.1 e he
    by_cases htt : t' = t
    · rw [← htt]
      exact he
    · exact absurd hw (Finset.disjoint_left.mp (P.window_disjoint htt) hw')
  · intro he
    exact ⟨⟨t, Finset.mem_univ _, he⟩, (hY t).2.2.1 e he⟩

/-- A value standing for the center cycles over the kept pairs that meet `Q`, with values standing
for each pair's kept arc sets substituted, stands for the cycles whose values at the cuts meet `Q`
and whose arc set over every window `φ` keeps. -/
theorem exp_subst_filter_of_exp [DecidableEq V] [Fintype V] [NeZero k] [NeZero m]
    (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) {f : V × V → FVal (V × V)}
    (hf : ∀ b, (f b).exp = arcSetsF dom P A φ (cdom dom P b.1) b.1 b.2) {t' : FVal (V × V)}
    (ht' : t'.Valid (fun b : V × V => cdom dom P b.1)) (Q : (ZMod m → V) → Prop)
    [DecidablePred Q]
    (hexp : t'.exp = ((cycles (cdom dom P) (centerF dom P A φ)).filter Q).image tupleSet) :
    (FVal.subst f t').exp =
      ((cycles dom A).filter (fun x => Q (fun s => x (P.c s)) ∧
        ∀ t, φ t (arcOf dom P x t))).image tupleSet := by
  have hdom' : ∀ b ∈ centerF dom P A φ, cdom dom P b.2 = cdom dom P b.1 + 1 :=
    fun b hb => cdom_centerF hA hb
  ext X
  rw [FVal.mem_exp_subst _ ht']
  constructor
  · rintro ⟨S, hS, c, hc, rfl⟩
    rw [hexp] at hS
    obtain ⟨y, hyQ, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨hy, hQ⟩ := Finset.mem_filter.mp hyQ
    have hyd := dom_of_mem_cycles hdom' hy
    set Y : ZMod m → Finset (V × V) := fun t => c (y t, y (t + 1)) with hYdef
    have hYa : ∀ t, IsArcFrom dom P A t (y t) (y (t + 1)) (Y t) ∧ φ t (Y t) := by
      intro t
      have h := hc (y t, y (t + 1)) (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)
      rw [hf, mem_arcSetsF] at h
      simp only at h
      rw [hyd t] at h
      exact h
    have hU : (tupleSet y).biUnion c = Finset.univ.biUnion Y := by
      unfold tupleSet
      rw [Finset.image_biUnion]
    have hcyc : IsCycSet dom A (Finset.univ.biUnion Y) := by
      apply isCycSet_biUnion P Y (fun t => (hYa t).1.1)
      intro t t' e he e' he' hee
      by_cases htt : t = t'
      · subst htt
        exact (hYa t).1.1.2.2.2 e he e' he' hee
      · have hw : dom e.1 ∈ P.window t := (hYa t).1.1.2.2.1 e he
        have hw' : dom e.1 + 1 ∈ P.window t' := hee ▸ (hYa t').1.1.2.2.1 e' he'
        obtain ⟨rfl, hcut⟩ := P.cross hw hw' htt
        obtain ⟨e₀, he₀, he₀d, he₀2⟩ := (hYa t).1.2.2
        obtain ⟨f₀, hf₀, hf₀d, hf₀1⟩ := (hYa (t + 1)).1.2.1
        have h1 : e = e₀ := injOn_dom_of_isArcSet (hYa t).1.1 he he₀
          (add_right_cancel (hcut.trans he₀d.symm))
        have h2 : e' = f₀ := injOn_dom_of_isArcSet (hYa (t + 1)).1.1 he' hf₀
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
      have hw : dom (x (P.c t)) ∈ P.window t' := (hYa t').1.1.2.2.1 _ he
      rw [hxd] at hw
      have htt : t' = t := by
        by_contra hne
        exact Finset.disjoint_left.mp (P.window_disjoint hne) hw (P.cut_mem_window t)
      rw [htt] at he
      obtain ⟨f₀, hf₀, hf₀d, hf₀1⟩ := (hYa t).1.2.1
      have hd : dom (x (P.c t)) = dom f₀.1 := by rw [hxd, hf₀d]
      have heq := injOn_dom_of_isArcSet (hYa t).1.1 he hf₀ hd
      have h1 := congrArg Prod.fst heq
      simp only at h1
      rw [h1, hf₀1]
    have harc : ∀ t, arcOf dom P x t = Y t := by
      intro t
      unfold arcOf
      rw [hxX]
      exact arc_eq_of_biUnion (fun t => (hYa t).1.1) t
    refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, ?_, fun t => ?_⟩, hxX⟩
    · rw [hproj]
      exact hQ
    · rw [harc t]
      exact (hYa t).2
  · intro hX
    obtain ⟨x, hxQ, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨hx, hQ, hφ⟩ := Finset.mem_filter.mp hxQ
    have hxd := dom_of_mem_cycles hA hx
    set y : ZMod m → V := fun t => x (P.c t) with hydef
    have hcy : ∀ t, cdom dom P (y t) = t := fun t => cdom_eq (hxd (P.c t)).symm
    set Y : ZMod m → Finset (V × V) := fun t => arcOf dom P x t with hYdef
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
    have hy : y ∈ cycles (cdom dom P) (centerF dom P A φ) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcy 0, fun t => ?_⟩
      exact mem_centerF.mpr ⟨t, Y t, mem_arcSetsF.mpr ⟨hYa t, hφ t⟩⟩
    refine ⟨tupleSet y, by
        rw [hexp]
        exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hQ⟩, rfl⟩,
      fun b => arcOf dom P x (cdom dom P b.1), ?_, ?_⟩
    · intro b hb
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hb
      rw [hf, mem_arcSetsF]
      simp only
      rw [hcy t]
      exact ⟨hYa t, hφ t⟩
    · unfold tupleSet
      rw [Finset.image_biUnion]
      ext e
      rw [Finset.mem_biUnion]
      constructor
      · intro he
        obtain ⟨t, ht⟩ := P.exists_window (dom e.1)
        refine ⟨t, Finset.mem_univ _, ?_⟩
        simp only
        rw [hcy t]
        exact Finset.mem_filter.mpr ⟨he, ht⟩
      · rintro ⟨t, _, he⟩
        exact (Finset.mem_filter.mp he).1

/-- A value standing for the center cycles over the kept pairs that meet `Q`, with the kept fibers
substituted, stands for the cycles whose values at the cuts meet `Q` and whose arc set over every
window `φ` keeps. -/
theorem exp_subst_fiberF_filter [DecidableEq V] [Fintype V] [NeZero k] [NeZero m]
    (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) {t' : FVal (V × V)}
    (ht' : t'.Valid (fun b : V × V => cdom dom P b.1)) (Q : (ZMod m → V) → Prop)
    [DecidablePred Q]
    (hexp : t'.exp = ((cycles (cdom dom P) (centerF dom P A φ)).filter Q).image tupleSet) :
    (FVal.subst (fiberF dom P A φ) t').exp =
      ((cycles dom A).filter (fun x => Q (fun s => x (P.c s)) ∧
        ∀ t, φ t (arcOf dom P x t))).image tupleSet :=
  exp_subst_filter_of_exp hA exp_fiberF ht' Q hexp

/-- A kept fiber has size at most `2 k + 2` per kept arc set, plus one. -/
lemma size_fiberF_le [DecidableEq V] [NeZero k] (b : V × V) :
    (fiberF dom P A φ b).size ≤
      (2 * k + 2) * (arcSetsF dom P A φ (cdom dom P b.1) b.1 b.2).card + 1 := by
  unfold fiberF
  set S := arcSetsF dom P A φ (cdom dom P b.1) b.1 b.2 with hS
  have hX : ∀ X ∈ S, (FVal.prodList (X.toList.map FVal.leaf)).size ≤ 2 * k + 1 := by
    intro X hX
    have hk := card_le_of_isArcSet (mem_arcSetsF.mp hX).1.1
    calc (FVal.prodList (X.toList.map FVal.leaf)).size ≤ 2 * X.toList.length + 1 :=
          FVal.size_prodList_leaf_le _
      _ ≤ 2 * k + 1 := by rw [Finset.length_toList]; omega
  calc (FVal.sumOver S (fun X => FVal.prodList (X.toList.map FVal.leaf))).size
      ≤ S.card + 1 + ∑ X ∈ S, (FVal.prodList (X.toList.map FVal.leaf)).size :=
        FVal.size_sumOver_le _ _
    _ ≤ S.card + 1 + ∑ _X ∈ S, (2 * k + 1) := by
        have := Finset.sum_le_sum hX
        omega
    _ = (2 * k + 2) * S.card + 1 := by
        rw [Finset.sum_const, smul_eq_mul]
        ring

/-- The kept fibers substituted into a value cost at most twice its size plus `2 k + 2` per kept arc
set over the pairs. -/
theorem size_subst_fiberF_le [DecidableEq V] [Fintype V] [NeZero k] (t' : FVal (V × V)) :
    (FVal.subst (fiberF dom P A φ) t').size ≤ 2 * t'.size +
      (2 * k + 2) * ∑ b : V × V, (arcSetsF dom P A φ (cdom dom P b.1) b.1 b.2).card := by
  calc (FVal.subst (fiberF dom P A φ) t').size
      ≤ t'.size + ∑ b ∈ t'.leaves, (fiberF dom P A φ b).size := FVal.size_subst_le _ _
    _ ≤ t'.size + ∑ b ∈ t'.leaves,
          ((2 * k + 2) * (arcSetsF dom P A φ (cdom dom P b.1) b.1 b.2).card + 1) :=
        Nat.add_le_add_left (Finset.sum_le_sum (fun b _ => size_fiberF_le b)) _
    _ = t'.size + ((2 * k + 2) *
          ∑ b ∈ t'.leaves, (arcSetsF dom P A φ (cdom dom P b.1) b.1 b.2).card +
          t'.leaves.card) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ t'.size + ((2 * k + 2) *
          ∑ b : V × V, (arcSetsF dom P A φ (cdom dom P b.1) b.1 b.2).card + t'.size) := by
        have h4 : ∑ b ∈ t'.leaves, (arcSetsF dom P A φ (cdom dom P b.1) b.1 b.2).card ≤
            ∑ b : V × V, (arcSetsF dom P A φ (cdom dom P b.1) b.1 b.2).card :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ t'.leaves)
        exact Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul_left (2 * k + 2) h4)
          (FVal.card_leaves_le_size t')) _
    _ = 2 * t'.size + (2 * k + 2) *
          ∑ b : V × V, (arcSetsF dom P A φ (cdom dom P b.1) b.1 b.2).card := by ring

/-- Over all pairs, the kept arc sets number at most the arc sets over all windows. -/
lemma sum_card_arcSetsF_le [Fintype V] [NeZero m] :
    ∑ b : V × V, (arcSetsF dom P A φ (cdom dom P b.1) b.1 b.2).card ≤
      ∑ s, (arcsOver dom P A s).card :=
  (Finset.sum_le_sum (fun _ _ => Finset.card_filter_le _ _)).trans sum_card_arcSets_le

/-- A value of the center cycles over the kept pairs that meet `Q` gives a value of the cycles
whose values at the cuts meet `Q` and whose arc sets `φ` keeps, at size at most twice the center
value's plus `2 k + 2` per arc set over the windows. -/
theorem exists_cut_value_filterF [DecidableEq V] [Fintype V] [NeZero k] [NeZero m]
    (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) {t' : FVal (V × V)}
    (ht' : t'.Valid (fun b : V × V => cdom dom P b.1)) (Q : (ZMod m → V) → Prop)
    [DecidablePred Q]
    (hexp : t'.exp = ((cycles (cdom dom P) (centerF dom P A φ)).filter Q).image tupleSet) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom A).filter (fun x => Q (fun s => x (P.c s)) ∧
        ∀ t, φ t (arcOf dom P x t))).image tupleSet ∧
      t.size ≤ 2 * t'.size + (2 * k + 2) * ∑ s, (arcsOver dom P A s).card :=
  ⟨FVal.subst (fiberF dom P A φ) t', valid_subst_fiberF ht',
    exp_subst_fiberF_filter hA ht' Q hexp, (size_subst_fiberF_le t').trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ sum_card_arcSetsF_le) _)⟩

end CutValue

end BaseMonoidLattice
