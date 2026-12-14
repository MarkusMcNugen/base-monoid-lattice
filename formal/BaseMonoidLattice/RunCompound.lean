/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.TypedDiag

/-!
# Tops over a window glued from two run windows

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`. A top plan's window `tc` may run over a run plan's windows `0` and `1`,
through the run's middle cut. Its arc sets from `a` to `s` are then the unions of a run arc set
from `a` to some `b` and one from `b` to `s` (`isArcFrom_union`, `exists_split_of_isArcFrom`). Kept
by a predicate `φR` on both parts (`compPred`), they sum over the middles `b` the product of the two
kept run fibers (`glueVal`, `exp_glueVal`), and every such glued value shares those fibers. With the
glued values over window `tc` and the kept fibers elsewhere substituted into the diagonal value of
the pairs below a rank's top, the cycles whose top among the plan's cuts `0`, `1` and `3` is cut `0`
and whose run arc sets `φR` keeps have a value counting each middle once per pair `(a, s)` and each
run fiber once (`exists_compTop_value`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace FVal

variable {β : Type*} [DecidableEq β]

/-- The leaves of a union over a list are those of its members. -/
lemma leaves_sumList_subset : ∀ l : List (FVal β), (sumList l).leaves ⊆ l.toFinset.biUnion leaves
  | [] => by simp [sumList, leaves]
  | s :: l => by
      intro x hx
      change x ∈ s.leaves ∪ (sumList l).leaves at hx
      rcases Finset.mem_union.mp hx with h | h
      · exact Finset.mem_biUnion.mpr ⟨s, List.mem_toFinset.mpr List.mem_cons_self, h⟩
      · obtain ⟨t, ht, hxt⟩ := Finset.mem_biUnion.mp (leaves_sumList_subset l h)
        exact Finset.mem_biUnion.mpr
          ⟨t, List.mem_toFinset.mpr (List.mem_cons_of_mem s (List.mem_toFinset.mp ht)), hxt⟩

/-- The leaves of a union over a finite set are those of its members. -/
lemma leaves_sumOver_subset {γ : Type*} (S : Finset γ) (f : γ → FVal β) :
    (sumOver S f).leaves ⊆ S.biUnion (fun c => (f c).leaves) := by
  unfold sumOver
  intro x hx
  obtain ⟨t, ht, hxt⟩ := Finset.mem_biUnion.mp (leaves_sumList_subset _ hx)
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
  exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_toList.mp hc, hxt⟩

end FVal

namespace CutValue

section Leaves

variable {V : Type*} [DecidableEq V]

/-- The leaves of the diagonal value are pairs of `E`. -/
lemma leaves_diagVal_subset (E : Finset (V × V)) (κ : V → ZMod 4) (F : V × V → Prop)
    [DecidablePred F] : (diagVal E κ F).leaves ⊆ E := by
  have htwo : ∀ u v, (twoPath E u v).leaves ⊆ E := by
    intro u v r hr
    unfold twoPath at hr
    obtain ⟨q, hq, hr⟩ := Finset.mem_biUnion.mp (FVal.leaves_sumOver_subset _ _ hr)
    obtain ⟨hqE, -, hq2⟩ := mem_stepsVia.mp hq
    change r ∈ ({q} : Finset (V × V)) ∪ {(q.2, v)} at hr
    rcases Finset.mem_union.mp hr with h | h
    · rw [Finset.mem_singleton.mp h]
      exact hqE
    · rw [Finset.mem_singleton.mp h]
      exact hq2
  intro q hq
  unfold diagVal at hq
  obtain ⟨vu, -, hq⟩ := Finset.mem_biUnion.mp (FVal.leaves_sumOver_subset _ _ hq)
  change q ∈ (twoPath E vu.1 vu.2).leaves ∪ (twoPath E vu.2 vu.1).leaves at hq
  rcases Finset.mem_union.mp hq with h | h
  · exact htwo _ _ h
  · exact htwo _ _ h

end Leaves

section Glue

variable {V : Type*} [DecidableEq V] {k : ℕ} {dom : V → ZMod k} {A : Finset (V × V)}

omit [DecidableEq V] in
/-- An arc set's tuples at part of its positions form an arc set over that part. -/
lemma isArcSet_filter {W W' : Finset (ZMod k)} {Z : Finset (V × V)} (hZ : IsArcSet dom A W Z)
    (hW : W' ⊆ W) : IsArcSet dom A W' (Z.filter (fun e => dom e.1 ∈ W')) := by
  obtain ⟨hZA, huniq, -, hlink⟩ := hZ
  refine ⟨(Finset.filter_subset _ _).trans hZA, fun i hi => ?_,
    fun e he => (Finset.mem_filter.mp he).2,
    fun e he e' he' h => hlink e (Finset.mem_filter.mp he).1 e' (Finset.mem_filter.mp he').1 h⟩
  obtain ⟨e, ⟨he, hei⟩, heu⟩ := huniq i (hW hi)
  refine ⟨e, ⟨Finset.mem_filter.mpr ⟨he, hei ▸ hi⟩, hei⟩, ?_⟩
  rintro e' ⟨he', he'i⟩
  exact heu e' ⟨(Finset.mem_filter.mp he').1, he'i⟩

/-- Run arc sets over windows `0` and `1`, the first ending where the second starts, glue into an
arc set over both windows. -/
lemma isArcSet_union_of_isArcFrom (R : CutPlan k 4) {a b s : V} {X Y : Finset (V × V)}
    (hX : IsArcFrom dom R A 0 a b X) (hY : IsArcFrom dom R A 1 b s Y) :
    IsArcSet dom A (R.window 0 ∪ R.window 1) (X ∪ Y) := by
  have hd : Disjoint (R.window 0) (R.window 1) := R.window_disjoint (by decide)
  obtain ⟨hXs, hXu, hXp, hXl⟩ := hX.1
  obtain ⟨hYs, hYu, hYp, hYl⟩ := hY.1
  refine ⟨Finset.union_subset hXs hYs, fun i hi => ?_, fun e he => ?_, fun e he e' he' h => ?_⟩
  · rcases Finset.mem_union.mp hi with hi | hi
    · obtain ⟨e, ⟨he, hei⟩, heu⟩ := hXu i hi
      refine ⟨e, ⟨Finset.mem_union_left _ he, hei⟩, ?_⟩
      rintro e' ⟨he', he'i⟩
      rcases Finset.mem_union.mp he' with he' | he'
      · exact heu e' ⟨he', he'i⟩
      · exact absurd (he'i ▸ hYp e' he' : i ∈ R.window 1) (Finset.disjoint_left.mp hd hi)
    · obtain ⟨e, ⟨he, hei⟩, heu⟩ := hYu i hi
      refine ⟨e, ⟨Finset.mem_union_right _ he, hei⟩, ?_⟩
      rintro e' ⟨he', he'i⟩
      rcases Finset.mem_union.mp he' with he' | he'
      · exact absurd (he'i ▸ hXp e' he' : i ∈ R.window 0) (Finset.disjoint_right.mp hd hi)
      · exact heu e' ⟨he', he'i⟩
  · rcases Finset.mem_union.mp he with he | he
    · exact Finset.mem_union_left _ (hXp e he)
    · exact Finset.mem_union_right _ (hYp e he)
  · rcases Finset.mem_union.mp he with he | he <;> rcases Finset.mem_union.mp he' with he' | he'
    · exact hXl e he e' he' h
    · have hi' : dom e.1 + 1 ∈ R.window 1 := h ▸ hYp e' he'
      obtain ⟨-, hc⟩ := R.cross (hXp e he) hi' (by decide)
      obtain ⟨f, hf, hfd, hf2⟩ := hX.2.2
      obtain ⟨g, hg, hgd, hg1⟩ := hY.2.1
      have hef : e = f := injOn_dom_of_isArcSet hX.1 he hf (add_right_cancel (hc.trans hfd.symm))
      have he'g : e' = g := injOn_dom_of_isArcSet hY.1 he' hg
        ((h.trans hc).trans ((congrArg R.c (zero_add 1)).trans hgd.symm))
      rw [hef, he'g, hf2, hg1]
    · have hi' : dom e.1 + 1 ∈ R.window 0 := h ▸ hXp e' he'
      obtain ⟨h0, -⟩ := R.cross (hYp e he) hi' (by decide)
      exact absurd h0 (by decide)
    · exact hYl e he e' he' h

/-- A plan's window at a run's first cut, as long as the run's windows `0` and `1` together, is
their union. -/
lemma window_eq_union {P R : CutPlan k 4} {tc : ZMod 4} (hc : P.c tc = R.c 0)
    (hl : P.len tc = R.len 0 + R.len 1) : P.window tc = R.window 0 ∪ R.window 1 := by
  have hn : R.c 0 + (R.len 0 : ZMod k) = R.c 1 := by
    rw [R.next 0, zero_add]
  ext i
  rw [Finset.mem_union, P.mem_window, R.mem_window, R.mem_window, hc, hl]
  constructor
  · rintro ⟨r, hr, rfl⟩
    by_cases h : r < R.len 0
    · exact Or.inl ⟨r, h, rfl⟩
    · refine Or.inr ⟨r - R.len 0, by omega, ?_⟩
      rw [← hn, add_assoc, ← Nat.cast_add, Nat.add_sub_of_le (by omega)]
  · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    · exact ⟨r, by omega, rfl⟩
    · refine ⟨R.len 0 + r, by omega, ?_⟩
      rw [← hn, Nat.cast_add, add_assoc]

/-- A plan's cut after a window covering a run's windows `0` and `1` is the run's cut `2`. -/
lemma cut_succ_eq {P R : CutPlan k 4} {tc : ZMod 4} (hc : P.c tc = R.c 0)
    (hl : P.len tc = R.len 0 + R.len 1) : P.c (tc + 1) = R.c 2 := by
  rw [← P.next tc, hc, hl, Nat.cast_add, ← add_assoc, R.next 0, zero_add, R.next 1]
  exact congrArg R.c (by decide)

/-- Glued at `b`, run arc sets from `a` and to `s` form an arc set from `a` to `s` over a plan's
window covering the two run windows. -/
lemma isArcFrom_union {P R : CutPlan k 4} {tc : ZMod 4} (hc : P.c tc = R.c 0)
    (hl : P.len tc = R.len 0 + R.len 1) {a b s : V} {X Y : Finset (V × V)}
    (hX : IsArcFrom dom R A 0 a b X) (hY : IsArcFrom dom R A 1 b s Y) :
    IsArcFrom dom P A tc a s (X ∪ Y) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [window_eq_union hc hl]
    exact isArcSet_union_of_isArcFrom R hX hY
  · obtain ⟨e, he, hed, he1⟩ := hX.2.1
    exact ⟨e, Finset.mem_union_left _ he, hed.trans hc.symm, he1⟩
  · obtain ⟨e, he, hed, he2⟩ := hY.2.2
    refine ⟨e, Finset.mem_union_right _ he, ?_, he2⟩
    rw [hed, cut_succ_eq hc hl]
    exact congrArg R.c (by decide)

/-- An arc set from `a` to `s` over a plan's window covering a run's windows `0` and `1` is glued,
at its value `b` at the run's middle cut, from its parts over the two run windows. -/
lemma exists_split_of_isArcFrom {P R : CutPlan k 4} {tc : ZMod 4} (hc : P.c tc = R.c 0)
    (hl : P.len tc = R.len 0 + R.len 1) {a s : V} {Z : Finset (V × V)}
    (hZ : IsArcFrom dom P A tc a s Z) :
    ∃ b, IsArcFrom dom R A 0 a b (Z.filter (fun e => dom e.1 ∈ R.window 0)) ∧
      IsArcFrom dom R A 1 b s (Z.filter (fun e => dom e.1 ∈ R.window 1)) ∧
      Z.filter (fun e => dom e.1 ∈ R.window 0) ∪ Z.filter (fun e => dom e.1 ∈ R.window 1) = Z := by
  have hZa : IsArcSet dom A (R.window 0 ∪ R.window 1) Z := by
    rw [← window_eq_union hc hl]
    exact hZ.1
  have h1 : R.c (0 + 1) = R.c 1 := congrArg R.c (zero_add 1)
  have h2 : R.c (1 + 1) = R.c 2 := congrArg R.c (by decide)
  obtain ⟨g, ⟨hg, hgd⟩, -⟩ := hZa.2.1 (R.c 1) (Finset.mem_union_right _ (R.cut_mem_window 1))
  refine ⟨g.1, ⟨isArcSet_filter hZa Finset.subset_union_left, ?_, ?_⟩,
    ⟨isArcSet_filter hZa Finset.subset_union_right, ?_, ?_⟩, ?_⟩
  · obtain ⟨e, he, hed, he1⟩ := hZ.2.1
    refine ⟨e, Finset.mem_filter.mpr ⟨he, ?_⟩, hed.trans hc, he1⟩
    rw [hed, hc]
    exact R.cut_mem_window 0
  · have hm : R.c (0 + 1) - 1 ∈ R.window 0 ∪ R.window 1 :=
      Finset.mem_union_left _ (R.pred_cut_mem_window 0)
    obtain ⟨f, ⟨hf, hfd⟩, -⟩ := hZa.2.1 _ hm
    refine ⟨f, Finset.mem_filter.mpr ⟨hf, ?_⟩, ?_, ?_⟩
    · rw [hfd]
      exact R.pred_cut_mem_window 0
    · rw [hfd, sub_add_cancel]
    · refine (hZa.2.2.2 f hf g hg ?_).symm
      rw [hgd, hfd, sub_add_cancel, h1]
  · refine ⟨g, Finset.mem_filter.mpr ⟨hg, ?_⟩, hgd, rfl⟩
    rw [hgd]
    exact R.cut_mem_window 1
  · obtain ⟨e, he, hed, he2⟩ := hZ.2.2
    have hed' : dom e.1 + 1 = R.c (1 + 1) := by rw [hed, cut_succ_eq hc hl, h2]
    refine ⟨e, Finset.mem_filter.mpr ⟨he, ?_⟩, hed', he2⟩
    rw [eq_sub_of_add_eq hed']
    exact R.pred_cut_mem_window 1
  · rw [← Finset.filter_or]
    exact Finset.filter_true_of_mem (fun e he => Finset.mem_union.mp (hZa.2.2.1 e he))

/-- A glued arc set's tuples over the run's window `0` are its first part. -/
lemma filter_union_window0 (R : CutPlan k 4) {X Y : Finset (V × V)}
    (hX : IsArcSet dom A (R.window 0) X) (hY : IsArcSet dom A (R.window 1) Y) :
    (X ∪ Y).filter (fun e => dom e.1 ∈ R.window 0) = X := by
  rw [Finset.filter_union, Finset.filter_true_of_mem (fun e he => hX.2.2.1 e he),
    Finset.filter_false_of_mem (fun e he h => Finset.disjoint_left.mp
      (R.window_disjoint (by decide : (1 : ZMod 4) ≠ 0)) (hY.2.2.1 e he) h),
    Finset.union_empty]

/-- A glued arc set's tuples over the run's window `1` are its second part. -/
lemma filter_union_window1 (R : CutPlan k 4) {X Y : Finset (V × V)}
    (hX : IsArcSet dom A (R.window 0) X) (hY : IsArcSet dom A (R.window 1) Y) :
    (X ∪ Y).filter (fun e => dom e.1 ∈ R.window 1) = Y := by
  rw [Finset.filter_union, Finset.filter_false_of_mem (fun e he h => Finset.disjoint_left.mp
      (R.window_disjoint (by decide : (0 : ZMod 4) ≠ 1)) (hX.2.2.1 e he) h),
    Finset.filter_true_of_mem (fun e he => hY.2.2.1 e he), Finset.empty_union]

omit [DecidableEq V] in
/-- Over one window, distinct pairs have distinct arc sets, so over any pairs they number at most
the window's arc sets. -/
lemma sum_card_arcSets_window_le {m : ℕ} (P : CutPlan k m) (t : ZMod m) (S : Finset (V × V)) :
    ∑ q ∈ S, (arcSets dom P A t q.1 q.2).card ≤ (arcsOver dom P A t).card := by
  classical
  have hdisj : Set.PairwiseDisjoint (S : Set (V × V)) (fun q => arcSets dom P A t q.1 q.2) := by
    intro b _ b' _ hbb
    rw [Function.onFun, Finset.disjoint_left]
    intro X hX hX'
    obtain ⟨h1, h2⟩ := eq_of_isArcFrom (mem_arcSets.mp hX) (mem_arcSets.mp hX')
    exact hbb (Prod.ext h1 h2)
  rw [← Finset.card_biUnion hdisj]
  apply Finset.card_le_card
  intro X hX
  obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp hX
  have hXa := mem_arcSets.mp hb
  unfold arcsOver
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨hXa.1.1, hXa.1⟩

omit [DecidableEq V] in
/-- A kept arc set from `u` places `u` at its window's cut. -/
lemma cdom_of_arcSetsF_nonempty (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) {m : ℕ} {P : CutPlan k m}
    {φ : ZMod m → Finset (V × V) → Prop} [∀ t, DecidablePred (φ t)] {t : ZMod m} {u u' : V}
    (h : (arcSetsF dom P A φ t u u').Nonempty) : cdom dom P u = t := by
  obtain ⟨X, hX⟩ := h
  exact cdom_eq (dom_of_isArcFrom hA (mem_arcSetsF.mp hX).1).1.symm

/-- The kept fibers of pairs joined by kept arc sets over one window have at most `2 k + 3` nodes
per arc set over the window. -/
lemma card_biUnion_nodes_fiberF_le [NeZero k] (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) {m : ℕ}
    (P : CutPlan k m) (φ : ZMod m → Finset (V × V) → Prop) [∀ t, DecidablePred (φ t)]
    (t : ZMod m) (S : Finset (V × V)) (hS : ∀ r ∈ S, (arcSetsF dom P A φ t r.1 r.2).Nonempty) :
    (S.biUnion (fun r => (fiberF dom P A φ r).nodes)).card ≤
      (2 * k + 3) * (arcsOver dom P A t).card := by
  calc (S.biUnion (fun r => (fiberF dom P A φ r).nodes)).card
      ≤ ∑ r ∈ S, (fiberF dom P A φ r).nodes.card := Finset.card_biUnion_le
    _ ≤ ∑ r ∈ S, (2 * k + 3) * (arcSets dom P A t r.1 r.2).card := by
        refine Finset.sum_le_sum fun r hr => ?_
        have h1 := size_fiberF_le (dom := dom) (P := P) (A := A) (φ := φ) r
        rw [cdom_of_arcSetsF_nonempty hA (hS r hr)] at h1
        have h2 : (arcSetsF dom P A φ t r.1 r.2).card ≤ (arcSets dom P A t r.1 r.2).card :=
          Finset.card_filter_le _ _
        have h3 : 0 < (arcSetsF dom P A φ t r.1 r.2).card := Finset.card_pos.mpr (hS r hr)
        have h4 := Nat.mul_le_mul_left (2 * k + 2) h2
        change (fiberF dom P A φ r).size ≤ _
        nlinarith
    _ = (2 * k + 3) * ∑ r ∈ S, (arcSets dom P A t r.1 r.2).card := by rw [Finset.mul_sum]
    _ ≤ (2 * k + 3) * (arcsOver dom P A t).card :=
        Nat.mul_le_mul_left _ (sum_card_arcSets_window_le P t S)

end Glue

section Compound

variable {V : Type*} [DecidableEq V] {k : ℕ} {dom : V → ZMod k} {A : Finset (V × V)}

variable (dom) in
/-- On a top plan's windows: over window `tc`, the arc sets whose parts over a run plan's windows
`0` and `1` `φR` keeps; every arc set elsewhere. -/
def compPred (R : CutPlan k 4) (tc : ZMod 4) (φR : ZMod 4 → Finset (V × V) → Prop) (t : ZMod 4)
    (Z : Finset (V × V)) : Prop :=
  t = tc → φR 0 (Z.filter (fun e => dom e.1 ∈ R.window 0)) ∧
    φR 1 (Z.filter (fun e => dom e.1 ∈ R.window 1))

instance (R : CutPlan k 4) (tc : ZMod 4) (φR : ZMod 4 → Finset (V × V) → Prop)
    [∀ t, DecidablePred (φR t)] (t : ZMod 4) : DecidablePred (compPred dom R tc φR t) :=
  fun Z => by
    unfold compPred
    infer_instance

variable [Fintype V]

variable (dom A) in
/-- The middles joining a kept arc set over a run plan's window `0` from `a` to a kept one over its
window `1` to `s`. -/
noncomputable def midSet (R : CutPlan k 4) (φR : ZMod 4 → Finset (V × V) → Prop)
    [∀ t, DecidablePred (φR t)] (a s : V) : Finset V :=
  Finset.univ.filter (fun b => (arcSetsF dom R A φR 0 a b).Nonempty ∧
    (arcSetsF dom R A φR 1 b s).Nonempty)

variable (dom A) in
/-- The product of the kept run fibers from `q.1` to `b` and from `b` to `q.2`. -/
noncomputable def glueTerm (R : CutPlan k 4) (φR : ZMod 4 → Finset (V × V) → Prop)
    [∀ t, DecidablePred (φR t)] (q : V × V) (b : V) : FVal (V × V) :=
  FVal.mul (fiberF dom R A φR (q.1, b)) (fiberF dom R A φR (b, q.2))

variable (dom A) in
/-- The kept arc sets from `q.1` to `q.2` over a run plan's windows `0` and `1`, summed over their
middles. -/
noncomputable def glueVal (R : CutPlan k 4) (φR : ZMod 4 → Finset (V × V) → Prop)
    [∀ t, DecidablePred (φR t)] (q : V × V) : FVal (V × V) :=
  FVal.sumOver (midSet dom A R φR q.1 q.2) (glueTerm dom A R φR q)

variable (dom A) in
/-- A top plan's replacing values: glued over its window `tc`, its kept fibers elsewhere. -/
noncomputable def compFiber (P R : CutPlan k 4) (tc : ZMod 4)
    (φR : ZMod 4 → Finset (V × V) → Prop) [∀ t, DecidablePred (φR t)] (q : V × V) :
    FVal (V × V) :=
  if cdom dom P q.1 = tc then glueVal dom A R φR q else fiberF dom P A (compPred dom R tc φR) q

variable {φR : ZMod 4 → Finset (V × V) → Prop} [∀ t, DecidablePred (φR t)]

omit [DecidableEq V] in
lemma mem_midSet {R : CutPlan k 4} {a s b : V} :
    b ∈ midSet dom A R φR a s ↔
      (arcSetsF dom R A φR 0 a b).Nonempty ∧ (arcSetsF dom R A φR 1 b s).Nonempty := by
  unfold midSet
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- Over a kept middle, the glued product stands for the unions of the two kept run arc sets. -/
lemma mem_exp_glueTerm (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) {R : CutPlan k 4} {q : V × V}
    {b : V} (hb : b ∈ midSet dom A R φR q.1 q.2) {Z : Finset (V × V)} :
    Z ∈ (glueTerm dom A R φR q b).exp ↔ ∃ X ∈ arcSetsF dom R A φR 0 q.1 b,
      ∃ Y ∈ arcSetsF dom R A φR 1 b q.2, X ∪ Y = Z := by
  obtain ⟨hab, hbs⟩ := mem_midSet.mp hb
  unfold glueTerm
  rw [FVal.exp_mul, Finset.mem_image₂, exp_fiberF, exp_fiberF]
  dsimp only
  rw [cdom_of_arcSetsF_nonempty hA hab, cdom_of_arcSetsF_nonempty hA hbs]

/-- The glued value stands for the arc sets from `q.1` to `q.2` over a plan's window covering the
run's windows `0` and `1` whose two run parts `φR` keeps. -/
theorem exp_glueVal (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) {P R : CutPlan k 4} {tc : ZMod 4}
    (hc : P.c tc = R.c 0) (hl : P.len tc = R.len 0 + R.len 1) (q : V × V) :
    (glueVal dom A R φR q).exp = arcSetsF dom P A (compPred dom R tc φR) tc q.1 q.2 := by
  ext Z
  rw [glueVal, FVal.mem_exp_sumOver, mem_arcSetsF]
  constructor
  · rintro ⟨b, hb, hZ⟩
    obtain ⟨X, hX, Y, hY, rfl⟩ := (mem_exp_glueTerm hA hb).mp hZ
    obtain ⟨hXa, hXφ⟩ := mem_arcSetsF.mp hX
    obtain ⟨hYa, hYφ⟩ := mem_arcSetsF.mp hY
    refine ⟨isArcFrom_union hc hl hXa hYa, ?_⟩
    intro _
    rw [filter_union_window0 R hXa.1 hYa.1, filter_union_window1 R hXa.1 hYa.1]
    exact ⟨hXφ, hYφ⟩
  · rintro ⟨hZa, hZφ⟩
    obtain ⟨b, hX, hY, hZ⟩ := exists_split_of_isArcFrom hc hl hZa
    obtain ⟨hφ0, hφ1⟩ := hZφ rfl
    have hXF : Z.filter (fun e => dom e.1 ∈ R.window 0) ∈ arcSetsF dom R A φR 0 q.1 b :=
      mem_arcSetsF.mpr ⟨hX, hφ0⟩
    have hYF : Z.filter (fun e => dom e.1 ∈ R.window 1) ∈ arcSetsF dom R A φR 1 b q.2 :=
      mem_arcSetsF.mpr ⟨hY, hφ1⟩
    have hb : b ∈ midSet dom A R φR q.1 q.2 := mem_midSet.mpr ⟨⟨_, hXF⟩, ⟨_, hYF⟩⟩
    exact ⟨b, hb, (mem_exp_glueTerm hA hb).mpr ⟨_, hXF, _, hYF, hZ⟩⟩

/-- The glued value is valid for the positions of its tuples' first values. -/
theorem valid_glueVal (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) (R : CutPlan k 4) (q : V × V) :
    (glueVal dom A R φR q).Valid (fun e : V × V => dom e.1) := by
  unfold glueVal
  apply FVal.valid_sumOver
  · intro b hb
    refine FVal.valid_mul.mpr ⟨valid_fiberF _, valid_fiberF _, fun X hX Y hY => ?_⟩
    obtain ⟨hab, hbs⟩ := mem_midSet.mp hb
    rw [exp_fiberF] at hX hY
    dsimp only at hX hY
    rw [cdom_of_arcSetsF_nonempty hA hab] at hX
    rw [cdom_of_arcSetsF_nonempty hA hbs] at hY
    rw [Finset.disjoint_left]
    intro i hiX hiY
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hiX
    obtain ⟨e', he', he'e⟩ := Finset.mem_image.mp hiY
    have h0 : dom e.1 ∈ R.window 0 := (mem_arcSetsF.mp hX).1.1.2.2.1 e he
    have h1 : dom e'.1 ∈ R.window 1 := (mem_arcSetsF.mp hY).1.1.2.2.1 e' he'
    rw [he'e] at h1
    exact Finset.disjoint_left.mp (R.window_disjoint (by decide)) h0 h1
  · intro b hb b' hb' hbb
    rw [Finset.disjoint_left]
    intro Z hZ hZ'
    obtain ⟨X, hX, Y, hY, rfl⟩ := (mem_exp_glueTerm hA hb).mp hZ
    obtain ⟨X', hX', Y', hY', hXY⟩ := (mem_exp_glueTerm hA hb').mp hZ'
    have hXa := (mem_arcSetsF.mp hX).1
    have hYa := (mem_arcSetsF.mp hY).1
    have hXa' := (mem_arcSetsF.mp hX').1
    have hYa' := (mem_arcSetsF.mp hY').1
    have hXX : X' = X := by
      rw [← filter_union_window0 R hXa'.1 hYa'.1, hXY, filter_union_window0 R hXa.1 hYa.1]
    rw [hXX] at hXa'
    exact hbb (eq_of_isArcFrom hXa hXa').2

theorem exp_compFiber (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) {P R : CutPlan k 4} {tc : ZMod 4}
    (hc : P.c tc = R.c 0) (hl : P.len tc = R.len 0 + R.len 1) (q : V × V) :
    (compFiber dom A P R tc φR q).exp =
      arcSetsF dom P A (compPred dom R tc φR) (cdom dom P q.1) q.1 q.2 := by
  unfold compFiber
  split_ifs with h
  · rw [exp_glueVal hA hc hl, h]
  · exact exp_fiberF q

theorem valid_compFiber (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) (P R : CutPlan k 4) (tc : ZMod 4)
    (q : V × V) : (compFiber dom A P R tc φR q).Valid (fun e : V × V => dom e.1) := by
  unfold compFiber
  split_ifs
  · exact valid_glueVal hA R q
  · exact valid_fiberF q

omit [DecidableEq V] in
/-- A pair joined over the glued window has a middle. -/
lemma card_midSet_pos (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) {P R : CutPlan k 4} {tc : ZMod 4}
    (hc : P.c tc = R.c 0) (hl : P.len tc = R.len 0 + R.len 1) {q : V × V}
    (hq : (arcSetsF dom P A (compPred dom R tc φR) tc q.1 q.2).Nonempty) :
    0 < (midSet dom A R φR q.1 q.2).card := by
  classical
  obtain ⟨Z, hZ⟩ := hq
  rw [← exp_glueVal hA hc hl q, glueVal, FVal.mem_exp_sumOver] at hZ
  obtain ⟨b, hb, -⟩ := hZ
  exact Finset.card_pos.mpr ⟨b, hb⟩

/-- The glued values of any pairs have at most two nodes per middle of each pair and one per
pair, besides the run fibers' nodes: at most `2 k + 3` per arc set over the two run windows. -/
theorem card_biUnion_nodes_glueVal_le [NeZero k] (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1)
    (R : CutPlan k 4) (S : Finset (V × V)) :
    (S.biUnion (fun q => (glueVal dom A R φR q).nodes)).card ≤
      ∑ q ∈ S, (2 * (midSet dom A R φR q.1 q.2).card + 1) +
        (2 * k + 3) * (arcsOver dom R A 0).card + (2 * k + 3) * (arcsOver dom R A 1).card := by
  set T0 := S.biUnion (fun q => (midSet dom A R φR q.1 q.2).image (fun b => (q.1, b))) with hT0
  set T1 := S.biUnion (fun q => (midSet dom A R φR q.1 q.2).image (fun b => (b, q.2))) with hT1
  set H := S.biUnion (fun q => FVal.spineOver (midSet dom A R φR q.1 q.2) (glueTerm dom A R φR q) ∪
    (midSet dom A R φR q.1 q.2).image (glueTerm dom A R φR q)) with hH
  have hsub : S.biUnion (fun q => (glueVal dom A R φR q).nodes) ⊆
      H ∪ T0.biUnion (fun r => (fiberF dom R A φR r).nodes) ∪
        T1.biUnion (fun r => (fiberF dom R A φR r).nodes) := by
    intro x hx
    obtain ⟨q, hq, hxq⟩ := Finset.mem_biUnion.mp hx
    unfold glueVal at hxq
    rcases Finset.mem_union.mp (FVal.nodes_sumOver_subset _ _ hxq) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
        ⟨q, hq, Finset.mem_union_left _ h⟩))
    · obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.mp h
      change x ∈ insert (glueTerm dom A R φR q b) ((fiberF dom R A φR (q.1, b)).nodes ∪
        (fiberF dom R A φR (b, q.2)).nodes) at hxb
      rcases Finset.mem_insert.mp hxb with rfl | hxb
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨q, hq, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb)⟩))
      · rcases Finset.mem_union.mp hxb with hxb | hxb
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨(q.1, b), Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_image_of_mem _ hb⟩, hxb⟩))
        · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨(b, q.2), Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_image_of_mem _ hb⟩, hxb⟩)
  have hHc : H.card ≤ ∑ q ∈ S, (2 * (midSet dom A R φR q.1 q.2).card + 1) := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun q _ => ?_)
    have h1 := FVal.card_spineOver_le (midSet dom A R φR q.1 q.2) (glueTerm dom A R φR q)
    have h2 := Finset.card_image_le (s := midSet dom A R φR q.1 q.2) (f := glueTerm dom A R φR q)
    have h3 := Finset.card_union_le
      (FVal.spineOver (midSet dom A R φR q.1 q.2) (glueTerm dom A R φR q))
      ((midSet dom A R φR q.1 q.2).image (glueTerm dom A R φR q))
    omega
  have hT0c : (T0.biUnion (fun r => (fiberF dom R A φR r).nodes)).card ≤
      (2 * k + 3) * (arcsOver dom R A 0).card := by
    refine card_biUnion_nodes_fiberF_le hA R φR 0 T0 fun r hr => ?_
    obtain ⟨q, _, hr⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hr
    exact (mem_midSet.mp hb).1
  have hT1c : (T1.biUnion (fun r => (fiberF dom R A φR r).nodes)).card ≤
      (2 * k + 3) * (arcsOver dom R A 1).card := by
    refine card_biUnion_nodes_fiberF_le hA R φR 1 T1 fun r hr => ?_
    obtain ⟨q, _, hr⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hr
    exact (mem_midSet.mp hb).2
  have hc := Finset.card_le_card hsub
  have hu1 := Finset.card_union_le (H ∪ T0.biUnion (fun r => (fiberF dom R A φR r).nodes))
    (T1.biUnion (fun r => (fiberF dom R A φR r).nodes))
  have hu2 := Finset.card_union_le H (T0.biUnion (fun r => (fiberF dom R A φR r).nodes))
  omega

/-- The replacing values of kept pairs: at most `2 k + 3` nodes per arc set over each window but
`tc`, besides the glued values' nodes. -/
theorem card_biUnion_nodes_compFiber_le [NeZero k] (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1)
    {P R : CutPlan k 4} {tc : ZMod 4} {U1 : ℕ}
    (hU : ∀ t, t ≠ tc → (arcsOver dom P A t).card ≤ U1) (S : Finset (V × V))
    (hS : S ⊆ centerF dom P A (compPred dom R tc φR)) :
    (S.biUnion (fun q => (compFiber dom A P R tc φR q).nodes)).card ≤
      3 * ((2 * k + 3) * U1) + ((S.filter (fun q => cdom dom P q.1 = tc)).biUnion
        (fun q => (glueVal dom A R φR q).nodes)).card := by
  set S3 := S.filter (fun q => cdom dom P q.1 = tc) with hS3
  set F1 : ZMod 4 → Finset (FVal (V × V)) := fun t =>
    (S.filter (fun q => cdom dom P q.1 = t)).biUnion
      (fun q => (fiberF dom P A (compPred dom R tc φR) q).nodes) with hF1
  have hsub : S.biUnion (fun q => (compFiber dom A P R tc φR q).nodes) ⊆
      (Finset.univ.erase tc).biUnion F1 ∪ S3.biUnion (fun q => (glueVal dom A R φR q).nodes) := by
    intro x hx
    obtain ⟨q, hq, hxq⟩ := Finset.mem_biUnion.mp hx
    unfold compFiber at hxq
    split_ifs at hxq with h
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨q, Finset.mem_filter.mpr ⟨hq, h⟩, hxq⟩)
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨cdom dom P q.1,
        Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩,
        Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, rfl⟩, hxq⟩⟩)
  have hF1c : ∀ t ∈ Finset.univ.erase tc, (F1 t).card ≤ (2 * k + 3) * U1 := by
    intro t ht
    refine (card_biUnion_nodes_fiberF_le hA P _ t _ fun r hr => ?_).trans
      (Nat.mul_le_mul_left _ (hU t (Finset.mem_erase.mp ht).1))
    obtain ⟨hrS, hrt⟩ := Finset.mem_filter.mp hr
    obtain ⟨t', ht'⟩ := mem_centerF.mp (hS hrS)
    rw [← hrt, cdom_of_arcSetsF_nonempty hA ht']
    exact ht'
  have h1 : ((Finset.univ.erase tc).biUnion F1).card ≤ 3 * ((2 * k + 3) * U1) := by
    calc ((Finset.univ.erase tc).biUnion F1).card
        ≤ ∑ t ∈ Finset.univ.erase tc, (F1 t).card := Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ Finset.univ.erase tc, (2 * k + 3) * U1 := Finset.sum_le_sum hF1c
      _ = 3 * ((2 * k + 3) * U1) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            ZMod.card, smul_eq_mul]
  have h2 := Finset.card_le_card hsub
  have h3 := Finset.card_union_le ((Finset.univ.erase tc).biUnion F1)
    (S3.biUnion (fun q => (glueVal dom A R φR q).nodes))
  omega

end Compound

section Top

variable {V : Type*} [LinearOrder V] [Fintype V] {k : ℕ} [NeZero k] {dom : V → ZMod k}
  {A : Finset (V × V)}

/-- The size bound of a top over a glued window: `B0` and `B2` bound the two-step paths from
positions `0` and `2`, `U1` the arc sets over every window but the glued one and over the two run
windows, and `Tri` the middles over all pairs. -/
def compBound (k U1 Tri B0 B2 : ℕ) : ℕ :=
  1 + 6 * B0 + 2 * B2 + 5 * ((2 * k + 3) * U1) + 3 * U1 + 4 * Tri

/-- The cycles whose values at a plan's cuts `1` and `3` rank below their value at cut `0`, and
whose arc sets over a run plan's windows `0` and `1`, which the plan's window `tc` covers, `φR`
keeps, have a value of size at most `compBound k U1 Tri B0 B2`. -/
theorem exists_compTop_value (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) (P R : CutPlan k 4)
    {tc : ZMod 4} (hc : P.c tc = R.c 0) (hl : P.len tc = R.len 0 + R.len 1)
    (φR : ZMod 4 → Finset (V × V) → Prop) [∀ t, DecidablePred (φR t)] (τ : V → ℕ)
    {U1 Tri B0 B2 : ℕ} (hU : ∀ t, t ≠ tc → (arcsOver dom P A t).card ≤ U1)
    (hR0 : (arcsOver dom R A 0).card ≤ U1) (hR1 : (arcsOver dom R A 1).card ≤ U1)
    (hTri : ∑ q : V × V, (midSet dom A R φR q.1 q.2).card ≤ Tri)
    (hp0 : (pathsFrom (topE (centerF dom P A (compPred dom R tc φR)) (cdom dom P) τ)
      (cdom dom P) 0).card ≤ B0)
    (hp2 : (pathsFrom (topE (centerF dom P A (compPred dom R tc φR)) (cdom dom P) τ)
      (cdom dom P) 2).card ≤ B2) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom A).filter (fun x =>
        (Below τ (x (P.c 1)) (x (P.c 0)) ∧ Below τ (x (P.c 3)) (x (P.c 0))) ∧
          φR 0 (arcOf dom R x 0) ∧ φR 1 (arcOf dom R x 1))).image tupleSet ∧
      t.size ≤ compBound k U1 Tri B0 B2 := by
  set φP := compPred dom R tc φR with hφP
  set C := centerF dom P A φP with hC
  set E' := topE C (cdom dom P) τ with hE'
  have hCE : ∀ b ∈ C, cdom dom P b.2 = cdom dom P b.1 + 1 := fun b hb => cdom_centerF hA hb
  have hE'C : E' ⊆ C := topE_subset
  set t' := diagVal E' (cdom dom P) (fun _ : V × V => True) with ht'
  have hv' : t'.Valid (fun b : V × V => cdom dom P b.1) := valid_diagTopF _ hCE
  have hexp' : t'.exp = ((cycles (cdom dom P) C).filter
      (fun c => topQ τ c ∧ True)).image tupleSet := exp_diagTopF _ hCE
  have hfe : ∀ b, (compFiber dom A P R tc φR b).exp =
      arcSetsF dom P A φP (cdom dom P b.1) b.1 b.2 := exp_compFiber hA hc hl
  refine ⟨FVal.subst (compFiber dom A P R tc φR) t',
    valid_subst_of_exp hfe (valid_compFiber hA P R tc) hv', ?_, ?_⟩
  · rw [exp_subst_filter_of_exp hA hfe hv' _ hexp']
    congr 1
    apply Finset.filter_congr
    intro x _
    have hW := window_eq_union hc hl
    have harc : ∀ i : ZMod 4, i = 0 ∨ i = 1 →
        (arcOf dom P x tc).filter (fun e => dom e.1 ∈ R.window i) = arcOf dom R x i := by
      intro i hi
      unfold arcOf
      rw [Finset.filter_filter]
      apply Finset.filter_congr
      intro e _
      rw [hW]
      refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
      rcases hi with rfl | rfl
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ h
    have h0 := harc 0 (Or.inl rfl)
    have h1 := harc 1 (Or.inr rfl)
    constructor
    · rintro ⟨⟨htop, -⟩, hall⟩
      obtain ⟨hφ0, hφ1⟩ := hall tc rfl
      rw [h0] at hφ0
      rw [h1] at hφ1
      exact ⟨htop, hφ0, hφ1⟩
    · rintro ⟨htop, hφ0, hφ1⟩
      refine ⟨⟨htop, trivial⟩, fun t => ?_⟩
      intro ht
      rw [ht, h0, h1]
      exact ⟨hφ0, hφ1⟩
  · -- the nodes: the diagonal value's and the replacing values' of its leaves
    have hE'E : ∀ b ∈ E', cdom dom P b.2 = cdom dom P b.1 + 1 := fun b hb => hCE b (hE'C hb)
    have hsize : (FVal.subst (compFiber dom A P R tc φR) t').size ≤ t'.size +
        (E'.biUnion (fun q => (compFiber dom A P R tc φR q).nodes)).card := by
      calc (FVal.subst (compFiber dom A P R tc φR) t').nodes.card
          ≤ (t'.nodes.image (FVal.subst (compFiber dom A P R tc φR)) ∪
              t'.leaves.biUnion (fun b => (compFiber dom A P R tc φR b).nodes)).card :=
            Finset.card_le_card (FVal.nodes_subst_subset _ _)
        _ ≤ (t'.nodes.image (FVal.subst (compFiber dom A P R tc φR))).card +
              (t'.leaves.biUnion (fun b => (compFiber dom A P R tc φR b).nodes)).card :=
            Finset.card_union_le _ _
        _ ≤ t'.size + (E'.biUnion (fun q => (compFiber dom A P R tc φR q).nodes)).card :=
            Nat.add_le_add Finset.card_image_le (Finset.card_le_card
              (Finset.biUnion_subset_biUnion_of_subset_left _
                (leaves_diagVal_subset E' (cdom dom P) _)))
    have hdiag := size_diagVal_le (E := E') (κ := cdom dom P) (F := fun _ : V × V => True) hE'E
    have hD : ((diagPairs E' (cdom dom P)).filter (fun _ : V × V => True)).card ≤ B0 :=
      ((Finset.card_filter_le _ _).trans card_diagPairs_le).trans hp0
    -- the replacing values' nodes
    set E3 := E'.filter (fun q => cdom dom P q.1 = tc) with hE3
    have hnodes := card_biUnion_nodes_compFiber_le hA hU E' hE'C
    rw [← hE3] at hnodes
    have hglue := card_biUnion_nodes_glueVal_le (φR := φR) hA R E3
    have hmid : ∑ q ∈ E3, (midSet dom A R φR q.1 q.2).card ≤ Tri :=
      (Finset.sum_le_sum_of_subset (Finset.subset_univ E3)).trans hTri
    have hE3pos : ∀ q ∈ E3, 1 ≤ (midSet dom A R φR q.1 q.2).card := by
      intro q hq
      obtain ⟨hqE, hq3⟩ := Finset.mem_filter.mp hq
      obtain ⟨t, ht⟩ := mem_centerF.mp (hE'C hqE)
      rw [← cdom_of_arcSetsF_nonempty hA ht, hq3] at ht
      exact card_midSet_pos hA hc hl ht
    have hE3c : E3.card ≤ Tri := by
      calc E3.card = ∑ _q ∈ E3, 1 := Finset.card_eq_sum_ones _
        _ ≤ ∑ q ∈ E3, (midSet dom A R φR q.1 q.2).card := Finset.sum_le_sum hE3pos
        _ ≤ Tri := hmid
    have hsum3 : ∑ q ∈ E3, (2 * (midSet dom A R φR q.1 q.2).card + 1) ≤ 2 * Tri + E3.card := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one]
      omega
    -- the kept pairs off the glued window
    have hE1c : (E'.filter (fun q => cdom dom P q.1 ≠ tc)).card ≤ 3 * U1 := by
      have hcov : E'.filter (fun q => cdom dom P q.1 ≠ tc) ⊆ (Finset.univ.erase tc).biUnion
          (fun t => E'.filter (fun q => cdom dom P q.1 = t)) := by
        intro q hq
        obtain ⟨hqE, hqt⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_biUnion.mpr ⟨cdom dom P q.1, Finset.mem_erase.mpr ⟨hqt, Finset.mem_univ _⟩,
          Finset.mem_filter.mpr ⟨hqE, rfl⟩⟩
      have hwin : ∀ t ∈ Finset.univ.erase tc,
          (E'.filter (fun q => cdom dom P q.1 = t)).card ≤ U1 := by
        intro t ht
        have hpos : ∀ q ∈ E'.filter (fun q => cdom dom P q.1 = t),
            1 ≤ (arcSets dom P A t q.1 q.2).card := by
          intro q hq
          obtain ⟨hqE, hqt⟩ := Finset.mem_filter.mp hq
          obtain ⟨t', X, hX⟩ := mem_centerF.mp (hE'C hqE)
          have ht' : cdom dom P q.1 = t' := cdom_of_arcSetsF_nonempty hA ⟨X, hX⟩
          rw [← hqt, ht']
          exact Finset.card_pos.mpr ⟨X, mem_arcSets.mpr (mem_arcSetsF.mp hX).1⟩
        calc (E'.filter (fun q => cdom dom P q.1 = t)).card
            = ∑ _q ∈ E'.filter (fun q => cdom dom P q.1 = t), 1 := Finset.card_eq_sum_ones _
          _ ≤ ∑ q ∈ E'.filter (fun q => cdom dom P q.1 = t), (arcSets dom P A t q.1 q.2).card :=
              Finset.sum_le_sum hpos
          _ ≤ (arcsOver dom P A t).card := sum_card_arcSets_window_le P t _
          _ ≤ U1 := hU t (Finset.mem_erase.mp ht).1
      calc (E'.filter (fun q => cdom dom P q.1 ≠ tc)).card
          ≤ ((Finset.univ.erase tc).biUnion
              (fun t => E'.filter (fun q => cdom dom P q.1 = t))).card := Finset.card_le_card hcov
        _ ≤ ∑ t ∈ Finset.univ.erase tc, (E'.filter (fun q => cdom dom P q.1 = t)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _t ∈ Finset.univ.erase tc, U1 := Finset.sum_le_sum hwin
        _ = 3 * U1 := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
              ZMod.card, smul_eq_mul]
    have hE'c : E'.card ≤ 3 * U1 + Tri := by
      have h := Finset.card_filter_add_card_filter_not (s := E') (fun q => cdom dom P q.1 = tc)
      rw [← hE3] at h
      have h' : (E'.filter (fun q => ¬ cdom dom P q.1 = tc)).card ≤ 3 * U1 := hE1c
      omega
    have hR0' := Nat.mul_le_mul_left (2 * k + 3) hR0
    have hR1' := Nat.mul_le_mul_left (2 * k + 3) hR1
    change (FVal.subst (compFiber dom A P R tc φR) t').size ≤ compBound k U1 Tri B0 B2
    unfold compBound
    change t'.nodes.card ≤ _ at hdiag
    change (FVal.subst (compFiber dom A P R tc φR) t').size ≤ t'.nodes.card + _ at hsize
    omega

end Top

end CutValue

end BaseMonoidLattice
