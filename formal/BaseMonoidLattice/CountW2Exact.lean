/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.CountW2

/-!
# Theorem W's counter counts every hexagon of its product

`docs/MULTI_BASE_LATTICE.md`, appendix, Theorem W (`w2_count`). Over any set of tuples `A` (the
tuples live at `v`'s turn), the fat-forward product's hexagons at `v` are the paths
`v, y1, y2, z, x4, x5, v` through `A` whose first tuple is fat at `v`, counted here as a sum over
the five values (`prodCount`), the backward starts filtered by `keep` (all of them for the
fat-forward product, those thin at `v` for the thin-forward product read backward). The counter
sums, over the backward 2-paths `x4 -> x5 -> v`, the forward counts `f(z)` of the in-tuples of
`x4` it reads: all of them outside the rest class, those thin at `x4` in it; and for each rest
start `x5` and two-step value `y2` it adds `g(y2)` times the S paths of `(y2, x5)`
(`counted`). The two are equal (`prodCount_eq_counted`): the hexagon count factors along the path
into `g`, then `f`, then the reads at `x4`, and the rest class's reads fat at `x4` regroup by
`(y2, x5)`.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

variable {V : Type*} [LinearOrder V] [Fintype V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

open Classical in
/-- The fat-forward product's hexagons at `v` over `A`, by their five other values, the backward
start kept by `keep`. -/
noncomputable def prodCount (A : Finset (V × V)) (v : V) (keep : V → Prop) : ℕ :=
  ∑ x5, ∑ x4, ∑ z, ∑ y2, ∑ y1,
    (if (((v, y1) ∈ A ∧ G.FatOut (v, y1)) ∧ (y1, y2) ∈ A) ∧ ((y2, z) ∈ A ∧ ((z, x4) ∈ A ∧
      ((x4, x5) ∈ A ∧ ((x5, v) ∈ A ∧ keep x5)))) then 1 else 0)

open Classical in
/-- `g(y2)`: the paths `v, y1, y2` over `A` whose first tuple is fat at `v`. -/
noncomputable def gCount (A : Finset (V × V)) (v y2 : V) : ℕ :=
  ∑ y1, (if ((v, y1) ∈ A ∧ G.FatOut (v, y1)) ∧ (y1, y2) ∈ A then 1 else 0)

open Classical in
/-- `f(z)`: those paths on to `z`. -/
noncomputable def fCount (A : Finset (V × V)) (v z : V) : ℕ :=
  ∑ y2, (if (y2, z) ∈ A then G.gCount A v y2 else 0)

open Classical in
/-- `x5` is a rest start of `v` over `A`, kept. -/
def RestStart (A : Finset (V × V)) (v : V) (keep : V → Prop) (x5 : V) : Prop :=
  ((x5, v) ∈ A ∧ keep x5) ∧ ¬ G.FatIn (x5, v) ∧ G.FatOut (x5, v)

open Classical in
/-- The reads at `x4`: `f` over its in-tuples in `A`, all of them or (`thinOnly`) those thin at
`x4`. -/
noncomputable def readAt (A : Finset (V × V)) (v x4 : V) (thinOnly : Prop) : ℕ :=
  ∑ z, (if (z, x4) ∈ A ∧ (thinOnly → ¬ G.FatIn (z, x4)) then G.fCount A v z else 0)

open Classical in
/-- The S paths of `(y2, x5)` over `A`: `(z, x4)` with `(y2, z)`, `(z, x4)` fat at `x4` and
`(x4, x5)` thin at `x4`, all in `A`. -/
noncomputable def sigmaCount (A : Finset (V × V)) (y2 x5 : V) : ℕ :=
  ∑ z, ∑ x4, (if (y2, z) ∈ A ∧ ((z, x4) ∈ A ∧ G.FatIn (z, x4)) ∧
    ((x4, x5) ∈ A ∧ ¬ G.FatOut (x4, x5)) then 1 else 0)

open Classical in
/-- The counter's sum at `v`: over the backward 2-paths, the reads at `x4` (thin at `x4` only on
a rest 2-path), and over the rest starts and two-step values, `g` times the S paths. -/
noncomputable def counted (A : Finset (V × V)) (v : V) (keep : V → Prop) : ℕ :=
  (∑ x5, ∑ x4, (if (x4, x5) ∈ A ∧ ((x5, v) ∈ A ∧ keep x5) then
    G.readAt A v x4 (G.RestStart A v keep x5 ∧ ¬ G.FatOut (x4, x5)) else 0))
  + ∑ x5, (if G.RestStart A v keep x5 then
      ∑ y2, G.gCount A v y2 * G.sigmaCount A y2 x5 else 0)

open Classical in
/-- The hexagon count factored along the path: over the backward 2-paths, `f` summed over every
in-tuple of `x4`. -/
theorem prodCount_eq_reads (A : Finset (V × V)) (v : V) (keep : V → Prop) :
    G.prodCount A v keep = ∑ x5, ∑ x4, (if (x4, x5) ∈ A ∧ ((x5, v) ∈ A ∧ keep x5) then
      ∑ z, (if (z, x4) ∈ A then G.fCount A v z else 0) else 0) := by
  unfold prodCount
  apply Finset.sum_congr rfl
  intro x5 _
  apply Finset.sum_congr rfl
  intro x4 _
  have hy1 : ∀ z y2, ∑ y1, (if (((v, y1) ∈ A ∧ G.FatOut (v, y1)) ∧ (y1, y2) ∈ A) ∧
      ((y2, z) ∈ A ∧ ((z, x4) ∈ A ∧ ((x4, x5) ∈ A ∧ ((x5, v) ∈ A ∧ keep x5)))) then 1 else 0)
      = if (y2, z) ∈ A ∧ ((z, x4) ∈ A ∧ ((x4, x5) ∈ A ∧ ((x5, v) ∈ A ∧ keep x5))) then
        G.gCount A v y2 else 0 := by
    intro z y2
    by_cases hB : (y2, z) ∈ A ∧ ((z, x4) ∈ A ∧ ((x4, x5) ∈ A ∧ ((x5, v) ∈ A ∧ keep x5)))
    · simp only [hB, and_true, ↓reduceIte]
      rfl
    · simp only [hB, and_false, ↓reduceIte, Finset.sum_const_zero]
  have hy2 : ∀ z, ∑ y2, (if (y2, z) ∈ A ∧ ((z, x4) ∈ A ∧ ((x4, x5) ∈ A ∧
      ((x5, v) ∈ A ∧ keep x5))) then G.gCount A v y2 else 0)
      = if (z, x4) ∈ A ∧ ((x4, x5) ∈ A ∧ ((x5, v) ∈ A ∧ keep x5)) then G.fCount A v z else 0 := by
    intro z
    by_cases hB : (z, x4) ∈ A ∧ ((x4, x5) ∈ A ∧ ((x5, v) ∈ A ∧ keep x5))
    · simp only [hB, and_true, ↓reduceIte]
      rfl
    · simp only [hB, and_false, ↓reduceIte, Finset.sum_const_zero]
  simp only [hy1, hy2]
  by_cases hB : (x4, x5) ∈ A ∧ ((x5, v) ∈ A ∧ keep x5)
  · simp only [hB, and_true, ↓reduceIte]
  · simp only [hB, and_false, ↓reduceIte, Finset.sum_const_zero]

omit [LinearOrder V] [Fintype V] in
/-- A condition outside a sum goes inside it. -/
lemma ite_sum_zero {α : Type*} (s : Finset α) (P : Prop) [Decidable P] (f : α → ℕ) :
    (if P then ∑ i ∈ s, f i else 0) = ∑ i ∈ s, (if P then f i else 0) := by
  by_cases hp : P
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hp)]
    exact Finset.sum_congr rfl (fun i _ => (ite_eq_left_of_eq_true _ _ (eq_true hp)).symm)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hp)]
    exact (Finset.sum_eq_zero (fun i _ => ite_eq_right_of_eq_false _ _ (eq_false hp))).symm

omit [LinearOrder V] [Fintype V] in
/-- Two nested conditions are their conjunction. -/
lemma ite_ite_zero (P Q : Prop) [Decidable P] [Decidable Q] [Decidable (P ∧ Q)] (a : ℕ) :
    (if P then (if Q then a else 0) else 0) = if P ∧ Q then a else 0 := by
  by_cases hp : P
  · by_cases hq : Q
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hp), ite_eq_left_of_eq_true _ _ (eq_true hq),
        ite_eq_left_of_eq_true _ _ (eq_true ⟨hp, hq⟩)]
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hp), ite_eq_right_of_eq_false _ _ (eq_false hq),
        ite_eq_right_of_eq_false _ _ (eq_false (fun h => hq h.2))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hp),
      ite_eq_right_of_eq_false _ _ (eq_false (fun h => hp h.1))]

omit [LinearOrder V] [Fintype V] in
/-- Equivalent conditions select the same value. -/
lemma ite_congr_zero {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) (a : ℕ) :
    (if P then a else 0) = if Q then a else 0 := by
  by_cases hp : P
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hp), ite_eq_left_of_eq_true _ _ (eq_true (h.mp hp))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hp),
      ite_eq_right_of_eq_false _ _ (eq_false (fun hq => hp (h.mpr hq)))]

open Classical in
/-- At one backward 2-path, every in-tuple's read is the counter's read plus, on a rest 2-path,
the reads fat at `x4`. -/
lemma reads_split (A : Finset (V × V)) (v x4 : V) (R : Prop) [Decidable R] :
    ∑ z, (if (z, x4) ∈ A then G.fCount A v z else 0)
      = G.readAt A v x4 R + ∑ z, (if (z, x4) ∈ A ∧ (R ∧ G.FatIn (z, x4)) then G.fCount A v z
        else 0) := by
  unfold readAt
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  by_cases ha : (z, x4) ∈ A
  · by_cases hr : R
    · by_cases hf : G.FatIn (z, x4)
      · simp [ha, hr, hf]
      · simp [ha, hr, hf]
    · simp [ha, hr]
  · simp [ha]

open Classical in
/-- At a rest start `x5`, the reads fat at `x4` over its rest 2-paths regroup by two-step value:
`g(y2)` times the S paths of `(y2, x5)`. -/
lemma fat_reads_regroup (A : Finset (V × V)) (v x5 : V) :
    ∑ x4, (if (x4, x5) ∈ A then ∑ z, (if (z, x4) ∈ A ∧ (¬ G.FatOut (x4, x5) ∧ G.FatIn (z, x4))
      then G.fCount A v z else 0) else 0)
      = ∑ y2, G.gCount A v y2 * G.sigmaCount A y2 x5 := by
  unfold fCount sigmaCount
  have hl : ∀ x4, (if (x4, x5) ∈ A then ∑ z, (if (z, x4) ∈ A ∧ (¬ G.FatOut (x4, x5) ∧
      G.FatIn (z, x4)) then ∑ y2, (if (y2, z) ∈ A then G.gCount A v y2 else 0) else 0) else 0)
      = ∑ z, ∑ y2, (if (y2, z) ∈ A ∧ ((z, x4) ∈ A ∧ G.FatIn (z, x4)) ∧
        ((x4, x5) ∈ A ∧ ¬ G.FatOut (x4, x5)) then G.gCount A v y2 else 0) := by
    intro x4
    rw [ite_sum_zero]
    apply Finset.sum_congr rfl
    intro z _
    rw [ite_ite_zero, ite_sum_zero]
    apply Finset.sum_congr rfl
    intro y2 _
    rw [ite_ite_zero]
    exact ite_congr_zero (by tauto) _
  have hr : ∀ y2, (∑ y1, (if ((v, y1) ∈ A ∧ G.FatOut (v, y1)) ∧ (y1, y2) ∈ A then 1 else 0))
      * (∑ z, ∑ x4, (if (y2, z) ∈ A ∧ ((z, x4) ∈ A ∧ G.FatIn (z, x4)) ∧
        ((x4, x5) ∈ A ∧ ¬ G.FatOut (x4, x5)) then 1 else 0))
      = ∑ z, ∑ x4, (if (y2, z) ∈ A ∧ ((z, x4) ∈ A ∧ G.FatIn (z, x4)) ∧
        ((x4, x5) ∈ A ∧ ¬ G.FatOut (x4, x5)) then G.gCount A v y2 else 0) := by
    intro y2
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x4 _
    unfold gCount
    split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun x4 _ => hl x4)]
  unfold gCount at hr ⊢
  rw [Finset.sum_congr rfl (fun y2 _ => hr y2)]
  calc ∑ x4, ∑ z, ∑ y2, (if (y2, z) ∈ A ∧ ((z, x4) ∈ A ∧ G.FatIn (z, x4)) ∧
        ((x4, x5) ∈ A ∧ ¬ G.FatOut (x4, x5)) then
          ∑ y1, (if ((v, y1) ∈ A ∧ G.FatOut (v, y1)) ∧ (y1, y2) ∈ A then 1 else 0) else 0)
      = ∑ z, ∑ x4, ∑ y2, (if (y2, z) ∈ A ∧ ((z, x4) ∈ A ∧ G.FatIn (z, x4)) ∧
        ((x4, x5) ∈ A ∧ ¬ G.FatOut (x4, x5)) then
          ∑ y1, (if ((v, y1) ∈ A ∧ G.FatOut (v, y1)) ∧ (y1, y2) ∈ A then 1 else 0) else 0) :=
        Finset.sum_comm
    _ = ∑ z, ∑ y2, ∑ x4, (if (y2, z) ∈ A ∧ ((z, x4) ∈ A ∧ G.FatIn (z, x4)) ∧
        ((x4, x5) ∈ A ∧ ¬ G.FatOut (x4, x5)) then
          ∑ y1, (if ((v, y1) ∈ A ∧ G.FatOut (v, y1)) ∧ (y1, y2) ∈ A then 1 else 0) else 0) :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ y2, ∑ z, ∑ x4, (if (y2, z) ∈ A ∧ ((z, x4) ∈ A ∧ G.FatIn (z, x4)) ∧
        ((x4, x5) ∈ A ∧ ¬ G.FatOut (x4, x5)) then
          ∑ y1, (if ((v, y1) ∈ A ∧ G.FatOut (v, y1)) ∧ (y1, y2) ∈ A then 1 else 0) else 0) :=
        Finset.sum_comm

open Classical in
/-- Theorem W's counter is exact: over any tuples `A`, its sum at `v` is the number of the
product's hexagons at `v`. -/
theorem prodCount_eq_counted (A : Finset (V × V)) (v : V) (keep : V → Prop) :
    G.prodCount A v keep = G.counted A v keep := by
  rw [G.prodCount_eq_reads]
  unfold counted
  have hsplit : ∀ x5 x4, (if (x4, x5) ∈ A ∧ ((x5, v) ∈ A ∧ keep x5) then
      ∑ z, (if (z, x4) ∈ A then G.fCount A v z else 0) else 0)
      = (if (x4, x5) ∈ A ∧ ((x5, v) ∈ A ∧ keep x5) then
          G.readAt A v x4 (G.RestStart A v keep x5 ∧ ¬ G.FatOut (x4, x5)) else 0)
        + (if (x4, x5) ∈ A ∧ ((x5, v) ∈ A ∧ keep x5) then
          ∑ z, (if (z, x4) ∈ A ∧ ((G.RestStart A v keep x5 ∧ ¬ G.FatOut (x4, x5)) ∧
            G.FatIn (z, x4)) then G.fCount A v z else 0) else 0) := by
    intro x5 x4
    by_cases hb : (x4, x5) ∈ A ∧ ((x5, v) ∈ A ∧ keep x5)
    · simp only [hb, and_self, ↓reduceIte]
      exact G.reads_split A v x4 _
    · simp only [hb, ↓reduceIte, add_zero]
  have hfat : ∀ x5, ∑ x4, (if (x4, x5) ∈ A ∧ ((x5, v) ∈ A ∧ keep x5) then
      ∑ z, (if (z, x4) ∈ A ∧ ((G.RestStart A v keep x5 ∧ ¬ G.FatOut (x4, x5)) ∧
        G.FatIn (z, x4)) then G.fCount A v z else 0) else 0)
      = if G.RestStart A v keep x5 then ∑ y2, G.gCount A v y2 * G.sigmaCount A y2 x5 else 0 := by
    intro x5
    by_cases hR : G.RestStart A v keep x5
    · simp only [hR, ↓reduceIte]
      rw [← G.fat_reads_regroup A v x5]
      apply Finset.sum_congr rfl
      intro x4 _
      have h6 : (x5, v) ∈ A ∧ keep x5 := hR.1
      by_cases h5 : (x4, x5) ∈ A
      · simp only [h5, h6, and_self, ↓reduceIte, true_and]
      · simp only [h5, false_and, ↓reduceIte]
    · simp only [hR, ↓reduceIte, false_and, and_false, ite_self, Finset.sum_const_zero]
  simp only [hsplit, Finset.sum_add_distrib, hfat]

end ChainGraph

end BaseMonoidLattice
