/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.LemmaB

/-!
# Lemma T, its core: fat tuples sit at the ends of in-runs

`docs/MULTI_BASE_LATTICE.md`, appendix, proof of Lemma T: a tuple
`(v, y1)` fat at `v` is the first or the last of `y1`'s in-run in its
chain, since a value strictly inside that in-run has `y1` as its only
out-neighbour there (Lemma B); so at most two values per chain, and at
most `2 w` values in all, reach `y1` by a tuple fat at their own end.
A tuple is fat at `v` when `v` has another out-neighbour in its chain.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- In one chain, at most two values reach `y` by a tuple fat at their own
end. -/
theorem fat_in_run_card_le_two (c : Finset (α × β)) (hc : IsChain' c) (y : β)
    (S : Finset α) (hS : ∀ v ∈ S, (v, y) ∈ c ∧ ∃ y', y' ≠ y ∧ (v, y') ∈ c) :
    S.card ≤ 2 := by
  classical
  by_contra hle
  have hcard : 2 < S.card := not_le.mp hle
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  set m := S.min' hne
  set M := S.max' hne
  have hrest : ((S.erase m).erase M).Nonempty := by
    apply Finset.card_pos.mp
    have h1 : (S.erase m).card = S.card - 1 := Finset.card_erase_of_mem (S.min'_mem hne)
    have h2 : ((S.erase m).erase M).card ≥ (S.erase m).card - 1 := by
      have := Finset.card_erase_le (s := S.erase m) (a := M)
      have := Finset.pred_card_le_card_erase (s := S.erase m) (a := M)
      omega
    omega
  obtain ⟨x, hx⟩ := hrest
  have hxM : x ≠ M := (Finset.mem_erase.mp hx).1
  have hxm : x ≠ m := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
  have hxS : x ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
  have hlo : m < x := lt_of_le_of_ne (S.min'_le x hxS) (Ne.symm hxm)
  have hhi : x < M := lt_of_le_of_ne (S.le_max' x hxS) hxM
  obtain ⟨_, y', hy', hxy'⟩ := hS x hxS
  have hmy := (hS m (S.min'_mem hne)).1
  have hMy := (hS M (S.max'_mem hne)).1
  exact hy' (inside_run_single hc hmy hMy hlo hhi hxy')

/-- Over a partition of a relation into `w` chains, at most `2 w` values
reach `y` by a tuple fat at their own end. -/
theorem fat_reach_card_le {w : ℕ} (R0 : Finset (α × β)) (chainOf : α × β → Fin w)
    (hchain : ∀ i, IsChain' (R0.filter (fun t => chainOf t = i))) (y : β) (S : Finset α)
    (hS : ∀ v ∈ S, (v, y) ∈ R0 ∧ ∃ y', y' ≠ y ∧ (v, y') ∈ R0 ∧ chainOf (v, y') = chainOf (v, y)) :
    S.card ≤ 2 * w := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun v => chainOf (v, y)) (t := Finset.univ)
    (fun v _ => Finset.mem_univ _)]
  calc ∑ i, (S.filter (fun v => chainOf (v, y) = i)).card ≤ ∑ _i : Fin w, 2 := by
        apply Finset.sum_le_sum
        intro i _
        apply fat_in_run_card_le_two _ (hchain i) y
        intro v hv
        obtain ⟨hvS, hvi⟩ := Finset.mem_filter.mp hv
        obtain ⟨hvy, y', hy', hvy', hch⟩ := hS v hvS
        refine ⟨Finset.mem_filter.mpr ⟨hvy, hvi⟩, y', hy', Finset.mem_filter.mpr ⟨hvy', ?_⟩⟩
        rw [hch, hvi]
    _ = 2 * w := by simp [Nat.mul_comm]

variable {γ : Type*} [LinearOrder γ]

/-- Lemma T: if every value of `P` reaches every value of `Q` in two
steps, the first a tuple fat at the value and ending in `Y1v v ⊆ Y1`,
then `|P| |Q| ≤ 2 w · w (|Y1| + |Q| - 1)`, within `2 w^2 (|Y1| + |Q|)`. -/
theorem lemmaT {w : ℕ} (P : Finset α) (Y1 : Finset β) (Q : Finset γ)
    (R0 : Finset (α × β)) (chainOf : α × β → Fin w)
    (hchain : ∀ i, IsChain' (R0.filter (fun t => chainOf t = i)))
    (R1 : Finset (β × γ)) (chains1 : Fin w → Finset (β × γ))
    (hcover1 : R1 ⊆ Finset.univ.biUnion chains1) (hchains1 : ∀ i, IsChain' (chains1 i))
    (Y1v : α → Finset β)
    (hfat : ∀ v ∈ P, ∀ y ∈ Y1v v,
      (v, y) ∈ R0 ∧ ∃ y', y' ≠ y ∧ (v, y') ∈ R0 ∧ chainOf (v, y') = chainOf (v, y))
    (hY1 : ∀ v ∈ P, Y1v v ⊆ Y1)
    (hreach : ∀ v ∈ P, ∀ q ∈ Q, ∃ y ∈ Y1v v, (y, q) ∈ R1) :
    P.card * Q.card ≤ 2 * w * (w * (Y1.card + Q.card - 1)) := by
  classical
  set N : β → Finset γ := fun y => Q.filter (fun q => (y, q) ∈ R1) with hN
  -- each value covers Q through its own first steps
  have hcov : ∀ v ∈ P, Q.card ≤ ∑ y ∈ Y1, if y ∈ Y1v v then (N y).card else 0 := by
    intro v hv
    calc Q.card ≤ ((Y1v v).biUnion N).card := by
          apply Finset.card_le_card
          intro q hq
          obtain ⟨y, hy, hyq⟩ := hreach v hv q hq
          exact Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_filter.mpr ⟨hq, hyq⟩⟩
      _ ≤ ∑ y ∈ Y1v v, (N y).card := Finset.card_biUnion_le
      _ = ∑ y ∈ Y1, if y ∈ Y1v v then (N y).card else 0 := by
          rw [← Finset.sum_filter]
          congr 1
          ext y
          simp only [Finset.mem_filter]
          exact ⟨fun h => ⟨hY1 v hv h, h⟩, fun h => h.2⟩
  -- each y is reached by at most 2 w values of P
  have hreach2 : ∀ y ∈ Y1, (P.filter (fun v => y ∈ Y1v v)).card ≤ 2 * w := by
    intro y _
    apply fat_reach_card_le R0 chainOf hchain y
    intro v hv
    obtain ⟨hvP, hyv⟩ := Finset.mem_filter.mp hv
    exact hfat v hvP y hyv
  -- the R1 tuples between Y1 and Q
  have hR1 : ∑ y ∈ Y1, (N y).card = (R1.filter (fun t => t ∈ Y1 ×ˢ Q)).card := by
    have : R1.filter (fun t => t ∈ Y1 ×ˢ Q) = (Y1 ×ˢ Q).filter (fun t => t ∈ R1) := by
      ext t
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
    rw [this, Finset.card_filter, Finset.sum_product]
    simp only [hN, Finset.card_filter]
  have hA := lemmaA Y1 Q R1 chains1 hcover1 hchains1
  calc P.card * Q.card = ∑ _v ∈ P, Q.card := by simp
    _ ≤ ∑ v ∈ P, ∑ y ∈ Y1, (if y ∈ Y1v v then (N y).card else 0) :=
        Finset.sum_le_sum hcov
    _ = ∑ y ∈ Y1, ∑ v ∈ P, (if y ∈ Y1v v then (N y).card else 0) := Finset.sum_comm
    _ = ∑ y ∈ Y1, (P.filter (fun v => y ∈ Y1v v)).card * (N y).card := by
        apply Finset.sum_congr rfl
        intro y _
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ y ∈ Y1, 2 * w * (N y).card := by
        apply Finset.sum_le_sum
        intro y hy
        exact Nat.mul_le_mul_right _ (hreach2 y hy)
    _ = 2 * w * ∑ y ∈ Y1, (N y).card := by rw [Finset.mul_sum]
    _ ≤ 2 * w * (w * (Y1.card + Q.card - 1)) := by
        rw [hR1]
        exact Nat.mul_le_mul_left _ hA

/-- Lemma T's second claim: if no `Y1v v` has more than `d` values and
`|Q| ≥ 4 w^2 d`, then `|P| ≤ 4 w^2`. -/
theorem lemmaT_card_le {w d : ℕ} (P : Finset α) (Q : Finset γ) (hQ : Q.Nonempty)
    (R0 : Finset (α × β)) (chainOf : α × β → Fin w)
    (hchain : ∀ i, IsChain' (R0.filter (fun t => chainOf t = i)))
    (R1 : Finset (β × γ)) (chains1 : Fin w → Finset (β × γ))
    (hcover1 : R1 ⊆ Finset.univ.biUnion chains1) (hchains1 : ∀ i, IsChain' (chains1 i))
    (Y1v : α → Finset β) (hd : ∀ v ∈ P, (Y1v v).card ≤ d)
    (hfat : ∀ v ∈ P, ∀ y ∈ Y1v v,
      (v, y) ∈ R0 ∧ ∃ y', y' ≠ y ∧ (v, y') ∈ R0 ∧ chainOf (v, y') = chainOf (v, y))
    (hreach : ∀ v ∈ P, ∀ q ∈ Q, ∃ y ∈ Y1v v, (y, q) ∈ R1)
    (hQd : 4 * w ^ 2 * d ≤ Q.card) :
    P.card ≤ 4 * w ^ 2 := by
  classical
  set Y1 := P.biUnion Y1v with hY1
  have hY1sub : ∀ v ∈ P, Y1v v ⊆ Y1 := fun v hv => Finset.subset_biUnion_of_mem Y1v hv
  have hT := lemmaT P Y1 Q R0 chainOf hchain R1 chains1 hcover1 hchains1 Y1v hfat hY1sub hreach
  have hY1card : Y1.card ≤ d * P.card := by
    calc Y1.card ≤ ∑ v ∈ P, (Y1v v).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ P, d := Finset.sum_le_sum hd
      _ = d * P.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hQpos : 0 < Q.card := Finset.card_pos.mpr hQ
  have h1 : P.card * Q.card ≤ 2 * w ^ 2 * (d * P.card) + 2 * w ^ 2 * Q.card := by
    calc P.card * Q.card ≤ 2 * w * (w * (Y1.card + Q.card - 1)) := hT
      _ ≤ 2 * w * (w * (d * P.card + Q.card)) := by
          apply Nat.mul_le_mul_left
          apply Nat.mul_le_mul_left
          omega
      _ = 2 * w ^ 2 * (d * P.card) + 2 * w ^ 2 * Q.card := by ring
  have h2 : 4 * w ^ 2 * d * P.card ≤ Q.card * P.card := Nat.mul_le_mul_right _ hQd
  have h3 : P.card * Q.card ≤ 4 * w ^ 2 * Q.card := by nlinarith [h1, h2]
  exact Nat.le_of_mul_le_mul_right h3 hQpos

end BaseMonoidLattice
