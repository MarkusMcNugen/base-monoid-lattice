/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import Mathlib

/-!
# The subset family's counts

`docs/MULTI_BASE_LATTICE.md`, refutation R8, the subset family. A meeting value with one U content
per subset of `w` closers carries `|S| - 1` R entries beyond the first in content `S`: summed over
the subsets, `w 2^(w-1) - 2^w + 1` (`sum_card_sub_one`, from `sum_card`). Placing `w^3` alphas on
distinct subsets of size `⌈w/2⌉` needs `C(w, ⌈w/2⌉) ≥ w^3`, which fails at `w = 12` and `13`
(`choose_half_lt_twelve`, `choose_half_lt_thirteen`) and holds from `w = 14` on
(`cube_le_choose_half`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace SubsetSizes

/-- The subsets of `w` closers hold `w 2^(w-1)` closers in all. -/
theorem sum_card (w : ℕ) : 2 * ∑ S ∈ (range w).powerset, S.card = w * 2 ^ w := by
  induction w with
  | zero => simp
  | succ n ih =>
    rw [Finset.range_add_one, Finset.sum_powerset_insert Finset.notMem_range_self]
    have h : ∑ t ∈ (range n).powerset, (insert n t).card =
        ∑ t ∈ (range n).powerset, (t.card + 1) := by
      refine Finset.sum_congr rfl (fun t ht => ?_)
      have hn : n ∉ t := fun hm => Finset.notMem_range_self (Finset.mem_powerset.mp ht hm)
      exact Finset.card_insert_of_notMem hn
    rw [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_powerset, Finset.card_range,
      smul_eq_mul, mul_one, pow_succ]
    nlinarith [ih]

/-- The R entries beyond the first over the subsets of `w` closers, `w 2^(w-1) - 2^w + 1`. -/
theorem sum_card_sub_one (w : ℕ) :
    2 * ∑ S ∈ (range w).powerset, (S.card - 1) + 2 * 2 ^ w = w * 2 ^ w + 2 := by
  have h1 := sum_card w
  have h2 : ∑ S ∈ (range w).powerset, (S.card - 1) + (2 ^ w - 1) =
      ∑ S ∈ (range w).powerset, S.card := by
    have hsplit : ∑ S ∈ (range w).powerset, S.card =
        ∑ S ∈ (range w).powerset, (S.card - 1) +
          ∑ S ∈ (range w).powerset.filter (fun S => S.Nonempty), 1 := by
      rw [Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun S _ => ?_)
      by_cases hS : S.Nonempty
      · have := Finset.card_pos.mpr hS
        simp only [hS, ↓reduceIte]
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        simp [hS]
    have hcount : ((range w).powerset.filter (fun S => S.Nonempty)).card = 2 ^ w - 1 := by
      have := Finset.card_filter_add_card_filter_not (s := (range w).powerset)
        (fun S : Finset ℕ => S.Nonempty)
      have hempty : ((range w).powerset.filter (fun S : Finset ℕ => ¬ S.Nonempty)).card = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨∅, ?_⟩
        ext S
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.not_nonempty_iff_eq_empty,
          Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro rfl
          exact ⟨Finset.empty_subset _, rfl⟩
      rw [Finset.card_powerset, Finset.card_range] at this
      omega
    rw [hsplit, Finset.sum_const, smul_eq_mul, mul_one, hcount]
  have hpos : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  omega

/-- `C(12, 6) < 12^3`: `12^3` alphas on distinct subsets of size `6` are not possible. -/
theorem choose_half_lt_twelve : Nat.choose 12 ((12 + 1) / 2) < 12 ^ 3 := by decide

/-- `C(13, 7) < 13^3`. -/
theorem choose_half_lt_thirteen : Nat.choose 13 ((13 + 1) / 2) < 13 ^ 3 := by decide

lemma two_pow_le_choose_half (w : ℕ) : 2 ^ w ≤ (w + 1) * Nat.choose w (w / 2) := by
  rw [← Nat.sum_range_choose w]
  calc ∑ r ∈ range (w + 1), Nat.choose w r ≤ ∑ _r ∈ range (w + 1), Nat.choose w (w / 2) :=
        Finset.sum_le_sum (fun r _ => Nat.choose_le_middle r w)
    _ = (w + 1) * Nat.choose w (w / 2) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

lemma cube_mul_le_two_pow {w : ℕ} (hw : 17 ≤ w) : (w + 1) * w ^ 3 ≤ 2 ^ w := by
  induction w, hw using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h17 : 17 * n ^ 2 ≤ n * n ^ 2 := Nat.mul_le_mul_right _ hn
    have h17' : 17 * n ≤ n * n := Nat.mul_le_mul_right n hn
    have h0 : (n + 2) * (n + 1) ^ 2 ≤ 2 * n ^ 3 := by nlinarith
    have h : (n + 1 + 1) * (n + 1) ^ 3 ≤ 2 * ((n + 1) * n ^ 3) := by
      calc (n + 1 + 1) * (n + 1) ^ 3 = (n + 1) * ((n + 2) * (n + 1) ^ 2) := by ring
        _ ≤ (n + 1) * (2 * n ^ 3) := Nat.mul_le_mul_left _ h0
        _ = 2 * ((n + 1) * n ^ 3) := by ring
    rw [pow_succ 2 n]
    omega

/-- From `w = 14` on, `w^3` alphas fit on distinct subsets of size `⌈w/2⌉`. -/
theorem cube_le_choose_half {w : ℕ} (hw : 14 ≤ w) : w ^ 3 ≤ Nat.choose w ((w + 1) / 2) := by
  have hsym : Nat.choose w ((w + 1) / 2) = Nat.choose w (w / 2) := by
    rw [← Nat.choose_symm (by omega : (w + 1) / 2 ≤ w)]
    congr 1
    omega
  rw [hsym]
  rcases (show w = 14 ∨ w = 15 ∨ w = 16 ∨ 17 ≤ w by omega) with h | h | h | h
  · subst h
    decide
  · subst h
    decide
  · subst h
    decide
  · have h1 := two_pow_le_choose_half w
    have h2 := cube_mul_le_two_pow h
    have h3 : (w + 1) * w ^ 3 ≤ (w + 1) * Nat.choose w (w / 2) := le_trans h2 h1
    exact Nat.le_of_mul_le_mul_left h3 (by omega)

end SubsetSizes

end BaseMonoidLattice
