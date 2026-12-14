/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import Mathlib

/-!
# Digit shifts: a window's sum determines its shifts

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values, the family
attaining `N w^ceil((k-2)/2)`. With `m = k / 2` digits in base `4 w`, position `i < m` shifts by
`c (4 w)^i` for `0 ≤ c < w`, position `m + i` by `c (4 w)^i` for `-2 w < c ≤ 0`, and, when `k` is
odd, position `2 m` by `c (1 + 4 w + ... + (4 w)^(m-1))` for `0 ≤ c < w` (`dig`, `unit`, `coefs`).

Over any window of at most `m` cyclically consecutive positions the sum of the shifts determines
each coefficient (`window_inj`). A window holds at most one position per digit (`dig_ne`) and at
most one past `2 m` (`eq_of_two_le`), so each digit's coefficient in base `4 w` is at most two of
the window's coefficients and differs by less than the base between two windows; equal sums then
give equal base-`4 w` coefficients (`eq_zero_of_sum_mul_pow`). A window holding the position past
`2 m` misses some digit, which reads that position's coefficient alone; every other position's
coefficient is its digit's less that one.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace Digit

variable (k w : ℕ)

/-- The digit that position `i < 2 (k / 2)` reads. -/
def dig (i : ℕ) : ℕ := if i < k / 2 then i else i - k / 2

/-- Position `i`'s unit shift: its digit's power of `4 w` below `2 (k / 2)`, the sum of all
digits' powers after. -/
def unit (i : ℕ) : ℤ :=
  if i < 2 * (k / 2) then (4 * w : ℤ) ^ dig k i else ∑ l ∈ range (k / 2), (4 * w : ℤ) ^ l

/-- Position `i`'s coefficients: `-2 w < c ≤ 0` from `k / 2` to `2 (k / 2)`, `0 ≤ c < w`
elsewhere. -/
def coefs (i : ℕ) : Finset ℤ :=
  if k / 2 ≤ i ∧ i < 2 * (k / 2) then Ioc (-(2 * w : ℤ)) 0 else Ico 0 (w : ℤ)

/-- Position `i`'s digit vector: one at its digit below `2 (k / 2)`, one at every digit after. -/
def vec (i l : ℕ) : ℤ := if i < 2 * (k / 2) then (if dig k i = l then 1 else 0) else 1

variable {k w}

lemma dig_lt {i : ℕ} (hi : i < 2 * (k / 2)) : dig k i < k / 2 := by
  unfold dig
  split_ifs <;> omega

lemma unit_eq_sum (i : ℕ) : unit k w i = ∑ l ∈ range (k / 2), vec k i l * (4 * w : ℤ) ^ l := by
  unfold unit vec
  split_ifs with hi
  · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, mem_range, dig_lt hi, ↓reduceIte]
  · simp only [one_mul]

lemma mod_eq_ite {p j : ℕ} (hp : p < k) (hj : j < k) :
    (p + j) % k = if p + j < k then p + j else p + j - k := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Two positions of a window of at most `k / 2` read different digits: below `2 (k / 2)` they
are less than `k / 2` apart, and the position past it reads `k / 2`, no position's digit below. -/
lemma dig_ne {p j j' : ℕ} (hp : p < k) (hj : j < k / 2) (hj' : j' < k / 2) (hne : j ≠ j') :
    dig k ((p + j) % k) ≠ dig k ((p + j') % k) := by
  rw [mod_eq_ite (j := j) hp (by omega), mod_eq_ite (j := j') hp (by omega)]
  unfold dig
  split_ifs <;> omega

/-- A window of at most `k / 2` holds at most one position past `2 (k / 2)`. -/
lemma eq_of_two_le {p j j' : ℕ} (hp : p < k) (hj : j < k / 2) (hj' : j' < k / 2)
    (h1 : 2 * (k / 2) ≤ (p + j) % k) (h2 : 2 * (k / 2) ≤ (p + j') % k) : j = j' := by
  have hl1 := Nat.mod_lt (p + j) (show 0 < k by omega)
  have hl2 := Nat.mod_lt (p + j') (show 0 < k by omega)
  rw [mod_eq_ite hp (by omega)] at h1 hl1
  rw [mod_eq_ite hp (by omega)] at h2 hl2
  split_ifs at h1 h2 hl1 hl2 <;> omega

/-- Two coefficients of one position differ by less than `2 w`. -/
lemma abs_sub_lt {i : ℕ} {c c' : ℤ} (hc : c ∈ coefs k w i) (hc' : c' ∈ coefs k w i) :
    |c - c'| < 2 * w := by
  have hw : (0 : ℤ) ≤ w := Nat.cast_nonneg w
  unfold coefs at hc hc'
  split_ifs at hc hc'
  · rw [mem_Ioc] at hc hc'
    rw [abs_lt]
    constructor <;> linarith [hc.1, hc.2, hc'.1, hc'.2]
  · rw [mem_Ico] at hc hc'
    rw [abs_lt]
    constructor <;> linarith [hc.1, hc.2, hc'.1, hc'.2]

/-- Coefficients smaller than the base vanish when their base expansion does. -/
lemma eq_zero_of_sum_mul_pow {b : ℤ} (hb : 0 < b) :
    ∀ (n : ℕ) (f : ℕ → ℤ), (∀ l < n, |f l| < b) → ∑ l ∈ range n, f l * b ^ l = 0 →
      ∀ l < n, f l = 0
  | 0, _, _, _, l, hl => absurd hl (Nat.not_lt_zero l)
  | n + 1, f, hf, hsum, l, hl => by
      have key : ∑ l ∈ range n, f (l + 1) * b ^ (l + 1) =
          b * ∑ l ∈ range n, f (l + 1) * b ^ l := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun l _ => by ring)
      rw [Finset.sum_range_succ', key, pow_zero, mul_one] at hsum
      have hdvd : b ∣ f 0 := ⟨-∑ l ∈ range n, f (l + 1) * b ^ l, by linarith⟩
      have h0 : f 0 = 0 := Int.eq_zero_of_abs_lt_dvd hdvd (hf 0 (by omega))
      have hrest : ∑ l ∈ range n, f (l + 1) * b ^ l = 0 := by
        rw [h0, add_zero] at hsum
        rcases mul_eq_zero.mp hsum with h | h
        · exact absurd h (ne_of_gt hb)
        · exact h
      rcases l with _ | l
      · exact h0
      · exact eq_zero_of_sum_mul_pow hb n (fun l => f (l + 1))
          (fun l hl => hf (l + 1) (by omega)) hrest l (by omega)

/-- Over a window of at most `k / 2` cyclically consecutive positions, the sum of the shifts
determines every coefficient. -/
theorem window_inj (hk : 2 ≤ k) (hw : 1 ≤ w) {p L : ℕ} (hp : p < k) (hL : L ≤ k / 2)
    {c c' : ℕ → ℤ} (hc : ∀ j < L, c j ∈ coefs k w ((p + j) % k))
    (hc' : ∀ j < L, c' j ∈ coefs k w ((p + j) % k))
    (heq : ∑ j ∈ range L, c j * unit k w ((p + j) % k) =
      ∑ j ∈ range L, c' j * unit k w ((p + j) % k)) :
    ∀ j < L, c j = c' j := by
  classical
  have hm1 : 1 ≤ k / 2 := by omega
  have hdb : ∀ j < L, |c j - c' j| ≤ 2 * w - 1 := by
    intro j hj
    have := abs_sub_lt (hc j hj) (hc' j hj)
    omega
  -- the digit sums of the coefficient differences
  have hsum : ∑ l ∈ range (k / 2), (∑ j ∈ range L, (c j - c' j) * vec k ((p + j) % k) l) *
      (4 * w : ℤ) ^ l = 0 := by
    have h1 : ∑ j ∈ range L, (c j - c' j) * unit k w ((p + j) % k) = 0 := by
      simp only [sub_mul, Finset.sum_sub_distrib]
      rw [heq, sub_self]
    rw [← h1]
    simp only [unit_eq_sum, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun j _ => by ring))
  -- each digit sum is the regular position reading it plus the position past `2 (k / 2)`
  set reg : ℕ → Finset ℕ := fun l => (range L).filter
    (fun j => (p + j) % k < 2 * (k / 2) ∧ dig k ((p + j) % k) = l) with hreg
  set spec : Finset ℕ := (range L).filter (fun j => 2 * (k / 2) ≤ (p + j) % k) with hspec
  have hsplit : ∀ l, ∑ j ∈ range L, (c j - c' j) * vec k ((p + j) % k) l =
      ∑ j ∈ reg l, (c j - c' j) + ∑ j ∈ spec, (c j - c' j) := by
    intro l
    rw [hreg, hspec, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    unfold vec
    by_cases hlt : (p + j) % k < 2 * (k / 2)
    · have hn : ¬ 2 * (k / 2) ≤ (p + j) % k := by omega
      by_cases hd : dig k ((p + j) % k) = l
      · simp only [hlt, hd, and_self, ↓reduceIte, hn, mul_one, add_zero]
      · simp only [hlt, hd, and_false, ↓reduceIte, hn, mul_zero, add_zero]
    · have hn : 2 * (k / 2) ≤ (p + j) % k := by omega
      simp only [hlt, false_and, ↓reduceIte, hn, mul_one, zero_add]
  have hregc : ∀ l, (reg l).card ≤ 1 := by
    intro l
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [hreg, Finset.mem_filter, mem_range] at ha hb
    by_contra hab
    exact dig_ne hp (by omega) (by omega) hab (ha.2.2.trans hb.2.2.symm)
  have hspecc : spec.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [hspec, Finset.mem_filter, mem_range] at ha hb
    exact eq_of_two_le hp (by omega) (by omega) ha.2 hb.2
  have hbound : ∀ S : Finset ℕ, S ⊆ range L → S.card ≤ 1 → |∑ j ∈ S, (c j - c' j)| ≤ 2 * w - 1 := by
    intro S hS hc1
    calc |∑ j ∈ S, (c j - c' j)| ≤ ∑ j ∈ S, |c j - c' j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ S.card • (2 * (w : ℤ) - 1) := Finset.sum_le_card_nsmul _ _ _
          (fun j hj => hdb j (mem_range.mp (hS hj)))
      _ ≤ 2 * w - 1 := by
          rw [nsmul_eq_mul]
          have : (S.card : ℤ) ≤ 1 := by exact_mod_cast hc1
          have h2 : (0 : ℤ) ≤ 2 * w - 1 := by
            have : (1 : ℤ) ≤ w := by exact_mod_cast hw
            linarith
          nlinarith
  have hzero : ∀ l < k / 2, ∑ j ∈ range L, (c j - c' j) * vec k ((p + j) % k) l = 0 := by
    refine eq_zero_of_sum_mul_pow (by positivity) (k / 2) _ (fun l _ => ?_) hsum
    rw [hsplit]
    have h1 := hbound (reg l) (Finset.filter_subset _ _) (hregc l)
    have h2 := hbound spec (Finset.filter_subset _ _) hspecc
    calc |∑ j ∈ reg l, (c j - c' j) + ∑ j ∈ spec, (c j - c' j)|
        ≤ |∑ j ∈ reg l, (c j - c' j)| + |∑ j ∈ spec, (c j - c' j)| := abs_add_le _ _
      _ < 4 * w := by linarith
  -- the position past `2 (k / 2)` reads a digit alone
  have hspec0 : ∑ j ∈ spec, (c j - c' j) = 0 := by
    rcases Finset.eq_empty_or_nonempty spec with he | ⟨j0, hj0⟩
    · rw [he, Finset.sum_empty]
    · set R := (range L).filter (fun j => (p + j) % k < 2 * (k / 2)) with hR
      have hRc : R.card < k / 2 := by
        have hsub : R ⊆ (range L).erase j0 := by
          intro j hj
          rw [hR, Finset.mem_filter] at hj
          rw [hspec, Finset.mem_filter] at hj0
          refine Finset.mem_erase.mpr ⟨fun h => ?_, hj.1⟩
          rw [h] at hj
          omega
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.filter_subset _ _ hj0), card_range] at this
        omega
      have himg : (R.image (fun j => dig k ((p + j) % k))).card < (range (k / 2)).card := by
        rw [card_range]
        exact lt_of_le_of_lt Finset.card_image_le hRc
      obtain ⟨l, hl, hln⟩ := Finset.exists_mem_notMem_of_card_lt_card himg
      have hregl : reg l = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro j hj
        rw [hreg, Finset.mem_filter] at hj
        exact hln (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj.1, hj.2.1⟩, hj.2.2⟩)
      have := hzero l (mem_range.mp hl)
      rw [hsplit, hregl, Finset.sum_empty, zero_add] at this
      exact this
  intro j hj
  have hd : c j - c' j = 0 := by
    by_cases hlt : (p + j) % k < 2 * (k / 2)
    · have hjr : j ∈ reg (dig k ((p + j) % k)) :=
        Finset.mem_filter.mpr ⟨mem_range.mpr hj, hlt, rfl⟩
      have hsing : reg (dig k ((p + j) % k)) = {j} := by
        obtain ⟨a, ha⟩ := Finset.card_le_one_iff_subset_singleton.mp
          (hregc (dig k ((p + j) % k)))
        have hja := Finset.mem_singleton.mp (ha hjr)
        subst hja
        exact Finset.Subset.antisymm ha (Finset.singleton_subset_iff.mpr hjr)
      have := hzero _ (dig_lt hlt)
      rw [hsplit, hsing, Finset.sum_singleton, hspec0, add_zero] at this
      exact this
    · have hjs : j ∈ spec := Finset.mem_filter.mpr ⟨mem_range.mpr hj, by omega⟩
      have hsing : spec = {j} := by
        obtain ⟨a, ha⟩ := Finset.card_le_one_iff_subset_singleton.mp hspecc
        have hja := Finset.mem_singleton.mp (ha hjs)
        subst hja
        exact Finset.Subset.antisymm ha (Finset.singleton_subset_iff.mpr hjs)
      rw [hsing, Finset.sum_singleton] at hspec0
      exact hspec0
  linarith

end Digit

end BaseMonoidLattice
