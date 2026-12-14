/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.ClusterFamily

/-!
# R9's cluster family: the limits as the width grows

`docs/MULTI_BASE_LATTICE.md`, R9/O5. At the default of `w^2` holders the family's size `N`
(`ClusterFamily.card_N`) is about `w^2 (3 * 2^(w-1) + 2 w^3)` as the width grows
(`tendsto_N`), the B-content count `w^4 (w 2^(w-1) - w)` (`bEntries_default`) levels toward
`W^3 N / 3` (`tendsto_count`), the hash-consed B nodes toward `(2/3) W^3 N` (`tendsto_bnodes`),
the split trie toward `(10/3) W^2 N` (`tendsto_trie`), and the joint value's G nodes toward
`(2/3) W^2 N` (`tendsto_gnodes`).

Every ratio is of the form `(count / (w^a 2^w)) / (N / (w^2 2^w))`, so each tends to a ratio of
leading coefficients. The one analytic input beyond `w^p / 2^w → 0` is `N / (w^2 2^w) → 3/2`,
whose two non-trivial pieces are `pad / 2^w → 1/2` and `r1 / (w^2 2^w) → 1/2` (`tendsto_r1`),
the latter by squeezing `r1` between `(nL / band) nQ` and `nL * part` through two elementary
sums over the first steps' blocks (`sum_min_tile`, `sum_mod_period`).
-/

@[expose] public section

open Finset Filter Topology

namespace BaseMonoidLattice

namespace ClusterFamily

/-! ### Real-analysis helpers -/

/-- `w^p / 2^w` tends to `0`. -/
lemma tendsto_pow_div_two_pow (p : ℕ) :
    Tendsto (fun w : ℕ => (w : ℝ) ^ p / 2 ^ w) atTop (𝓝 0) :=
  tendsto_pow_const_div_const_pow_of_one_lt p (by norm_num)

/-- `w / (w - 1)` tends to `1`. -/
lemma tendsto_w_div_pred : Tendsto (fun w : ℕ => (w : ℝ) / ((w : ℝ) - 1)) atTop (𝓝 1) := by
  have hz : Tendsto (fun w : ℕ => 1 / ((w : ℝ) - 1)) atTop (𝓝 0) := by
    have hcomp : Tendsto (fun w : ℕ => (w : ℝ) - 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-1) tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp hcomp
  have h : Tendsto (fun w : ℕ => 1 + 1 / ((w : ℝ) - 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hz
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with w hw
  have hw2 : (2 : ℝ) ≤ w := by exact_mod_cast hw
  have hne' : (w : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- A lower bound on a natural-number quotient after casting: `a/b ≥ a/b - 1` as reals. -/
lemma nat_div_cast_ge {a b : ℕ} (hb : 0 < b) : (a : ℝ) / b - 1 ≤ ((a / b : ℕ) : ℝ) := by
  have h := Nat.div_add_mod a b
  have hr : a % b < b := Nat.mod_lt a hb
  have hbr : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [sub_le_iff_le_add, div_le_iff₀ hbr]
  have hcast : (a : ℝ) = (b : ℝ) * ((a / b : ℕ) : ℝ) + ((a % b : ℕ) : ℝ) := by
    exact_mod_cast h.symm
  have hrcast : ((a % b : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hr.le
  rw [hcast]
  nlinarith [hrcast]

/-- `(2^w - (w+1)) / (2 * 2^w)` tends to `1/2`: the `nS` block over twice the top. -/
lemma tendsto_nS_div : Tendsto (fun w : ℕ => (nS w : ℝ) / (2 * 2 ^ w)) atTop (𝓝 (1 / 2)) := by
  have h0 : Tendsto (fun w : ℕ => ((w : ℝ) + 1) / 2 ^ w) atTop (𝓝 0) := by
    have ha : Tendsto (fun w : ℕ => (w : ℝ) / 2 ^ w) atTop (𝓝 0) := by
      simpa using tendsto_pow_div_two_pow 1
    have hb : Tendsto (fun w : ℕ => (1 : ℝ) / 2 ^ w) atTop (𝓝 0) := by
      simpa using tendsto_pow_div_two_pow 0
    have hsum := ha.add hb
    simp only [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with w _
    ring
  have hlim := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub (h0.const_mul (1 / 2))
  simp only [mul_zero, sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with w hw
  have hle : w + 1 ≤ 2 ^ w := Nat.succ_le_of_lt (Nat.lt_two_pow_self)
  have hpos : (0 : ℝ) < 2 ^ w := by positivity
  have hcast : (nS w : ℝ) = (2 : ℝ) ^ w - ((w : ℝ) + 1) := by
    unfold nS
    rw [Nat.cast_sub hle]
    push_cast
    ring
  rw [hcast]
  field_simp

/-- `nS / 2^w` tends to `1`. -/
lemma tendsto_nS_div_one : Tendsto (fun w : ℕ => (nS w : ℝ) / 2 ^ w) atTop (𝓝 1) := by
  have h := tendsto_nS_div.const_mul 2
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with w _
  have hpos : (0 : ℝ) < 2 ^ w := by positivity
  field_simp

/-! ### Two elementary sums over the first steps' blocks -/

/-- Filling `q` into bins of `p`: the truncated-subtraction sum telescopes to `min (m p) q`. -/
lemma sum_min_tile (p q : ℕ) :
    ∀ m, ∑ j ∈ range m, min p (q - j * p) = min (m * p) q := by
  intro m
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, Nat.succ_mul]; omega

/-- A `b`-periodic summand over `b q` indices is `q` whole periods. -/
lemma sum_mod_period (f : ℕ → ℕ) (b q : ℕ) :
    ∑ k ∈ range (b * q), f (k % b) = q * ∑ j ∈ range b, f j := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive (fun k => f (k % b)) (Nat.zero_le (b * q))
        (Nat.le_add_right (b * q) b), ← Finset.range_eq_Ico, ih]
    have hre : ∑ k ∈ Finset.Ico (b * q) (b * q + b), f (k % b) = ∑ j ∈ range b, f j := by
      rw [Finset.sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel_left]
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have : (b * q + i) % b = i := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Finset.mem_range.mp hi)]
      rw [this]
    rw [hre, Nat.succ_mul]

/-! ### `part`, `pad` and `r1` over `2^w` -/

/-- `band * part ≥ nQ`: the blocks cover every two-step value. -/
lemma nQ_le_band_mul_part (w : ℕ) (hb : 0 < band w) : nQ w ≤ band w * part w := by
  have h := Nat.div_add_mod (nQ w + band w - 1) (band w)
  have hr := Nat.mod_lt (nQ w + band w - 1) hb
  unfold part
  omega

/-- The width-`w` default keeps the band under the laps, so `nL = nY1`. -/
lemma nL_default {w : ℕ} (hw : 3 ≤ w) : nL w (w * w) = w * w + 2 * w - 3 := by
  unfold nL
  rw [min_eq_left (nY1_default hw)]
  unfold nY1 band
  omega

/-- `r1` is at least `nL / band` whole periods, each covering every two-step value. -/
lemma r1_ge {w : ℕ} (hw : 3 ≤ w) :
    nL w (w * w) / band w * nQ w ≤ r1 w (w * w) := by
  have hb : 0 < band w := by unfold band; omega
  rw [r1_eq]
  have hle : band w * (nL w (w * w) / band w) ≤ nL w (w * w) := by
    rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
  have key : ∑ k ∈ range (band w * (nL w (w * w) / band w)),
      min (part w) (nQ w - k % band w * part w) = nL w (w * w) / band w * nQ w := by
    rw [sum_mod_period (fun j => min (part w) (nQ w - j * part w)) (band w)
      (nL w (w * w) / band w), sum_min_tile, min_eq_right (nQ_le_band_mul_part w hb)]
  calc nL w (w * w) / band w * nQ w
      = ∑ k ∈ range (band w * (nL w (w * w) / band w)),
          min (part w) (nQ w - k % band w * part w) := key.symm
    _ ≤ ∑ k ∈ range (nL w (w * w)), min (part w) (nQ w - k % band w * part w) := by
        apply Finset.sum_le_sum_of_subset
        intro x hx
        rw [Finset.mem_range] at hx ⊢
        exact lt_of_lt_of_le hx hle

/-- `r1` is at most `nL * part`: every block holds at most `part` values. -/
lemma r1_le (w : ℕ) : r1 w (w * w) ≤ nL w (w * w) * part w := by
  rw [r1_eq]
  calc ∑ k ∈ range (nL w (w * w)), min (part w) (nQ w - k % band w * part w)
      ≤ ∑ _k ∈ range (nL w (w * w)), part w := Finset.sum_le_sum (fun k _ => min_le_left _ _)
    _ = nL w (w * w) * part w := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- `part / 2^w` tends to `1/2`. -/
lemma tendsto_part : Tendsto (fun w : ℕ => (part w : ℝ) / 2 ^ w) atTop (𝓝 (1 / 2)) := by
  have hlow : Tendsto (fun w : ℕ => (nQ w : ℝ) / ((band w : ℝ) * 2 ^ w)) atTop (𝓝 (1 / 2)) := by
    have hmul := tendsto_w_div_pred.mul tendsto_nS_div
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with w hw
    have hw2 : (2 : ℝ) ≤ w := by exact_mod_cast hw
    have hne : (w : ℝ) - 1 ≠ 0 := by linarith
    have hpos : (0 : ℝ) < 2 ^ w := by positivity
    have hb : (band w : ℝ) = 2 * ((w : ℝ) - 1) := by
      unfold band; push_cast [Nat.cast_sub (by omega : 1 ≤ w)]; ring
    have hq : (nQ w : ℝ) = (w : ℝ) * (nS w : ℝ) := by unfold nQ; push_cast; ring
    rw [hb, hq]
    field_simp
  have hupp : Tendsto (fun w : ℕ => ((nQ w + band w : ℕ) : ℝ) / ((band w : ℝ) * 2 ^ w))
      atTop (𝓝 (1 / 2)) := by
    have hrest := hlow.add (show Tendsto (fun w : ℕ => (1 : ℝ) / 2 ^ w) atTop (𝓝 0) by
      simpa using tendsto_pow_div_two_pow 0)
    simp only [add_zero] at hrest
    refine hrest.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with w hw
    have hw2 : (2 : ℝ) ≤ w := by exact_mod_cast hw
    have hbpos : (0 : ℝ) < (band w : ℝ) := by
      unfold band; push_cast [Nat.cast_sub (by omega : 1 ≤ w)]; linarith
    have hpos : (0 : ℝ) < 2 ^ w := by positivity
    push_cast
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with w hw
    have hb : 0 < band w := by unfold band; omega
    have hbpos : (0 : ℝ) < (band w : ℝ) := by exact_mod_cast hb
    have hpos : (0 : ℝ) < 2 ^ w := by positivity
    have h1 : (nQ w : ℝ) ≤ (band w : ℝ) * (part w : ℝ) := by
      exact_mod_cast nQ_le_band_mul_part w hb
    rw [← div_div]
    gcongr
    rw [div_le_iff₀ hbpos]
    nlinarith [h1]
  · filter_upwards [eventually_ge_atTop 2] with w hw
    have hb : 0 < band w := by unfold band; omega
    have hbpos : (0 : ℝ) < (band w : ℝ) := by exact_mod_cast hb
    have hpos : (0 : ℝ) < 2 ^ w := by positivity
    have h2 : band w * part w ≤ nQ w + band w := by
      have h := Nat.div_add_mod (nQ w + band w - 1) (band w)
      unfold part
      omega
    have h2' : (band w : ℝ) * (part w : ℝ) ≤ ((nQ w + band w : ℕ) : ℝ) := by exact_mod_cast h2
    rw [show ((nQ w + band w : ℕ) : ℝ) / ((band w : ℝ) * 2 ^ w)
      = ((nQ w + band w : ℕ) : ℝ) / band w / 2 ^ w from by rw [div_div]]
    gcongr
    rw [le_div_iff₀ hbpos]
    nlinarith [h2']

/-- `pad / 2^w` tends to `1/2`. -/
lemma tendsto_pad : Tendsto (fun w : ℕ => (pad w (w * w) : ℝ) / 2 ^ w) atTop (𝓝 (1 / 2)) := by
  have hA : Tendsto (fun w : ℕ => ((2 ^ (w - 1) - 1 + X5 w (w * w) : ℕ) : ℝ) / 2 ^ w)
      atTop (𝓝 (1 / 2)) := by
    have ha : Tendsto (fun w : ℕ => (1 : ℝ) / 2 ^ w) atTop (𝓝 0) := by
      simpa using tendsto_pow_div_two_pow 0
    have hb : Tendsto (fun w : ℕ => (w : ℝ) ^ 3 / 2 ^ w) atTop (𝓝 0) := tendsto_pow_div_two_pow 3
    have h := ((tendsto_const_nhds (x := (1 / 2 : ℝ))).sub ha).add hb
    simp only [sub_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with w hw
    have hp1 : (1 : ℕ) ≤ 2 ^ (w - 1) := Nat.one_le_two_pow
    have htwo : (2 : ℝ) ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ']; congr 1; omega
    have hpos : (0 : ℝ) < 2 ^ (w - 1) := by positivity
    have hcast : ((2 ^ (w - 1) - 1 + X5 w (w * w) : ℕ) : ℝ) =
        (2 : ℝ) ^ (w - 1) - 1 + (w : ℝ) ^ 3 := by
      unfold X5
      rw [Nat.cast_add, Nat.cast_sub (by exact_mod_cast hp1)]
      push_cast
      ring
    rw [hcast, htwo]
    field_simp
  have hB : Tendsto (fun w : ℕ => ((band w + part w : ℕ) : ℝ) / 2 ^ w) atTop (𝓝 (1 / 2)) := by
    have ha : Tendsto (fun w : ℕ => (band w : ℝ) / 2 ^ w) atTop (𝓝 0) := by
      have h := ((tendsto_pow_div_two_pow 1).const_mul 2).sub
        ((tendsto_pow_div_two_pow 0).const_mul 2)
      simp only [mul_zero, sub_self] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with w hw
      have hpos : (0 : ℝ) < 2 ^ w := by positivity
      have hbval : (band w : ℝ) = 2 * (w : ℝ) - 2 := by
        unfold band; push_cast [Nat.cast_sub (by omega : 1 ≤ w)]; ring
      rw [hbval]
      simp only [pow_one, pow_zero]
      field_simp
    have h := ha.add tendsto_part
    simp only [zero_add] at h
    refine h.congr' ?_
    filter_upwards with w
    push_cast
    ring
  have hrest : Tendsto (fun w : ℕ => ((1 : ℝ) - band w - w) / 2 ^ w) atTop (𝓝 0) := by
    have h := ((tendsto_pow_div_two_pow 0).const_mul 3).sub
      ((tendsto_pow_div_two_pow 1).const_mul 3)
    simp only [mul_zero, sub_self] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with w hw
    have hpos : (0 : ℝ) < 2 ^ w := by positivity
    have hbval : (band w : ℝ) = 2 * (w : ℝ) - 2 := by
      unfold band; push_cast [Nat.cast_sub (by omega : 1 ≤ w)]; ring
    rw [hbval]
    simp only [pow_one, pow_zero]
    field_simp
    ring
  have hmax := (hA.max hB).add hrest
  simp only [max_self, add_zero] at hmax
  refine hmax.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with w hw
  have hpos : (0 : ℝ) < 2 ^ w := by positivity
  set A := 2 ^ (w - 1) - 1 + X5 w (w * w) with hAdef
  set B := band w + part w with hBdef
  have hAge : band w + w ≤ A + 1 := by
    rw [hAdef]
    have h1 : (1 : ℕ) ≤ 2 ^ (w - 1) := Nat.one_le_two_pow
    have hX3 : 3 * w ≤ X5 w (w * w) := by
      unfold X5
      have h4 : 4 ≤ w * w := by have := Nat.mul_le_mul hw hw; omega
      have h5 := Nat.mul_le_mul h4 (le_refl w)
      omega
    unfold band
    omega
  have hpad : pad w (w * w) = max A B + 1 - band w - w := by
    unfold pad
    rw [← hAdef, ← hBdef]
  have hmaxge : band w + w ≤ max A B + 1 := le_trans hAge (by omega)
  have hcast : (pad w (w * w) : ℝ) = max (A : ℝ) (B : ℝ) + ((1 : ℝ) - band w - w) := by
    rw [hpad, Nat.cast_sub (show w ≤ max A B + 1 - band w by omega),
      Nat.cast_sub (show band w ≤ max A B + 1 by omega)]
    push_cast [Nat.cast_max]
    ring
  rw [hcast, add_div, max_div_div_right (le_of_lt hpos)]

/-- `r1 / (w^2 2^w)` tends to `1/2`. -/
lemma tendsto_r1 : Tendsto (fun w : ℕ => (r1 w (w * w) : ℝ) / ((w : ℝ) ^ 2 * 2 ^ w))
    atTop (𝓝 (1 / 2)) := by
  have hlow : Tendsto (fun w : ℕ => ((w : ℝ) + 1) / 2 * ((nQ w : ℝ) / ((w : ℝ) ^ 2 * 2 ^ w)))
      atTop (𝓝 (1 / 2)) := by
    have h1 : Tendsto (fun w : ℕ => ((w : ℝ) + 1) / (2 * w)) atTop (𝓝 (1 / 2)) := by
      have hh : Tendsto (fun w : ℕ => 1 / 2 + 1 / 2 * (1 / (w : ℝ))) atTop (𝓝 (1 / 2)) := by
        have := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add
          (tendsto_one_div_atTop_nhds_zero_nat.const_mul (1 / 2))
        simpa using this
      refine hh.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with w hw
      have hw0 : (w : ℝ) ≠ 0 := by positivity
      field_simp
    have hc := h1.mul tendsto_nS_div_one
    rw [mul_one] at hc
    refine hc.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with w hw
    have hpos : (0 : ℝ) < 2 ^ w := by positivity
    have hw0 : (w : ℝ) ≠ 0 := by positivity
    have hq : (nQ w : ℝ) = (w : ℝ) * (nS w : ℝ) := by unfold nQ; push_cast; ring
    rw [hq]
    field_simp
  have hupp : Tendsto (fun w : ℕ => (nL w (w * w) : ℝ) / (w : ℝ) ^ 2 * ((part w : ℝ) / 2 ^ w))
      atTop (𝓝 (1 / 2)) := by
    have hnL : Tendsto (fun w : ℕ => (nL w (w * w) : ℝ) / (w : ℝ) ^ 2) atTop (𝓝 1) := by
      have hh : Tendsto (fun w : ℕ => 1 + 2 * (1 / (w : ℝ)) - 3 * (1 / (w : ℝ)) ^ 2)
          atTop (𝓝 1) := by
        have h1 : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_one_div_atTop_nhds_zero_nat
        have hsq : Tendsto (fun n : ℕ => (1 / (n : ℝ)) ^ 2) atTop (𝓝 0) := by
          simpa [pow_two] using h1.mul h1
        have := ((tendsto_const_nhds (x := (1 : ℝ))).add (h1.const_mul (2 : ℝ))).sub
          (hsq.const_mul (3 : ℝ))
        simpa using this
      refine hh.congr' ?_
      filter_upwards [eventually_ge_atTop 3] with w hw
      rw [nL_default hw]
      have hw3 : (3 : ℝ) ≤ w := by exact_mod_cast hw
      have hwne : (w : ℝ) ≠ 0 := by linarith
      have hc : ((w * w + 2 * w - 3 : ℕ) : ℝ) = (w : ℝ) ^ 2 + 2 * w - 3 := by
        push_cast [Nat.cast_sub (by nlinarith : 3 ≤ w * w + 2 * w)]
        ring
      rw [hc]
      field_simp
    have := hnL.mul tendsto_part
    rw [one_mul] at this
    exact this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hupp ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with w hw
    have hb : 0 < band w := by unfold band; omega
    have hpos : (0 : ℝ) < 2 ^ w := by positivity
    have hw0 : (0 : ℝ) < (w : ℝ) := by exact_mod_cast (by omega : 0 < w)
    have hval : (nL w (w * w) : ℝ) / (band w : ℝ) = ((w : ℝ) + 3) / 2 := by
      rw [nL_default hw]
      have hb2 : (band w : ℝ) = 2 * ((w : ℝ) - 1) := by
        unfold band; push_cast [Nat.cast_sub (by omega : 1 ≤ w)]; ring
      have hc : ((w * w + 2 * w - 3 : ℕ) : ℝ) = (w : ℝ) ^ 2 + 2 * w - 3 := by
        push_cast [Nat.cast_sub (by nlinarith : 3 ≤ w * w + 2 * w)]
        ring
      have hne : (w : ℝ) - 1 ≠ 0 := by
        have : (3 : ℝ) ≤ w := by exact_mod_cast hw
        linarith
      rw [hc, hb2]
      field_simp
      ring
    have hdiv : ((w : ℝ) + 1) / 2 ≤ ((nL w (w * w) / band w : ℕ) : ℝ) := by
      have hge2 := nat_div_cast_ge (a := nL w (w * w)) hb
      rw [hval] at hge2
      linarith
    have hr1 : ((w : ℝ) + 1) / 2 * (nQ w : ℝ) ≤ (r1 w (w * w) : ℝ) := by
      calc ((w : ℝ) + 1) / 2 * (nQ w : ℝ)
          ≤ ((nL w (w * w) / band w : ℕ) : ℝ) * (nQ w : ℝ) :=
            mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ = ((nL w (w * w) / band w * nQ w : ℕ) : ℝ) := by push_cast; ring
        _ ≤ (r1 w (w * w) : ℝ) := by exact_mod_cast r1_ge hw
    rw [← mul_div_assoc]
    gcongr
  · filter_upwards [eventually_ge_atTop 3] with w hw
    have hpos : (0 : ℝ) < 2 ^ w := by positivity
    have hr1 : (r1 w (w * w) : ℝ) ≤ (nL w (w * w) : ℝ) * (part w : ℝ) := by
      exact_mod_cast r1_le w
    rw [div_mul_div_comm]
    gcongr

/-! ### The size `N` and its leading term -/

/-- `N` at the default of `w ^ 2` holders, in closed form from `card_N` (`g = w * w`, so
`X5 w (w * w) = w ^ 3`): `E.card = w^2 band + w^2 pad + r1 + w^2 2^w / 2 + (w^5 + w^4 + 2 w^3) -
w^2`. -/
noncomputable def Ncf (w : ℕ) : ℝ :=
  (w : ℝ) ^ 2 * (band w : ℝ) + (w : ℝ) ^ 2 * (pad w (w * w) : ℝ) + (r1 w (w * w) : ℝ)
    + (w : ℝ) ^ 2 * 2 ^ w / 2 + ((w : ℝ) ^ 5 + (w : ℝ) ^ 4 + 2 * (w : ℝ) ^ 3) - (w : ℝ) ^ 2

/-- `Ncf w` is the family's size `(graph w (w * w)).E.card` for `w ≥ 3` (`card_N`). -/
lemma Ncf_eq_card {w : ℕ} [NeZero w] (_hw : 3 ≤ w) :
    Ncf w = ((graph w (w * w)).E.card : ℝ) := by
  have h := card_N (w := w) (g := w * w)
  have hX : X5 w (w * w) = w * w * w := by unfold X5; ring
  rw [hX] at h
  have hR := congrArg (fun n : ℕ => (n : ℝ)) h
  push_cast at hR
  rw [Ncf]
  linear_combination (-1 / 2 : ℝ) * hR

/-- `N` is positive for `w ≥ 2`: the `w^2 2^w / 2` term dominates the lone `- w^2`. -/
lemma Ncf_pos {w : ℕ} (hw : 2 ≤ w) : 0 < Ncf w := by
  rw [Ncf]
  have hb : (0 : ℝ) ≤ (band w : ℝ) := Nat.cast_nonneg _
  have hp : (0 : ℝ) ≤ (pad w (w * w) : ℝ) := Nat.cast_nonneg _
  have hr : (0 : ℝ) ≤ (r1 w (w * w) : ℝ) := Nat.cast_nonneg _
  have hwr : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have h2w : (4 : ℝ) ≤ 2 ^ w := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ w := by apply pow_le_pow_right₀ (by norm_num) hw
  nlinarith [mul_nonneg (sq_nonneg (w : ℝ)) hb, mul_nonneg (sq_nonneg (w : ℝ)) hp, hr,
    mul_le_mul_of_nonneg_left h2w (sq_nonneg (w : ℝ)), sq_nonneg (w : ℝ), hwr,
    pow_pos (show (0 : ℝ) < w by linarith) 3]

/-- The analytic core: `N / (w^2 2^w) → 3/2`, from `pad/2^w → 1/2`, `r1/(w^2 2^w) → 1/2`
(`tendsto_r1`), and `w^p / 2^w → 0`. -/
lemma tendsto_Ncf_div :
    Tendsto (fun w : ℕ => Ncf w / ((w : ℝ) ^ 2 * 2 ^ w)) atTop (𝓝 (3 / 2)) := by
  have hband : Tendsto (fun w : ℕ => (band w : ℝ) / 2 ^ w) atTop (𝓝 0) := by
    have h := ((tendsto_pow_div_two_pow 1).const_mul 2).sub
      ((tendsto_pow_div_two_pow 0).const_mul 2)
    simp only [mul_zero, sub_self] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with w hw
    have hpos : (0 : ℝ) < 2 ^ w := by positivity
    have hbval : (band w : ℝ) = 2 * (w : ℝ) - 2 := by
      unfold band; push_cast [Nat.cast_sub (by omega : 1 ≤ w)]; ring
    rw [hbval]; simp only [pow_one, pow_zero]; field_simp
  have hpoly : Tendsto (fun w : ℕ => ((w : ℝ) ^ 3 + (w : ℝ) ^ 2 + 2 * (w : ℝ)) / 2 ^ w)
      atTop (𝓝 0) := by
    have h := (((tendsto_pow_div_two_pow 3).add (tendsto_pow_div_two_pow 2)).add
      ((tendsto_pow_div_two_pow 1).const_mul 2))
    simp only [add_zero, mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with w hw
    have hpos : (0 : ℝ) < 2 ^ w := by positivity
    simp only [pow_one]; field_simp
  have hinv : Tendsto (fun w : ℕ => (1 : ℝ) / 2 ^ w) atTop (𝓝 0) := by
    simpa using tendsto_pow_div_two_pow 0
  have h := ((((hband.add tendsto_pad).add tendsto_r1).add
    (tendsto_const_nhds (x := (1 / 2 : ℝ)))).add hpoly).sub hinv
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with w hw
  have hpos : (0 : ℝ) < 2 ^ w := by positivity
  have hw0 : (w : ℝ) ≠ 0 := by positivity
  rw [Ncf]; field_simp

/-- `N` is about `w^2 (3 * 2^(w-1) + 2 w^3)` as the width grows: the ratio tends to `1`
(`docs/MULTI_BASE_LATTICE.md`, R9/O5). -/
lemma tendsto_N :
    Tendsto (fun w : ℕ => Ncf w / ((w : ℝ) ^ 2 * (3 * 2 ^ (w - 1) + 2 * (w : ℝ) ^ 3)))
      atTop (𝓝 1) := by
  have hhalf : Tendsto (fun w : ℕ => (3 : ℝ) * 2 ^ (w - 1) / 2 ^ w) atTop (𝓝 (3 / 2)) := by
    refine (tendsto_const_nhds (x := (3 / 2 : ℝ))).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with w hw
    have hpos : (0 : ℝ) < 2 ^ (w - 1) := by positivity
    have he : (2 : ℝ) ^ w = 2 * 2 ^ (w - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [he]; field_simp
  have hw3 : Tendsto (fun w : ℕ => 2 * (w : ℝ) ^ 3 / 2 ^ w) atTop (𝓝 0) := by
    have := (tendsto_pow_div_two_pow 3).const_mul 2
    simpa [mul_div_assoc] using this
  have hden : Tendsto (fun w : ℕ =>
      ((w : ℝ) ^ 2 * (3 * 2 ^ (w - 1) + 2 * (w : ℝ) ^ 3)) / ((w : ℝ) ^ 2 * 2 ^ w))
      atTop (𝓝 (3 / 2)) := by
    have h := hhalf.add hw3
    norm_num at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with w hw
    have hpos : (0 : ℝ) < 2 ^ w := by positivity
    have hw0 : (w : ℝ) ≠ 0 := by positivity
    field_simp
  have hfin := tendsto_Ncf_div.div hden (by norm_num : (3 / 2 : ℝ) ≠ 0)
  norm_num at hfin
  refine hfin.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with w hw
  have hpos : (0 : ℝ) < 2 ^ w := by positivity
  have hw0 : (w : ℝ) ≠ 0 := by positivity
  have h3 : (3 * (2 : ℝ) ^ (w - 1) + 2 * (w : ℝ) ^ 3) ≠ 0 := by positivity
  simp only [Pi.div_apply]
  field_simp

/-! ### The ratios -/

/-- Every ratio below reduces to `N / (w^2 2^w) → 3/2` (`tendsto_Ncf_div`): a count whose
`w^(a+2) 2^w`-scaled form tends to `c` tends to `c / (3/2)` once divided by `w^a N`. -/
lemma tendsto_ratio_of (a : ℕ) {f : ℕ → ℝ} {c : ℝ}
    (h : Tendsto (fun w : ℕ => f w / ((w : ℝ) ^ (a + 2) * 2 ^ w)) atTop (𝓝 c)) :
    Tendsto (fun w : ℕ => f w / ((w : ℝ) ^ a * Ncf w)) atTop (𝓝 (c / (3 / 2))) := by
  refine (h.div tendsto_Ncf_div (by norm_num)).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with w hw
  have hpos : (0 : ℝ) < 2 ^ w := by positivity
  have hw0 : (w : ℝ) ≠ 0 := by positivity
  have hN : Ncf w ≠ 0 := (Ncf_pos hw).ne'
  simp only [Pi.div_apply]
  rw [pow_add]
  field_simp

/-- `(1 + 1/w) - (3 + 1/w) / 2^w → 1`: the shape of both the B-node and the G-node costs once
scaled by `w^(a+2) 2^w`. -/
lemma tendsto_inv_form :
    Tendsto (fun w : ℕ => (1 + 1 / (w : ℝ)) - (3 + 1 / (w : ℝ)) * (1 / 2 ^ w)) atTop (𝓝 1) := by
  have hinvw : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hinv2 : Tendsto (fun w : ℕ => (1 : ℝ) / 2 ^ w) atTop (𝓝 0) := by
    simpa using tendsto_pow_div_two_pow 0
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).add hinvw).sub
    (((tendsto_const_nhds (x := (3 : ℝ))).add hinvw).mul hinv2)
  rw [show (1 : ℝ) + 0 - (3 + 0) * 0 = 1 by norm_num] at h
  exact h

/-- The B-content count `w^4 (w 2^(w-1) - w)` (`bEntries_default`). -/
noncomputable def countR (w : ℕ) : ℝ := ((w ^ 4 * (w * 2 ^ (w - 1) - w) : ℕ) : ℝ)

/-- The B-content count levels toward `W^3 N / 3`: `count / (w^3 N) → 1/3`. -/
theorem tendsto_count :
    Tendsto (fun w : ℕ => countR w / ((w : ℝ) ^ 3 * Ncf w)) atTop (𝓝 (1 / 3)) := by
  have hnum : Tendsto (fun w : ℕ => countR w / ((w : ℝ) ^ (3 + 2) * 2 ^ w))
      atTop (𝓝 (1 / 2)) := by
    have h := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub (tendsto_pow_div_two_pow 0)
    simp only [pow_zero, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with w hw
    have hpos : (0 : ℝ) < 2 ^ (w - 1) := by positivity
    have he : (2 : ℝ) ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ']; congr 1; omega
    have hle : w ≤ w * 2 ^ (w - 1) := by
      calc w = w * 1 := (mul_one w).symm
        _ ≤ w * 2 ^ (w - 1) := Nat.mul_le_mul_left w Nat.one_le_two_pow
    have hw0 : (w : ℝ) ≠ 0 := by positivity
    rw [countR, Nat.cast_mul, Nat.cast_sub hle]
    push_cast
    rw [he]
    field_simp
  have := tendsto_ratio_of 3 hnum
  rw [show (1 / 2 : ℝ) / (3 / 2) = 1 / 3 by norm_num] at this
  exact this

/-- `∑ k C(w,k) = w 2^(w-1)`, doubled to stay in `ℕ`, by the reflection `k ↦ w - k`. -/
lemma sum_range_mul_choose (w : ℕ) :
    2 * ∑ k ∈ range (w + 1), k * w.choose k = w * 2 ^ w := by
  have hrefl : ∑ k ∈ range (w + 1), k * w.choose k =
      ∑ k ∈ range (w + 1), (w - k) * w.choose k := by
    rw [← Finset.sum_range_reflect (fun k => k * w.choose k) (w + 1)]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    have hk' : k ≤ w := by omega
    have he : w + 1 - 1 - k = w - k := by omega
    change (w + 1 - 1 - k) * w.choose (w + 1 - 1 - k) = (w - k) * w.choose k
    rw [he, Nat.choose_symm hk']
  have h2 : 2 * ∑ k ∈ range (w + 1), k * w.choose k =
      ∑ k ∈ range (w + 1), (k * w.choose k + (w - k) * w.choose k) := by
    rw [Finset.sum_add_distrib, ← hrefl]; ring
  have h3 : ∑ k ∈ range (w + 1), (k * w.choose k + (w - k) * w.choose k) =
      ∑ k ∈ range (w + 1), w * w.choose k := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_range] at hk
    rw [← Nat.add_mul]
    congr 1
    omega
  rw [h2, h3, ← Finset.mul_sum, Nat.sum_range_choose]

/-- The hash-consed B nodes per pair of segment and rest start:
`∑_{k=2}^w C(w,k) (1 + 2k) = (w+1) 2^w - 3w - 1`. -/
lemma sum_choose_weighted {w : ℕ} (hw : 2 ≤ w) :
    ∑ k ∈ Icc 2 w, w.choose k * (1 + 2 * k) = (w + 1) * 2 ^ w - 3 * w - 1 := by
  have hrange : ∑ k ∈ range (w + 1), w.choose k * (1 + 2 * k) = (w + 1) * 2 ^ w := by
    have hexp : ∀ k, w.choose k * (1 + 2 * k) = w.choose k + 2 * (k * w.choose k) := by
      intro k; ring
    simp_rw [hexp]
    rw [Finset.sum_add_distrib, Nat.sum_range_choose, ← Finset.mul_sum, sum_range_mul_choose]
    ring
  have h01 : ∑ k ∈ Ico 0 2, w.choose k * (1 + 2 * k) = 1 + 3 * w := by
    rw [Finset.sum_Ico_succ_top (by norm_num : 0 ≤ 1), Finset.sum_Ico_succ_top (le_refl 0),
      Finset.Ico_self, Finset.sum_empty]
    simp only [Nat.choose_zero_right, Nat.choose_one_right]
    ring
  have key : (w + 1) * 2 ^ w = (1 + 3 * w) + ∑ k ∈ Icc 2 w, w.choose k * (1 + 2 * k) := by
    rw [← hrange, Finset.range_eq_Ico,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le 2) (by omega : 2 ≤ w + 1),
      Finset.Ico_add_one_right_eq_Icc, h01]
  generalize ∑ k ∈ Icc 2 w, w.choose k * (1 + 2 * k) = S at key ⊢
  generalize (w + 1) * 2 ^ w = A at key ⊢
  omega

/-- The hash-consed B nodes over the `w^4` pairs, `w^4 ((w+1) 2^w - 3w - 1)`. -/
noncomputable def bnodeR (w : ℕ) : ℝ := (w : ℝ) ^ 4 * (((w : ℝ) + 1) * 2 ^ w - 3 * w - 1)

/-- `bnodeR` is the B-node cost `w^4 ∑_{k=2}^w C(w,k) (1 + 2k)` of `cost_values`, for `w ≥ 2`. -/
lemma bnodeR_eq {w : ℕ} (hw : 2 ≤ w) :
    bnodeR w = ((w ^ 4 * ∑ k ∈ Icc 2 w, w.choose k * (1 + 2 * k) : ℕ) : ℝ) := by
  have hge : 3 * w + 1 ≤ (w + 1) * 2 ^ w := by
    have h1 : w < 2 ^ w := Nat.lt_two_pow_self
    nlinarith
  rw [sum_choose_weighted hw, Nat.sub_sub, Nat.cast_mul, Nat.cast_sub hge, bnodeR]
  push_cast
  ring

/-- The hash-consed B nodes are order `w^3 N`: `B / (w^3 N) → 2/3`. -/
theorem tendsto_bnodes :
    Tendsto (fun w : ℕ => bnodeR w / ((w : ℝ) ^ 3 * Ncf w)) atTop (𝓝 (2 / 3)) := by
  have hnum : Tendsto (fun w : ℕ => bnodeR w / ((w : ℝ) ^ (3 + 2) * 2 ^ w)) atTop (𝓝 1) := by
    refine tendsto_inv_form.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with w hw
    have hpos : (0 : ℝ) < 2 ^ w := by positivity
    have hw0 : (w : ℝ) ≠ 0 := by positivity
    rw [bnodeR]; field_simp; ring
  have := tendsto_ratio_of 3 hnum
  rw [show (1 : ℝ) / (3 / 2) = 2 / 3 by norm_num] at this
  exact this

/-- The split trie over the `w^4` pairs, `w^4 (5 * 2^w - 2w - 5)`: `3` per chain and `5` per
internal node. -/
noncomputable def trieR (w : ℕ) : ℝ := (w : ℝ) ^ 4 * (5 * 2 ^ w - 2 * w - 5)

/-- `trieR` is the split trie's cost `w^4 (3w + 5 trie w 0 6)` of `cost_values` for `w ≤ 64`,
the widths at which the depth-6 trie covers every chain (`trie_nodes`). -/
lemma trieR_eq {w : ℕ} (hw : w ≤ 64) :
    trieR w = ((w ^ 4 * (3 * w + 5 * trie w 0 6) : ℕ) : ℝ) := by
  have hge : w + 1 ≤ 2 ^ w := Nat.lt_two_pow_self
  rw [trie_nodes hw, Nat.sub_sub, trieR]
  push_cast [Nat.cast_sub hge]
  ring

/-- The split trie levels toward `(10/3) W^2 N`: `trie / (w^2 N) → 10/3`. -/
theorem tendsto_trie :
    Tendsto (fun w : ℕ => trieR w / ((w : ℝ) ^ 2 * Ncf w)) atTop (𝓝 (10 / 3)) := by
  have hnum : Tendsto (fun w : ℕ => trieR w / ((w : ℝ) ^ (2 + 2) * 2 ^ w)) atTop (𝓝 5) := by
    have h := ((tendsto_const_nhds (x := (5 : ℝ))).sub
      ((tendsto_pow_div_two_pow 1).const_mul 2)).sub ((tendsto_pow_div_two_pow 0).const_mul 5)
    simp only [mul_zero, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with w hw
    have hpos : (0 : ℝ) < 2 ^ w := by positivity
    have hw0 : (w : ℝ) ≠ 0 := by positivity
    rw [trieR]; simp only [pow_one, pow_zero]; field_simp; ring
  have := tendsto_ratio_of 2 hnum
  rw [show (5 : ℝ) / (3 / 2) = 10 / 3 by norm_num] at this
  exact this

/-- One holder's G nodes, `w nS + 2 w ∑ |S|` (`gJoint_cost`), are `(w^2 + w) 2^w - 3w^2 - w`. -/
lemma gholder_eq (w : ℕ) :
    ((w * nS w + 2 * (w * ∑ i ∈ range (nS w), (setAt w i).card) : ℕ) : ℝ) =
      ((w : ℝ) ^ 2 + w) * 2 ^ w - 3 * (w : ℝ) ^ 2 - w := by
  have hge : w + 1 ≤ 2 ^ w := Nat.lt_two_pow_self
  have hnS : (nS w : ℝ) = (2 : ℝ) ^ w - ((w : ℝ) + 1) := by
    unfold nS; push_cast [Nat.cast_sub hge]; ring
  have hsR := congrArg (fun n : ℕ => (n : ℝ)) (sum_card_setAt w)
  push_cast at hsR ⊢
  rw [hnS]
  linear_combination (w : ℝ) * hsR

/-- The joint value's G nodes at the default `w^2` holders, each pricing
`(w^2 + w) 2^w - 3w^2 - w` (`gholder_eq`). -/
noncomputable def gnodeR (w : ℕ) : ℝ :=
  (w : ℝ) ^ 2 * (((w : ℝ) ^ 2 + w) * 2 ^ w - 3 * (w : ℝ) ^ 2 - w)

/-- The joint value's G nodes level toward `(2/3) W^2 N`: `G / (w^2 N) → 2/3`. -/
theorem tendsto_gnodes :
    Tendsto (fun w : ℕ => gnodeR w / ((w : ℝ) ^ 2 * Ncf w)) atTop (𝓝 (2 / 3)) := by
  have hnum : Tendsto (fun w : ℕ => gnodeR w / ((w : ℝ) ^ (2 + 2) * 2 ^ w)) atTop (𝓝 1) := by
    refine tendsto_inv_form.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with w hw
    have hpos : (0 : ℝ) < 2 ^ w := by positivity
    have hw0 : (w : ℝ) ≠ 0 := by positivity
    rw [gnodeR]; field_simp; ring
  have := tendsto_ratio_of 2 hnum
  rw [show (1 : ℝ) / (3 / 2) = 2 / 3 by norm_num] at this
  exact this

end ClusterFamily

end BaseMonoidLattice
