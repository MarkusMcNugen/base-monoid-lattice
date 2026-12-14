/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.RandomWidthLower

/-!
# The limit of the last-passage value among Bernoulli points

`docs/MULTI_BASE_LATTICE.md`, the width paragraph; `RandomWidthUpper.lean` and
`RandomWidthLower.lean` for the two bounds on the `m` by `m` square. At density `s^2` the value
with no boundary, per column, tends to `2 s / (1 + s)`, first in mean and then in probability.

* `tendsto_mean`: its mean per column tends to `2 aStar s`. The upper bound holds at every `m`;
  the lower bound takes blocks of `m / K + 1` exits, so at most `K` of them, with `ε = γ / 4` and
  `K` past `4 / γ + 2 / gap`: every error term is then at most a fixed share of `γ` once
  `1 / m + 4 K / sqrt m` is small.
* `Ew_chebyshev`: the mean of the indicator of `|f - c| ≥ t` is at most `Ew ((f - c)^2) / t^2`.
* `tendsto_prob`: the probability that the value per column is `γ` or more from `2 aStar s` tends
  to `0`, by Chebyshev with variance at most `m`.
-/

@[expose] public section

namespace BaseMonoidLattice

namespace RandomWidth

/-- The mean of the value with no boundary on the `m` by `m` square at density `s^2`, per column,
tends to `2 s / (1 + s)`. -/
theorem tendsto_mean {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    Filter.Tendsto (fun m : ℕ => Ew (s ^ 2) m m (fun W => (lastL m W : ℝ)) / m)
      Filter.atTop (nhds (2 * aStar s)) := by
  have ha0 := aStar_nonneg hs0
  have ha1 := aStar_le_one hs0
  rw [tendsto_order]
  constructor
  · intro lo hlo
    obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = 2 * aStar s - lo := ⟨_, rfl⟩
    have hγ0 : 0 < γ := by linarith
    have hε0 : 0 < γ / 4 := by positivity
    have hg0 : 0 < gap s (γ / 4) := gap_pos hs0 hs1 hε0
    obtain ⟨K, hK⟩ : ∃ K : ℕ, K = Nat.ceil (4 / γ + 2 / gap s (γ / 4)) + 1 := ⟨_, rfl⟩
    have hK1 : 1 ≤ K := by omega
    have hK0 : (0 : ℝ) < K := by exact_mod_cast hK1
    have hKr : 4 / γ + 2 / gap s (γ / 4) ≤ (K : ℝ) := by
      have h := Nat.le_ceil (4 / γ + 2 / gap s (γ / 4))
      have hc : (K : ℝ) = (Nat.ceil (4 / γ + 2 / gap s (γ / 4)) : ℝ) + 1 := by
        rw [hK]; push_cast; ring
      linarith
    have hγK : 4 ≤ γ * K := by
      have h := le_trans (le_add_of_nonneg_right (by positivity : (0 : ℝ) ≤ 2 / gap s (γ / 4)))
        hKr
      rw [div_le_iff₀ hγ0] at h
      linarith
    have hgK : 2 ≤ gap s (γ / 4) * K := by
      have h := le_trans (le_add_of_nonneg_left (by positivity : (0 : ℝ) ≤ 4 / γ)) hKr
      rw [div_le_iff₀ hg0] at h
      linarith
    have h1 : Filter.Tendsto (fun m : ℕ => 1 / (m : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have h2 : Filter.Tendsto (fun m : ℕ => 1 / Real.sqrt m) Filter.atTop (nhds 0) := by
      have := tendsto_inv_atTop_zero.comp
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      simpa [Function.comp_def, one_div] using this
    have he : Filter.Tendsto (fun m : ℕ => 1 / (m : ℝ) + 4 * (K : ℝ) * (1 / Real.sqrt m))
        Filter.atTop (nhds 0) := by
      have := h1.add (h2.const_mul (4 * (K : ℝ)))
      simpa using this
    have hmin : 0 < min (gap s (γ / 4) / 2) (γ / 2) := lt_min (by positivity) (by positivity)
    filter_upwards [he.eventually (gt_mem_nhds hmin), Filter.eventually_ge_atTop 1] with m hme hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have hsq := Real.sqrt_nonneg (m : ℝ)
    have hk : (m : ℝ) * (1 / Real.sqrt m) = Real.sqrt m := by rw [mul_one_div, Real.div_sqrt]
    have hexp : (m : ℝ) * (1 / (m : ℝ) + 4 * (K : ℝ) * (1 / Real.sqrt m)) =
        1 + 4 * K * Real.sqrt m := by
      rw [mul_add, mul_one_div_cancel hm0.ne',
        show (m : ℝ) * (4 * (K : ℝ) * (1 / Real.sqrt m)) =
          4 * K * ((m : ℝ) * (1 / Real.sqrt m)) by ring, hk]
    have hgm : 1 + 4 * K * Real.sqrt m < m * (gap s (γ / 4) / 2) := by
      have h := mul_lt_mul_of_pos_left (lt_of_lt_of_le hme (min_le_left _ _)) hm0
      linarith
    have hγm : 1 + 4 * K * Real.sqrt m < m * (γ / 2) := by
      have h := mul_lt_mul_of_pos_left (lt_of_lt_of_le hme (min_le_right _ _)) hm0
      linarith
    obtain ⟨b, hb⟩ : ∃ b : ℕ, b = m / K + 1 := ⟨_, rfl⟩
    have hb1 : 1 ≤ b := by rw [hb]; exact Nat.le_add_left 1 (m / K)
    have hJ : m / b + 1 ≤ K := by
      have hmb : m < K * b := by rw [hb]; exact Nat.lt_mul_div_succ m (by omega)
      exact Nat.succ_le_of_lt
        ((Nat.div_lt_iff_lt_mul (Nat.lt_of_lt_of_le Nat.zero_lt_one hb1)).mpr hmb)
    have hJr : ((m / b + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast hJ
    have hbr : (b : ℝ) ≤ m / K + 1 := by
      have hc : (b : ℝ) = ((m / K : ℕ) : ℝ) + 1 := by rw [hb]; push_cast; ring
      have := Nat.cast_div_le (m := m) (n := K) (α := ℝ)
      linarith
    have hmK_g : (m : ℝ) / K ≤ m * (gap s (γ / 4) / 2) := by
      rw [div_le_iff₀ hK0]
      have : (m : ℝ) * 1 ≤ m * (gap s (γ / 4) * K / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hm0.le
      linarith
    have hmK_γ : (m : ℝ) / K ≤ m * (γ / 4) := by
      rw [div_le_iff₀ hK0]
      have : (m : ℝ) * 1 ≤ m * (γ * K / 4) := mul_le_mul_of_nonneg_left (by linarith) hm0.le
      linarith
    have hba : (b : ℝ) * aStar s ≤ b := mul_le_of_le_one_right (Nat.cast_nonneg b) ha1
    have hJs : 4 * ((m / b + 1 : ℕ) : ℝ) * Real.sqrt m ≤ 4 * K * Real.sqrt m := by
      have := mul_le_mul_of_nonneg_right hJr hsq
      linarith
    have hcond : b * aStar s + 4 * ((m / b + 1 : ℕ) : ℝ) * Real.sqrt m <
        m * gap s (γ / 4) := by
      linarith
    have hlb := lower_bound hs0 hs1 hε0 m b hb1 hcond
    have hεm : γ / 4 * m * aStar s ≤ γ / 4 * m :=
      mul_le_of_le_one_right (by positivity) ha1
    have hlo : lo = 2 * aStar s - γ := by linarith
    rw [lt_div_iff₀ hm0, hlo]
    rw [add_mul] at hlb
    linarith
  · intro hi hhi
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have h := expect_lastL_le_sq hs0.le hs1.le m m
    rw [div_lt_iff₀ hm0]
    have e : ((m : ℝ) + m) * (s / (1 + s)) = 2 * aStar s * m := by unfold aStar; ring
    have h3 := mul_lt_mul_of_pos_right hhi hm0
    linarith

/-- Chebyshev: the mean of the indicator of `|f - c| ≥ t` is at most `Ew ((f - c)^2) / t^2`. -/
lemma Ew_chebyshev {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m n : ℕ) (f : List (List Bool) → ℝ)
    (c t : ℝ) (ht : 0 < t) :
    Ew p m n (fun W => if t ≤ |f W - c| then 1 else 0) ≤
      Ew p m n (fun W => (f W - c) ^ 2) / t ^ 2 := by
  rw [le_div_iff₀ (by positivity)]
  have h := Ew_lin p (t ^ 2) 0 m n (fun W => if t ≤ |f W - c| then 1 else 0) (fun _ => 0)
  simp only [zero_mul, add_zero, Ew_const] at h
  rw [mul_comm, ← h]
  apply Ew_mono hp0 hp1 m n
  intro W
  split_ifs with hW
  · have : t ^ 2 ≤ |f W - c| ^ 2 := pow_le_pow_left₀ ht.le hW 2
    rw [sq_abs] at this
    linarith
  · simp only [mul_zero]
    exact sq_nonneg _

/-- The value with no boundary on the `m` by `m` square at density `s^2`, per column, tends to
`2 s / (1 + s)` in probability: for every `γ > 0` the probability that it is `γ` or more away
tends to `0`. -/
theorem tendsto_prob {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {γ : ℝ} (hγ : 0 < γ) :
    Filter.Tendsto (fun m : ℕ => Ew (s ^ 2) m m (fun W =>
      if γ ≤ |(lastL m W : ℝ) / m - 2 * aStar s| then 1 else 0)) Filter.atTop (nhds 0) := by
  have hp0 : 0 ≤ s ^ 2 := sq_nonneg s
  have hp1 : s ^ 2 ≤ 1 := by nlinarith
  have hmean := tendsto_mean hs0 hs1
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hmean) (γ / 2) (by positivity)
  have hup : Filter.Tendsto (fun m : ℕ => (4 / γ ^ 2) / (m : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
  · filter_upwards with m
    calc (0 : ℝ) = Ew (s ^ 2) m m (fun _ => 0) := (Ew_const _ 0 m m).symm
      _ ≤ _ := Ew_mono hp0 hp1 m m (fun W => by split_ifs <;> norm_num)
  · filter_upwards [Filter.eventually_ge_atTop (max M 1)] with m hm
    have hmM : M ≤ m := le_trans (le_max_left _ _) hm
    have hm1 : 1 ≤ m := le_trans (le_max_right _ _) hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    set EL := Ew (s ^ 2) m m (fun W => (lastL m W : ℝ)) with hEL
    have hclose : |EL / m - 2 * aStar s| < γ / 2 := by
      have := hM m hmM
      rwa [Real.dist_eq] at this
    have hpt : ∀ W : List (List Bool),
        (if γ ≤ |(lastL m W : ℝ) / m - 2 * aStar s| then (1 : ℝ) else 0) ≤
          (if γ * m / 2 ≤ |(lastL m W : ℝ) - EL| then 1 else 0) := by
      intro W
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso
        apply h2
        have htri : |(lastL m W : ℝ) / m - 2 * aStar s| ≤
            |(lastL m W : ℝ) / m - EL / m| + |EL / m - 2 * aStar s| := abs_sub_le _ _ _
        have hdiv : |(lastL m W : ℝ) / m - EL / m| = |(lastL m W : ℝ) - EL| / m := by
          rw [← sub_div, abs_div, abs_of_pos hm0]
        rw [hdiv] at htri
        have : γ / 2 ≤ |(lastL m W : ℝ) - EL| / m := by linarith
        rw [le_div_iff₀ hm0] at this
        linarith
      · norm_num
      · exact le_rfl
    calc Ew (s ^ 2) m m (fun W => if γ ≤ |(lastL m W : ℝ) / m - 2 * aStar s| then 1 else 0)
        ≤ Ew (s ^ 2) m m (fun W => if γ * m / 2 ≤ |(lastL m W : ℝ) - EL| then 1 else 0) :=
          Ew_mono hp0 hp1 m m hpt
      _ ≤ Ew (s ^ 2) m m (fun W => ((lastL m W : ℝ) - EL) ^ 2) / (γ * m / 2) ^ 2 :=
          Ew_chebyshev hp0 hp1 m m _ EL _ (by positivity)
      _ = VarW (s ^ 2) m m (fun W => (lastL m W : ℝ)) / (γ * m / 2) ^ 2 := by
          rw [Ew_sq_dev, hEL, sub_self]
          ring
      _ ≤ m / (γ * m / 2) ^ 2 := by
          apply div_le_div_of_nonneg_right (varW_lastL_le hp0 hp1 m m) (by positivity)
      _ = (4 / γ ^ 2) / m := by
          field_simp
          ring

end RandomWidth

end BaseMonoidLattice
