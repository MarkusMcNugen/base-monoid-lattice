/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.CloneMatching

/-!
# The clone family's shares as the band grows

`docs/MULTI_BASE_LATTICE.md`, O4, case (c): the doc's clone family (`docClone`: `W` bases of `W`
clones each, `W` periods, `K = 2 W + 1`) as the meeting values grow. The band starts meeting
value `j` at `floor (j a)`, `a = (W + 1) / (W - 1)` (`rate`, `st_real`), so `N` stays within a
constant of `λ n`, `λ = (W + 3) a + 3 W + 1` (`nRate`, `N_near`), and the largest matching within
a constant of `W^2 a n` (`M_near`); a sequence within a constant of `l n` has `x n / n → l`
(`tendsto_div_of_near`). So the case (c) triples, `W^2 n (2 W + 1)` (`card_joins`), tend to
`(2 W + 1) (W - 1) / (4 W^2 + 2 W + 2)` of `W^2 N` (`tendsto_triples`), and the largest matching
to `W (W + 1) / (4 W^2 + 2 W + 2)` of `W N` (`tendsto_matching`): `27 / 74` and `10 / 37` at
`W = 4`, `119 / 274` and `36 / 137` at `8`, `275 / 602` and `78 / 301` at `12`, `495 / 1058` and
`136 / 529` at `16` (`limit_values`), the matching's share falling toward `1 / 4` and the
triples' rising toward `1 / 2`.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CloneCaseC

open CaseCPairs FlatCycles

/-- The doc's clone family: `W` bases of `W` clones, `W` periods, `K = 2 W + 1`. -/
def docClone (W n : ℕ) : Shape := ⟨W, 2 * W + 1, W, W, W, n⟩

lemma docClone_valid {W n : ℕ} (hW : 2 ≤ W) (hn : 0 < n) : (docClone W n).Valid where
  two_le_W := hW
  W_lt_K := by
    change 2 * W < 2 * W + 1
    omega
  P_pos := by
    change 0 < W
    omega
  P_le := le_refl W
  D_pos := by
    change 0 < W
    omega
  D_le := le_refl W
  E_pos := by
    change 0 < W
    omega
  E_le := le_refl W
  n_pos := hn

/-- `x n / n` tends to `l` when `x n` stays within a constant of `l n`. -/
lemma tendsto_div_of_near {x : ℕ → ℝ} {l c : ℝ} (h : ∀ n : ℕ, 1 ≤ n → |x n - l * n| ≤ c) :
    Filter.Tendsto (fun n : ℕ => x n / n) Filter.atTop (nhds l) := by
  have hc : Filter.Tendsto (fun n : ℕ => c / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h1 : Filter.Tendsto (fun n : ℕ => l - c / n) Filter.atTop (nhds l) := by
    simpa using (tendsto_const_nhds (x := l)).sub hc
  have h2 : Filter.Tendsto (fun n : ℕ => l + c / n) Filter.atTop (nhds l) := by
    simpa using (tendsto_const_nhds (x := l)).add hc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hb := abs_le.mp (h n hn)
    have e : l - c / n = (l * n - c) / n := by field_simp
    rw [e]
    exact (div_le_div_iff_of_pos_right hpos).mpr (by linarith [hb.1])
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hb := abs_le.mp (h n hn)
    have e : l + c / n = (l * n + c) / n := by field_simp
    rw [e]
    exact (div_le_div_iff_of_pos_right hpos).mpr (by linarith [hb.2])

/-- The band's start step, `a = (W + 1) / (W - 1)`. -/
noncomputable def rate (W : ℕ) : ℝ := ((W : ℝ) + 1) / ((W : ℝ) - 1)

/-- `N / n` in the limit: `λ = (W + 3) a + 3 W + 1`. -/
noncomputable def nRate (W : ℕ) : ℝ := ((W : ℝ) + 3) * rate W + 3 * W + 1

/-- The constant `N` stays within of `λ n`. -/
noncomputable def cN (W : ℕ) : ℝ :=
  ((W : ℝ) + 2) * W * (2 * W + 1) + ((W : ℝ) + 3) * (2 * W + 2 + rate W) + (W : ℝ) ^ 2

/-- The constant the largest matching stays within of `W^2 a n`. -/
noncomputable def cM (W : ℕ) : ℝ := (W : ℝ) ^ 2 * (6 * W + 3 + rate W)

variable {W n : ℕ}

lemma rate_pos (hW : 2 ≤ W) : 0 < rate W := by
  unfold rate
  have : (2 : ℝ) ≤ W := by exact_mod_cast hW
  apply div_pos <;> linarith

lemma docClone_X (hW : 1 ≤ W) : (docClone W n).X = W := by
  change (W * W + W - 1) / W = W
  have h : W * W + W - 1 = (W - 1) + W * W := by omega
  rw [h, Nat.add_mul_div_left _ _ (by omega : 0 < W), Nat.div_eq_of_lt (by omega : W - 1 < W),
    zero_add]

lemma docClone_N (hW : 1 ≤ W) : (docClone W n).N = (W * W + 2 * W) * (docClone W n).band.C +
    (docClone W n).band.L + n * (3 * W + 1) + W * W := by
  rw [Shape.card_N, docClone_X hW]
  change W * (docClone W n).band.C * 2 + (docClone W n).band.L + n * (2 * W + 1) + n * W +
    W * W + W * W * (docClone W n).band.C = _
  ring

/-- `L < P C + P K`: the classes miss at most one window's worth. -/
lemma L_lt_C (S : BandCaseC.Shape) (hP : 0 < S.P) (hK : 0 < S.K) :
    S.L < S.P * S.C + S.P * S.K := by
  unfold BandCaseC.Shape.C
  have h1 := Nat.div_add_mod' S.L (S.P * S.K)
  have h2 := Nat.mod_lt S.L (Nat.mul_pos hP hK)
  have h3 : S.P * (S.L / (S.P * S.K) * S.K) = S.L / (S.P * S.K) * (S.P * S.K) := by ring
  rw [Nat.mul_add, h3]
  omega

/-- The band's start, `floor (j a)`, within one of `j a`. -/
lemma st_real (hW : 2 ≤ W) (j : ℕ) :
    ((docClone W n).band.st j : ℝ) ≤ j * rate W ∧
      (j : ℝ) * rate W - 1 < (docClone W n).band.st j := by
  have hst : (docClone W n).band.st j = j * (W + 1) / (W - 1) := by
    change j * (2 * W + 1 - W) / (W - 1) = _
    rw [show 2 * W + 1 - W = W + 1 by omega]
  rw [hst]
  set q := j * (W + 1) / (W - 1) with hq
  have hd : 0 < W - 1 := by omega
  have h1 : q * (W - 1) ≤ j * (W + 1) := Nat.div_mul_le_self _ _
  have h2 : j * (W + 1) < (q + 1) * (W - 1) := by
    have e1 := Nat.div_add_mod' (j * (W + 1)) (W - 1)
    have e2 := Nat.mod_lt (j * (W + 1)) hd
    rw [← hq] at e1
    rw [Nat.add_one_mul]
    omega
  have hW1 : ((W - 1 : ℕ) : ℝ) = (W : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ W), Nat.cast_one]
  have hpos : (0 : ℝ) < (W : ℝ) - 1 := by
    have : (2 : ℝ) ≤ W := by exact_mod_cast hW
    linarith
  have r1 : (q : ℝ) * ((W : ℝ) - 1) ≤ j * ((W : ℝ) + 1) := by
    rw [← hW1]
    exact_mod_cast h1
  have r2 : (j : ℝ) * ((W : ℝ) + 1) < ((q : ℝ) + 1) * ((W : ℝ) - 1) := by
    rw [← hW1]
    exact_mod_cast h2
  unfold rate
  constructor
  · rw [mul_div_assoc', le_div_iff₀ hpos]
    exact r1
  · rw [mul_div_assoc', sub_lt_iff_lt_add, div_lt_iff₀ hpos]
    exact r2

/-- The facts behind `N_near` and `M_near`, read as reals. -/
lemma real_facts (hW : 3 ≤ W) (hn : 1 ≤ n) :
    ((docClone W n).N : ℝ) = ((W : ℝ) ^ 2 + 2 * W) * (docClone W n).band.C +
        (docClone W n).band.L + n * (3 * W + 1) + (W : ℝ) ^ 2 ∧
      ((docClone W n).band.L : ℝ) = (docClone W n).band.st (n - 1) + (2 * W + 1) ∧
      (W : ℝ) * (docClone W n).band.C ≤ (docClone W n).band.L + W * (2 * W + 1) ∧
      ((docClone W n).band.L : ℝ) < W * (docClone W n).band.C + W * (2 * W + 1) ∧
      ((docClone W n).band.st (n - 1) : ℝ) ≤ ((n : ℝ) - 1) * rate W ∧
      ((n : ℝ) - 1) * rate W - 1 < (docClone W n).band.st (n - 1) := by
  have hN := docClone_N (W := W) (n := n) (by omega)
  have hC1 : W * (docClone W n).band.C ≤ (docClone W n).band.L + W * (2 * W + 1) :=
    (docClone W n).band.P_mul_C_le
  have hC2 : (docClone W n).band.L < W * (docClone W n).band.C + W * (2 * W + 1) :=
    L_lt_C (docClone W n).band (by change 0 < W; omega) (by change 0 < 2 * W + 1; omega)
  have hL : (docClone W n).band.L = (docClone W n).band.st (n - 1) + (2 * W + 1) := rfl
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  obtain ⟨hs1, hs2⟩ := st_real (W := W) (n := n) (by omega) (n - 1)
  rw [hn1] at hs1 hs2
  refine ⟨?_, ?_, ?_, ?_, hs1, hs2⟩
  · rw [hN]
    push_cast
    ring
  · rw [hL]
    push_cast
    ring
  · exact_mod_cast hC1
  · exact_mod_cast hC2

/-- `N` stays within `cN` of `λ n`. -/
lemma N_near (hW : 3 ≤ W) (n : ℕ) (hn : 1 ≤ n) :
    |((docClone W n).N : ℝ) - nRate W * n| ≤ cN W := by
  obtain ⟨hN, hL, hC1, hC2, hs1, hs2⟩ := real_facts (W := W) (n := n) hW hn
  set c : ℝ := (((docClone W n).band.C : ℕ) : ℝ)
  set l : ℝ := (((docClone W n).band.L : ℕ) : ℝ)
  set s : ℝ := (((docClone W n).band.st (n - 1) : ℕ) : ℝ)
  set a : ℝ := rate W with ha
  have hWr : (3 : ℝ) ≤ W := by exact_mod_cast hW
  have ha0 : 0 < a := rate_pos (by omega)
  have p1 : ((W : ℝ) + 2) * ((W : ℝ) * c - l) ≤ ((W : ℝ) + 2) * ((W : ℝ) * (2 * W + 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have p2 : ((W : ℝ) + 2) * (-((W : ℝ) * (2 * W + 1))) ≤ ((W : ℝ) + 2) * ((W : ℝ) * c - l) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have p3 : ((W : ℝ) + 3) * (s - ((n : ℝ) - 1) * a) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have p4 : ((W : ℝ) + 3) * (((n : ℝ) - 1) * a - 1 - s) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hWa : 0 ≤ (W : ℝ) * a := by positivity
  unfold nRate cN
  rw [← ha, abs_le]
  constructor <;> nlinarith

/-- The largest matching stays within `cM` of `W^2 a n`. -/
lemma M_near (hW : 3 ≤ W) (n : ℕ) (hn : 1 ≤ n) :
    |((docClone W n).maxMatching : ℝ) - ((W : ℝ) ^ 2 * rate W) * n| ≤ cM W := by
  obtain ⟨-, hL, -, -, hs1, hs2⟩ := real_facts (W := W) (n := n) hW hn
  have hS := docClone_valid (W := W) (n := n) (by omega) (by omega)
  obtain ⟨hlo, hhi⟩ := Shape.maxMatching_bounds hS (by change 3 ≤ W; omega)
    (by change 2 * W + 1 = 2 * W + 1; rfl)
  have hlo' : (W * W * ((docClone W n).band.L - 2 * W - (2 * W + 1)) : ℕ) ≤
      (docClone W n).maxMatching := hlo
  have hhi' : (docClone W n).maxMatching ≤ (docClone W n).band.L * (W * W) := hhi
  have hsub : ((docClone W n).band.L : ℝ) - 2 * W - (2 * W + 1) ≤
      (((docClone W n).band.L - 2 * W - (2 * W + 1) : ℕ) : ℝ) := by
    rcases le_total (2 * W + (2 * W + 1) : ℕ) (docClone W n).band.L with h | h
    · rw [Nat.sub_sub, Nat.cast_sub h]
      push_cast
      linarith
    · rw [Nat.sub_sub, Nat.sub_eq_zero_of_le h, Nat.cast_zero]
      have h' : ((docClone W n).band.L : ℝ) ≤ ((2 * W + (2 * W + 1) : ℕ) : ℝ) := by
        exact_mod_cast h
      push_cast at h'
      linarith
  have hlo'' : (W : ℝ) ^ 2 * (((docClone W n).band.L : ℝ) - 2 * W - (2 * W + 1)) ≤
      (docClone W n).maxMatching := by
    have h1 : ((W * W * ((docClone W n).band.L - 2 * W - (2 * W + 1)) : ℕ) : ℝ) ≤
        (docClone W n).maxMatching := by exact_mod_cast hlo'
    rw [Nat.cast_mul, Nat.cast_mul] at h1
    have h2 : (W : ℝ) ^ 2 * (((docClone W n).band.L : ℝ) - 2 * W - (2 * W + 1)) ≤
        (W : ℝ) * W * (((docClone W n).band.L - 2 * W - (2 * W + 1) : ℕ) : ℝ) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left hsub (by positivity)
    linarith
  have hhi'' : ((docClone W n).maxMatching : ℝ) ≤ ((docClone W n).band.L : ℝ) * (W : ℝ) ^ 2 := by
    have h1 : ((docClone W n).maxMatching : ℝ) ≤
        (((docClone W n).band.L * (W * W) : ℕ) : ℝ) := by exact_mod_cast hhi'
    push_cast at h1
    rw [sq]
    exact h1
  set l : ℝ := (((docClone W n).band.L : ℕ) : ℝ)
  set s : ℝ := (((docClone W n).band.st (n - 1) : ℕ) : ℝ)
  set a : ℝ := rate W with ha
  set M : ℝ := (((docClone W n).maxMatching : ℕ) : ℝ)
  have hWr : (3 : ℝ) ≤ W := by exact_mod_cast hW
  have ha0 : 0 < a := rate_pos (by omega)
  have hW2 : 0 ≤ (W : ℝ) ^ 2 := by positivity
  have p3 : (W : ℝ) ^ 2 * (s - ((n : ℝ) - 1) * a) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hW2 (by linarith)
  have p4 : (W : ℝ) ^ 2 * (((n : ℝ) - 1) * a - 1 - s) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hW2 (by linarith)
  have hW2a : 0 ≤ (W : ℝ) ^ 2 * a := by positivity
  have hW3 : 0 ≤ (W : ℝ) ^ 3 := by positivity
  unfold cM
  rw [← ha, abs_le]
  constructor <;> nlinarith

lemma nRate_pos (hW : 2 ≤ W) : 0 < nRate W := by
  unfold nRate
  have := rate_pos hW
  have : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  positivity

lemma N_pos (hW : 2 ≤ W) (hn : 1 ≤ n) : (0 : ℝ) < (docClone W n).N := by
  rw [docClone_N (by omega)]
  have : 1 ≤ n * (3 * W + 1) := by nlinarith
  exact_mod_cast (show 0 < _ by omega)

/-- The case (c) triples tend to `(2 W + 1) (W - 1) / (4 W^2 + 2 W + 2)` of `W^2 N`. -/
theorem tendsto_triples (hW : 3 ≤ W) :
    Filter.Tendsto (fun n : ℕ => ((joins (docClone W n).rel (docClone W n).ch).card : ℝ) /
      ((W : ℝ) ^ 2 * (docClone W n).N)) Filter.atTop
      (nhds ((2 * W + 1) * (W - 1) / (4 * W ^ 2 + 2 * W + 2))) := by
  have hN : Filter.Tendsto (fun n : ℕ => ((docClone W n).N : ℝ) / n) Filter.atTop
      (nhds (nRate W)) := tendsto_div_of_near (N_near hW)
  have hl := (nRate_pos (by omega : 2 ≤ W)).ne'
  have hWr : (3 : ℝ) ≤ W := by exact_mod_cast hW
  have hW1 : (W : ℝ) - 1 ≠ 0 := by linarith
  have hd : (4 * (W : ℝ) ^ 2 + 2 * W + 2) ≠ 0 := by positivity
  have key : (2 * (W : ℝ) + 1) / nRate W = (2 * W + 1) * (W - 1) / (4 * W ^ 2 + 2 * W + 2) := by
    rw [div_eq_div_iff hl hd]
    unfold nRate rate
    field_simp
    ring
  rw [← key]
  refine ((tendsto_const_nhds (x := 2 * (W : ℝ) + 1)).div hN hl).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hS := docClone_valid (W := W) (n := n) (by omega) (by omega)
  have hNpos := N_pos (W := W) (n := n) (by omega) hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hWpos : (0 : ℝ) < W := by linarith
  rw [Shape.card_joins hS]
  change (2 * (W : ℝ) + 1) / (((docClone W n).N : ℝ) / n) =
    ((W * W * n * (2 * W + 1) : ℕ) : ℝ) / ((W : ℝ) ^ 2 * (docClone W n).N)
  push_cast
  field_simp

/-- The largest matching tends to `W (W + 1) / (4 W^2 + 2 W + 2)` of `W N`. -/
theorem tendsto_matching (hW : 3 ≤ W) :
    Filter.Tendsto (fun n : ℕ => ((docClone W n).maxMatching : ℝ) /
      ((W : ℝ) * (docClone W n).N)) Filter.atTop
      (nhds (W * (W + 1) / (4 * W ^ 2 + 2 * W + 2))) := by
  have hN : Filter.Tendsto (fun n : ℕ => ((docClone W n).N : ℝ) / n) Filter.atTop
      (nhds (nRate W)) := tendsto_div_of_near (N_near hW)
  have hM : Filter.Tendsto (fun n : ℕ => ((docClone W n).maxMatching : ℝ) / n) Filter.atTop
      (nhds ((W : ℝ) ^ 2 * rate W)) := tendsto_div_of_near (M_near hW)
  have hl := (nRate_pos (by omega : 2 ≤ W)).ne'
  have hWr : (3 : ℝ) ≤ W := by exact_mod_cast hW
  have hW0 : (W : ℝ) ≠ 0 := by linarith
  have hW1 : (W : ℝ) - 1 ≠ 0 := by linarith
  have hden : (W : ℝ) * nRate W ≠ 0 := mul_ne_zero hW0 hl
  have hd : (4 * (W : ℝ) ^ 2 + 2 * W + 2) ≠ 0 := by positivity
  have key : (W : ℝ) ^ 2 * rate W / ((W : ℝ) * nRate W) =
      W * (W + 1) / (4 * W ^ 2 + 2 * W + 2) := by
    rw [div_eq_div_iff hden hd]
    unfold nRate rate
    field_simp
    ring
  rw [← key]
  refine (hM.div ((tendsto_const_nhds (x := (W : ℝ))).mul hN) hden).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hNpos := N_pos (W := W) (n := n) (by omega) hn
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  simp only [Pi.div_apply]
  field_simp

/-- The limits at `W = 4, 8, 12, 16`: the triples' and the matching's shares. -/
theorem limit_values :
    ((2 * 4 + 1) * (4 - 1) / (4 * 4 ^ 2 + 2 * 4 + 2) : ℝ) = 27 / 74 ∧
      ((4 : ℝ) * (4 + 1) / (4 * 4 ^ 2 + 2 * 4 + 2)) = 10 / 37 ∧
      ((2 * 8 + 1) * (8 - 1) / (4 * 8 ^ 2 + 2 * 8 + 2) : ℝ) = 119 / 274 ∧
      ((8 : ℝ) * (8 + 1) / (4 * 8 ^ 2 + 2 * 8 + 2)) = 36 / 137 ∧
      ((2 * 12 + 1) * (12 - 1) / (4 * 12 ^ 2 + 2 * 12 + 2) : ℝ) = 275 / 602 ∧
      ((12 : ℝ) * (12 + 1) / (4 * 12 ^ 2 + 2 * 12 + 2)) = 78 / 301 ∧
      ((2 * 16 + 1) * (16 - 1) / (4 * 16 ^ 2 + 2 * 16 + 2) : ℝ) = 495 / 1058 ∧
      ((16 : ℝ) * (16 + 1) / (4 * 16 ^ 2 + 2 * 16 + 2)) = 136 / 529 := by
  norm_num

end CloneCaseC

end BaseMonoidLattice
