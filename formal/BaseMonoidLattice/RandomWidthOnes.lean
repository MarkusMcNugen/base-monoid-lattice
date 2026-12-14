/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.RandomWidthLevels
public import BaseMonoidLattice.RandomWidthLimit

/-!
# How many pairs a Bernoulli relation holds

`docs/MULTI_BASE_LATTICE.md`, the width paragraph; `RandomWidthLevels.lean` for the Bernoulli sum
`bern`. Under rows of bits of mean `q`, a relation on `m` values holds `q m^2` pairs on average,
and the weight of the relations holding more than `N ≥ (q + δ) m^2` pairs, or fewer than
`N ≤ (q - δ) m^2`, is at most `1 / (δ^2 m)`.

* `ones`: the set bits of a stack of rows; `ones_grid`: a relation's rows hold its pairs.
* `Ew_ones`: over `n` rows of `m` bits of mean `q` the mean count is `n m q`.
* `rowLip_ones`: replacing one row moves the count by at most `m`, so the count per row is
  Efron-Stein with constant one and `Ew_ones_far` is Chebyshev on it.
* `bern_card_gt_le`, `bern_card_lt_le`: the two tails of the size.
-/

@[expose] public section

namespace BaseMonoidLattice

namespace RandomWidth

open FlatCycles (pairs)

/-- The set bits of a stack of rows. -/
def ones (W : List (List Bool)) : ℕ := (W.map cnt).sum

lemma cnt_le_length : ∀ l : List Bool, cnt l ≤ l.length
  | [] => le_rfl
  | b :: l => by
    have := cnt_le_length l
    cases b <;> simp [cnt] <;> omega

lemma ones_append_cons (pre post : List (List Bool)) (ws : List Bool) :
    ones (pre ++ ws :: post) = ones pre + cnt ws + ones post := by
  unfold ones
  rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
  omega

/-- Replacing one row of `m` bits moves the count per row by at most one. -/
lemma rowLip_ones (m : ℕ) : RowLip m (fun W => (ones W : ℝ) / m) := by
  intro pre post ws ws' hws _
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    have h1 := cnt_le_length ws
    have key : ones (pre ++ ws :: post) ≤ ones (pre ++ ws' :: post) + m := by
      rw [ones_append_cons, ones_append_cons]
      omega
    rw [div_le_iff₀ hm0, add_mul, div_mul_cancel₀ _ hm0.ne', one_mul]
    exact_mod_cast key

/-- Over `n` rows of `m` bits of mean `q` the mean count is `n m q`. -/
lemma Ew_ones (q : ℝ) (m n : ℕ) : Ew q m n (fun W => (ones W : ℝ)) = n * (m * q) := by
  induction n with
  | zero => simp [Ew, ones]
  | succ n ih =>
    change Ev q m (fun ws => Ew q m n (fun W => (ones (ws :: W) : ℝ))) = _
    have h : ∀ ws : List Bool,
        Ew q m n (fun W => (ones (ws :: W) : ℝ)) = (cnt ws : ℝ) + n * (m * q) := by
      intro ws
      have e : (fun W => (ones (ws :: W) : ℝ)) = (fun W => (ones W : ℝ) + cnt ws) := by
        funext W
        simp only [ones, List.map_cons, List.sum_cons]
        push_cast
        ring
      rw [e, Ew_add_const, ih]
      ring
    simp only [h]
    rw [Ev_add_const, Ev_cnt]
    push_cast
    ring

/-- Chebyshev on the count per row: over `m` rows of `m` bits of mean `q`, it is `t` or more from
`m q` with weight at most `m / t^2`. -/
lemma Ew_ones_far {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : 0 < t) :
    Ew q m m (fun W => if t ≤ |(ones W : ℝ) / m - m * q| then 1 else 0) ≤ m / t ^ 2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hmean : Ew q m m (fun W => (ones W : ℝ) / m) = m * q := by
    have h := Ew_lin q (1 / (m : ℝ)) 0 m m (fun W => (ones W : ℝ)) (fun _ => 0)
    simp only [zero_mul, add_zero, Ew_ones] at h
    have e : (fun W => (ones W : ℝ) / m) = (fun W => 1 / (m : ℝ) * (ones W : ℝ)) := by
      funext W
      ring
    rw [e, h]
    field_simp
  calc Ew q m m (fun W => if t ≤ |(ones W : ℝ) / m - m * q| then 1 else 0)
      ≤ Ew q m m (fun W => ((ones W : ℝ) / m - m * q) ^ 2) / t ^ 2 :=
        Ew_chebyshev hq0 hq1 m m _ _ _ ht
    _ = VarW q m m (fun W => (ones W : ℝ) / m) / t ^ 2 := by
        rw [Ew_sq_dev, hmean, sub_self]
        ring
    _ ≤ m / t ^ 2 :=
        div_le_div_of_nonneg_right (varW_le hq0 hq1 m m _ (rowLip_ones m)) (by positivity)

lemma cnt_eq_sum : ∀ l : List Bool, cnt l = (l.map Bool.toNat).sum
  | [] => rfl
  | b :: l => by rw [cnt, cnt_eq_sum l, List.map_cons, List.sum_cons]

lemma sum_map_range (m : ℕ) (f : ℕ → ℕ) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- A relation's rows hold its pairs. -/
lemma ones_grid {m : ℕ} {S : Finset (ℕ × ℕ)} (hS : S ⊆ pairs m) : ones (grid m S) = S.card := by
  unfold ones grid
  simp only [List.map_map, Function.comp_def, cnt_eq_sum]
  rw [sum_map_range]
  simp only [sum_map_range]
  rw [← Finset.sum_product_right' (f := fun i j => (decide ((i, j) ∈ S)).toNat)]
  have hset : Finset.range m ×ˢ Finset.range m = pairs m := rfl
  rw [hset]
  have h1 : (pairs m).filter (fun x => x ∈ S) = S := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hS h, h⟩⟩
  have h2 : S.card = ∑ x ∈ pairs m, if x ∈ S then 1 else 0 := by
    rw [← Finset.card_filter, h1]
  rw [h2]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x ∈ S <;> simp [hx]

lemma bern_congr (q : ℝ) (m : ℕ) {G G' : Finset (ℕ × ℕ) → ℝ}
    (h : ∀ S, S ⊆ pairs m → G S = G' S) : bern q m G = bern q m G' := by
  unfold bern
  apply Finset.sum_congr rfl
  intro S hS
  rw [h S (Finset.mem_powerset.mp hS)]

/-- The Bernoulli weight of the relations holding more than `N` pairs, `N ≥ (q + δ) m^2`. -/
theorem bern_card_gt_le {q δ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hδ : 0 < δ) {m N : ℕ}
    (hm : 0 < m) (hN : (q + δ) * (m * m) ≤ N) :
    bern q m (fun S => if N < S.card then 1 else 0) ≤ 1 / (δ ^ 2 * m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have e : bern q m (fun S => if N < S.card then 1 else 0) =
      Ew q m m (fun W => if N < ones W then 1 else 0) := by
    rw [← bern_grid]
    apply bern_congr
    intro S hS
    simp only [ones_grid hS]
  rw [e]
  calc Ew q m m (fun W => if N < ones W then 1 else 0)
      ≤ Ew q m m (fun W => if δ * m ≤ |(ones W : ℝ) / m - m * q| then 1 else 0) := by
        apply Ew_mono hq0 hq1 m m
        intro W
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso
          apply h2
          have h3 : (N : ℝ) < ones W := by exact_mod_cast h1
          have h4 : (m * q + δ * m) * m ≤ (ones W : ℝ) := by
            have : (m * q + δ * m) * m = (q + δ) * (m * m) := by ring
            linarith
          have h5 : m * q + δ * m ≤ (ones W : ℝ) / m := by
            rw [le_div_iff₀ hm0]
            exact h4
          rw [le_abs]
          left
          linarith
        · norm_num
        · exact le_rfl
    _ ≤ m / (δ * m) ^ 2 := Ew_ones_far hq0 hq1 hm (by positivity)
    _ = 1 / (δ ^ 2 * m) := by
        field_simp

/-- The Bernoulli weight of the relations holding fewer than `N` pairs, `N ≤ (q - δ) m^2`. -/
theorem bern_card_lt_le {q δ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hδ : 0 < δ) {m N : ℕ}
    (hm : 0 < m) (hN : (N : ℝ) ≤ (q - δ) * (m * m)) :
    bern q m (fun S => if S.card < N then 1 else 0) ≤ 1 / (δ ^ 2 * m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have e : bern q m (fun S => if S.card < N then 1 else 0) =
      Ew q m m (fun W => if ones W < N then 1 else 0) := by
    rw [← bern_grid]
    apply bern_congr
    intro S hS
    simp only [ones_grid hS]
  rw [e]
  calc Ew q m m (fun W => if ones W < N then 1 else 0)
      ≤ Ew q m m (fun W => if δ * m ≤ |(ones W : ℝ) / m - m * q| then 1 else 0) := by
        apply Ew_mono hq0 hq1 m m
        intro W
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso
          apply h2
          have h3 : (ones W : ℝ) < N := by exact_mod_cast h1
          have h4 : (ones W : ℝ) ≤ (m * q - δ * m) * m := by
            have : (m * q - δ * m) * m = (q - δ) * (m * m) := by ring
            linarith
          have h5 : (ones W : ℝ) / m ≤ m * q - δ * m := by
            rw [div_le_iff₀ hm0]
            exact h4
          rw [le_abs]
          right
          linarith
        · norm_num
        · exact le_rfl
    _ ≤ m / (δ * m) ^ 2 := Ew_ones_far hq0 hq1 hm (by positivity)
    _ = 1 / (δ ^ 2 * m) := by
        field_simp

end RandomWidth

end BaseMonoidLattice
