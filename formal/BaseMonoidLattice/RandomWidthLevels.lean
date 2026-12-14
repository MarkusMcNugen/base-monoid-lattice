/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.RandomWidthSubsets

/-!
# Uniform relations of one size against the Bernoulli sum

`docs/MULTI_BASE_LATTICE.md`, the width paragraph: the width is drawn over the relations of `N`
pairs on `m` values, uniformly. `RandomWidthSubsets.lean` writes the Bernoulli rows as a sum over
relations weighted by size (`bern`); this file compares that sum with the mean over the relations
of one size (`av`).

* `bern_levels`: the Bernoulli sum is a sum over sizes of the level sums `lev`.
* `double_count`: removing a pair from the relations of size `k + 1` and adding a pair to those of
  size `k` reach the same pairs (relation, pair).
* `av_mono`: for a function growing with the relation, the mean over size `k` grows with `k`
  (`lev_mono_step`, `av_le_succ`).
* `bern_le_av`, `av_le_bern`: for such a function with values in `[0, 1]`, the mean over size `N`
  is at least the Bernoulli sum less the Bernoulli weight of size above `N`, and at most the
  Bernoulli sum plus the weight of size below `N`.
-/

@[expose] public section

namespace BaseMonoidLattice

namespace RandomWidth

open FlatCycles (pairs)

/-- The Bernoulli sum: each relation on `m` values weighted `q^|S| (1 - q)^(m^2 - |S|)`. -/
noncomputable def bern (q : ℝ) (m : ℕ) (G : Finset (ℕ × ℕ) → ℝ) : ℝ :=
  ∑ S ∈ (pairs m).powerset, q ^ S.card * (1 - q) ^ (m * m - S.card) * G S

/-- The sum over the relations on `m` values of size `k`. -/
noncomputable def lev (m k : ℕ) (G : Finset (ℕ × ℕ) → ℝ) : ℝ :=
  ∑ S ∈ (pairs m).powersetCard k, G S

/-- The mean over the relations on `m` values of size `k`. -/
noncomputable def av (m k : ℕ) (G : Finset (ℕ × ℕ) → ℝ) : ℝ :=
  lev m k G / ((m * m).choose k : ℝ)

/-- The Bernoulli sum of a function of the rows is the Bernoulli mean of the rows. -/
lemma bern_grid (q : ℝ) (m : ℕ) (F : List (List Bool) → ℝ) :
    bern q m (fun S => F (grid m S)) = Ew q m m F :=
  (Ew_eq_subsets q m F).symm

lemma bern_one (q : ℝ) (m : ℕ) : bern q m (fun _ => 1) = 1 := by
  have h := bern_grid q m (fun _ => 1)
  rw [Ew_const] at h
  exact h

lemma bern_levels (q : ℝ) (m : ℕ) (G : Finset (ℕ × ℕ) → ℝ) :
    bern q m G = ∑ k ∈ Finset.range (m * m + 1), q ^ k * (1 - q) ^ (m * m - k) * lev m k G := by
  have hmaps : ∀ S ∈ (pairs m).powerset, S.card ∈ Finset.range (m * m + 1) := by
    intro S hS
    rw [Finset.mem_range, Nat.lt_succ_iff, ← FlatCycles.card_pairs m]
    exact Finset.card_le_card (Finset.mem_powerset.mp hS)
  unfold bern lev
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.mul_sum]
  refine Finset.sum_congr Finset.powersetCard_eq_filter.symm ?_
  intro S hS
  rw [(Finset.mem_powersetCard.mp hS).2]

lemma lev_one (m k : ℕ) : lev m k (fun _ => 1) = (m * m).choose k := by
  unfold lev
  rw [Finset.sum_const, Finset.card_powersetCard, FlatCycles.card_pairs, nsmul_eq_mul, mul_one]

lemma lev_nonneg (m k : ℕ) {G : Finset (ℕ × ℕ) → ℝ} (hG0 : ∀ S, 0 ≤ G S) : 0 ≤ lev m k G :=
  Finset.sum_nonneg (fun S _ => hG0 S)

lemma lev_le_one (m k : ℕ) {G : Finset (ℕ × ℕ) → ℝ} (hG1 : ∀ S, G S ≤ 1) :
    lev m k G ≤ (m * m).choose k := by
  rw [← lev_one]
  exact Finset.sum_le_sum (fun S _ => hG1 S)

/-- The level sum of an event on the size: all of the level or none of it. -/
lemma lev_size (m k : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    lev m k (fun S => if p S.card then 1 else 0) = if p k then ((m * m).choose k : ℝ) else 0 := by
  rw [← lev_one]
  unfold lev
  split_ifs with hk
  · apply Finset.sum_congr rfl
    intro S hS
    simp only [(Finset.mem_powersetCard.mp hS).2, hk, ↓reduceIte]
  · apply Finset.sum_eq_zero
    intro S hS
    simp only [(Finset.mem_powersetCard.mp hS).2, hk, ↓reduceIte]

/-- Removing a pair from each relation of size `k + 1` and adding a pair outside each relation of
size `k` reach the same pairs (relation, pair). -/
lemma double_count (m k : ℕ) (G : Finset (ℕ × ℕ) → ℝ) :
    ∑ T ∈ (pairs m).powersetCard (k + 1), ∑ x ∈ T, G (T.erase x) =
      ∑ S ∈ (pairs m).powersetCard k, ∑ _x ∈ pairs m \ S, G S := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  apply Finset.sum_nbij' (fun p => ⟨p.1.erase p.2, p.2⟩) (fun p => ⟨insert p.2 p.1, p.2⟩)
  · rintro ⟨T, x⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powersetCard] at h ⊢
    obtain ⟨⟨hTP, hTc⟩, hxT⟩ := h
    refine ⟨⟨(Finset.erase_subset x T).trans hTP, ?_⟩, ?_⟩
    · rw [Finset.card_erase_of_mem hxT, hTc]
      rfl
    · rw [Finset.mem_sdiff]
      exact ⟨hTP hxT, Finset.notMem_erase x T⟩
  · rintro ⟨S, x⟩ h
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_sdiff] at h ⊢
    obtain ⟨⟨hSP, hSc⟩, hxP, hxS⟩ := h
    exact ⟨⟨Finset.insert_subset hxP hSP, by rw [Finset.card_insert_of_notMem hxS, hSc]⟩,
      Finset.mem_insert_self x S⟩
  · rintro ⟨T, x⟩ h
    simp only [Finset.mem_sigma] at h
    simp only [Finset.insert_erase h.2]
  · rintro ⟨S, x⟩ h
    simp only [Finset.mem_sigma, Finset.mem_sdiff] at h
    simp only [Finset.erase_insert h.2.2]
  · rintro ⟨T, x⟩ _
    rfl

/-- For a function growing with the relation: `(m^2 - k)` times the level sum at `k` is at most
`k + 1` times the level sum at `k + 1`. -/
lemma lev_mono_step (m k : ℕ) {G : Finset (ℕ × ℕ) → ℝ} (hG : ∀ S S', S ⊆ S' → G S ≤ G S') :
    ((m * m - k : ℕ) : ℝ) * lev m k G ≤ (k + 1) * lev m (k + 1) G := by
  have hL : ((m * m - k : ℕ) : ℝ) * lev m k G =
      ∑ S ∈ (pairs m).powersetCard k, ∑ _x ∈ pairs m \ S, G S := by
    unfold lev
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hS.1, FlatCycles.card_pairs,
      hS.2]
  have hR : ((k : ℝ) + 1) * lev m (k + 1) G =
      ∑ T ∈ (pairs m).powersetCard (k + 1), ∑ _x ∈ T, G T := by
    unfold lev
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro T hT
    rw [Finset.mem_powersetCard] at hT
    rw [Finset.sum_const, nsmul_eq_mul, hT.2]
    push_cast
    ring
  rw [hL, hR, ← double_count]
  apply Finset.sum_le_sum
  intro T _
  apply Finset.sum_le_sum
  intro x _
  exact hG _ _ (Finset.erase_subset x T)

/-- For a function growing with the relation, the mean over size `k` is at most the mean over size
`k + 1`. -/
lemma av_le_succ (m k : ℕ) (hk : k < m * m) {G : Finset (ℕ × ℕ) → ℝ}
    (hG : ∀ S S', S ⊆ S' → G S ≤ G S') : av m k G ≤ av m (k + 1) G := by
  unfold av
  have hc0 : (0 : ℝ) < (m * m).choose k := by exact_mod_cast Nat.choose_pos hk.le
  have hc1 : (0 : ℝ) < (m * m).choose (k + 1) := by exact_mod_cast Nat.choose_pos hk
  rw [div_le_div_iff₀ hc0 hc1]
  have hid : ((m * m).choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
      (m * m).choose k * ((m * m - k : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq (m * m) k
  have hstep := lev_mono_step m k hG
  have h2 := mul_le_mul_of_nonneg_left hstep hc0.le
  have h3 : lev m k G * ((m * m).choose (k + 1) : ℝ) * ((k : ℝ) + 1) ≤
      lev m (k + 1) G * ((m * m).choose k : ℝ) * ((k : ℝ) + 1) := by
    rw [mul_assoc, hid]
    nlinarith [h2]
  exact le_of_mul_le_mul_right h3 (by positivity)

/-- For a function growing with the relation, the mean over size `k` grows with `k`. -/
lemma av_mono (m : ℕ) {G : Finset (ℕ × ℕ) → ℝ} (hG : ∀ S S', S ⊆ S' → G S ≤ G S') {k N : ℕ}
    (hkN : k ≤ N) (hN : N ≤ m * m) : av m k G ≤ av m N G := by
  induction N, hkN using Nat.le_induction with
  | base => exact le_rfl
  | succ N _ ih => exact le_trans (ih (by omega)) (av_le_succ m N (by omega) hG)

lemma lev_eq_av (m k : ℕ) (hk : k ≤ m * m) (G : Finset (ℕ × ℕ) → ℝ) :
    lev m k G = (m * m).choose k * av m k G := by
  unfold av
  have : ((m * m).choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  field_simp

lemma av_nonneg (m k : ℕ) {G : Finset (ℕ × ℕ) → ℝ} (hG0 : ∀ S, 0 ≤ G S) : 0 ≤ av m k G :=
  div_nonneg (lev_nonneg m k hG0) (Nat.cast_nonneg _)

lemma av_le_one (m k : ℕ) (hk : k ≤ m * m) {G : Finset (ℕ × ℕ) → ℝ} (hG1 : ∀ S, G S ≤ 1) :
    av m k G ≤ 1 := by
  unfold av
  have : (0 : ℝ) < (m * m).choose k := by exact_mod_cast Nat.choose_pos hk
  rw [div_le_one this]
  exact lev_le_one m k hG1

/-- The mean over size `N` of a function growing with the relation, with values in `[0, 1]`, is at
least the Bernoulli sum less the Bernoulli weight of size above `N`. -/
theorem bern_le_av {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m N : ℕ) (hN : N ≤ m * m)
    {G : Finset (ℕ × ℕ) → ℝ} (hG : ∀ S S', S ⊆ S' → G S ≤ G S') (hG0 : ∀ S, 0 ≤ G S)
    (hG1 : ∀ S, G S ≤ 1) :
    bern q m G ≤ av m N G + bern q m (fun S => if N < S.card then 1 else 0) := by
  have hone := bern_one q m
  rw [bern_levels] at hone
  rw [bern_levels, bern_levels q m (fun S => if N < S.card then 1 else 0)]
  have hav0 := av_nonneg m N hG0
  have hper : ∀ k ∈ Finset.range (m * m + 1),
      q ^ k * (1 - q) ^ (m * m - k) * lev m k G ≤
        av m N G * (q ^ k * (1 - q) ^ (m * m - k) * lev m k (fun _ => 1)) +
          q ^ k * (1 - q) ^ (m * m - k) * lev m k (fun S => if N < S.card then 1 else 0) := by
    intro k hk
    have hkM : k ≤ m * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hw : 0 ≤ q ^ k * (1 - q) ^ (m * m - k) := by
      have : 0 ≤ 1 - q := by linarith
      positivity
    rw [lev_size m k (fun j => N < j), lev_one]
    by_cases hkN : N < k
    · rw [ite_eq_left hkN]
      have h1 := lev_le_one m k hG1
      have h2 : q ^ k * (1 - q) ^ (m * m - k) * lev m k G ≤
          q ^ k * (1 - q) ^ (m * m - k) * (m * m).choose k :=
        mul_le_mul_of_nonneg_left h1 hw
      have h3 : 0 ≤ av m N G * (q ^ k * (1 - q) ^ (m * m - k) * (m * m).choose k) := by
        have : (0 : ℝ) ≤ (m * m).choose k := Nat.cast_nonneg _
        positivity
      linarith
    · rw [ite_eq_right hkN, mul_zero, add_zero, lev_eq_av m k hkM G]
      have hmono := av_mono m hG (Nat.le_of_not_lt hkN) hN
      have hc : (0 : ℝ) ≤ (m * m).choose k := Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_left hmono (mul_nonneg hw hc)
      nlinarith [this]
  calc ∑ k ∈ Finset.range (m * m + 1), q ^ k * (1 - q) ^ (m * m - k) * lev m k G
      ≤ ∑ k ∈ Finset.range (m * m + 1), (av m N G * (q ^ k * (1 - q) ^ (m * m - k) *
          lev m k (fun _ => 1)) + q ^ k * (1 - q) ^ (m * m - k) *
            lev m k (fun S => if N < S.card then 1 else 0)) := Finset.sum_le_sum hper
    _ = av m N G * ∑ k ∈ Finset.range (m * m + 1), q ^ k * (1 - q) ^ (m * m - k) *
          lev m k (fun _ => 1) + ∑ k ∈ Finset.range (m * m + 1), q ^ k * (1 - q) ^ (m * m - k) *
            lev m k (fun S => if N < S.card then 1 else 0) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = av m N G + ∑ k ∈ Finset.range (m * m + 1), q ^ k * (1 - q) ^ (m * m - k) *
          lev m k (fun S => if N < S.card then 1 else 0) := by
        rw [hone, mul_one]

/-- The mean over size `N` of a function growing with the relation, with values in `[0, 1]`, is at
most the Bernoulli sum plus the Bernoulli weight of size below `N`. -/
theorem av_le_bern {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m N : ℕ) (hN : N ≤ m * m)
    {G : Finset (ℕ × ℕ) → ℝ} (hG : ∀ S S', S ⊆ S' → G S ≤ G S') (hG0 : ∀ S, 0 ≤ G S)
    (hG1 : ∀ S, G S ≤ 1) :
    av m N G ≤ bern q m G + bern q m (fun S => if S.card < N then 1 else 0) := by
  have hone := bern_one q m
  rw [bern_levels] at hone
  rw [bern_levels, bern_levels q m (fun S => if S.card < N then 1 else 0)]
  have hav1 := av_le_one m N hN hG1
  have hper : ∀ k ∈ Finset.range (m * m + 1),
      av m N G * (q ^ k * (1 - q) ^ (m * m - k) * lev m k (fun _ => 1)) ≤
        q ^ k * (1 - q) ^ (m * m - k) * lev m k G +
          q ^ k * (1 - q) ^ (m * m - k) * lev m k (fun S => if S.card < N then 1 else 0) := by
    intro k hk
    have hkM : k ≤ m * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hw : 0 ≤ q ^ k * (1 - q) ^ (m * m - k) := by
      have : 0 ≤ 1 - q := by linarith
      positivity
    rw [lev_size m k (fun j => j < N), lev_one]
    have hc : (0 : ℝ) ≤ (m * m).choose k := Nat.cast_nonneg _
    by_cases hkN : k < N
    · rw [ite_eq_left hkN]
      have h1 := lev_nonneg m k hG0
      have h2 : av m N G * (q ^ k * (1 - q) ^ (m * m - k) * (m * m).choose k) ≤
          q ^ k * (1 - q) ^ (m * m - k) * (m * m).choose k := by
        have := mul_le_mul_of_nonneg_right hav1 (mul_nonneg hw hc)
        linarith
      have h3 : 0 ≤ q ^ k * (1 - q) ^ (m * m - k) * lev m k G := mul_nonneg hw h1
      linarith
    · rw [ite_eq_right hkN, mul_zero, add_zero, lev_eq_av m k hkM G]
      have hmono := av_mono m hG (Nat.le_of_not_lt hkN) hkM
      have := mul_le_mul_of_nonneg_left hmono (mul_nonneg hw hc)
      nlinarith [this]
  calc av m N G = av m N G * ∑ k ∈ Finset.range (m * m + 1), q ^ k * (1 - q) ^ (m * m - k) *
        lev m k (fun _ => 1) := by rw [hone, mul_one]
    _ = ∑ k ∈ Finset.range (m * m + 1), av m N G * (q ^ k * (1 - q) ^ (m * m - k) *
        lev m k (fun _ => 1)) := by rw [Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.range (m * m + 1), (q ^ k * (1 - q) ^ (m * m - k) * lev m k G +
          q ^ k * (1 - q) ^ (m * m - k) * lev m k (fun S => if S.card < N then 1 else 0)) :=
        Finset.sum_le_sum hper
    _ = _ := Finset.sum_add_distrib

end RandomWidth

end BaseMonoidLattice
