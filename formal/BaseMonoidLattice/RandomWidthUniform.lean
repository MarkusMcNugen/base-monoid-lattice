/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.RandomWidthOnes

/-!
# The width of a uniformly random relation

`docs/MULTI_BASE_LATTICE.md`, the width paragraph: the width of a relation is "about 1.3 sqrt(N)
for uniformly random ones". A relation of `N` pairs on `m` values drawn uniformly, as `m` grows
with `N / m^2 → ρ` in `(0, 1)`, has width per value tending to `2 √ρ / (1 + √ρ)` in probability:
the share of the relations whose width per value is `γ` or more from it tends to `0`
(`tendsto_width`). On `2 ⌊√N⌋` values, where `N / m^2 → 1/4`, the width per `√N` tends to `4/3`
in the same sense (`tendsto_width_sqrt`).

* `width_mono`: the width grows with the relation.
* `bern_flip`, `bern_width`: the reflection keeps the Bernoulli sum, so the Bernoulli sum of a
  function of the width is the Bernoulli mean of the same function of the last-passage value.
* `av_le_bern_anti`: for a function falling as the relation grows, the mean over size `N` is at
  most the Bernoulli sum plus the weight of size above `N`.
* `av_indicator`, `av_le_of_le`, `av_add`: the mean of an indicator over size `N` is the share of
  the relations of size `N` in the event.
* `av_width_ge_le`, `av_width_le_le`: the share of the relations of size `N` with width at least,
  or at most, a bound, against the last-passage value and the size tails.
* `aStar_sub_le`: `s ↦ s / (1 + s)` moves no faster than `s` on `[0, ∞)`.
-/

@[expose] public section

namespace BaseMonoidLattice

namespace RandomWidth

open FlatCycles (pairs)

/-- The width grows with the relation. -/
lemma width_mono {R R' : Finset (ℕ × ℕ)} (h : R ⊆ R') :
    FlatCycles.width R ≤ FlatCycles.width R' := by
  obtain ⟨A, hAR, hc, hcard⟩ := nwLen_attained R
  rw [width_eq_nwLen R, ← hcard]
  exact card_le_width (hAR.trans h) hc

/-- The reflection keeps the Bernoulli sum. -/
lemma bern_flip (q : ℝ) (m : ℕ) (G : Finset (ℕ × ℕ) → ℝ) :
    bern q m (fun R => G (flipRel m R)) = bern q m G := by
  unfold bern
  apply Finset.sum_nbij' (flipRel m) (flipRel m)
  · intro R hR
    exact Finset.mem_powerset.mpr (flipRel_subset (Finset.mem_powerset.mp hR))
  · intro R hR
    exact Finset.mem_powerset.mpr (flipRel_subset (Finset.mem_powerset.mp hR))
  · intro R hR
    exact flipRel_flipRel (Finset.mem_powerset.mp hR)
  · intro R hR
    exact flipRel_flipRel (Finset.mem_powerset.mp hR)
  · intro R hR
    rw [card_flipRel (Finset.mem_powerset.mp hR)]

/-- The Bernoulli sum of a function of the width is the Bernoulli mean of the same function of
the last-passage value of the rows. -/
lemma bern_width (q : ℝ) (m : ℕ) (F : ℕ → ℝ) :
    bern q m (fun R => F (FlatCycles.width R)) = Ew q m m (fun W => F (lastL m W)) := by
  have h1 : bern q m (fun R => F (FlatCycles.width R)) =
      bern q m (fun R => F (lastL m (grid m (flipRel m R)))) :=
    bern_congr q m (fun R hR => by rw [width_eq_lastL hR])
  rw [h1, bern_flip q m (fun S => F (lastL m (grid m S)))]
  exact bern_grid q m (fun W => F (lastL m W))

lemma bern_one_sub (q : ℝ) (m : ℕ) (G : Finset (ℕ × ℕ) → ℝ) :
    bern q m (fun S => 1 - G S) = 1 - bern q m G := by
  calc bern q m (fun S => 1 - G S) = bern q m (fun _ => 1) - bern q m G := by
        unfold bern
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro S _
        ring
    _ = 1 - bern q m G := by rw [bern_one]

lemma av_one_sub (m k : ℕ) (hk : k ≤ m * m) (G : Finset (ℕ × ℕ) → ℝ) :
    av m k (fun S => 1 - G S) = 1 - av m k G := by
  have hc : ((m * m).choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  have hl : lev m k (fun S => 1 - G S) = (m * m).choose k - lev m k G := by
    rw [← lev_one]
    unfold lev
    rw [← Finset.sum_sub_distrib]
  unfold av
  rw [hl, sub_div, div_self hc]

/-- For a function falling as the relation grows, with values in `[0, 1]`, the mean over size `N`
is at most the Bernoulli sum plus the Bernoulli weight of size above `N`. -/
theorem av_le_bern_anti {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m N : ℕ) (hN : N ≤ m * m)
    {G : Finset (ℕ × ℕ) → ℝ} (hG : ∀ S S', S ⊆ S' → G S' ≤ G S) (hG0 : ∀ S, 0 ≤ G S)
    (hG1 : ∀ S, G S ≤ 1) :
    av m N G ≤ bern q m G + bern q m (fun S => if N < S.card then 1 else 0) := by
  have h := bern_le_av hq0 hq1 m N hN (G := fun S => 1 - G S)
    (fun S S' hSS' => show 1 - G S ≤ 1 - G S' by linarith [hG S S' hSS'])
    (fun S => show 0 ≤ 1 - G S by linarith [hG1 S])
    (fun S => show 1 - G S ≤ 1 by linarith [hG0 S])
  rw [bern_one_sub, av_one_sub m N hN] at h
  linarith

/-- The mean of an indicator over size `N` is the share of the relations of size `N` in the
event. -/
lemma av_indicator (m N : ℕ) (P : Finset (ℕ × ℕ) → Prop) [DecidablePred P] :
    av m N (fun R => if P R then 1 else 0) =
      ((((pairs m).powersetCard N).filter P).card : ℝ) / ((m * m).choose N : ℝ) := by
  unfold av lev
  rw [Finset.sum_boole]

lemma av_le_of_le (m k : ℕ) {G G' : Finset (ℕ × ℕ) → ℝ} (h : ∀ S, G S ≤ G' S) :
    av m k G ≤ av m k G' := by
  unfold av lev
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun S _ => h S)) (Nat.cast_nonneg _)

lemma av_add (m k : ℕ) (G G' : Finset (ℕ × ℕ) → ℝ) :
    av m k (fun S => G S + G' S) = av m k G + av m k G' := by
  unfold av lev
  rw [Finset.sum_add_distrib, add_div]

/-- The share of the relations of size `N` with width at least `c`, against the last-passage
value at density `q` and the Bernoulli weight of size below `N`. -/
lemma av_width_ge_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m N : ℕ) (hN : N ≤ m * m) (c : ℝ) :
    av m N (fun R => if c ≤ (FlatCycles.width R : ℝ) then 1 else 0) ≤
      Ew q m m (fun W => if c ≤ (lastL m W : ℝ) then 1 else 0) +
        bern q m (fun S => if S.card < N then 1 else 0) := by
  have hmono : ∀ S S' : Finset (ℕ × ℕ), S ⊆ S' →
      (if c ≤ (FlatCycles.width S : ℝ) then (1 : ℝ) else 0) ≤
        (if c ≤ (FlatCycles.width S' : ℝ) then 1 else 0) := by
    intro S S' hSS'
    have hw : (FlatCycles.width S : ℝ) ≤ FlatCycles.width S' := by
      exact_mod_cast width_mono hSS'
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h1.trans hw) h2
    · norm_num
    · exact le_rfl
  have h0 : ∀ S : Finset (ℕ × ℕ), (0 : ℝ) ≤ if c ≤ (FlatCycles.width S : ℝ) then 1 else 0 := by
    intro S
    split_ifs <;> norm_num
  have h1 : ∀ S : Finset (ℕ × ℕ), (if c ≤ (FlatCycles.width S : ℝ) then (1 : ℝ) else 0) ≤ 1 := by
    intro S
    split_ifs <;> norm_num
  have h := av_le_bern hq0 hq1 m N hN hmono h0 h1
  rw [bern_width q m (fun w => if c ≤ (w : ℝ) then 1 else 0)] at h
  exact h

/-- The share of the relations of size `N` with width at most `c`, against the last-passage
value at density `q` and the Bernoulli weight of size above `N`. -/
lemma av_width_le_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m N : ℕ) (hN : N ≤ m * m) (c : ℝ) :
    av m N (fun R => if (FlatCycles.width R : ℝ) ≤ c then 1 else 0) ≤
      Ew q m m (fun W => if (lastL m W : ℝ) ≤ c then 1 else 0) +
        bern q m (fun S => if N < S.card then 1 else 0) := by
  have hanti : ∀ S S' : Finset (ℕ × ℕ), S ⊆ S' →
      (if (FlatCycles.width S' : ℝ) ≤ c then (1 : ℝ) else 0) ≤
        (if (FlatCycles.width S : ℝ) ≤ c then 1 else 0) := by
    intro S S' hSS'
    have hw : (FlatCycles.width S : ℝ) ≤ FlatCycles.width S' := by
      exact_mod_cast width_mono hSS'
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (hw.trans h1) h2
    · norm_num
    · exact le_rfl
  have h0 : ∀ S : Finset (ℕ × ℕ), (0 : ℝ) ≤ if (FlatCycles.width S : ℝ) ≤ c then 1 else 0 := by
    intro S
    split_ifs <;> norm_num
  have h1 : ∀ S : Finset (ℕ × ℕ), (if (FlatCycles.width S : ℝ) ≤ c then (1 : ℝ) else 0) ≤ 1 := by
    intro S
    split_ifs <;> norm_num
  have h := av_le_bern_anti hq0 hq1 m N hN hanti h0 h1
  rw [bern_width q m (fun w => if (w : ℝ) ≤ c then 1 else 0)] at h
  exact h

/-- `s ↦ s / (1 + s)` moves no faster than `s` on `[0, ∞)`. -/
lemma aStar_sub_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : aStar y - aStar x ≤ y - x := by
  unfold aStar
  have hy : 0 ≤ y := hx.trans hxy
  have h1 : 0 < 1 + x := by linarith
  have h2 : 0 < 1 + y := by linarith
  rw [div_sub_div _ _ h2.ne' h1.ne', div_le_iff₀ (by positivity)]
  have ha := mul_nonneg (sub_nonneg.mpr hxy) hx
  have hb := mul_nonneg (sub_nonneg.mpr hxy) hy
  have hc := mul_nonneg ha hy
  nlinarith [ha, hb, hc]

/-- A relation of `N` pairs on `m` values drawn uniformly, as `m` grows with `N / m^2 → ρ` in
`(0, 1)`: the share of the relations whose width per value is `γ` or more from
`2 √ρ / (1 + √ρ)` tends to `0`. -/
theorem tendsto_width {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {m N : ℕ → ℕ}
    (hm : Filter.Tendsto m Filter.atTop Filter.atTop)
    (hN : Filter.Tendsto (fun j => (N j : ℝ) / ((m j : ℝ) * m j)) Filter.atTop (nhds ρ))
    {γ : ℝ} (hγ : 0 < γ) :
    Filter.Tendsto (fun j => ((((pairs (m j)).powersetCard (N j)).filter
      (fun R => γ ≤ |(FlatCycles.width R : ℝ) / m j - 2 * aStar (Real.sqrt ρ)|)).card : ℝ) /
        ((m j * m j).choose (N j) : ℝ)) Filter.atTop (nhds 0) := by
  obtain ⟨s, hs⟩ : ∃ x, x = Real.sqrt ρ := ⟨_, rfl⟩
  rw [← hs]
  have hs0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.mpr hρ0
  have hss : s ^ 2 = ρ := by rw [hs]; exact Real.sq_sqrt hρ0.le
  have hs1 : s < 1 := by nlinarith
  obtain ⟨d1, hd1⟩ : ∃ d, d = min ((1 - s) / 2) (γ / 8) := ⟨_, rfl⟩
  obtain ⟨d2, hd2⟩ : ∃ d, d = min (s / 2) (γ / 8) := ⟨_, rfl⟩
  have hd1p : 0 < d1 := by rw [hd1]; exact lt_min (by linarith) (by linarith)
  have hd2p : 0 < d2 := by rw [hd2]; exact lt_min (by linarith) (by linarith)
  have hd1a : d1 ≤ (1 - s) / 2 := by rw [hd1]; exact min_le_left _ _
  have hd1b : d1 ≤ γ / 8 := by rw [hd1]; exact min_le_right _ _
  have hd2a : d2 ≤ s / 2 := by rw [hd2]; exact min_le_left _ _
  have hd2b : d2 ≤ γ / 8 := by rw [hd2]; exact min_le_right _ _
  obtain ⟨sH, hsH⟩ : ∃ x, x = s + d1 := ⟨_, rfl⟩
  obtain ⟨sL, hsL⟩ : ∃ x, x = s - d2 := ⟨_, rfl⟩
  have hsH0 : 0 < sH := by linarith
  have hsH1 : sH < 1 := by linarith
  have hsL0 : 0 < sL := by linarith
  have hsL1 : sL < 1 := by linarith
  have hfH : 2 * aStar sH ≤ 2 * aStar s + γ / 4 := by
    have := aStar_sub_le hs0.le (by linarith : s ≤ sH)
    linarith
  have hfL : 2 * aStar s - γ / 4 ≤ 2 * aStar sL := by
    have := aStar_sub_le hsL0.le (by linarith : sL ≤ s)
    linarith
  have hqH0 : 0 ≤ sH ^ 2 := sq_nonneg _
  have hqH1 : sH ^ 2 ≤ 1 := by
    have := mul_pos hsH0 (sub_pos.mpr hsH1)
    nlinarith
  have hqL0 : 0 ≤ sL ^ 2 := sq_nonneg _
  have hqL1 : sL ^ 2 ≤ 1 := by
    have := mul_pos hsL0 (sub_pos.mpr hsL1)
    nlinarith
  have hρH : ρ < sH ^ 2 := by
    rw [hsH, ← hss]
    nlinarith [mul_pos hs0 hd1p, mul_pos hd1p hd1p]
  have hρL : sL ^ 2 < ρ := by
    rw [hsL, ← hss]
    nlinarith [mul_pos hd2p (show 0 < 2 * s - d2 by linarith)]
  obtain ⟨eH, heH⟩ : ∃ e, e = (sH ^ 2 - ρ) / 2 := ⟨_, rfl⟩
  obtain ⟨eL, heL⟩ : ∃ e, e = (ρ - sL ^ 2) / 2 := ⟨_, rfl⟩
  have heH0 : 0 < eH := by rw [heH]; linarith
  have heL0 : 0 < eL := by rw [heL]; linarith
  have hA := (tendsto_prob hsH0 hsH1 (half_pos hγ)).comp hm
  have hB := (tendsto_const_div_atTop_nhds_zero_nat (1 / eH ^ 2 : ℝ)).comp hm
  have hC := (tendsto_prob hsL0 hsL1 (half_pos hγ)).comp hm
  have hD := (tendsto_const_div_atTop_nhds_zero_nat (1 / eL ^ 2 : ℝ)).comp hm
  have hsum := ((hA.add hB).add hC).add hD
  simp only [add_zero] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
  · filter_upwards with j
    positivity
  · obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hN) (min eH eL) (lt_min heH0 heL0)
    filter_upwards [Filter.eventually_ge_atTop J, hm.eventually_gt_atTop 0] with j hjJ hmj
    have hm0 : (0 : ℝ) < m j := by exact_mod_cast hmj
    have hmm : (0 : ℝ) < (m j : ℝ) * m j := by positivity
    have hdist := hJ j hjJ
    rw [Real.dist_eq, abs_sub_lt_iff] at hdist
    have hup : (N j : ℝ) ≤ (sH ^ 2 - eH) * ((m j : ℝ) * m j) := by
      have h1 : (N j : ℝ) / ((m j : ℝ) * m j) < ρ + eH := by
        have := min_le_left eH eL
        linarith
      rw [div_lt_iff₀ hmm] at h1
      have e : sH ^ 2 - eH = ρ + eH := by rw [heH]; ring
      rw [e]
      linarith
    have hlo : (sL ^ 2 + eL) * ((m j : ℝ) * m j) ≤ N j := by
      have h1 : ρ - eL < (N j : ℝ) / ((m j : ℝ) * m j) := by
        have := min_le_right eH eL
        linarith
      rw [lt_div_iff₀ hmm] at h1
      have e : sL ^ 2 + eL = ρ - eL := by rw [heL]; ring
      rw [e]
      linarith
    have hNle : N j ≤ m j * m j := by
      have h1 : sH ^ 2 - eH ≤ 1 := by rw [heH]; linarith
      have h2 : (N j : ℝ) ≤ (m j : ℝ) * m j := by
        have := mul_le_mul_of_nonneg_right h1 hmm.le
        linarith
      exact_mod_cast h2
    have hpt : ∀ R : Finset (ℕ × ℕ),
        (if γ ≤ |(FlatCycles.width R : ℝ) / m j - 2 * aStar s| then (1 : ℝ) else 0) ≤
          (if (2 * aStar s + γ) * m j ≤ (FlatCycles.width R : ℝ) then 1 else 0) +
            (if (FlatCycles.width R : ℝ) ≤ (2 * aStar s - γ) * m j then 1 else 0) := by
      intro R
      have hb1 : (0 : ℝ) ≤ if (2 * aStar s + γ) * m j ≤ (FlatCycles.width R : ℝ) then 1 else 0 := by
        split_ifs <;> norm_num
      have hb2 : (0 : ℝ) ≤ if (FlatCycles.width R : ℝ) ≤ (2 * aStar s - γ) * m j then 1 else 0 := by
        split_ifs <;> norm_num
      by_cases hR : γ ≤ |(FlatCycles.width R : ℝ) / m j - 2 * aStar s|
      · rw [ite_eq_left hR]
        rcases le_abs.mp hR with h | h
        · have h' : (2 * aStar s + γ) * m j ≤ (FlatCycles.width R : ℝ) := by
            rw [← le_div_iff₀ hm0]
            linarith
          rw [ite_eq_left h']
          linarith
        · have h' : (FlatCycles.width R : ℝ) ≤ (2 * aStar s - γ) * m j := by
            rw [← div_le_iff₀ hm0]
            linarith
          rw [ite_eq_left h']
          linarith
      · rw [ite_eq_right hR]
        linarith
    have hEH : ∀ W : List (List Bool),
        (if (2 * aStar s + γ) * m j ≤ (lastL (m j) W : ℝ) then (1 : ℝ) else 0) ≤
          (if γ / 2 ≤ |(lastL (m j) W : ℝ) / m j - 2 * aStar sH| then 1 else 0) := by
      intro W
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso
        apply h2
        have h3 : 2 * aStar s + γ ≤ (lastL (m j) W : ℝ) / m j := by
          rw [le_div_iff₀ hm0]
          exact h1
        rw [le_abs]
        left
        linarith
      · norm_num
      · exact le_rfl
    have hEL : ∀ W : List (List Bool),
        (if (lastL (m j) W : ℝ) ≤ (2 * aStar s - γ) * m j then (1 : ℝ) else 0) ≤
          (if γ / 2 ≤ |(lastL (m j) W : ℝ) / m j - 2 * aStar sL| then 1 else 0) := by
      intro W
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso
        apply h2
        have h3 : (lastL (m j) W : ℝ) / m j ≤ 2 * aStar s - γ := by
          rw [div_le_iff₀ hm0]
          exact h1
        rw [le_abs]
        right
        linarith
      · norm_num
      · exact le_rfl
    calc ((((pairs (m j)).powersetCard (N j)).filter
          (fun R => γ ≤ |(FlatCycles.width R : ℝ) / m j - 2 * aStar s|)).card : ℝ) /
            ((m j * m j).choose (N j) : ℝ)
        = av (m j) (N j) (fun R =>
            if γ ≤ |(FlatCycles.width R : ℝ) / m j - 2 * aStar s| then 1 else 0) :=
          (av_indicator _ _ _).symm
      _ ≤ av (m j) (N j) (fun R =>
            (if (2 * aStar s + γ) * m j ≤ (FlatCycles.width R : ℝ) then 1 else 0) +
              (if (FlatCycles.width R : ℝ) ≤ (2 * aStar s - γ) * m j then 1 else 0)) :=
          av_le_of_le _ _ hpt
      _ = av (m j) (N j) (fun R =>
            if (2 * aStar s + γ) * m j ≤ (FlatCycles.width R : ℝ) then 1 else 0) +
          av (m j) (N j) (fun R =>
            if (FlatCycles.width R : ℝ) ≤ (2 * aStar s - γ) * m j then 1 else 0) :=
          av_add _ _ _ _
      _ ≤ (Ew (sH ^ 2) (m j) (m j) (fun W =>
              if (2 * aStar s + γ) * m j ≤ (lastL (m j) W : ℝ) then 1 else 0) +
            bern (sH ^ 2) (m j) (fun S => if S.card < N j then 1 else 0)) +
          (Ew (sL ^ 2) (m j) (m j) (fun W =>
              if (lastL (m j) W : ℝ) ≤ (2 * aStar s - γ) * m j then 1 else 0) +
            bern (sL ^ 2) (m j) (fun S => if N j < S.card then 1 else 0)) :=
          add_le_add (av_width_ge_le hqH0 hqH1 _ _ hNle _) (av_width_le_le hqL0 hqL1 _ _ hNle _)
      _ ≤ (Ew (sH ^ 2) (m j) (m j) (fun W =>
              if γ / 2 ≤ |(lastL (m j) W : ℝ) / m j - 2 * aStar sH| then 1 else 0) +
            1 / (eH ^ 2 * m j)) +
          (Ew (sL ^ 2) (m j) (m j) (fun W =>
              if γ / 2 ≤ |(lastL (m j) W : ℝ) / m j - 2 * aStar sL| then 1 else 0) +
            1 / (eL ^ 2 * m j)) :=
          add_le_add
            (add_le_add (Ew_mono hqH0 hqH1 _ _ hEH) (bern_card_lt_le hqH0 hqH1 heH0 hmj hup))
            (add_le_add (Ew_mono hqL0 hqL1 _ _ hEL) (bern_card_gt_le hqL0 hqL1 heL0 hmj hlo))
      _ = _ := by
          simp only [Function.comp_apply]
          rw [div_div, div_div]
          ring

/-- A relation of `N` pairs on `2 ⌊√N⌋` values drawn uniformly: the share of the relations whose
width is `γ √N` or more from `(4/3) √N` tends to `0`. -/
theorem tendsto_width_sqrt {γ : ℝ} (hγ : 0 < γ) :
    Filter.Tendsto (fun N : ℕ => ((((pairs (2 * Nat.sqrt N)).powersetCard N).filter
      (fun R => γ ≤ |(FlatCycles.width R : ℝ) / Real.sqrt N - 4 / 3|)).card : ℝ) /
        (((2 * Nat.sqrt N) * (2 * Nat.sqrt N)).choose N : ℝ)) Filter.atTop (nhds 0) := by
  have hsqrt : Filter.Tendsto Nat.sqrt Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr (fun b => ⟨b * b, fun N hN => Nat.le_sqrt.mpr hN⟩)
  have hm : Filter.Tendsto (fun N : ℕ => 2 * Nat.sqrt N) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b * b, fun N hN => ?_⟩
    have := Nat.le_sqrt.mpr hN
    omega
  have hN : Filter.Tendsto (fun N : ℕ => (N : ℝ) / (((2 * Nat.sqrt N : ℕ) : ℝ) *
      ((2 * Nat.sqrt N : ℕ) : ℝ))) Filter.atTop (nhds (1 / 4)) := by
    have hup : Filter.Tendsto (fun N : ℕ => 1 / 4 + 1 / 2 / (Nat.sqrt N : ℝ)) Filter.atTop
        (nhds (1 / 4)) := by
      have h := ((tendsto_const_div_atTop_nhds_zero_nat (1 / 2 : ℝ)).comp hsqrt).const_add (1 / 4)
      rw [add_zero] at h
      exact h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
      have hr : 0 < Nat.sqrt N := Nat.sqrt_pos.mpr hN1
      have hm0 : (0 : ℝ) < ((2 * Nat.sqrt N : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos two_pos hr
      have hle : (Nat.sqrt N : ℝ) * Nat.sqrt N ≤ N := by exact_mod_cast Nat.sqrt_le N
      rw [le_div_iff₀ (mul_pos hm0 hm0)]
      push_cast
      nlinarith
    · filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
      have hr : 0 < Nat.sqrt N := Nat.sqrt_pos.mpr hN1
      have hr0 : (0 : ℝ) < Nat.sqrt N := by exact_mod_cast hr
      have hm0 : (0 : ℝ) < ((2 * Nat.sqrt N : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos two_pos hr
      have hlt : N < (Nat.sqrt N + 1) * (Nat.sqrt N + 1) := Nat.lt_succ_sqrt N
      have h3 : N ≤ Nat.sqrt N * Nat.sqrt N + 2 * Nat.sqrt N := by
        have e : (Nat.sqrt N + 1) * (Nat.sqrt N + 1) =
            (Nat.sqrt N * Nat.sqrt N + 2 * Nat.sqrt N) + 1 := by ring
        rw [e] at hlt
        exact Nat.le_of_lt_succ hlt
      have h3' : (N : ℝ) ≤ (Nat.sqrt N : ℝ) * Nat.sqrt N + 2 * Nat.sqrt N := by exact_mod_cast h3
      rw [div_le_iff₀ (mul_pos hm0 hm0)]
      have e : (1 / 4 + 1 / 2 / (Nat.sqrt N : ℝ)) * (((2 * Nat.sqrt N : ℕ) : ℝ) *
          ((2 * Nat.sqrt N : ℕ) : ℝ)) = (Nat.sqrt N : ℝ) * Nat.sqrt N + 2 * Nat.sqrt N := by
        push_cast
        field_simp
        ring
      rw [e]
      exact h3'
  have h14 : 2 * aStar (Real.sqrt (1 / 4)) = 2 / 3 := by
    have h12 : Real.sqrt (1 / 4) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h12]
    unfold aStar
    norm_num
  have hlim := tendsto_width (ρ := 1 / 4) (by norm_num) (by norm_num)
    (m := fun N => 2 * Nat.sqrt N) (N := fun N => N) hm hN (γ := γ / 4) (by positivity)
  rw [h14] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards with N
    positivity
  · obtain ⟨K, hK⟩ : ∃ K : ℕ, (8 / (3 * γ)) ^ 2 < K := exists_nat_gt _
    filter_upwards [Filter.eventually_ge_atTop (max K 1)] with N hN
    have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
    have hNK : K ≤ N := le_trans (le_max_left _ _) hN
    have hr0 : (0 : ℝ) < Nat.sqrt N := by exact_mod_cast Nat.sqrt_pos.mpr hN1
    have hsq0 : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast hN1)
    have hrle : (Nat.sqrt N : ℝ) ≤ Real.sqrt N := Real.nat_sqrt_le_real_sqrt
    have hrlt : Real.sqrt N < Nat.sqrt N + 1 := Real.real_sqrt_lt_nat_sqrt_succ
    obtain ⟨t, ht⟩ : ∃ x, x = 2 * (Nat.sqrt N : ℝ) / Real.sqrt N := ⟨_, rfl⟩
    have ht0 : 0 < t := by rw [ht]; exact div_pos (mul_pos two_pos hr0) hsq0
    have ht2 : t ≤ 2 := by
      rw [ht, div_le_iff₀ hsq0]
      linarith
    have htN : t * Real.sqrt N = 2 * Nat.sqrt N := by
      rw [ht]
      exact div_mul_cancel₀ _ hsq0.ne'
    have hbig : 8 < 3 * γ * Real.sqrt N := by
      have h1 : 8 / (3 * γ) < Real.sqrt N := by
        rw [Real.lt_sqrt (by positivity)]
        have : (K : ℝ) ≤ N := by exact_mod_cast hNK
        linarith
      rw [div_lt_iff₀ (by positivity)] at h1
      linarith
    have htclose : 2 / 3 * |t - 2| < γ / 2 := by
      rw [abs_of_nonpos (by linarith : t - 2 ≤ 0)]
      have h1 : (2 - t) * Real.sqrt N < 2 := by
        rw [sub_mul, htN]
        linarith
      have hp1 := mul_lt_mul_of_pos_right h1 (show (0 : ℝ) < 3 * γ by positivity)
      have hp2 := mul_le_mul_of_nonneg_left hbig.le (show (0 : ℝ) ≤ 2 - t by linarith)
      nlinarith [hp1, hp2]
    have hsub : ((pairs (2 * Nat.sqrt N)).powersetCard N).filter
          (fun R => γ ≤ |(FlatCycles.width R : ℝ) / Real.sqrt N - 4 / 3|) ⊆
        ((pairs (2 * Nat.sqrt N)).powersetCard N).filter
          (fun R => γ / 4 ≤ |(FlatCycles.width R : ℝ) / ((2 * Nat.sqrt N : ℕ) : ℝ) - 2 / 3|) := by
      intro R hR
      rw [Finset.mem_filter] at hR ⊢
      refine ⟨hR.1, ?_⟩
      by_contra hcon
      have hc := not_le.mp hcon
      have hm2 : ((2 * Nat.sqrt N : ℕ) : ℝ) = 2 * (Nat.sqrt N : ℝ) := by push_cast; ring
      rw [hm2] at hc
      have hwm : (FlatCycles.width R : ℝ) / (2 * (Nat.sqrt N : ℝ)) * t =
          (FlatCycles.width R : ℝ) / Real.sqrt N := by
        rw [ht, div_mul_div_comm, mul_comm (FlatCycles.width R : ℝ),
          mul_div_mul_left _ _ (mul_pos two_pos hr0).ne']
      have hid : (FlatCycles.width R : ℝ) / Real.sqrt N - 4 / 3 =
          ((FlatCycles.width R : ℝ) / (2 * (Nat.sqrt N : ℝ)) - 2 / 3) * t + 2 / 3 * (t - 2) := by
        rw [← hwm]
        ring
      have h1 : |(FlatCycles.width R : ℝ) / Real.sqrt N - 4 / 3| ≤
          |(FlatCycles.width R : ℝ) / (2 * (Nat.sqrt N : ℝ)) - 2 / 3| * t +
            2 / 3 * |t - 2| := by
        rw [hid]
        calc |((FlatCycles.width R : ℝ) / (2 * (Nat.sqrt N : ℝ)) - 2 / 3) * t +
              2 / 3 * (t - 2)|
            ≤ |((FlatCycles.width R : ℝ) / (2 * (Nat.sqrt N : ℝ)) - 2 / 3) * t| +
                |2 / 3 * (t - 2)| := abs_add_le _ _
          _ = |(FlatCycles.width R : ℝ) / (2 * (Nat.sqrt N : ℝ)) - 2 / 3| * t +
                2 / 3 * |t - 2| := by
              rw [abs_mul, abs_mul, abs_of_pos ht0, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
      have h2 : |(FlatCycles.width R : ℝ) / (2 * (Nat.sqrt N : ℝ)) - 2 / 3| * t ≤ γ / 4 * 2 :=
        mul_le_mul hc.le ht2 ht0.le (by positivity)
      linarith [hR.2]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub)
      (Nat.cast_nonneg _)

end RandomWidth

end BaseMonoidLattice
