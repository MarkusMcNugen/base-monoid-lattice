/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.RandomWidthJoint

/-!
# The lower bound for the last-passage value among Bernoulli points

`docs/MULTI_BASE_LATTICE.md`, the width paragraph; `RandomWidthUpper.lean` for the upper bound
`2 m s / (1 + s)` at density `s^2`. This file proves the matching lower bound on the `m` by `m`
square with no limit taken. The stationary square with both boundaries at the mean
`aStar s = s / (1 + s)` has mean `2 m aStar s` and is at most its best exit. Exits a fraction `ε`
or more along fall short of `2 m aStar s` by `m gap s ε`, a margin linear in `m`, while the mean
distance of a block of exits from its mean grows only as `sqrt m`; so for `m` large the best exit
is near the corner, where it is the value with no boundary.

* `tangency`: with the rate `kap s = s (1 + s) / (2 (1 - s))` and the shifted odds
  `aShift s ε = s + kap s ε`, the far-exit bound
  `ε aStar + (1 - ε) a' / (1 + a') + s^2 / (a' + s^2)` falls short of `2 aStar` by `gap s ε`,
  through `f - 2 aStar = (a' - s) / ((1 + s) (1 + a')) ((a' - s) (1 - s) / (a' + s^2) - ε)`.
* `block_center_le`: a block's mean is at most the far bound or the near bound.
* `lower_key`: `2 m aStar` is at most the larger of the two plus `4 J sqrt m` over `J` blocks.
* `lower_bound`: once `m gap` exceeds `b aStar + 4 J sqrt m`, the value's mean is at least
  `2 m aStar - (ε m + b) aStar - 4 J sqrt m`.
-/

@[expose] public section

namespace BaseMonoidLattice

namespace RandomWidth

/-- The boundary mean at density `s^2`. -/
noncomputable def aStar (s : ℝ) : ℝ := s / (1 + s)

/-- The rate of the shifted odds. -/
noncomputable def kap (s : ℝ) : ℝ := s * (1 + s) / (2 * (1 - s))

/-- The shifted odds, for blocks a fraction `ε` or more along. -/
noncomputable def aShift (s ε : ℝ) : ℝ := s + kap s * ε

/-- The margin per column by which far blocks fall short. -/
noncomputable def gap (s ε : ℝ) : ℝ := kap s * ε ^ 2 / (2 * (1 + s) * (1 + aShift s ε))

lemma aStar_nonneg {s : ℝ} (hs0 : 0 < s) : 0 ≤ aStar s :=
  div_nonneg hs0.le (by linarith)

lemma aStar_le_one {s : ℝ} (hs0 : 0 < s) : aStar s ≤ 1 := by
  unfold aStar
  rw [div_le_one (by linarith)]
  linarith

lemma kap_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : 0 < kap s := by
  unfold kap
  exact div_pos (mul_pos hs0 (by linarith)) (by linarith)

lemma s_lt_aShift {s ε : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hε0 : 0 < ε) : s < aShift s ε := by
  unfold aShift
  have := mul_pos (kap_pos hs0 hs1) hε0
  linarith

lemma gap_pos {s ε : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hε0 : 0 < ε) : 0 < gap s ε := by
  unfold gap
  have h1 := kap_pos hs0 hs1
  have h2 := s_lt_aShift hs0 hs1 hε0
  exact div_pos (mul_pos h1 (pow_pos hε0 2))
    (mul_pos (mul_pos two_pos (by linarith)) (by linarith))

lemma burke_star {s : ℝ} (hs0 : 0 < s) :
    aStar s * aStar s = s ^ 2 * ((1 - aStar s) * (1 - aStar s)) := by
  unfold aStar
  have : (1 + s) ≠ 0 := (by linarith : (0 : ℝ) < 1 + s).ne'
  field_simp
  ring

lemma burke_shift {s a' : ℝ} (hs0 : 0 < s) (ha' : 0 < a') :
    a' / (1 + a') * (s ^ 2 / (a' + s ^ 2)) =
      s ^ 2 * ((1 - a' / (1 + a')) * (1 - s ^ 2 / (a' + s ^ 2))) := by
  have h1 : (1 + a') ≠ 0 := (by linarith : (0 : ℝ) < 1 + a').ne'
  have h2 : (a' + s ^ 2) ≠ 0 := (add_pos ha' (pow_pos hs0 2)).ne'
  field_simp
  ring

/-- The far-exit bound at the shifted odds falls short of `2 aStar` by `gap`. -/
lemma tangency {s ε : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hε0 : 0 < ε) :
    ε * aStar s + (1 - ε) * (aShift s ε / (1 + aShift s ε)) +
        s ^ 2 / (aShift s ε + s ^ 2) ≤ 2 * aStar s - gap s ε := by
  have hκ := kap_pos hs0 hs1
  have ha' := s_lt_aShift hs0 hs1 hε0
  have hda : aShift s ε - s = kap s * ε := by unfold aShift; ring
  have hκ1 : kap s * (1 - s) = s * (1 + s) / 2 := by
    unfold kap
    have : (1 - s) ≠ 0 := (by linarith : (0 : ℝ) < 1 - s).ne'
    field_simp
  unfold gap aStar
  generalize kap s = κ at *
  generalize aShift s ε = a' at *
  have h1s : 0 < 1 + s := by linarith
  have h1a : 0 < 1 + a' := by linarith
  have has : 0 < a' + s ^ 2 := by have := sq_nonneg s; linarith
  have hid : ε * (s / (1 + s)) + (1 - ε) * (a' / (1 + a')) + s ^ 2 / (a' + s ^ 2) -
      2 * (s / (1 + s)) =
        (a' - s) / ((1 + s) * (1 + a')) * ((a' - s) * (1 - s) / (a' + s ^ 2) - ε) := by
    have := h1s.ne'
    have := h1a.ne'
    have := has.ne'
    field_simp
    ring
  have hbr : (a' - s) * (1 - s) / (a' + s ^ 2) ≤ ε / 2 := by
    rw [div_le_iff₀ has, hda]
    calc κ * ε * (1 - s) = ε * (κ * (1 - s)) := by ring
      _ = ε * (s * (1 + s) / 2) := by rw [hκ1]
      _ ≤ ε / 2 * (a' + s ^ 2) := by nlinarith [mul_pos hε0 (sub_pos.mpr ha')]
  have hF : 0 ≤ (a' - s) / ((1 + s) * (1 + a')) :=
    div_nonneg (by linarith) (mul_pos h1s h1a).le
  have hprod := mul_le_mul_of_nonneg_left
    (show (a' - s) * (1 - s) / (a' + s ^ 2) - ε ≤ -(ε / 2) by linarith) hF
  have hval : (a' - s) / ((1 + s) * (1 + a')) * (-(ε / 2)) =
      -(κ * ε ^ 2 / (2 * (1 + s) * (1 + a'))) := by
    rw [hda]
    have := h1s.ne'
    have := h1a.ne'
    field_simp
  linarith [hid, hprod, hval]

/-- A block's mean, its count `K ≤ D + b` at the boundary mean plus a value `lam`, is at most the
far bound when the block starts a fraction `ε` or more along, and the near bound otherwise. -/
lemma block_center_le {s ε : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hε0 : 0 < ε)
    (m b D K : ℕ) (hK : K ≤ D + b) (lam EL : ℝ)
    (hfar : lam ≤ ((m : ℝ) - D) * (aShift s ε / (1 + aShift s ε)) +
      m * (s ^ 2 / (aShift s ε + s ^ 2)))
    (hnear : lam ≤ EL) :
    (K : ℝ) * aStar s + lam ≤ max (m * (2 * aStar s - gap s ε) + b * aStar s)
      ((ε * m + b) * aStar s + EL) := by
  have ha0 := aStar_nonneg hs0
  have hK' : (K : ℝ) ≤ D + b := by exact_mod_cast hK
  have hKa : (K : ℝ) * aStar s ≤ (D + b) * aStar s := mul_le_mul_of_nonneg_right hK' ha0
  by_cases hfar' : ε * m ≤ D
  · apply le_max_of_le_left
    have htan := tangency hs0 hs1 hε0
    have ha' := s_lt_aShift hs0 hs1 hε0
    have hle : aStar s ≤ aShift s ε / (1 + aShift s ε) := by
      unfold aStar
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : ((D : ℝ) - ε * m) * (aStar s - aShift s ε / (1 + aShift s ε)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have h2 := mul_le_mul_of_nonneg_left htan hm0
    nlinarith [h1, h2, hfar, hKa]
  · apply le_max_of_le_right
    have h3 := mul_le_mul_of_nonneg_right (not_le.mp hfar').le ha0
    nlinarith [hKa, hnear, h3]

lemma lam_le_full {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m D : ℕ) (hD : D ≤ m) :
    Ew p (m - D) m (fun W => (lastL (m - D) W : ℝ)) ≤ Ew p m m (fun W => (lastL m W : ℝ)) := by
  rw [← Ew_mapDrop p m D m (fun W => (lastL (m - D) W : ℝ))]
  apply Ew_mono_len hp0 hp1 m m
  intro W _ hW
  exact Nat.cast_le.mpr (lastL_mapDrop_le m D W hW hD)

lemma mu_le_full {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m D : ℕ) (hD : D ≤ m) :
    Ew p m (m - D) (fun W => (lastL m W : ℝ)) ≤ Ew p m m (fun W => (lastL m W : ℝ)) := by
  rw [← Ew_drop p m D m (fun W => (lastL m W : ℝ))]
  apply Ew_mono_len hp0 hp1 m m
  intro W hWl hW
  exact Nat.cast_le.mpr (lastL_drop_le m D W hW (by omega))

lemma Ej_three (a p Q : ℝ) (m : ℕ) (R : Finset ℕ)
    (FX FY : ℕ → List Bool → List (Bool × List Bool) → ℝ) :
    Ej a p m (fun xs rs => Q + ∑ j ∈ R, FX j xs rs + ∑ j ∈ R, FY j xs rs) =
      Q + ∑ j ∈ R, Ej a p m (FX j) + ∑ j ∈ R, Ej a p m (FY j) := by
  rw [Ej_add a p m (fun xs rs => Q + ∑ j ∈ R, FX j xs rs) (fun xs rs => ∑ j ∈ R, FY j xs rs),
    Ej_add a p m (fun _ _ => Q) (fun xs rs => ∑ j ∈ R, FX j xs rs), Ej_const, Ej_sum, Ej_sum]

/-- On the `m` by `m` square at density `s^2`, with exits in blocks of `b`: `2 m aStar` is at most
the larger of the far bound and the near bound plus `4 J sqrt m`, `J` the number of blocks. -/
theorem lower_key {s ε : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hε0 : 0 < ε)
    (m b : ℕ) (hb : 1 ≤ b) :
    2 * m * aStar s ≤ max (m * (2 * aStar s - gap s ε) + b * aStar s)
        ((ε * m + b) * aStar s + Ew (s ^ 2) m m (fun W => (lastL m W : ℝ))) +
      4 * ((m / b + 1 : ℕ) : ℝ) * Real.sqrt m := by
  have ha0 := aStar_nonneg hs0
  have ha1 := aStar_le_one hs0
  have hp0 : 0 ≤ s ^ 2 := sq_nonneg s
  have hp1 : s ^ 2 ≤ 1 := by nlinarith
  have hb' := burke_star hs0
  have ha'pos : 0 < aShift s ε := lt_trans hs0 (s_lt_aShift hs0 hs1 hε0)
  have hα'0 : 0 ≤ aShift s ε / (1 + aShift s ε) := div_nonneg ha'pos.le (by linarith)
  have hα'1 : aShift s ε / (1 + aShift s ε) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have hβ'0 : 0 ≤ s ^ 2 / (aShift s ε + s ^ 2) := div_nonneg hp0 (by positivity)
  have hβ'1 : s ^ 2 / (aShift s ε + s ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hbs := burke_shift hs0 ha'pos
  have hbs' : s ^ 2 / (aShift s ε + s ^ 2) * (aShift s ε / (1 + aShift s ε)) =
      s ^ 2 * ((1 - s ^ 2 / (aShift s ε + s ^ 2)) * (1 - aShift s ε / (1 + aShift s ε))) := by
    rw [mul_comm, hbs]; ring
  set a := aStar s with ha
  set p := s ^ 2 with hp
  set EL := Ew p m m (fun W => (lastL m W : ℝ)) with hEL
  set J := m / b + 1 with hJ
  set Q := max (m * (2 * a - gap s ε) + b * a) ((ε * m + b) * a + EL) with hQ
  have hEL0 : 0 ≤ EL := by
    calc (0 : ℝ) = Ew p m m (fun _ => 0) := (Ew_const p 0 m m).symm
      _ ≤ EL := Ew_mono hp0 hp1 m m (fun W => Nat.cast_nonneg _)
  have hQ0 : 0 ≤ Q := le_trans (by positivity) (le_max_right _ _)
  have hDm : ∀ j ∈ Finset.range J, j * b ≤ m := by
    intro j hj
    have := Finset.mem_range.mp hj
    exact (Nat.le_div_iff_mul_le (by omega)).mp (by omega)
  have hKD : ∀ j, min ((j + 1) * b) m ≤ j * b + b := by
    intro j
    rw [show (j + 1) * b = j * b + b by ring]
    exact min_le_left _ _
  set c : ℕ → ℝ := fun j => ((min ((j + 1) * b) m : ℕ) : ℝ) * a +
    Ew p (m - j * b) m (fun W => (lastL (m - j * b) W : ℝ)) with hc
  set d : ℕ → ℝ := fun j => ((min ((j + 1) * b) m : ℕ) : ℝ) * a +
    Ew p m (m - j * b) (fun W => (lastL m W : ℝ)) with hd
  have hcQ : ∀ j ∈ Finset.range J, c j ≤ Q := by
    intro j hj
    have hD := hDm j hj
    refine block_center_le hs0 hs1 hε0 m b (j * b) (min ((j + 1) * b) m) (hKD j) _ EL ?_
      (lam_le_full hp0 hp1 m (j * b) hD)
    have h := expect_lastL_le hα'0 hα'1 hβ'0 hβ'1 hp0 hp1 hbs (m - j * b) m
    rw [Nat.cast_sub hD] at h
    exact h
  have hdQ : ∀ j ∈ Finset.range J, d j ≤ Q := by
    intro j hj
    have hD := hDm j hj
    refine block_center_le hs0 hs1 hε0 m b (j * b) (min ((j + 1) * b) m) (hKD j) _ EL ?_
      (mu_le_full hp0 hp1 m (j * b) hD)
    have h := expect_lastL_le hβ'0 hβ'1 hα'0 hα'1 hp0 hp1 hbs' m (m - j * b)
    rw [Nat.cast_sub hD] at h
    linarith
  have hpt : ∀ (xs : List Bool) (rs : List (Bool × List Bool)), xs.length = m →
      rs.length = m → (∀ r ∈ rs, r.2.length = m) →
      (stat xs rs : ℝ) ≤ Q + ∑ j ∈ Finset.range J,
        |((cnt (xs.take (min ((j + 1) * b) m)) +
          lastL (m - j * b) ((rs.map Prod.snd).map (List.drop (j * b))) : ℕ) : ℝ) - c j| +
        ∑ j ∈ Finset.range J, |((cnt ((rs.map Prod.fst).take (min ((j + 1) * b) m)) +
          lastL m ((rs.map Prod.snd).drop (j * b)) : ℕ) : ℝ) - d j| := by
    intro xs rs hxs hrsl hrs
    have hW : ∀ ws ∈ rs.map Prod.snd, ws.length = m := by
      intro ws hws
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hws
      exact hrs r hr
    have hWl : (rs.map Prod.snd).length = m := by simp [hrsl]
    have h1 := stat_le_exits m xs rs hxs hrs
    rw [hrsl] at h1
    have h4 := le_trans h1 (max_le_max (exits_blocks_bot m b hb xs (rs.map Prod.snd) hW)
      (exits_blocks_left m b hb (rs.map Prod.fst) (rs.map Prod.snd) hW hWl))
    have h5 := cast_sup_le (R := Finset.range J) (fun j => cnt (xs.take (min ((j + 1) * b) m)) +
      lastL (m - j * b) ((rs.map Prod.snd).map (List.drop (j * b)))) c Q hcQ hQ0
    have h6 := cast_sup_le (R := Finset.range J)
      (fun j => cnt ((rs.map Prod.fst).take (min ((j + 1) * b) m)) +
        lastL m ((rs.map Prod.snd).drop (j * b))) d Q hdQ hQ0
    have hSX : 0 ≤ ∑ j ∈ Finset.range J,
        |((cnt (xs.take (min ((j + 1) * b) m)) +
          lastL (m - j * b) ((rs.map Prod.snd).map (List.drop (j * b))) : ℕ) : ℝ) - c j| :=
      Finset.sum_nonneg (fun j _ => abs_nonneg _)
    have hSY : 0 ≤ ∑ j ∈ Finset.range J, |((cnt ((rs.map Prod.fst).take (min ((j + 1) * b) m)) +
          lastL m ((rs.map Prod.snd).drop (j * b)) : ℕ) : ℝ) - d j| :=
      Finset.sum_nonneg (fun j _ => abs_nonneg _)
    have h7 : (stat xs rs : ℝ) ≤ max (((Finset.range J).sup
        (fun j => cnt (xs.take (min ((j + 1) * b) m)) +
          lastL (m - j * b) ((rs.map Prod.snd).map (List.drop (j * b)))) : ℕ) : ℝ)
        (((Finset.range J).sup (fun j => cnt ((rs.map Prod.fst).take (min ((j + 1) * b) m)) +
          lastL m ((rs.map Prod.snd).drop (j * b))) : ℕ) : ℝ) := by
      rw [← Nat.cast_max]
      exact_mod_cast h4
    exact le_trans h7 (max_le (by linarith) (by linarith))
  have hE := Ej_mono ha0 ha1 hp0 hp1 m hpt
  rw [Ej_stat hb' m, Ej_three] at hE
  have hX : ∑ j ∈ Finset.range J, Ej a p m (fun xs rs =>
      |((cnt (xs.take (min ((j + 1) * b) m)) +
        lastL (m - j * b) ((rs.map Prod.snd).map (List.drop (j * b))) : ℕ) : ℝ) - c j|) ≤
      ∑ _j ∈ Finset.range J, 2 * Real.sqrt m :=
    Finset.sum_le_sum (fun j _ => Ej_absX_le ha0 ha1 hp0 hp1 m _ (j * b) (min_le_right _ _))
  have hY : ∑ j ∈ Finset.range J, Ej a p m (fun xs rs =>
      |((cnt ((rs.map Prod.fst).take (min ((j + 1) * b) m)) +
        lastL m ((rs.map Prod.snd).drop (j * b)) : ℕ) : ℝ) - d j|) ≤
      ∑ _j ∈ Finset.range J, 2 * Real.sqrt m :=
    Finset.sum_le_sum (fun j _ => Ej_absY_le ha0 ha1 hp0 hp1 m _ (j * b) (min_le_right _ _))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hX hY
  linarith

/-- The lower bound: once `m gap` exceeds `b aStar + 4 J sqrt m`, the value with no boundary on the
`m` by `m` square at density `s^2` has mean at least `2 m aStar - (ε m + b) aStar - 4 J sqrt m`. -/
theorem lower_bound {s ε : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hε0 : 0 < ε)
    (m b : ℕ) (hb : 1 ≤ b)
    (hm : b * aStar s + 4 * ((m / b + 1 : ℕ) : ℝ) * Real.sqrt m < m * gap s ε) :
    2 * m * aStar s - (ε * m + b) * aStar s - 4 * ((m / b + 1 : ℕ) : ℝ) * Real.sqrt m ≤
      Ew (s ^ 2) m m (fun W => (lastL m W : ℝ)) := by
  have h := lower_key hs0 hs1 hε0 m b hb
  rcases max_choice (m * (2 * aStar s - gap s ε) + b * aStar s)
      ((ε * m + b) * aStar s + Ew (s ^ 2) m m (fun W => (lastL m W : ℝ))) with hmax | hmax
  · rw [hmax] at h
    nlinarith
  · rw [hmax] at h
    linarith

end RandomWidth

end BaseMonoidLattice
