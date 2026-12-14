/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.EnteredValues

/-!
# R13's size and its limits

`docs/MULTI_BASE_LATTICE.md`, refutation R13. Once `s ≥ 2 (w - 1)` the entered walker family has
exactly `N = k w + w^2 s + w^3 s - w (w - 1) + (2 w - 1) s + w k + k r` tuples (`card_rel2`,
`card_N`), for the in-run `r = k + B + 1` and the block `B = ⌈(2 w - 1) s / w⌉`: the probe's `N`
less its `2 w` sentinels. At the doc's `k = 2 w^3` and `n = w s = w^4` that is
`9 w^6 - w^5 + 6 w^4 + w^3 - w^2 + w` (`doc_N`, `doc_N_real`). Along that recipe the meeting values
over `w^2 N` and the meeting states over `w^3 N` both tend to `2 / 9` as `w` grows
(`tendsto_values_doc`, `tendsto_states_doc`), and the states over `w` times the values tend to `1`
(`tendsto_states_values_doc`), never exceeding it (`states_le_values`). Regrown at fixed `w` with
`k = 2 m` and `n = w m`, the states over `w N` tend to `w^3 / (4 w - 1)` and the values over
`w^2 N` to `w / (4 w - 1)` as `m` grows (`tendsto_states_regrown`, `tendsto_values_regrown`).
-/

@[expose] public section

open Finset Filter Topology

namespace BaseMonoidLattice

namespace EnteredWalker

open SixDomains

variable {w k s : ℕ}

/-- Relation 2 drops exactly the `w (w - 1)` tuples of `y1 = 0` whose time `c` in window 0 lies
below `2 d`. -/
theorem card_rel2 [NeZero w] (hs : 2 * (w - 1) ≤ s) :
    (rel w k s 2).card + w * (w - 1) = w * w * s * w := by
  have hw := NeZero.pos w
  have hinj : Set.InjOn (fun x : ((ℕ × ℕ) × ℕ) × ℕ =>
      (((x.1.1.1 + x.1.1.2) * s + x.1.2) * w + x.1.1.1,
        (x.1.1.1 + x.1.1.2) * s + x.1.2 - 2 * x.2))
      ((((range w ×ˢ range w) ×ˢ range s) ×ˢ range w).filter
        (fun x => 2 * x.2 ≤ (x.1.1.1 + x.1.1.2) * s + x.1.2) :
        Finset (((ℕ × ℕ) × ℕ) × ℕ)) := by
    rintro ⟨⟨⟨a, b⟩, c⟩, d⟩ hx ⟨⟨⟨a', b'⟩, c'⟩, d'⟩ hy hxy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx hy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := radix_inj hx.1.1.1.1 hy.1.1.1.1 hxy.1
    obtain ⟨h3, h4⟩ := radix_inj hx.1.1.2 hy.1.1.2 h1
    simp only [Prod.mk.injEq]
    omega
  have hc2 : (rel w k s 2).card = ((((range w ×ˢ range w) ×ˢ range s) ×ˢ range w).filter
      (fun x => 2 * x.2 ≤ (x.1.1.1 + x.1.1.2) * s + x.1.2)).card := by
    simp only [rel]
    exact Finset.card_image_of_injOn hinj
  have hneg : ((((range w ×ˢ range w) ×ˢ range s) ×ˢ range w).filter
      (fun x => ¬ 2 * x.2 ≤ (x.1.1.1 + x.1.1.2) * s + x.1.2)) =
      ((range w).sigma (fun d => range (2 * d))).image
        (fun x : (Σ _ : ℕ, ℕ) => (((0, 0), x.2), x.1)) := by
    ext ⟨⟨⟨a, b⟩, c⟩, d⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
      Finset.mem_sigma, Sigma.exists, Prod.mk.injEq, not_le]
    constructor
    · rintro ⟨⟨⟨⟨-, -⟩, -⟩, hd⟩, hlt⟩
      have hab : a + b = 0 := by
        by_contra hne
        have : s ≤ (a + b) * s := Nat.le_mul_of_pos_left s (by omega)
        omega
      have h0 : (a + b) * s = 0 := by rw [hab, Nat.zero_mul]
      exact ⟨d, c, ⟨hd, by omega⟩, ⟨⟨by omega, by omega⟩, rfl⟩, rfl⟩
    · rintro ⟨d', c', ⟨hd', hc'⟩, ⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
      exact ⟨⟨⟨⟨hw, hw⟩, by omega⟩, hd'⟩, by omega⟩
  have hcard : (((range w).sigma (fun d => range (2 * d))).image
      (fun x : (Σ _ : ℕ, ℕ) => (((0, 0), x.2), x.1))).card = w * (w - 1) := by
    rw [Finset.card_image_of_injective _ (by
      rintro ⟨d, c⟩ ⟨d', c'⟩ h
      have h1 := congrArg (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.2) h
      have h2 := congrArg (fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.1.2) h
      simp only at h1 h2
      subst h1 h2
      rfl), Finset.card_sigma]
    simp only [Finset.card_range]
    rw [← Finset.mul_sum]
    have := Finset.sum_range_id_mul_two w
    omega
  have e1 : ((((range w ×ˢ range w) ×ˢ range s) ×ˢ range w).filter
        (fun x => 2 * x.2 ≤ (x.1.1.1 + x.1.1.2) * s + x.1.2)).card +
      ((((range w ×ˢ range w) ×ˢ range s) ×ˢ range w).filter
        (fun x => ¬ 2 * x.2 ≤ (x.1.1.1 + x.1.1.2) * s + x.1.2)).card =
      (((range w ×ˢ range w) ×ˢ range s) ×ˢ range w).card :=
    Finset.card_filter_add_card_filter_not _
  rw [hneg, hcard] at e1
  simp only [Finset.card_product, Finset.card_range] at e1
  rw [hc2]
  omega

/-- The entered walker family's size: `N + w^2 + s = k w + w^2 s + w^3 s + w + 2 w s + w k + k r`,
that is `N = k w + w^2 s + w^3 s - w (w - 1) + (2 w - 1) s + w k + k r`. -/
theorem card_N [NeZero w] [NeZero s] (hs : 2 * (w - 1) ≤ s) :
    (graph w k s).E.card + w * w + s =
      k * w + w * w * s + w * w * s * w + w + 2 * w * s + w * k + k * r w k s := by
  change (E (rel w k s)).card + w * w + s = _
  rw [card_E]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  have hw := NeZero.pos w
  have hr : 0 < r w k s := by unfold r; omega
  have c0 : (rel w k s 0).card = k * w := by
    simp only [rel]
    rw [Finset.card_product, Finset.card_range, Finset.card_range]
  have c1 : (rel w k s 1).card = w * w * s := by
    simp only [rel]
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_product,
      Finset.card_range, Finset.card_range]
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨h1, -⟩ := radix_inj (a := (x.1.1 + x.1.2) * s + x.2)
      (a' := (y.1.1 + y.1.2) * s + y.2) hx.1.1 hy.1.1 hxy.2
    obtain ⟨h3, h4⟩ := radix_inj (a := x.1.1 + x.1.2) (a' := y.1.1 + y.1.2) hx.2 hy.2 h1
    exact Prod.ext (Prod.ext hxy.1 (by omega)) h4
  have c2 := card_rel2 (k := k) hs
  have c3 : (rel w k s 3).card = (2 * w - 1) * s := by
    simp only [rel]
    rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h), Finset.card_range]
  have c4 : (rel w k s 4).card = w * k := by
    simp only [rel]
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
    intro x hx y hy hxy
    simp only [Prod.mk.injEq] at hxy
    exact Prod.ext hxy.1 (Nat.eq_of_mul_eq_mul_right hr hxy.2)
  have c5 : (rel w k s 5).card = k * r w k s := by
    simp only [rel]
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := radix_inj hx.2 hy.2 hxy.1
    exact Prod.ext h1 h2
  have h3 : (2 * w - 1) * s + s = 2 * w * s := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ 2 * w)]
  have h4 : w * (w - 1) + w = w * w := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hw]
  rw [c0, c1, c3, c4, c5]
  omega

/-- The meeting states summed never exceed `w` times the meeting values summed. -/
theorem states_le_values (w k : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    k * (w * (w * (w * s) - w + 1)) ≤ w * (k * (w * (w * s) + 2 * (w - 1) ^ 2)) := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp
  · have hle : w ≤ w * (w * s) := Nat.le_mul_of_pos_right w (Nat.mul_pos hw hs)
    have h : w * (w * s) - w + 1 ≤ w * (w * s) + 2 * (w - 1) ^ 2 := by omega
    calc k * (w * (w * (w * s) - w + 1)) ≤ k * (w * (w * (w * s) + 2 * (w - 1) ^ 2)) :=
          Nat.mul_le_mul_left k (Nat.mul_le_mul_left w h)
      _ = w * (k * (w * (w * s) + 2 * (w - 1) ^ 2)) := by ring

section Doc

/-- At the doc's recipe the hub's block is `(2 w - 1) w^2`. -/
theorem blk_doc [NeZero w] : blk w (w ^ 3) = (2 * w - 1) * w ^ 2 := by
  have hw := NeZero.pos w
  unfold blk
  have e : (2 * w - 1) * w ^ 3 + w - 1 = (w - 1) + w * ((2 * w - 1) * w ^ 2) := by
    have : (2 * w - 1) * w ^ 3 = w * ((2 * w - 1) * w ^ 2) := by ring
    omega
  rw [e, Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt (by omega), Nat.zero_add]

/-- At `k = 2 w^3` and `n = w^4`, `N = 9 w^6 - w^5 + 6 w^4 + w^3 - w^2 + w`. -/
theorem doc_N [NeZero w] :
    (graph w (2 * w ^ 3) (w ^ 3)).E.card + w ^ 5 + w ^ 2 = 9 * w ^ 6 + 6 * w ^ 4 + w ^ 3 + w := by
  have hw := NeZero.pos w
  have h2 : 2 * w ≤ w * w + 1 := by
    rcases Nat.lt_or_ge w 2 with h | h
    · interval_cases w
      norm_num
    · nlinarith
  have h3 : w * w ≤ w ^ 3 := by
    calc w * w = w * w * 1 := (Nat.mul_one _).symm
      _ ≤ w * w * w := Nat.mul_le_mul_left _ hw
      _ = w ^ 3 := by ring
  have hs : 2 * (w - 1) ≤ w ^ 3 := by omega
  have h := card_N (k := 2 * w ^ 3) hs
  unfold r at h
  rw [blk_doc] at h
  generalize (graph w (2 * w ^ 3) (w ^ 3)).E.card = N at h ⊢
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  have e : 2 * (v + 1) - 1 = 2 * v + 1 := by omega
  rw [e] at h
  zify at h ⊢
  linear_combination h

/-- `doc_N` over the reals. -/
theorem doc_N_real [NeZero w] : ((graph w (2 * w ^ 3) (w ^ 3)).E.card : ℝ) =
    9 * (w : ℝ) ^ 6 - w ^ 5 + 6 * w ^ 4 + w ^ 3 - w ^ 2 + w := by
  have h : (((graph w (2 * w ^ 3) (w ^ 3)).E.card + w ^ 5 + w ^ 2 : ℕ) : ℝ) =
      ((9 * w ^ 6 + 6 * w ^ 4 + w ^ 3 + w : ℕ) : ℝ) := by rw [doc_N]
  push_cast at h
  linarith

/-- `N / w^6` along the doc's recipe, in powers of `1 / w`, tends to `9`. -/
theorem tendsto_den_doc : Tendsto (fun w : ℕ => 9 - (1 : ℝ) / w + 6 * ((1 : ℝ) / w) ^ 2 +
    ((1 : ℝ) / w) ^ 3 - ((1 : ℝ) / w) ^ 4 + ((1 : ℝ) / w) ^ 5) atTop (𝓝 9) := by
  have hx : Tendsto (fun w : ℕ => (1 : ℝ) / w) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h := (((((tendsto_const_nhds (x := (9 : ℝ))).sub hx).add
    ((tendsto_const_nhds (x := (6 : ℝ))).mul (hx.pow 2))).add (hx.pow 3)).sub (hx.pow 4)).add
    (hx.pow 5)
  have hval : (9 - 0 + 6 * 0 ^ 2 + 0 ^ 3 - 0 ^ 4 + 0 ^ 5 : ℝ) = 9 := by norm_num
  rwa [hval] at h

/-- The values summed over `w^8`, in powers of `1 / w`, tend to `2`. -/
theorem tendsto_values_scaled : Tendsto (fun w : ℕ =>
    2 + 4 * (1 - (1 : ℝ) / w) ^ 2 * ((1 : ℝ) / w) ^ 3) atTop (𝓝 2) := by
  have hx : Tendsto (fun w : ℕ => (1 : ℝ) / w) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h := (tendsto_const_nhds (x := (2 : ℝ))).add (((tendsto_const_nhds (x := (4 : ℝ))).mul
    (((tendsto_const_nhds (x := (1 : ℝ))).sub hx).pow 2)).mul (hx.pow 3))
  have hval : (2 + 4 * (1 - 0) ^ 2 * 0 ^ 3 : ℝ) = 2 := by norm_num
  rwa [hval] at h

/-- The states summed over `w^9`, in powers of `1 / w`, tend to `2`. -/
theorem tendsto_states_scaled : Tendsto (fun w : ℕ =>
    2 - 2 * ((1 : ℝ) / w) ^ 4 + 2 * ((1 : ℝ) / w) ^ 5) atTop (𝓝 2) := by
  have hx : Tendsto (fun w : ℕ => (1 : ℝ) / w) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h := ((tendsto_const_nhds (x := (2 : ℝ))).sub
    ((tendsto_const_nhds (x := (2 : ℝ))).mul (hx.pow 4))).add
    ((tendsto_const_nhds (x := (2 : ℝ))).mul (hx.pow 5))
  have hval : (2 - 2 * 0 ^ 4 + 2 * 0 ^ 5 : ℝ) = 2 := by norm_num
  rwa [hval] at h

theorem values_scaled {w : ℕ} (hw : 1 ≤ w) :
    ((2 * w ^ 3 * (w * (w * w ^ 3) + 2 * (w - 1) ^ 2) : ℕ) : ℝ) / (w : ℝ) ^ 8 =
      2 + 4 * (1 - (1 : ℝ) / w) ^ 2 * ((1 : ℝ) / w) ^ 3 := by
  have hw0 : (w : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ w := by exact_mod_cast hw
    linarith
  have hsub : ((w - 1 : ℕ) : ℝ) = (w : ℝ) - 1 := by rw [Nat.cast_sub hw, Nat.cast_one]
  push_cast [hsub]
  field_simp
  ring

theorem states_scaled {w : ℕ} (hw : 1 ≤ w) :
    ((2 * w ^ 3 * (w * (w * (w * w ^ 3) - w + 1)) : ℕ) : ℝ) / (w : ℝ) ^ 9 =
      2 - 2 * ((1 : ℝ) / w) ^ 4 + 2 * ((1 : ℝ) / w) ^ 5 := by
  have hw0 : (w : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ w := by exact_mod_cast hw
    linarith
  have hle : w ≤ w * (w * w ^ 3) := Nat.le_mul_of_pos_right w (by positivity)
  have hsub : ((w * (w * w ^ 3) - w : ℕ) : ℝ) = (w : ℝ) * ((w : ℝ) * (w : ℝ) ^ 3) - w := by
    rw [Nat.cast_sub hle]
    push_cast
    ring
  push_cast [hsub]
  field_simp

theorem den_scaled {w : ℕ} (hw : 1 ≤ w) (j : ℕ) :
    (w : ℝ) ^ j * (9 * (w : ℝ) ^ 6 - w ^ 5 + 6 * w ^ 4 + w ^ 3 - w ^ 2 + w) / (w : ℝ) ^ (j + 6) =
      9 - (1 : ℝ) / w + 6 * ((1 : ℝ) / w) ^ 2 + ((1 : ℝ) / w) ^ 3 - ((1 : ℝ) / w) ^ 4 +
        ((1 : ℝ) / w) ^ 5 := by
  have hw0 : (w : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ w := by exact_mod_cast hw
    linarith
  rw [pow_add]
  field_simp

/-- Along `k = 2 w^3` and `n = w^4`, the meeting values summed, `2 w^3 (w^5 + 2 (w - 1)^2)`, over
`w^2 N` tend to `2 / 9`. -/
theorem tendsto_values_doc :
    Tendsto (fun w : ℕ => ((2 * w ^ 3 * (w * (w * w ^ 3) + 2 * (w - 1) ^ 2) : ℕ) : ℝ) /
      ((w : ℝ) ^ 2 * (9 * (w : ℝ) ^ 6 - w ^ 5 + 6 * w ^ 4 + w ^ 3 - w ^ 2 + w))) atTop
      (𝓝 (2 / 9)) := by
  have h : Tendsto (fun w : ℕ => (2 + 4 * (1 - (1 : ℝ) / w) ^ 2 * ((1 : ℝ) / w) ^ 3) /
      (9 - (1 : ℝ) / w + 6 * ((1 : ℝ) / w) ^ 2 + ((1 : ℝ) / w) ^ 3 - ((1 : ℝ) / w) ^ 4 +
        ((1 : ℝ) / w) ^ 5)) atTop (𝓝 (2 / 9)) :=
    tendsto_values_scaled.div tendsto_den_doc (by norm_num)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with w hw
  have hw0 : (w : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ w := by exact_mod_cast hw
    linarith
  rw [← values_scaled hw, ← den_scaled hw 2, div_div_div_cancel_right₀ (pow_ne_zero _ hw0)]

/-- Along `k = 2 w^3` and `n = w^4`, the meeting states summed, `2 w^4 (w^5 - w + 1)`, over
`w^3 N` tend to `2 / 9`. -/
theorem tendsto_states_doc :
    Tendsto (fun w : ℕ => ((2 * w ^ 3 * (w * (w * (w * w ^ 3) - w + 1)) : ℕ) : ℝ) /
      ((w : ℝ) ^ 3 * (9 * (w : ℝ) ^ 6 - w ^ 5 + 6 * w ^ 4 + w ^ 3 - w ^ 2 + w))) atTop
      (𝓝 (2 / 9)) := by
  have h : Tendsto (fun w : ℕ => (2 - 2 * ((1 : ℝ) / w) ^ 4 + 2 * ((1 : ℝ) / w) ^ 5) /
      (9 - (1 : ℝ) / w + 6 * ((1 : ℝ) / w) ^ 2 + ((1 : ℝ) / w) ^ 3 - ((1 : ℝ) / w) ^ 4 +
        ((1 : ℝ) / w) ^ 5)) atTop (𝓝 (2 / 9)) :=
    tendsto_states_scaled.div tendsto_den_doc (by norm_num)
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with w hw
  have hw0 : (w : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ w := by exact_mod_cast hw
    linarith
  rw [← states_scaled hw, ← den_scaled hw 3, div_div_div_cancel_right₀ (pow_ne_zero _ hw0)]

/-- Along `k = 2 w^3` and `n = w^4`, the meeting states summed over `w` times the meeting values
summed tend to `1`. -/
theorem tendsto_states_values_doc :
    Tendsto (fun w : ℕ => ((2 * w ^ 3 * (w * (w * (w * w ^ 3) - w + 1)) : ℕ) : ℝ) /
      ((w : ℝ) * ((2 * w ^ 3 * (w * (w * w ^ 3) + 2 * (w - 1) ^ 2) : ℕ) : ℝ))) atTop
      (𝓝 1) := by
  have h : Tendsto (fun w : ℕ => (2 - 2 * ((1 : ℝ) / w) ^ 4 + 2 * ((1 : ℝ) / w) ^ 5) /
      (2 + 4 * (1 - (1 : ℝ) / w) ^ 2 * ((1 : ℝ) / w) ^ 3)) atTop (𝓝 1) := by
    have := tendsto_states_scaled.div tendsto_values_scaled (by norm_num)
    rwa [div_self (by norm_num : (2 : ℝ) ≠ 0)] at this
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with w hw
  have hw0 : (w : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ w := by exact_mod_cast hw
    linarith
  have e : (w : ℝ) * ((2 * w ^ 3 * (w * (w * w ^ 3) + 2 * (w - 1) ^ 2) : ℕ) : ℝ) / (w : ℝ) ^ 9 =
      2 + 4 * (1 - (1 : ℝ) / w) ^ 2 * ((1 : ℝ) / w) ^ 3 := by
    rw [← values_scaled hw]
    field_simp
  rw [← states_scaled hw, ← e, div_div_div_cancel_right₀ (pow_ne_zero _ hw0)]

end Doc

section Regrown

variable (w) [NeZero w]

/-- The hub's block over the time count tends to `(2 w - 1) / w`. -/
theorem tendsto_blk :
    Tendsto (fun m : ℕ => (blk w (m + 1) : ℝ) / ((m : ℝ) + 1)) atTop
      (𝓝 ((2 * (w : ℝ) - 1) / w)) := by
  have hw := NeZero.pos w
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have hw0 : (w : ℝ) ≠ 0 := hw'.ne'
  have hc : ((2 * w - 1 : ℕ) : ℝ) = 2 * (w : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hx : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hup : Tendsto (fun m : ℕ =>
      (2 * (w : ℝ) - 1) / w + ((w : ℝ) - 1) / w * (1 / ((m : ℝ) + 1))) atTop
      (𝓝 ((2 * (w : ℝ) - 1) / w)) := by
    have := (tendsto_const_nhds (x := (2 * (w : ℝ) - 1) / w)).add
      ((tendsto_const_nhds (x := ((w : ℝ) - 1) / w)).mul hx)
    rwa [mul_zero, add_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun m => ?_)
    (fun m => ?_)
  · have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h : (((2 * w - 1) * (m + 1) : ℕ) : ℝ) ≤ ((w * blk w (m + 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (mul_blk_ge w (m + 1))
    push_cast [hc] at h
    rw [div_le_div_iff₀ hw' hm]
    linarith [mul_comm (w : ℝ) (blk w (m + 1) : ℝ)]
  · have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm0 : (m : ℝ) + 1 ≠ 0 := hm.ne'
    have h2 : w * blk w (m + 1) + 1 ≤ (2 * w - 1) * (m + 1) + w := by
      have := mul_blk_le w (m + 1)
      omega
    have h : ((w * blk w (m + 1) + 1 : ℕ) : ℝ) ≤ (((2 * w - 1) * (m + 1) + w : ℕ) : ℝ) :=
      Nat.cast_le.mpr h2
    push_cast [hc] at h
    rw [div_le_iff₀ hm]
    have e : ((2 * (w : ℝ) - 1) / w + ((w : ℝ) - 1) / w * (1 / ((m : ℝ) + 1))) * ((m : ℝ) + 1) =
        ((2 * (w : ℝ) - 1) * ((m : ℝ) + 1) + w - 1) / w := by
      field_simp
      ring
    rw [e, le_div_iff₀ hw']
    linarith [mul_comm (w : ℝ) (blk w (m + 1) : ℝ)]

/-- Regrown with `k = 2 m` and `s = m`, `N / m^2` tends to `4 + 2 (2 w - 1) / w`. -/
theorem tendsto_card_regrown :
    Tendsto (fun m : ℕ => ((graph w (2 * (m + 1)) (m + 1)).E.card : ℝ) / ((m : ℝ) + 1) ^ 2)
      atTop (𝓝 (4 + 2 * ((2 * (w : ℝ) - 1) / w))) := by
  have hw := NeZero.pos w
  have hx : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h := (((tendsto_const_nhds (x := (4 : ℝ))).add
    ((tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_blk w))).add
    ((tendsto_const_nhds (x := (w : ℝ) ^ 3 + (w : ℝ) ^ 2 + 6 * w + 1)).mul hx)).add
    ((tendsto_const_nhds (x := (w : ℝ) - (w : ℝ) ^ 2)).mul (hx.pow 2))
  have hval : (4 + 2 * ((2 * (w : ℝ) - 1) / w) + ((w : ℝ) ^ 3 + (w : ℝ) ^ 2 + 6 * w + 1) * 0 +
      ((w : ℝ) - (w : ℝ) ^ 2) * 0 ^ 2) = 4 + 2 * ((2 * (w : ℝ) - 1) / w) := by ring
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (2 * w)] with m hm
  have hs : 2 * (w - 1) ≤ m + 1 := by omega
  have hN := card_N (k := 2 * (m + 1)) hs
  unfold r at hN
  have hR : ((graph w (2 * (m + 1)) (m + 1)).E.card : ℝ) = 4 * ((m : ℝ) + 1) ^ 2 +
      2 * ((m : ℝ) + 1) * (blk w (m + 1) : ℝ) +
      ((m : ℝ) + 1) * ((w : ℝ) ^ 3 + (w : ℝ) ^ 2 + 6 * w + 1) + ((w : ℝ) - (w : ℝ) ^ 2) := by
    have h' := congrArg (Nat.cast (R := ℝ)) hN
    push_cast at h'
    linear_combination h'
  have hm0 : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [hR]
  field_simp

/-- Regrown with `k = 2 m` and `n = w m`, the meeting states summed over `w N` tend to
`w^3 / (4 w - 1)`. -/
theorem tendsto_states_regrown :
    Tendsto (fun m : ℕ => ((2 * (m + 1) * (w * (w * (w * (m + 1)) - w + 1)) : ℕ) : ℝ) /
      ((w : ℝ) * ((graph w (2 * (m + 1)) (m + 1)).E.card : ℝ))) atTop
      (𝓝 ((w : ℝ) ^ 3 / (4 * w - 1))) := by
  have hw := NeZero.pos w
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hw0 : (w : ℝ) ≠ 0 := by linarith
  have hx : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hnum : Tendsto (fun m : ℕ =>
      2 * (w : ℝ) * ((w : ℝ) ^ 2 - ((w : ℝ) - 1) * (1 / ((m : ℝ) + 1)))) atTop
      (𝓝 (2 * (w : ℝ) ^ 3)) := by
    have := (tendsto_const_nhds (x := 2 * (w : ℝ))).mul
      ((tendsto_const_nhds (x := (w : ℝ) ^ 2)).sub
        ((tendsto_const_nhds (x := (w : ℝ) - 1)).mul hx))
    have hv : 2 * (w : ℝ) * ((w : ℝ) ^ 2 - ((w : ℝ) - 1) * 0) = 2 * (w : ℝ) ^ 3 := by ring
    rwa [hv] at this
  have hden : Tendsto (fun m : ℕ => (w : ℝ) *
      (((graph w (2 * (m + 1)) (m + 1)).E.card : ℝ) / ((m : ℝ) + 1) ^ 2)) atTop
      (𝓝 (8 * (w : ℝ) - 2)) := by
    have := (tendsto_card_regrown w).const_mul (w : ℝ)
    have hv : (w : ℝ) * (4 + 2 * ((2 * (w : ℝ) - 1) / w)) = 8 * (w : ℝ) - 2 := by
      field_simp
      ring
    rwa [hv] at this
  have h : Tendsto (fun m : ℕ =>
      2 * (w : ℝ) * ((w : ℝ) ^ 2 - ((w : ℝ) - 1) * (1 / ((m : ℝ) + 1))) /
      ((w : ℝ) * (((graph w (2 * (m + 1)) (m + 1)).E.card : ℝ) / ((m : ℝ) + 1) ^ 2))) atTop
      (𝓝 ((w : ℝ) ^ 3 / (4 * w - 1))) := by
    have := hnum.div hden (by linarith)
    have hv : 2 * (w : ℝ) ^ 3 / (8 * (w : ℝ) - 2) = (w : ℝ) ^ 3 / (4 * w - 1) := by
      rw [div_eq_div_iff (by linarith) (by linarith)]
      ring
    rw [hv] at this
    exact this
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with m _
  have hm0 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hle : w ≤ w * (w * (m + 1)) := Nat.le_mul_of_pos_right w (Nat.mul_pos hw (Nat.succ_pos m))
  have hsub : ((w * (w * (m + 1)) - w : ℕ) : ℝ) = (w : ℝ) * ((w : ℝ) * ((m : ℝ) + 1)) - w := by
    rw [Nat.cast_sub hle]
    push_cast
    ring
  have e1 : ((2 * (m + 1) * (w * (w * (w * (m + 1)) - w + 1)) : ℕ) : ℝ) / ((m : ℝ) + 1) ^ 2 =
      2 * (w : ℝ) * ((w : ℝ) ^ 2 - ((w : ℝ) - 1) * (1 / ((m : ℝ) + 1))) := by
    push_cast [hsub]
    field_simp
    ring
  rw [← e1, ← mul_div_assoc, div_div_div_cancel_right₀ (pow_ne_zero 2 hm0)]

/-- Regrown with `k = 2 m` and `n = w m`, the meeting values summed over `w^2 N` tend to
`w / (4 w - 1)`. -/
theorem tendsto_values_regrown :
    Tendsto (fun m : ℕ => ((2 * (m + 1) * (w * (w * (m + 1)) + 2 * (w - 1) ^ 2) : ℕ) : ℝ) /
      ((w : ℝ) ^ 2 * ((graph w (2 * (m + 1)) (m + 1)).E.card : ℝ))) atTop
      (𝓝 ((w : ℝ) / (4 * w - 1))) := by
  have hw := NeZero.pos w
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hw0 : (w : ℝ) ≠ 0 := by linarith
  have hx : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hnum : Tendsto (fun m : ℕ =>
      2 * ((w : ℝ) ^ 2 + 2 * ((w : ℝ) - 1) ^ 2 * (1 / ((m : ℝ) + 1)))) atTop
      (𝓝 (2 * (w : ℝ) ^ 2)) := by
    have := (tendsto_const_nhds (x := (2 : ℝ))).mul
      ((tendsto_const_nhds (x := (w : ℝ) ^ 2)).add
        ((tendsto_const_nhds (x := 2 * ((w : ℝ) - 1) ^ 2)).mul hx))
    have hv : 2 * ((w : ℝ) ^ 2 + 2 * ((w : ℝ) - 1) ^ 2 * 0) = 2 * (w : ℝ) ^ 2 := by ring
    rwa [hv] at this
  have hden : Tendsto (fun m : ℕ => (w : ℝ) ^ 2 *
      (((graph w (2 * (m + 1)) (m + 1)).E.card : ℝ) / ((m : ℝ) + 1) ^ 2)) atTop
      (𝓝 ((w : ℝ) * (8 * (w : ℝ) - 2))) := by
    have := (tendsto_card_regrown w).const_mul ((w : ℝ) ^ 2)
    have hv : (w : ℝ) ^ 2 * (4 + 2 * ((2 * (w : ℝ) - 1) / w)) = (w : ℝ) * (8 * (w : ℝ) - 2) := by
      field_simp
      ring
    rwa [hv] at this
  have h : Tendsto (fun m : ℕ =>
      2 * ((w : ℝ) ^ 2 + 2 * ((w : ℝ) - 1) ^ 2 * (1 / ((m : ℝ) + 1))) /
      ((w : ℝ) ^ 2 * (((graph w (2 * (m + 1)) (m + 1)).E.card : ℝ) / ((m : ℝ) + 1) ^ 2))) atTop
      (𝓝 ((w : ℝ) / (4 * w - 1))) := by
    have hpos : (0 : ℝ) < (w : ℝ) * (8 * (w : ℝ) - 2) := by nlinarith
    have := hnum.div hden hpos.ne'
    have hv : 2 * (w : ℝ) ^ 2 / ((w : ℝ) * (8 * (w : ℝ) - 2)) = (w : ℝ) / (4 * w - 1) := by
      rw [div_eq_div_iff hpos.ne' (by linarith)]
      ring
    rw [hv] at this
    exact this
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with m _
  have hm0 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hsub : ((w - 1 : ℕ) : ℝ) = (w : ℝ) - 1 := by rw [Nat.cast_sub hw, Nat.cast_one]
  have e1 : ((2 * (m + 1) * (w * (w * (m + 1)) + 2 * (w - 1) ^ 2) : ℕ) : ℝ) /
      ((m : ℝ) + 1) ^ 2 = 2 * ((w : ℝ) ^ 2 + 2 * ((w : ℝ) - 1) ^ 2 * (1 / ((m : ℝ) + 1))) := by
    push_cast [hsub]
    field_simp
  rw [← e1, ← mul_div_assoc, div_div_div_cancel_right₀ (pow_ne_zero 2 hm0)]

end Regrown

end EnteredWalker

end BaseMonoidLattice
