/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.MergedWalker

/-!
# R14: the meeting values summed over the high wedges are not `O(w^2 N)`

`docs/MULTI_BASE_LATTICE.md`, refutation R14, on `conveyor_walker_instance(w, k, r)` of
`tools/multi_base/multi_base_hexagon_probe.py` with its chain cover stated directly. Walker
`i < k` has an in-run of `P = r + k + w` and steps to each `y1 = b < w`; every `y1` feeds every
`y2 = m < w`; `y2 = m` holds, in chain `i`, the block `i w + m` of `r` meeting values. The
`T = w (w + 1) / 2` blocks `p w + j` with `p + j < w` go to the backward hub `j` in chain `p`, so
hub `j` takes `w - j` runs of `r` from different chains (the checker reaches the same counts with
the triangular block order that steers its greedy cover); each hub reaches the first value of every
walker's in-run. Every walker wedge has local degree `P + 1` and every other wedge at most `P`, so
the walker wedges come first in any order non-increasing in local degree, and each meets all
`T r` hub-bound meeting values: `k w T r = k w^2 (w + 1) r / 2` summed, against
`N = k (r + k + w) + (w^2 + T) r + 2 w k + w^2`. With `r = k` that is more than `C w^2 N` once
`w ≥ 8 C + 8` and `k ≥ 2 w^2 + 3 w`.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ConveyorWalker

open SixDomains

/-- A walker's in-run, `r + k + w`. -/
def P (w k r : ℕ) : ℕ := r + k + w

/-- The blocks that reach the backward hubs: `(p, j)` for block `p w + j` and hub `j`. -/
def S (w : ℕ) : Finset (ℕ × ℕ) := (range w ×ˢ range w).filter (fun x => x.1 + x.2 < w)

/-- Relation `i` of the conveyor walker family. -/
def rel (w k r : ℕ) : ℕ → Finset (ℕ × ℕ)
  | 0 => range k ×ˢ range w
  | 1 => range w ×ˢ range w
  | 2 => ((range w ×ˢ range w) ×ˢ range r).image
      (fun x => (x.1.1, (x.1.2 * w + x.1.1) * r + x.2))
  | 3 => (S w ×ˢ range r).image (fun x => ((x.1.1 * w + x.1.2) * r + x.2, x.1.2))
  | 4 => (range w ×ˢ range k).image (fun x => (x.1, x.2 * P w k r))
  | 5 => (range k ×ˢ range (P w k r)).image (fun x => (x.1 * P w k r + x.2, x.1))
  | _ => ∅

lemma mem_rel0 {w k r : ℕ} {t : ℕ × ℕ} : t ∈ rel w k r 0 ↔ t.1 < k ∧ t.2 < w := by
  simp only [rel, Finset.mem_product, Finset.mem_range]

lemma mem_rel1 {w k r : ℕ} {t : ℕ × ℕ} : t ∈ rel w k r 1 ↔ t.1 < w ∧ t.2 < w := by
  simp only [rel, Finset.mem_product, Finset.mem_range]

lemma mem_rel2 {w k r : ℕ} {t : ℕ × ℕ} : t ∈ rel w k r 2 ↔
    ∃ a b c, ((a < w ∧ b < w) ∧ c < r) ∧ (a, (b * w + a) * r + c) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel3 {w k r : ℕ} {t : ℕ × ℕ} : t ∈ rel w k r 3 ↔
    ∃ a b c, (((a < w ∧ b < w) ∧ a + b < w) ∧ c < r) ∧ ((a * w + b) * r + c, b) = t := by
  simp only [rel, S, Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_range,
    Prod.exists]

lemma mem_rel4 {w k r : ℕ} {t : ℕ × ℕ} : t ∈ rel w k r 4 ↔
    ∃ a b, (a < w ∧ b < k) ∧ (a, b * P w k r) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel5 {w k r : ℕ} {t : ℕ × ℕ} : t ∈ rel w k r 5 ↔
    ∃ a b, (a < k ∧ b < P w k r) ∧ (a * P w k r + b, a) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

/-- `T`: twice the blocks that reach the hubs is `w (w + 1)`. -/
theorem card_S (w : ℕ) : 2 * (S w).card = w * (w + 1) := by
  have h1 : (S w).card = ∑ p ∈ range w, (w - p) := by
    unfold S
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    rw [Finset.mem_range] at hp
    rw [← Finset.card_filter, show (range w).filter (fun j => p + j < w) = range (w - p) by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range]
      omega, Finset.card_range]
  have h2 : ∑ p ∈ range w, (w - p) = ∑ p ∈ range w, (p + 1) := by
    rw [← Finset.sum_range_reflect (fun p => p + 1) w]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    rw [Finset.mem_range] at hp
    omega
  have h3 : ∑ p ∈ range w, (p + 1) = ∑ p ∈ range w, p + w := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have h4 := Finset.sum_range_id_mul_two w
  rw [h1, h2, h3]
  rcases w with _ | w
  · simp
  · simp only [Nat.add_sub_cancel] at h4
    nlinarith

lemma card_S_le (w : ℕ) : (S w).card ≤ w * w := by
  calc (S w).card ≤ (range w ×ˢ range w).card := Finset.card_filter_le _ _
    _ = w * w := by rw [Finset.card_product, Finset.card_range]

variable (w k r : ℕ) [NeZero w] [NeZero k] [NeZero r]

/-- The chains: relations 0 and 1 by the column `b`, relations 2 and 3 by the block's chain `p`
(`block / w`), relation 4 by the hub, the others one chain. -/
def ch : ℕ → ℕ × ℕ → Fin w
  | 0, t => ClosedWalker.fin w t.2
  | 1, t => ClosedWalker.fin w t.1
  | 2, t => ClosedWalker.fin w (t.2 / r / w)
  | 3, t => ClosedWalker.fin w (t.1 / r / w)
  | 4, t => ClosedWalker.fin w t.1
  | _, _ => ClosedWalker.fin w 0

variable {w k r}

omit [NeZero w] [NeZero k] [NeZero r] in
lemma P_pos (hk : 0 < k) : 0 < P w k r := by
  unfold P
  omega

omit [NeZero k] [NeZero r] in
lemma ch_rel2 {a b c : ℕ} (ha : a < w) (hc : c < r) :
    ch w r 2 (a, (b * w + a) * r + c) = ClosedWalker.fin w b := by
  simp only [ch]
  rw [radix_div hc, radix_div ha]

omit [NeZero k] [NeZero r] in
lemma ch_rel3 {a b c : ℕ} (hb : b < w) (hc : c < r) :
    ch w r 3 ((a * w + b) * r + c, b) = ClosedWalker.fin w a := by
  simp only [ch]
  rw [radix_div hc, radix_div hb]

lemma ch_chain (w k r : ℕ) [NeZero w] [NeZero k] [NeZero r] :
    ∀ i < 6, ∀ t ∈ rel w k r i, ∀ t' ∈ rel w k r i, ch w r i t = ch w r i t' →
      Comparable t t' := by
  intro i hi t ht t' ht' h
  unfold Comparable
  interval_cases i
  · obtain ⟨-, hb⟩ := mem_rel0.mp ht
    obtain ⟨-, hb'⟩ := mem_rel0.mp ht'
    have hbb := ClosedWalker.fin_inj hb hb' h
    rcases le_total t.1 t'.1 with h1 | h1
    · exact Or.inl ⟨h1, hbb.le⟩
    · exact Or.inr ⟨h1, hbb.ge⟩
  · obtain ⟨hb, -⟩ := mem_rel1.mp ht
    obtain ⟨hb', -⟩ := mem_rel1.mp ht'
    have hbb := ClosedWalker.fin_inj hb hb' h
    rcases le_total t.2 t'.2 with h1 | h1
    · exact Or.inl ⟨hbb.le, h1⟩
    · exact Or.inr ⟨hbb.ge, h1⟩
  · obtain ⟨m, c, u, ⟨⟨hm, hc⟩, hu⟩, rfl⟩ := mem_rel2.mp ht
    obtain ⟨m', c', u', ⟨⟨hm', hc'⟩, hu'⟩, rfl⟩ := mem_rel2.mp ht'
    rw [ch_rel2 hm hu, ch_rel2 hm' hu'] at h
    have hcc := ClosedWalker.fin_inj hc hc' h
    subst hcc
    dsimp only
    rcases lt_trichotomy m m' with h1 | rfl | h1
    · have e1 : c * w + m < c * w + m' := by omega
      exact Or.inl ⟨h1.le, (radix_lt (b' := u') hu e1).le⟩
    · rcases le_total u u' with h2 | h2
      · exact Or.inl ⟨le_refl _, by omega⟩
      · exact Or.inr ⟨le_refl _, by omega⟩
    · have e1 : c * w + m' < c * w + m := by omega
      exact Or.inr ⟨h1.le, (radix_lt (b' := u) hu' e1).le⟩
  · obtain ⟨p, j, u, ⟨⟨⟨hp, hj⟩, -⟩, hu⟩, rfl⟩ := mem_rel3.mp ht
    obtain ⟨p', j', u', ⟨⟨⟨hp', hj'⟩, -⟩, hu'⟩, rfl⟩ := mem_rel3.mp ht'
    rw [ch_rel3 hj hu, ch_rel3 hj' hu'] at h
    have hpp := ClosedWalker.fin_inj hp hp' h
    subst hpp
    dsimp only
    rcases lt_trichotomy j j' with h1 | rfl | h1
    · have e1 : p * w + j < p * w + j' := by omega
      exact Or.inl ⟨(radix_lt (b' := u') hu e1).le, h1.le⟩
    · rcases le_total u u' with h2 | h2
      · exact Or.inl ⟨by omega, le_refl _⟩
      · exact Or.inr ⟨by omega, le_refl _⟩
    · have e1 : p * w + j' < p * w + j := by omega
      exact Or.inr ⟨(radix_lt (b' := u) hu' e1).le, h1.le⟩
  · obtain ⟨c, i, ⟨hc, -⟩, rfl⟩ := mem_rel4.mp ht
    obtain ⟨c', i', ⟨hc', -⟩, rfl⟩ := mem_rel4.mp ht'
    have hcc := ClosedWalker.fin_inj hc hc' h
    subst hcc
    dsimp only
    rcases le_total i i' with h1 | h1
    · exact Or.inl ⟨le_refl _, Nat.mul_le_mul_right _ h1⟩
    · exact Or.inr ⟨le_refl _, Nat.mul_le_mul_right _ h1⟩
  · obtain ⟨i, u, ⟨-, hu⟩, rfl⟩ := mem_rel5.mp ht
    obtain ⟨i', u', ⟨-, hu'⟩, rfl⟩ := mem_rel5.mp ht'
    dsimp only
    rcases lt_trichotomy i i' with h1 | rfl | h1
    · exact Or.inl ⟨(radix_lt (b' := u') hu h1).le, h1.le⟩
    · omega
    · exact Or.inr ⟨(radix_lt (b' := u) hu' h1).le, h1.le⟩

/-- The conveyor walker family as a chain graph with `w` chains. -/
abbrev graph (w k r : ℕ) [NeZero w] [NeZero k] [NeZero r] : ChainGraph ℕ ℕ w :=
  SixDomains.graph (ch w r) (ch_chain w k r)


/-- `N = k (r + k + w) + (w^2 + T) r + 2 w k + w^2`. -/
theorem card_N : (graph w k r).E.card =
    k * P w k r + (w * w + (S w).card) * r + 2 * w * k + w * w := by
  change (E (rel w k r)).card = _
  rw [card_E]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  have hw := NeZero.pos w
  have hk := NeZero.pos k
  have hr := NeZero.pos r
  have hP := P_pos (w := w) (r := r) hk
  have c0 : (rel w k r 0).card = k * w := by
    simp only [rel]
    rw [Finset.card_product, Finset.card_range, Finset.card_range]
  have c1 : (rel w k r 1).card = w * w := by
    simp only [rel]
    rw [Finset.card_product, Finset.card_range]
  have c2 : (rel w k r 2).card = w * w * r := by
    simp only [rel]
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_product,
      Finset.card_range, Finset.card_range]
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := radix_inj (a := x.1.2 * w + x.1.1) (a' := y.1.2 * w + y.1.1)
      hx.2 hy.2 hxy.2
    have h3 := hxy.1
    have h4 : x.1.2 = y.1.2 := Nat.eq_of_mul_eq_mul_right hw (by omega)
    exact Prod.ext (Prod.ext h3 h4) h2
  have c3 : (rel w k r 3).card = (S w).card * r := by
    simp only [rel]
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range]
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio,
      Finset.mem_coe, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx hy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := radix_inj (a := x.1.1 * w + x.1.2) (a' := y.1.1 * w + y.1.2)
      hx.2 hy.2 hxy.1
    have h3 := hxy.2
    have h4 : x.1.1 = y.1.1 := Nat.eq_of_mul_eq_mul_right hw (by omega)
    exact Prod.ext (Prod.ext h4 h3) h2
  have c4 : (rel w k r 4).card = w * k := by
    simp only [rel]
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    exact Prod.ext hxy.1 (Nat.eq_of_mul_eq_mul_right hP hxy.2)
  have c5 : (rel w k r 5).card = k * P w k r := by
    simp only [rel]
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    have h1 := hxy.2
    rw [h1] at hxy
    exact Prod.ext h1 (by omega)
  rw [c0, c1, c2, c3, c4, c5]
  ring

lemma t0 {i b : ℕ} (hi : i < k) (hb : b < w) : (6 * i, 6 * b + 1) ∈ (graph w k r).E := by
  change _ ∈ E (rel w k r)
  simpa using mem_E_of (R := rel w k r) (i := 0) (a := i) (b := b) (by norm_num)
    (mem_rel0.mpr ⟨hi, hb⟩)

lemma t1 {b m : ℕ} (hb : b < w) (hm : m < w) : (6 * b + 1, 6 * m + 2) ∈ (graph w k r).E := by
  change _ ∈ E (rel w k r)
  simpa using mem_E_of (R := rel w k r) (i := 1) (a := b) (b := m) (by norm_num)
    (mem_rel1.mpr ⟨hb, hm⟩)

lemma t2 {m c u : ℕ} (hm : m < w) (hc : c < w) (hu : u < r) :
    (6 * m + 2, 6 * ((c * w + m) * r + u) + 3) ∈ (graph w k r).E := by
  change _ ∈ E (rel w k r)
  simpa using mem_E_of (R := rel w k r) (i := 2) (a := m) (b := (c * w + m) * r + u)
    (by norm_num) (mem_rel2.mpr ⟨m, c, u, ⟨⟨hm, hc⟩, hu⟩, rfl⟩)

lemma t3 {p j u : ℕ} (hp : p < w) (hj : j < w) (hpj : p + j < w) (hu : u < r) :
    (6 * ((p * w + j) * r + u) + 3, 6 * j + 4) ∈ (graph w k r).E := by
  change _ ∈ E (rel w k r)
  simpa using mem_E_of (R := rel w k r) (i := 3) (a := (p * w + j) * r + u) (b := j)
    (by norm_num) (mem_rel3.mpr ⟨p, j, u, ⟨⟨⟨hp, hj⟩, hpj⟩, hu⟩, rfl⟩)

lemma t4 {j i : ℕ} (hj : j < w) (hi : i < k) :
    (6 * j + 4, 6 * (i * P w k r) + 5) ∈ (graph w k r).E := by
  change _ ∈ E (rel w k r)
  simpa using mem_E_of (R := rel w k r) (i := 4) (a := j) (b := i * P w k r) (by norm_num)
    (mem_rel4.mpr ⟨j, i, ⟨hj, hi⟩, rfl⟩)

lemma t5 {i u : ℕ} (hi : i < k) (hu : u < P w k r) :
    (6 * (i * P w k r + u) + 5, 6 * i) ∈ (graph w k r).E := by
  change _ ∈ E (rel w k r)
  simpa using mem_E_of (R := rel w k r) (i := 5) (a := i * P w k r + u) (b := i) (by norm_num)
    (mem_rel5.mpr ⟨i, u, ⟨hi, hu⟩, rfl⟩)

lemma k0 (i b : ℕ) : (graph w k r).chainOf (6 * i, 6 * b + 1) = ClosedWalker.fin w b := by
  rw [chainOf_eq]
  have h1 : 6 * i % 6 = 0 := by omega
  have h3 : (6 * b + 1) / 6 = b := by omega
  simp only [h1, h3]
  rfl

lemma k1 (b m : ℕ) : (graph w k r).chainOf (6 * b + 1, 6 * m + 2) = ClosedWalker.fin w b := by
  rw [chainOf_eq]
  have h1 : (6 * b + 1) % 6 = 1 := by omega
  have h2 : (6 * b + 1) / 6 = b := by omega
  simp only [h1, h2]
  rfl

lemma k2 {m c u : ℕ} (hm : m < w) (hu : u < r) :
    (graph w k r).chainOf (6 * m + 2, 6 * ((c * w + m) * r + u) + 3) = ClosedWalker.fin w c := by
  rw [chainOf_eq]
  have h1 : (6 * m + 2) % 6 = 2 := by omega
  have h2 : (6 * m + 2) / 6 = m := by omega
  have h3 : (6 * ((c * w + m) * r + u) + 3) / 6 = (c * w + m) * r + u := by omega
  simp only [h1, h2, h3]
  exact ch_rel2 hm hu

lemma k3 {p j u : ℕ} (hj : j < w) (hu : u < r) :
    (graph w k r).chainOf (6 * ((p * w + j) * r + u) + 3, 6 * j + 4) = ClosedWalker.fin w p := by
  rw [chainOf_eq]
  have h1 : (6 * ((p * w + j) * r + u) + 3) % 6 = 3 := by omega
  have h2 : (6 * ((p * w + j) * r + u) + 3) / 6 = (p * w + j) * r + u := by omega
  have h3 : (6 * j + 4) / 6 = j := by omega
  simp only [h1, h2, h3]
  exact ch_rel3 hj hu

lemma k4 (j y : ℕ) : (graph w k r).chainOf (6 * j + 4, 6 * y + 5) = ClosedWalker.fin w j := by
  rw [chainOf_eq]
  have h1 : (6 * j + 4) % 6 = 4 := by omega
  have h2 : (6 * j + 4) / 6 = j := by omega
  simp only [h1, h2]
  rfl

lemma k5 (y i : ℕ) : (graph w k r).chainOf (6 * y + 5, 6 * i) = ClosedWalker.fin w 0 := by
  rw [chainOf_eq]
  have h1 : (6 * y + 5) % 6 = 5 := by omega
  simp only [h1]
  rfl

/-- The walker wedge of walker `i` and out-chain `b`. -/
abbrev walkerWedge (i b : ℕ) : ℕ × Fin w × Fin w :=
  (6 * i, ClosedWalker.fin w 0, ClosedWalker.fin w b)

section Walks

variable {D : Finset (ℕ × Fin w × Fin w)} (hD : ∀ p ∈ D, p.1 % 6 = 0) {i b : ℕ}
  (hi : i < k) (hb : b < w)

include hD hi hb in
/-- Each walker wedge meets every hub-bound meeting value. -/
lemma walk_meet {p j u : ℕ} (hp : p < w) (hj : j < w) (hpj : p + j < w) (hu : u < r) :
    6 * ((p * w + j) * r + u) + 3 ∈ (graph w k r).meetVals D (walkerWedge i b) := by
  have f1 : (6 * b + 1, ClosedWalker.fin w b) ∈ (graph w k r).wf1 (walkerWedge i b) := by
    unfold ChainGraph.wf1
    exact Finset.mem_image.mpr ⟨6 * b + 1, (graph w k r).mem_outRun.mpr ⟨t0 hi hb, k0 i b⟩,
      rfl⟩
  have f2 : (6 * j + 2, ClosedWalker.fin w b) ∈ (graph w k r).wf2 D (walkerWedge i b) := by
    unfold ChainGraph.wf2
    rw [ChainGraph.mem_fstep]
    exact ⟨_, f1, t1 hb hj, k1 b j, ClosedWalker.notDone hD (by omega) _ _⟩
  have f3 : (6 * ((p * w + j) * r + u) + 3, ClosedWalker.fin w p) ∈
      (graph w k r).wf3 D (walkerWedge i b) := by
    unfold ChainGraph.wf3
    rw [ChainGraph.mem_fstep]
    exact ⟨_, f2, t2 hj hp hu, k2 hj hu, ClosedWalker.notDone hD (by omega) _ _⟩
  have b1 : (6 * (i * P w k r + 0) + 5, ClosedWalker.fin w 0) ∈
      (graph w k r).wb1 (walkerWedge i b) := by
    unfold ChainGraph.wb1
    exact Finset.mem_image.mpr ⟨_, (graph w k r).mem_inRun.mpr
      ⟨t5 hi (P_pos (NeZero.pos k)), k5 _ _⟩, rfl⟩
  have b2 : (6 * j + 4, ClosedWalker.fin w j) ∈ (graph w k r).wb2 D (walkerWedge i b) := by
    unfold ChainGraph.wb2
    rw [ChainGraph.mem_bstep]
    exact ⟨_, b1, t4 hj hi, k4 _ _, ClosedWalker.notDone hD (by omega) _ _⟩
  have b3 : (6 * ((p * w + j) * r + u) + 3, ClosedWalker.fin w p) ∈
      (graph w k r).wb3 D (walkerWedge i b) := by
    unfold ChainGraph.wb3
    rw [ChainGraph.mem_bstep]
    exact ⟨_, b2, t3 hp hj hpj hu, k3 hj hu, ClosedWalker.notDone hD (by omega) _ _⟩
  exact Finset.mem_image.mpr ⟨_, ChainGraph.mem_products f3 b3
    (ClosedWalker.notDone hD (by omega) _ _), rfl⟩

include hD hi hb in
theorem meet_walker : (S w).card * r ≤ ((graph w k r).meetVals D (walkerWedge i b)).card := by
  have hsub : (S w ×ˢ range r).image (fun x => 6 * ((x.1.1 * w + x.1.2) * r + x.2) + 3) ⊆
      (graph w k r).meetVals D (walkerWedge i b) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    simp only [S, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hx
    exact walk_meet hD hi hb hx.1.1.1 hx.1.1.2 hx.1.2 hx.2
  have hinj : Set.InjOn (fun x : (ℕ × ℕ) × ℕ => 6 * ((x.1.1 * w + x.1.2) * r + x.2) + 3)
      (S w ×ˢ range r : Finset ((ℕ × ℕ) × ℕ)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio,
      Finset.mem_coe, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx hy
    have h : (x.1.1 * w + x.1.2) * r + x.2 = (y.1.1 * w + y.1.2) * r + y.2 := by
      have h' : 6 * ((x.1.1 * w + x.1.2) * r + x.2) + 3 =
          6 * ((y.1.1 * w + y.1.2) * r + y.2) + 3 := hxy
      omega
    obtain ⟨h1, h2⟩ := radix_inj (a := x.1.1 * w + x.1.2) (a' := y.1.1 * w + y.1.2) hx.2 hy.2 h
    obtain ⟨h3, h4⟩ := radix_inj (a := x.1.1) (a' := y.1.1) hx.1.1.2 hy.1.1.2 h1
    exact Prod.ext (Prod.ext h3 h4) h2
  have := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range] at this

end Walks

/-- The walker wedges: `k` walkers, one wedge per out-chain. -/
def walkers (w k r : ℕ) [NeZero w] [NeZero k] [NeZero r] : Finset (ℕ × Fin w × Fin w) :=
  (range k ×ˢ range w).image (fun x => walkerWedge x.1 x.2)

/-- When every wedge done before each walker wedge is at a walker, the walker wedges meet at
least `k w T r` meeting values. -/
theorem meet_sum (D : ℕ × Fin w × Fin w → Finset (ℕ × Fin w × Fin w))
    (hD : ∀ q ∈ walkers w k r, ∀ p ∈ D q, p.1 % 6 = 0) :
    k * w * ((S w).card * r) ≤ ∑ q ∈ walkers w k r, ((graph w k r).meetVals (D q) q).card := by
  have hinj : Set.InjOn (fun x : ℕ × ℕ => walkerWedge (w := w) x.1 x.2)
      (range k ×ˢ range w : Finset (ℕ × ℕ)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [walkerWedge, Prod.mk.injEq] at hxy
    obtain ⟨h1, -, h3⟩ := hxy
    exact Prod.ext (by omega) (ClosedWalker.fin_inj hx.2 hy.2 h3)
  have hcard : (range k ×ˢ range w).card = k * w := by
    rw [Finset.card_product, Finset.card_range, Finset.card_range]
  unfold walkers
  rw [Finset.sum_image hinj, ← hcard, ← smul_eq_mul]
  apply Finset.card_nsmul_le_sum
  intro x hx
  have hmem : walkerWedge x.1 x.2 ∈ walkers w k r := Finset.mem_image.mpr ⟨x, hx, rfl⟩
  simp only [Finset.mem_product, Finset.mem_range] at hx
  exact meet_walker (hD _ hmem) hx.1 hx.2

lemma inRun_walker {i : ℕ} (hi : i < k) :
    (graph w k r).inRun (6 * i) (ClosedWalker.fin w 0) =
      (range (P w k r)).image (fun u => 6 * (i * P w k r + u) + 5) := by
  ext y
  rw [(graph w k r).mem_inRun, Finset.mem_image]
  constructor
  · rintro ⟨hE, -⟩
    have hd := decode (R := rel w k r) hE
    have ha : y % 6 = 5 := by omega
    have h2 : 6 * i / 6 = i := by omega
    rw [ha, h2] at hd
    obtain ⟨x, u, ⟨-, hu⟩, h⟩ := mem_rel5.mp hd.1
    have h3 : x * P w k r + u = y / 6 := congrArg Prod.fst h
    have h4 : x = i := congrArg Prod.snd h
    rw [h4] at h3
    refine ⟨u, Finset.mem_range.mpr hu, ?_⟩
    omega
  · rintro ⟨u, hu, rfl⟩
    exact ⟨t5 hi (Finset.mem_range.mp hu), k5 _ _⟩

lemma outRun_walker {i b : ℕ} (hi : i < k) (hb : b < w) :
    (graph w k r).outRun (6 * i) (ClosedWalker.fin w b) = {6 * b + 1} := by
  ext y
  rw [(graph w k r).mem_outRun, Finset.mem_singleton]
  constructor
  · rintro ⟨hE, hc⟩
    have hd := decode (R := rel w k r) hE
    have h1 : 6 * i % 6 = 0 := by omega
    have h2 : 6 * i / 6 = i := by omega
    rw [h1, h2] at hd
    obtain ⟨-, hy⟩ := mem_rel0.mp hd.1
    have hy2 : y / 6 < w := hy
    have hy' : y = 6 * (y / 6) + 1 := by omega
    rw [hy', k0] at hc
    have h3 : y / 6 = b := ClosedWalker.fin_inj hy2 hb hc
    omega
  · rintro rfl
    exact ⟨t0 hi hb, k0 i b⟩

/-- A walker wedge has local degree `P + 1`. -/
lemma localDeg_walker {i b : ℕ} (hi : i < k) (hb : b < w) :
    (graph w k r).localDeg (6 * i) (ClosedWalker.fin w 0) (ClosedWalker.fin w b) =
      P w k r + 1 := by
  have hinj : Function.Injective (fun u : ℕ => 6 * (i * P w k r + u) + 5) := by
    intro a a' h
    have h' : 6 * (i * P w k r + a) + 5 = 6 * (i * P w k r + a') + 5 := h
    omega
  unfold ChainGraph.localDeg
  rw [inRun_walker hi, outRun_walker hi hb, Finset.card_image_of_injective _ hinj,
    Finset.card_range, Finset.card_singleton]

omit [NeZero w] [NeZero k] [NeZero r] in
lemma in1 (y : ℕ) : ((rel w k r 0).filter (fun t => t.2 = y)).card ≤ k := by
  have hsub : (rel w k r 0).filter (fun t => t.2 = y) ⊆ (range k).image (fun i => (i, y)) := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
    obtain ⟨hi, -⟩ := mem_rel0.mp ht1
    exact Finset.mem_image.mpr ⟨t.1, Finset.mem_range.mpr hi, Prod.ext rfl ht2.symm⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range k).card := Finset.card_image_le
    _ = k := Finset.card_range _

omit [NeZero w] [NeZero k] [NeZero r] in
lemma out1 (y : ℕ) : ((rel w k r 1).filter (fun t => t.1 = y)).card ≤ w := by
  have hsub : (rel w k r 1).filter (fun t => t.1 = y) ⊆ (range w).image (fun m => (y, m)) := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
    obtain ⟨-, hm⟩ := mem_rel1.mp ht1
    exact Finset.mem_image.mpr ⟨t.2, Finset.mem_range.mpr hm, Prod.ext ht2.symm rfl⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range w).card := Finset.card_image_le
    _ = w := Finset.card_range _

omit [NeZero w] [NeZero k] [NeZero r] in
lemma in2 (y : ℕ) : ((rel w k r 1).filter (fun t => t.2 = y)).card ≤ w := by
  have hsub : (rel w k r 1).filter (fun t => t.2 = y) ⊆ (range w).image (fun b => (b, y)) := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
    obtain ⟨hb, -⟩ := mem_rel1.mp ht1
    exact Finset.mem_image.mpr ⟨t.1, Finset.mem_range.mpr hb, Prod.ext rfl ht2.symm⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range w).card := Finset.card_image_le
    _ = w := Finset.card_range _

lemma out2 {v : ℕ} (hv : v % 6 = 2) (c : Fin w) : ((graph w k r).outRun v c).card ≤ r := by
  have hsub : (graph w k r).outRun v c ⊆
      (range r).image (fun u => 6 * ((c.val * w + v / 6) * r + u) + 3) := by
    intro z hz
    obtain ⟨hE, hc⟩ := (graph w k r).mem_outRun.mp hz
    have hd := decode (R := rel w k r) hE
    rw [hv] at hd
    obtain ⟨m, c', u, ⟨⟨hm, hc'⟩, hu⟩, h⟩ := mem_rel2.mp hd.1
    have h1 : m = v / 6 := congrArg Prod.fst h
    have h2 : (c' * w + m) * r + u = z / 6 := congrArg Prod.snd h
    have hv' : v = 6 * m + 2 := by omega
    have hz' : z = 6 * ((c' * w + m) * r + u) + 3 := by omega
    rw [hv', hz', k2 hm hu] at hc
    have hcv : c.val = c' := by
      rw [← hc]
      simp only [ClosedWalker.fin]
      exact Nat.mod_eq_of_lt hc'
    refine Finset.mem_image.mpr ⟨u, Finset.mem_range.mpr hu, ?_⟩
    rw [hcv, ← h1, hz']
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range r).card := Finset.card_image_le
    _ = r := Finset.card_range _

omit [NeZero w] [NeZero k] [NeZero r] in
lemma in3 (y : ℕ) : ((rel w k r 2).filter (fun t => t.2 = y)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro t ht t' ht'
  obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht1', ht2'⟩ := Finset.mem_filter.mp ht'
  obtain ⟨m, c, u, ⟨⟨hm, -⟩, hu⟩, rfl⟩ := mem_rel2.mp ht1
  obtain ⟨m', c', u', ⟨⟨hm', -⟩, hu'⟩, rfl⟩ := mem_rel2.mp ht1'
  simp only at ht2 ht2'
  obtain ⟨h1, h2⟩ := radix_inj (a := c * w + m) (a' := c' * w + m') hu hu' (by omega)
  obtain ⟨h3, h4⟩ := radix_inj (a := c) (a' := c') hm hm' h1
  rw [h3, h4, h2]

omit [NeZero w] [NeZero k] [NeZero r] in
lemma out3 (y : ℕ) : ((rel w k r 3).filter (fun t => t.1 = y)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro t ht t' ht'
  obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht1', ht2'⟩ := Finset.mem_filter.mp ht'
  obtain ⟨p, j, u, ⟨⟨⟨-, hj⟩, -⟩, hu⟩, rfl⟩ := mem_rel3.mp ht1
  obtain ⟨p', j', u', ⟨⟨⟨-, hj'⟩, -⟩, hu'⟩, rfl⟩ := mem_rel3.mp ht1'
  simp only at ht2 ht2'
  obtain ⟨h1, h2⟩ := radix_inj (a := p * w + j) (a' := p' * w + j') hu hu' (by omega)
  obtain ⟨h3, h4⟩ := radix_inj (a := p) (a' := p') hj hj' h1
  rw [h3, h4, h2]

lemma in4 {v : ℕ} (hv : v % 6 = 4) (c : Fin w) : ((graph w k r).inRun v c).card ≤ r := by
  have hsub : (graph w k r).inRun v c ⊆
      (range r).image (fun u => 6 * ((c.val * w + v / 6) * r + u) + 3) := by
    intro z hz
    obtain ⟨hE, hc⟩ := (graph w k r).mem_inRun.mp hz
    have hd := decode (R := rel w k r) hE
    have hz3 : z % 6 = 3 := by omega
    rw [hz3] at hd
    obtain ⟨p, j, u, ⟨⟨⟨hp, hj⟩, -⟩, hu⟩, h⟩ := mem_rel3.mp hd.1
    have h1 : (p * w + j) * r + u = z / 6 := congrArg Prod.fst h
    have h2 : j = v / 6 := congrArg Prod.snd h
    have hv' : v = 6 * j + 4 := by omega
    have hz' : z = 6 * ((p * w + j) * r + u) + 3 := by omega
    rw [hv', hz', k3 hj hu] at hc
    have hcv : c.val = p := by
      rw [← hc]
      simp only [ClosedWalker.fin]
      exact Nat.mod_eq_of_lt hp
    refine Finset.mem_image.mpr ⟨u, Finset.mem_range.mpr hu, ?_⟩
    rw [hcv, ← h2, hz']
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range r).card := Finset.card_image_le
    _ = r := Finset.card_range _

omit [NeZero w] [NeZero k] [NeZero r] in
lemma out4 (y : ℕ) : ((rel w k r 4).filter (fun t => t.1 = y)).card ≤ k := by
  have hsub : (rel w k r 4).filter (fun t => t.1 = y) ⊆
      (range k).image (fun i => (y, i * P w k r)) := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
    obtain ⟨c, i, ⟨-, hi⟩, rfl⟩ := mem_rel4.mp ht1
    simp only at ht2
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, by rw [ht2]⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range k).card := Finset.card_image_le
    _ = k := Finset.card_range _

omit [NeZero w] [NeZero k] [NeZero r] in
lemma in5 (y : ℕ) : ((rel w k r 4).filter (fun t => t.2 = y)).card ≤ w := by
  have hsub : (rel w k r 4).filter (fun t => t.2 = y) ⊆ (range w).image (fun c => (c, y)) := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
    obtain ⟨c, i, ⟨hc, -⟩, rfl⟩ := mem_rel4.mp ht1
    simp only at ht2
    exact Finset.mem_image.mpr ⟨c, Finset.mem_range.mpr hc, by rw [ht2]⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range w).card := Finset.card_image_le
    _ = w := Finset.card_range _

omit [NeZero w] [NeZero k] [NeZero r] in
lemma out5 (y : ℕ) : ((rel w k r 5).filter (fun t => t.1 = y)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro t ht t' ht'
  obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht1', ht2'⟩ := Finset.mem_filter.mp ht'
  obtain ⟨i, u, ⟨-, hu⟩, rfl⟩ := mem_rel5.mp ht1
  obtain ⟨i', u', ⟨-, hu'⟩, rfl⟩ := mem_rel5.mp ht1'
  simp only at ht2 ht2'
  obtain ⟨h1, h2⟩ := radix_inj (a := i) (a' := i') hu hu' (by omega)
  rw [h1, h2]

/-- Every wedge outside the walkers' domain has local degree at most `P`. -/
theorem localDeg_le {v : ℕ} (hv : v % 6 ≠ 0) (a b : Fin w) :
    (graph w k r).localDeg v a b ≤ P w k r := by
  have hin : ((graph w k r).inRun v a).card ≤ (graph w k r).indeg v := by
    rw [← (graph w k r).sum_card_inRun v]
    exact Finset.single_le_sum (f := fun c => ((graph w k r).inRun v c).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  have hout : ((graph w k r).outRun v b).card ≤ (graph w k r).outdeg v := by
    rw [← (graph w k r).sum_card_outRun v]
    exact Finset.single_le_sum (f := fun c => ((graph w k r).outRun v c).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
  rw [indeg_eq] at hin
  rw [outdeg_eq] at hout
  have hP : P w k r = r + k + w := rfl
  have hk := NeZero.pos k
  have hr := NeZero.pos r
  unfold ChainGraph.localDeg
  have h6 : v % 6 = 1 ∨ v % 6 = 2 ∨ v % 6 = 3 ∨ v % 6 = 4 ∨ v % 6 = 5 := by omega
  rcases h6 with h | h | h | h | h <;> rw [h] at hin hout <;>
    simp only [Nat.reduceAdd, Nat.reduceMod] at hin hout
  · have h1 := in1 (w := w) (k := k) (r := r) (v / 6)
    have h2 := out1 (w := w) (k := k) (r := r) (v / 6)
    omega
  · have h1 := in2 (w := w) (k := k) (r := r) (v / 6)
    have h2 := out2 (k := k) (r := r) h b
    omega
  · have h1 := in3 (w := w) (k := k) (r := r) (v / 6)
    have h2 := out3 (w := w) (k := k) (r := r) (v / 6)
    omega
  · have h1 := in4 (k := k) (r := r) h a
    have h2 := out4 (w := w) (k := k) (r := r) (v / 6)
    omega
  · have h1 := in5 (w := w) (k := k) (r := r) (v / 6)
    have h2 := out5 (w := w) (k := k) (r := r) (v / 6)
    omega

/-- R14: in any order of a set `H` of wedges holding the walker wedges, non-increasing in local
degree, every wedge done before a walker wedge is a walker's, so the walker wedges meet at least
`k w T r` meeting values. -/
theorem meet_in_order (H : Finset (ℕ × Fin w × Fin w)) (pos : ℕ × Fin w × Fin w → ℕ)
    (hH : walkers w k r ⊆ H)
    (hmono : ∀ q ∈ H, ∀ q' ∈ H, pos q < pos q' →
      (graph w k r).localDeg q'.1 q'.2.1 q'.2.2 ≤ (graph w k r).localDeg q.1 q.2.1 q.2.2) :
    k * w * ((S w).card * r) ≤
      ∑ q ∈ walkers w k r, ((graph w k r).meetVals (H.filter (fun p => pos p < pos q)) q).card := by
  apply meet_sum
  intro q hq p hp
  obtain ⟨hpH, hpq⟩ := Finset.mem_filter.mp hp
  have h1 := hmono p hpH q (hH hq) hpq
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
  simp only [Finset.mem_product, Finset.mem_range] at hx
  have h1' : (graph w k r).localDeg (6 * x.1) (ClosedWalker.fin w 0) (ClosedWalker.fin w x.2) ≤
      (graph w k r).localDeg p.1 p.2.1 p.2.2 := h1
  rw [localDeg_walker hx.1 hx.2] at h1'
  by_contra hne
  have h3 := localDeg_le (k := k) (r := r) hne p.2.1 p.2.2
  omega

/-- The meeting values summed are not `O(w^2 N)`: with `r = k`, `w ≥ 8 C + 8` and
`k ≥ 2 w^2 + 3 w` they exceed `C w^2 N`. -/
theorem meet_not_quadratic (C : ℕ) (hw : 8 * C + 8 ≤ w) (hk : 2 * w ^ 2 + 3 * w ≤ k)
    (H : Finset (ℕ × Fin w × Fin w)) (pos : ℕ × Fin w × Fin w → ℕ) (hH : walkers w k k ⊆ H)
    (hmono : ∀ q ∈ H, ∀ q' ∈ H, pos q < pos q' →
      (graph w k k).localDeg q'.1 q'.2.1 q'.2.2 ≤ (graph w k k).localDeg q.1 q.2.1 q.2.2) :
    C * w ^ 2 * (graph w k k).E.card <
      ∑ q ∈ walkers w k k, ((graph w k k).meetVals (H.filter (fun p => pos p < pos q)) q).card := by
  have h1 := meet_in_order H pos hH hmono
  rw [card_N]
  have hT := card_S w
  have hTle := card_S_le w
  have hP : P w k k = k + k + w := rfl
  rw [hP]
  have hw0 : 0 < w := NeZero.pos w
  have hk0 : 0 < k := NeZero.pos k
  set T := (S w).card with hTdef
  have hN : k * (k + k + w) + (w * w + T) * k + 2 * w * k + w * w ≤ 4 * k ^ 2 := by
    nlinarith
  set N' := k * (k + k + w) + (w * w + T) * k + 2 * w * k + w * w with hN'
  have hpos : 0 < w ^ 2 * k ^ 2 := Nat.mul_pos (pow_pos hw0 2) (pow_pos hk0 2)
  have e1 : 2 * (k * w * (T * k)) = (w + 1) * (w ^ 2 * k ^ 2) := by
    have e : 2 * (k * w * (T * k)) = (2 * T) * (w * k ^ 2) := by ring
    rw [e, hT]
    ring
  have k1 : C * w ^ 2 * N' ≤ C * w ^ 2 * (4 * k ^ 2) := Nat.mul_le_mul_left _ hN
  have k3 : (8 * C + 8) * (w ^ 2 * k ^ 2) ≤ (w + 1) * (w ^ 2 * k ^ 2) :=
    Nat.mul_le_mul_right _ (by omega)
  have key : C * w ^ 2 * N' < k * w * (T * k) := by
    have q1 : (C * w ^ 2 * N' : ℚ) ≤ C * w ^ 2 * (4 * k ^ 2) := by exact_mod_cast k1
    have q2 : ((8 * C + 8) * (w ^ 2 * k ^ 2) : ℚ) ≤ (w + 1) * (w ^ 2 * k ^ 2) := by
      exact_mod_cast k3
    have q3 : (2 * (k * w * (T * k)) : ℚ) = (w + 1) * (w ^ 2 * k ^ 2) := by exact_mod_cast e1
    have q4 : (0 : ℚ) < w ^ 2 * k ^ 2 := by exact_mod_cast hpos
    have : (C * w ^ 2 * N' : ℚ) < k * w * (T * k) := by nlinarith
    exact_mod_cast this
  exact lt_of_lt_of_le key h1

end ConveyorWalker

end BaseMonoidLattice
