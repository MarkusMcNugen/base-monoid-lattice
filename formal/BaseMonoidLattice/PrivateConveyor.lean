/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.ConveyorWalker
public import BaseMonoidLattice.KeyedPhase

/-!
# R15: the backward-keyed wedge phase is not `O(w^2 N)`

`docs/MULTI_BASE_LATTICE.md`, refutation R15, on `conveyor_walker_instance(w, k, r, private=True)`
of `tools/multi_base/multi_base_hexagon_probe.py`, its chain cover stated directly and its hubs
taking their blocks as in `ConveyorWalker`. Walker `i < k` has an in-run of `P = k w + r + w + 1`
and its own first steps `y1 = b k + i`, one per chain `b`, each feeding every `y2 = m < w`. The
backward-keyed phase keys its nodes `G` by the forward head, so no two walker wedges share one, and
each walker wedge pays, per hub `j`, a node `G` over the `(w - j) r` hub-bound meeting values.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace PrivateConveyor

open SixDomains

/-- A walker's in-run, `k w + r + w + 1`. -/
def P (w k r : ℕ) : ℕ := k * w + r + w + 1

/-- Relation `i` of the conveyor family with private first steps. -/
def rel (w k r : ℕ) : ℕ → Finset (ℕ × ℕ)
  | 0 => (range k ×ˢ range w).image (fun x => (x.1, x.2 * k + x.1))
  | 1 => ((range w ×ˢ range k) ×ˢ range w).image (fun x => (x.1.1 * k + x.1.2, x.2))
  | 2 => ((range w ×ˢ range w) ×ˢ range r).image
      (fun x => (x.1.1, (x.1.2 * w + x.1.1) * r + x.2))
  | 3 => (ConveyorWalker.S w ×ˢ range r).image
      (fun x => ((x.1.1 * w + x.1.2) * r + x.2, x.1.2))
  | 4 => (range w ×ˢ range k).image (fun x => (x.1, x.2 * P w k r))
  | 5 => (range k ×ˢ range (P w k r)).image (fun x => (x.1 * P w k r + x.2, x.1))
  | _ => ∅

lemma mem_rel0 {w k r : ℕ} {t : ℕ × ℕ} : t ∈ rel w k r 0 ↔
    ∃ a b, (a < k ∧ b < w) ∧ (a, b * k + a) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel1 {w k r : ℕ} {t : ℕ × ℕ} : t ∈ rel w k r 1 ↔
    ∃ a b c, ((a < w ∧ b < k) ∧ c < w) ∧ (a * k + b, c) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel2 {w k r : ℕ} {t : ℕ × ℕ} : t ∈ rel w k r 2 ↔
    ∃ a b c, ((a < w ∧ b < w) ∧ c < r) ∧ (a, (b * w + a) * r + c) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel3 {w k r : ℕ} {t : ℕ × ℕ} : t ∈ rel w k r 3 ↔
    ∃ a b c, (((a < w ∧ b < w) ∧ a + b < w) ∧ c < r) ∧ ((a * w + b) * r + c, b) = t := by
  simp only [rel, ConveyorWalker.S, Finset.mem_image, Finset.mem_product, Finset.mem_filter,
    Finset.mem_range, Prod.exists]

lemma mem_rel4 {w k r : ℕ} {t : ℕ × ℕ} : t ∈ rel w k r 4 ↔
    ∃ a b, (a < w ∧ b < k) ∧ (a, b * P w k r) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel5 {w k r : ℕ} {t : ℕ × ℕ} : t ∈ rel w k r 5 ↔
    ∃ a b, (a < k ∧ b < P w k r) ∧ (a * P w k r + b, a) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

variable (w k r : ℕ) [NeZero w] [NeZero k] [NeZero r]

/-- The chains: relation 0 by the column `b`, relation 1 by the target `m`, relations 2 and 3
by the block's chain, relation 4 by the hub, the others one chain. -/
def ch : ℕ → ℕ × ℕ → Fin w
  | 0, t => ClosedWalker.fin w (t.2 / k)
  | 1, t => ClosedWalker.fin w t.2
  | 2, t => ClosedWalker.fin w (t.2 / r / w)
  | 3, t => ClosedWalker.fin w (t.1 / r / w)
  | 4, t => ClosedWalker.fin w t.1
  | _, _ => ClosedWalker.fin w 0

variable {w k r}

omit [NeZero w] [NeZero k] [NeZero r] in
lemma P_pos : 0 < P w k r := by
  unfold P
  omega

omit [NeZero k] [NeZero r] in
lemma ch_rel0 {a b : ℕ} (ha : a < k) : ch w k r 0 (a, b * k + a) = ClosedWalker.fin w b := by
  simp only [ch]
  rw [radix_div ha]

omit [NeZero k] [NeZero r] in
lemma ch_rel2 {a b c : ℕ} (ha : a < w) (hc : c < r) :
    ch w k r 2 (a, (b * w + a) * r + c) = ClosedWalker.fin w b := by
  simp only [ch]
  rw [radix_div hc, radix_div ha]

omit [NeZero k] [NeZero r] in
lemma ch_rel3 {a b c : ℕ} (hb : b < w) (hc : c < r) :
    ch w k r 3 ((a * w + b) * r + c, b) = ClosedWalker.fin w a := by
  simp only [ch]
  rw [radix_div hc, radix_div hb]

lemma ch_chain (w k r : ℕ) [NeZero w] [NeZero k] [NeZero r] :
    ∀ i < 6, ∀ t ∈ rel w k r i, ∀ t' ∈ rel w k r i, ch w k r i t = ch w k r i t' →
      Comparable t t' := by
  intro i hi t ht t' ht' h
  unfold Comparable
  interval_cases i
  · obtain ⟨a, b, ⟨ha, hb⟩, rfl⟩ := mem_rel0.mp ht
    obtain ⟨a', b', ⟨ha', hb'⟩, rfl⟩ := mem_rel0.mp ht'
    rw [ch_rel0 ha, ch_rel0 ha'] at h
    have hbb := ClosedWalker.fin_inj hb hb' h
    subst hbb
    dsimp only
    rcases le_total a a' with h1 | h1
    · exact Or.inl ⟨h1, by omega⟩
    · exact Or.inr ⟨h1, by omega⟩
  · obtain ⟨b, i, m, ⟨⟨-, -⟩, hm⟩, rfl⟩ := mem_rel1.mp ht
    obtain ⟨b', i', m', ⟨⟨-, -⟩, hm'⟩, rfl⟩ := mem_rel1.mp ht'
    have hmm := ClosedWalker.fin_inj hm hm' h
    subst hmm
    dsimp only
    rcases le_total (b * k + i) (b' * k + i') with h1 | h1
    · exact Or.inl ⟨h1, le_refl _⟩
    · exact Or.inr ⟨h1, le_refl _⟩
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

/-- The conveyor family with private first steps as a chain graph with `w` chains. -/
abbrev graph (w k r : ℕ) [NeZero w] [NeZero k] [NeZero r] : ChainGraph ℕ ℕ w :=
  SixDomains.graph (ch w k r) (ch_chain w k r)

/-- `N = k w + k w^2 + w^2 r + T r + w k + k P`. -/
theorem card_N : (graph w k r).E.card =
    k * w + w * k * w + w * w * r + (ConveyorWalker.S w).card * r + w * k + k * P w k r := by
  change (E (rel w k r)).card = _
  rw [card_E]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  have hw := NeZero.pos w
  have hk := NeZero.pos k
  have hP := P_pos (w := w) (k := k) (r := r)
  have c0 : (rel w k r 0).card = k * w := by
    simp only [rel]
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
    intro x hx y hy hxy
    simp only [Prod.mk.injEq] at hxy
    have h1 := hxy.1
    rw [h1] at hxy
    exact Prod.ext h1 (Nat.eq_of_mul_eq_mul_right hk (by omega))
  have c1 : (rel w k r 1).card = w * k * w := by
    simp only [rel]
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_product,
      Finset.card_range, Finset.card_range]
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := radix_inj (a := x.1.1) (a' := y.1.1) hx.1.2 hy.1.2 hxy.1
    exact Prod.ext (Prod.ext h1 h2) hxy.2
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
  have c3 : (rel w k r 3).card = (ConveyorWalker.S w).card * r := by
    simp only [rel]
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range]
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio,
      Finset.mem_coe, ConveyorWalker.S, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range] at hx hy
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

lemma t0 {i b : ℕ} (hi : i < k) (hb : b < w) :
    (6 * i, 6 * (b * k + i) + 1) ∈ (graph w k r).E := by
  change _ ∈ E (rel w k r)
  simpa using mem_E_of (R := rel w k r) (i := 0) (a := i) (b := b * k + i) (by norm_num)
    (mem_rel0.mpr ⟨i, b, ⟨hi, hb⟩, rfl⟩)

lemma t1 {b i m : ℕ} (hb : b < w) (hi : i < k) (hm : m < w) :
    (6 * (b * k + i) + 1, 6 * m + 2) ∈ (graph w k r).E := by
  change _ ∈ E (rel w k r)
  simpa using mem_E_of (R := rel w k r) (i := 1) (a := b * k + i) (b := m) (by norm_num)
    (mem_rel1.mpr ⟨b, i, m, ⟨⟨hb, hi⟩, hm⟩, rfl⟩)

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

lemma k0 {i b : ℕ} (hi : i < k) :
    (graph w k r).chainOf (6 * i, 6 * (b * k + i) + 1) = ClosedWalker.fin w b := by
  rw [chainOf_eq]
  have h1 : 6 * i % 6 = 0 := by omega
  have h2 : 6 * i / 6 = i := by omega
  have h3 : (6 * (b * k + i) + 1) / 6 = b * k + i := by omega
  simp only [h1, h2, h3]
  exact ch_rel0 hi

lemma k1 (y m : ℕ) : (graph w k r).chainOf (6 * y + 1, 6 * m + 2) = ClosedWalker.fin w m := by
  rw [chainOf_eq]
  have h1 : (6 * y + 1) % 6 = 1 := by omega
  have h3 : (6 * m + 2) / 6 = m := by omega
  simp only [h1, h3]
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

include hi hb in
lemma walk_f1 :
    (6 * (b * k + i) + 1, ClosedWalker.fin w b) ∈ (graph w k r).wf1 (walkerWedge i b) := by
  unfold ChainGraph.wf1
  exact Finset.mem_image.mpr ⟨_, (graph w k r).mem_outRun.mpr ⟨t0 hi hb, k0 hi⟩, rfl⟩

include hD hi hb in
lemma walk_f3 {p j u : ℕ} (hp : p < w) (hj : j < w) (hu : u < r) :
    (6 * ((p * w + j) * r + u) + 3, ClosedWalker.fin w p) ∈
      (graph w k r).wf3 D (walkerWedge i b) := by
  have f2 : (6 * j + 2, ClosedWalker.fin w j) ∈ (graph w k r).wf2 D (walkerWedge i b) := by
    unfold ChainGraph.wf2
    rw [ChainGraph.mem_fstep]
    exact ⟨_, walk_f1 hi hb, t1 hb hi hj, k1 _ _, ClosedWalker.notDone hD (by omega) _ _⟩
  unfold ChainGraph.wf3
  rw [ChainGraph.mem_fstep]
  exact ⟨_, f2, t2 hj hp hu, k2 hj hu, ClosedWalker.notDone hD (by omega) _ _⟩

include hD hi in
lemma walk_b2 {j : ℕ} (hj : j < w) :
    (6 * j + 4, ClosedWalker.fin w j) ∈ (graph w k r).wb2 D (walkerWedge i b) := by
  have b1 : (6 * (i * P w k r + 0) + 5, ClosedWalker.fin w 0) ∈
      (graph w k r).wb1 (walkerWedge i b) := by
    unfold ChainGraph.wb1
    exact Finset.mem_image.mpr ⟨_, (graph w k r).mem_inRun.mpr ⟨t5 hi P_pos, k5 _ _⟩, rfl⟩
  unfold ChainGraph.wb2
  rw [ChainGraph.mem_bstep]
  exact ⟨_, b1, t4 hj hi, k4 _ _, ClosedWalker.notDone hD (by omega) _ _⟩

include hD hi hb in
/-- The node `G` at hub `j` holds every hub-bound meeting value of the hub. -/
lemma entries_ge {j : ℕ} (hj : j < w) :
    (w - j) * r ≤
      ((graph w k r).entries D (walkerWedge i b) (6 * j + 4) (ClosedWalker.fin w j)).card := by
  have hsub : (range (w - j) ×ˢ range r).image (fun x =>
      ((6 * ((x.1 * w + j) * r + x.2) + 3 : ℕ), ClosedWalker.fin w x.1)) ⊆
      (graph w k r).entries D (walkerWedge i b) (6 * j + 4) (ClosedWalker.fin w j) := by
    intro s hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
    simp only [Finset.mem_product, Finset.mem_range] at hx
    have hp : x.1 < w := by omega
    have hpj : x.1 + j < w := by omega
    unfold ChainGraph.entries
    refine Finset.mem_filter.mpr ⟨?_, ⟨ClosedWalker.fin w x.1, ?_⟩⟩
    · unfold ChainGraph.third
      refine Finset.mem_image.mpr ⟨(6 * ((x.1 * w + j) * r + x.2) + 3, 6 * j + 4),
        Finset.mem_filter.mpr ⟨t3 hp hj hpj hx.2, rfl, ?_⟩, ?_⟩
      · rw [k3 hj hx.2]
        exact ClosedWalker.notDone hD (by omega) _ _
      · rw [k3 hj hx.2]
    · unfold ChainGraph.allowed
      exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨walk_f3 hD hi hb hp hj hx.2, rfl,
        ClosedWalker.notDone hD (by omega) _ _⟩, rfl⟩
  have hinj : Set.InjOn (fun x : ℕ × ℕ =>
      ((6 * ((x.1 * w + j) * r + x.2) + 3 : ℕ), ClosedWalker.fin w x.1))
      (range (w - j) ×ˢ range r : Finset (ℕ × ℕ)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    have h : (x.1 * w + j) * r + x.2 = (y.1 * w + j) * r + y.2 := by omega
    obtain ⟨h1, h2⟩ := radix_inj (a := x.1 * w + j) (a' := y.1 * w + j) hx.2 hy.2 h
    have h3 : x.1 = y.1 := Nat.eq_of_mul_eq_mul_right (NeZero.pos w) (by omega)
    exact Prod.ext h3 h2
  have := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range,
    Finset.card_range] at this

include hD hi hb in
/-- A walker wedge has a product. -/
lemma walk_products : ((graph w k r).products D (walkerWedge i b)).Nonempty := by
  have hw := NeZero.pos w
  have hr := NeZero.pos r
  have b3 : (6 * ((0 * w + 0) * r + 0) + 3, ClosedWalker.fin w 0) ∈
      (graph w k r).wb3 D (walkerWedge i b) := by
    unfold ChainGraph.wb3
    rw [ChainGraph.mem_bstep]
    exact ⟨_, walk_b2 hD hi hw, t3 hw hw (by omega) hr, k3 hw hr,
      ClosedWalker.notDone hD (by omega) _ _⟩
  exact ⟨_, ChainGraph.mem_products (walk_f3 hD hi hb hw hw hr) b3
    (ClosedWalker.notDone hD (by omega) _ _)⟩

include hD hi hb in
/-- Each walker wedge stores nodes `G` of full size at least `Σ_j (1 + 2 (w - j) r)`. -/
theorem gnode_walker :
    ∑ j ∈ range w, (1 + 2 * ((w - j) * r)) ≤ (graph w k r).gnodeSum D (walkerWedge i b) := by
  have hr := NeZero.pos r
  have hinj : Set.InjOn (fun j : ℕ => ((6 * j + 4 : ℕ), ClosedWalker.fin w j))
      (range w : Finset ℕ) := by
    intro x _ y _ hxy
    simp only [Prod.mk.injEq] at hxy
    omega
  have hsub : (range w).image (fun j => ((6 * j + 4 : ℕ), ClosedWalker.fin w j)) ⊆
      (graph w k r).wb2 D (walkerWedge i b) := by
    intro xe hxe
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hxe
    exact walk_b2 hD hi (Finset.mem_range.mp hj)
  unfold ChainGraph.gnodeSum
  calc ∑ j ∈ range w, (1 + 2 * ((w - j) * r))
      ≤ ∑ xe ∈ (range w).image (fun j => ((6 * j + 4 : ℕ), ClosedWalker.fin w j)),
          (if ((graph w k r).entries D (walkerWedge i b) xe.1 xe.2).Nonempty then
            1 + 2 * ((graph w k r).entries D (walkerWedge i b) xe.1 xe.2).card else 0) := by
        rw [Finset.sum_image hinj]
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_range.mp hj
        have he := entries_ge (r := r) hD hi hb hj'
        have hne : ((graph w k r).entries D (walkerWedge i b) (6 * j + 4)
            (ClosedWalker.fin w j)).Nonempty := by
          rw [← Finset.card_pos]
          have : 0 < (w - j) * r := Nat.mul_pos (by omega) hr
          omega
        simp only [hne, ↓reduceIte]
        omega
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

end Walks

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
    (graph w k r).outRun (6 * i) (ClosedWalker.fin w b) = {6 * (b * k + i) + 1} := by
  ext y
  rw [(graph w k r).mem_outRun, Finset.mem_singleton]
  constructor
  · rintro ⟨hE, hc⟩
    have hd := decode (R := rel w k r) hE
    have h1 : 6 * i % 6 = 0 := by omega
    have h2 : 6 * i / 6 = i := by omega
    rw [h1, h2] at hd
    obtain ⟨a, b', ⟨ha, hb'⟩, h⟩ := mem_rel0.mp hd.1
    have h3 : a = i := congrArg Prod.fst h
    have h4 : b' * k + a = y / 6 := congrArg Prod.snd h
    rw [h3] at h4
    have hy : y = 6 * (b' * k + i) + 1 := by omega
    rw [hy, k0 hi] at hc
    have h5 := ClosedWalker.fin_inj hb' hb hc
    rw [hy, h5]
  · rintro rfl
    exact ⟨t0 hi hb, k0 hi⟩

/-- A walker wedge's first level: its own first step alone. -/
lemma wf1_walker {i b : ℕ} (hi : i < k) (hb : b < w) :
    (graph w k r).wf1 (walkerWedge i b) = {(6 * (b * k + i) + 1, ClosedWalker.fin w b)} := by
  unfold ChainGraph.wf1
  change ((graph w k r).outRun (6 * i) (ClosedWalker.fin w b)).image _ = _
  rw [outRun_walker hi hb, Finset.image_singleton]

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
lemma in1 (y : ℕ) : ((rel w k r 0).filter (fun t => t.2 = y)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro t ht t' ht'
  obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht1', ht2'⟩ := Finset.mem_filter.mp ht'
  obtain ⟨i, b, ⟨hi, -⟩, rfl⟩ := mem_rel0.mp ht1
  obtain ⟨i', b', ⟨hi', -⟩, rfl⟩ := mem_rel0.mp ht1'
  simp only at ht2 ht2'
  obtain ⟨h1, h2⟩ := radix_inj (a := b) (a' := b') hi hi' (by omega)
  rw [h1, h2]

omit [NeZero w] [NeZero k] [NeZero r] in
lemma out1 (y : ℕ) : ((rel w k r 1).filter (fun t => t.1 = y)).card ≤ w := by
  have hsub : (rel w k r 1).filter (fun t => t.1 = y) ⊆ (range w).image (fun m => (y, m)) := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
    obtain ⟨b, i, m, ⟨-, hm⟩, rfl⟩ := mem_rel1.mp ht1
    simp only at ht2
    exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm, by rw [ht2]⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range w).card := Finset.card_image_le
    _ = w := Finset.card_range _

omit [NeZero w] [NeZero k] [NeZero r] in
lemma in2 (y : ℕ) : ((rel w k r 1).filter (fun t => t.2 = y)).card ≤ w * k := by
  have hsub : (rel w k r 1).filter (fun t => t.2 = y) ⊆
      (range w ×ˢ range k).image (fun x => (x.1 * k + x.2, y)) := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
    obtain ⟨b, i, m, ⟨⟨hb, hi⟩, -⟩, rfl⟩ := mem_rel1.mp ht1
    simp only at ht2
    exact Finset.mem_image.mpr ⟨(b, i), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hb, Finset.mem_range.mpr hi⟩, by rw [ht2]⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range w ×ˢ range k).card := Finset.card_image_le
    _ = w * k := by rw [Finset.card_product, Finset.card_range, Finset.card_range]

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
  have hP : P w k r = k * w + r + w + 1 := rfl
  have hw := NeZero.pos w
  have hkw : k ≤ k * w := Nat.le_mul_of_pos_right k hw
  unfold ChainGraph.localDeg
  have h6 : v % 6 = 1 ∨ v % 6 = 2 ∨ v % 6 = 3 ∨ v % 6 = 4 ∨ v % 6 = 5 := by omega
  rcases h6 with h | h | h | h | h <;> rw [h] at hin hout <;>
    simp only [Nat.reduceAdd, Nat.reduceMod] at hin hout
  · have h1 := in1 (w := w) (k := k) (r := r) (v / 6)
    have h2 := out1 (w := w) (k := k) (r := r) (v / 6)
    omega
  · have h1 := in2 (w := w) (k := k) (r := r) (v / 6)
    have h2 := out2 (k := k) (r := r) h b
    have e : w * k = k * w := Nat.mul_comm w k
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

/-- The walker wedges: `k` walkers, one wedge per out-chain. -/
def walkers (w k r : ℕ) [NeZero w] [NeZero k] [NeZero r] : Finset (ℕ × Fin w × Fin w) :=
  (range k ×ˢ range w).image (fun x => walkerWedge x.1 x.2)

/-- Along an order non-increasing in local degree, every wedge before a walker wedge is at a
walker, so each walker wedge pays its nodes `G` in full. -/
theorem gnodePhase_ge : ∀ (order : List (ℕ × Fin w × Fin w)) (D : Finset (ℕ × Fin w × Fin w)),
    order.Pairwise (fun q q' =>
      (graph w k r).localDeg q'.1 q'.2.1 q'.2.2 ≤ (graph w k r).localDeg q.1 q.2.1 q.2.2) →
    (∀ q ∈ order, q ∈ walkers w k r → ∀ p ∈ D, p.1 % 6 = 0) →
    (order.filter (fun q => q ∈ walkers w k r)).length *
        (∑ j ∈ range w, (1 + 2 * ((w - j) * r))) ≤
      (graph w k r).gnodePhase (walkers w k r) order D := by
  intro order
  induction order with
  | nil => intro D _ _; simp
  | cons q rest ih =>
    intro D hpw hD
    rw [List.pairwise_cons] at hpw
    have hD' : ∀ q'' ∈ rest, q'' ∈ walkers w k r → ∀ p ∈ insert q D, p.1 % 6 = 0 := by
      intro q'' hq'' hW p hp
      rcases Finset.mem_insert.mp hp with hpq | hp
      · have h1 := hpw.1 q'' hq''
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hW
        simp only [Finset.mem_product, Finset.mem_range] at hx
        have h2 : (graph w k r).localDeg (6 * x.1) (ClosedWalker.fin w 0)
            (ClosedWalker.fin w x.2) ≤ (graph w k r).localDeg q.1 q.2.1 q.2.2 := h1
        rw [localDeg_walker hx.1 hx.2] at h2
        rw [hpq]
        by_contra hne
        have := localDeg_le (k := k) (r := r) hne q.2.1 q.2.2
        omega
      · exact hD q'' (List.mem_cons_of_mem _ hq'') hW p hp
    have h1 := ih (insert q D) hpw.2 hD'
    by_cases hW : q ∈ walkers w k r
    · obtain ⟨x, hx, hxq⟩ := Finset.mem_image.mp hW
      simp only [Finset.mem_product, Finset.mem_range] at hx
      have hDq := hD q List.mem_cons_self hW
      have hg := gnode_walker (r := r) hDq hx.1 hx.2
      have hp := walk_products (r := r) hDq hx.1 hx.2
      rw [hxq] at hg hp
      simp only [ChainGraph.gnodePhase, List.filter_cons, hW, decide_true, ↓reduceIte,
        List.length_cons, hp, and_self, Nat.add_mul, Nat.one_mul]
      omega
    · simp only [ChainGraph.gnodePhase, List.filter_cons, hW, decide_false,
        Bool.false_eq_true, ↓reduceIte, false_and, Nat.zero_add]
      exact h1

/-- A wedge with an in-run that shares a walker wedge's first level is that walker wedge. -/
lemma eq_of_wf1 {q q' : ℕ × Fin w × Fin w} (hq : q ∈ walkers w k r)
    (hin : ((graph w k r).inRun q'.1 q'.2.1).Nonempty)
    (h : (graph w k r).wf1 q' = (graph w k r).wf1 q) : q' = q := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
  simp only [Finset.mem_product, Finset.mem_range] at hx
  have hmem : (6 * (x.2 * k + x.1) + 1, ClosedWalker.fin w x.2) ∈ (graph w k r).wf1 q' := by
    rw [h, wf1_walker hx.1 hx.2]
    exact Finset.mem_singleton_self _
  unfold ChainGraph.wf1 at hmem
  obtain ⟨y, hy, hyq⟩ := Finset.mem_image.mp hmem
  simp only [Prod.mk.injEq] at hyq
  obtain ⟨rfl, hb⟩ := hyq
  obtain ⟨hE, -⟩ := (graph w k r).mem_outRun.mp hy
  have hd := decode (R := rel w k r) hE
  have h0 : q'.1 % 6 = 0 := by omega
  have h3 : (6 * (x.2 * k + x.1) + 1) / 6 = x.2 * k + x.1 := by omega
  rw [h0, h3] at hd
  obtain ⟨a, b', ⟨ha, -⟩, hab⟩ := mem_rel0.mp hd.1
  have h4 : a = q'.1 / 6 := congrArg Prod.fst hab
  have h5 : b' * k + a = x.2 * k + x.1 := congrArg Prod.snd hab
  obtain ⟨-, h6⟩ := radix_inj (a := b') (a' := x.2) ha hx.1 h5
  have hv : q'.1 = 6 * x.1 := by omega
  obtain ⟨y', hy'⟩ := hin
  obtain ⟨hE', hc'⟩ := (graph w k r).mem_inRun.mp hy'
  have hd' := decode (R := rel w k r) hE'
  have hy5 : y' % 6 = 5 := by omega
  have hy'' : y' = 6 * (y' / 6) + 5 := by omega
  rw [hy'', hv, k5] at hc'
  obtain ⟨v, a', b''⟩ := q'
  simp only at hv hb hc'
  rw [hv, hb, ← hc']

/-- `2 Σ_{j < w} (w - j) = w (w + 1)`. -/
lemma two_sum_sub (w : ℕ) : 2 * ∑ j ∈ range w, (w - j) = w * (w + 1) := by
  have h2 : ∑ j ∈ range w, (w - j) = ∑ j ∈ range w, (j + 1) := by
    rw [← Finset.sum_range_reflect (fun j => j + 1) w]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Finset.mem_range] at hj
    omega
  have h3 : ∑ j ∈ range w, (j + 1) = ∑ j ∈ range w, j + w := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have h4 := Finset.sum_range_id_mul_two w
  rw [h2, h3]
  rcases w with _ | w
  · simp
  · simp only [Nat.add_sub_cancel] at h4
    nlinarith

/-- R15: along any order of distinct wedges with in-runs, holding the walker wedges and
non-increasing in local degree, the backward-keyed phase pays at least `k w^2 (w + 1) r`, the
walker wedges' nodes `G` alone. -/
theorem keyed_ge (order : List (ℕ × Fin w × Fin w)) (hnd : order.Nodup)
    (hW : walkers w k r ⊆ order.toFinset)
    (hin : ∀ q ∈ order, ((graph w k r).inRun q.1 q.2.1).Nonempty)
    (hmono : order.Pairwise (fun q q' =>
      (graph w k r).localDeg q'.1 q'.2.1 q'.2.2 ≤ (graph w k r).localDeg q.1 q.2.1 q.2.2)) :
    k * w * (r * (w * (w + 1))) ≤ (graph w k r).keyedPhase order ∅ ∅ := by
  have h1 := gnodePhase_ge (r := r) order ∅ hmono (by simp)
  have hpw : order.Pairwise (fun q' q => q ∈ walkers w k r →
      (graph w k r).wf1 q' ≠ (graph w k r).wf1 q) := by
    refine List.Pairwise.imp_of_mem ?_ (List.nodup_iff_pairwise_ne.mp hnd |>.and hmono)
    intro a b ha _ hab hbW heq
    exact hab.1 (eq_of_wf1 hbW (hin a ha) heq)
  have h2 := (graph w k r).gnodePhase_le (walkers w k r) order ∅ ∅ hpw (by simp)
  have hcount : (order.filter (fun q => q ∈ walkers w k r)).length = k * w := by
    have hinj : Set.InjOn (fun x : ℕ × ℕ => walkerWedge (w := w) x.1 x.2)
        (range k ×ˢ range w : Finset (ℕ × ℕ)) := by
      intro x hx y hy hxy
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
      simp only [walkerWedge, Prod.mk.injEq] at hxy
      obtain ⟨h1, -, h3⟩ := hxy
      exact Prod.ext (by omega) (ClosedWalker.fin_inj hx.2 hy.2 h3)
    rw [← List.toFinset_card_of_nodup (hnd.filter _), List.toFinset_filter]
    have e : order.toFinset.filter (fun q => q ∈ walkers w k r) = walkers w k r := by
      ext q
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hW h, h⟩⟩
    simp only [decide_eq_true_eq] at e ⊢
    rw [e]
    unfold walkers
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range,
      Finset.card_range]
  have h3 := two_sum_sub w
  have h4 : r * (w * (w + 1)) ≤ ∑ j ∈ range w, (1 + 2 * ((w - j) * r)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
      ← Finset.mul_sum, ← Finset.sum_mul, ← h3]
    nlinarith
  rw [hcount] at h1
  calc k * w * (r * (w * (w + 1))) ≤ k * w * ∑ j ∈ range w, (1 + 2 * ((w - j) * r)) :=
        Nat.mul_le_mul_left _ h4
    _ ≤ _ := h1
    _ ≤ _ := h2

/-- The backward-keyed phase is not `O(w^2 N)`: with `r = k w` (the checker's `k = r / w`),
`w ≥ 3 C + 1` and `k ≥ 2 w^3 + w^2 + 3 w + 1`, it costs more than `C w^2 N`. -/
theorem keyed_not_quadratic (C : ℕ) (hw : 3 * C + 1 ≤ w)
    (hk : 2 * w ^ 3 + w ^ 2 + 3 * w + 1 ≤ k) (hr : r = k * w)
    (order : List (ℕ × Fin w × Fin w)) (hnd : order.Nodup)
    (hW : walkers w k r ⊆ order.toFinset)
    (hin : ∀ q ∈ order, ((graph w k r).inRun q.1 q.2.1).Nonempty)
    (hmono : order.Pairwise (fun q q' =>
      (graph w k r).localDeg q'.1 q'.2.1 q'.2.2 ≤ (graph w k r).localDeg q.1 q.2.1 q.2.2)) :
    C * w ^ 2 * (graph w k r).E.card < (graph w k r).keyedPhase order ∅ ∅ := by
  have h1 := keyed_ge order hnd hW hin hmono
  rw [card_N]
  have hS := ConveyorWalker.card_S_le w
  have hP : P w k r = k * w + r + w + 1 := rfl
  rw [hP]
  subst hr
  set T := (ConveyorWalker.S w).card with hT
  have hw0 : 0 < w := NeZero.pos w
  have hk0 : 0 < k := NeZero.pos k
  have eN : k * w + w * k * w + w * w * (k * w) + T * (k * w) + w * k +
      k * (k * w + k * w + w + 1) =
      2 * k ^ 2 * w + k * (w ^ 3 + w ^ 2 + T * w + 3 * w + 1) := by ring
  have hTw : T * w ≤ w ^ 3 := by
    have := Nat.mul_le_mul_right w hS
    nlinarith
  have hX : w ^ 3 + w ^ 2 + T * w + 3 * w + 1 ≤ k := by omega
  have hN : 2 * k ^ 2 * w + k * (w ^ 3 + w ^ 2 + T * w + 3 * w + 1) ≤ 3 * (k ^ 2 * w) := by
    have e1 := Nat.mul_le_mul_left k hX
    have e2 : k * k ≤ k ^ 2 * w := by nlinarith
    nlinarith
  have hpos : 0 < k ^ 2 * w ^ 3 := Nat.mul_pos (pow_pos hk0 2) (pow_pos hw0 3)
  have eC : k * w * (k * w * (w * (w + 1))) = (w + 1) * (k ^ 2 * w ^ 3) := by ring
  rw [eN]
  calc C * w ^ 2 * (2 * k ^ 2 * w + k * (w ^ 3 + w ^ 2 + T * w + 3 * w + 1))
      ≤ C * w ^ 2 * (3 * (k ^ 2 * w)) := Nat.mul_le_mul_left _ hN
    _ = 3 * C * (k ^ 2 * w ^ 3) := by ring
    _ < (w + 1) * (k ^ 2 * w ^ 3) := (Nat.mul_lt_mul_right hpos).mpr (by omega)
    _ = k * w * (k * w * (w * (w + 1))) := eC.symm
    _ ≤ _ := h1

end PrivateConveyor

end BaseMonoidLattice
