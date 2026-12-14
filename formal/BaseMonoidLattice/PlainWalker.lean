/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.ClosedWalker
public import BaseMonoidLattice.FlatCycles

/-!
# Theorem K's walker family: the bound is attained

`docs/MULTI_BASE_LATTICE.md`, Theorem K and Proposition O, on `walker_instance(w)` of
`tools/multi_base/multi_base_hexagon_probe.py`, four blocks, its chain cover stated directly.
Walker `x0 = j w^2 + k` of block `j` has an in-run of `L = 2 w^2 + 4 w` and steps to
`y1 = j w + b` in each chain `b`; `y1` runs in chain `c` over the `Q = w^2 + 4 w` values of group
`c (4 w) + y1`, and only the first value of its run in chain 0 goes on, to the block's meeting
value `z = j`, which goes to the block's `x4 = j`, which reaches the first value of each walker's
in-run. Every walker wedge has local degree `L + 1` and every other wedge at most `L`
(`localDeg_walker`, `localDeg_le`), so the walker wedges come first in any order non-increasing in
local degree, and each walks exactly the `w Q` two-step states of its `y1` (`wf2_walker`):
`4 w^4 Q` summed (`twoStep_in_order`) against `N = 12 w^4 + 36 w^3 + 4 w^2 + 4 w + 4` (`card_N`),
over `w^2 N` tending to `1 / 3` (`tendsto_twoStep`). Only one of a walker wedge's two-step states
is useful (`usefulF_walker`), and the hexagons are one per walker and out-chain, each through its
`y1`'s first two-step state (`hexagons_eq`, `card_hexagons`).
-/

@[expose] public section

open Finset Filter Topology

namespace BaseMonoidLattice

namespace PlainWalker

open SixDomains
open ClosedWalker (Q L fin fin_inj col_lt group_lt Q_pos L_pos)

/-- Relation `i` of the walker family with four blocks. -/
def rel (w : ℕ) : ℕ → Finset (ℕ × ℕ)
  | 0 => ((range 4 ×ˢ range (w * w)) ×ˢ range w).image
      (fun x => (x.1.1 * (w * w) + x.1.2, x.1.1 * w + x.2))
  | 1 => ((range (4 * w) ×ˢ range w) ×ˢ range (Q w)).image
      (fun x => (x.1.1, (x.1.2 * (4 * w) + x.1.1) * Q w + x.2))
  | 2 => (range 4 ×ˢ range w).image (fun x => ((x.1 * w + x.2) * Q w, x.1))
  | 3 => (range 4).image (fun j => (j, j))
  | 4 => (range 4 ×ˢ range (w * w)).image (fun x => (x.1, (x.1 * (w * w) + x.2) * L w))
  | 5 => (range (4 * (w * w)) ×ˢ range (L w)).image (fun x => (x.1 * L w + x.2, x.1))
  | _ => ∅

lemma mem_rel0 {w : ℕ} {t : ℕ × ℕ} : t ∈ rel w 0 ↔
    ∃ a b c, ((a < 4 ∧ b < w * w) ∧ c < w) ∧ (a * (w * w) + b, a * w + c) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel1 {w : ℕ} {t : ℕ × ℕ} : t ∈ rel w 1 ↔
    ∃ a b c, ((a < 4 * w ∧ b < w) ∧ c < Q w) ∧ (a, (b * (4 * w) + a) * Q w + c) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel2 {w : ℕ} {t : ℕ × ℕ} : t ∈ rel w 2 ↔
    ∃ a b, (a < 4 ∧ b < w) ∧ ((a * w + b) * Q w, a) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel3 {w : ℕ} {t : ℕ × ℕ} : t ∈ rel w 3 ↔ ∃ a < 4, (a, a) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_range]

lemma mem_rel4 {w : ℕ} {t : ℕ × ℕ} : t ∈ rel w 4 ↔
    ∃ a b, (a < 4 ∧ b < w * w) ∧ (a, (a * (w * w) + b) * L w) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel5 {w : ℕ} {t : ℕ × ℕ} : t ∈ rel w 5 ↔
    ∃ a b, (a < 4 * (w * w) ∧ b < L w) ∧ (a * L w + b, a) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

variable (w : ℕ) [NeZero w]

/-- The chains: relation 0 by the walker's column `b`, relation 1 by the group's chain `c`, every
other relation one chain. -/
def ch : ℕ → ℕ × ℕ → Fin w
  | 0, t => fin w t.2
  | 1, t => fin w (t.2 / Q w / (4 * w))
  | _, _ => fin w 0

variable {w}

lemma ch_rel0 {a b c : ℕ} (hc : c < w) : ch w 0 (a, b * w + c) = fin w c := by
  simp only [ch, fin]
  congr 1
  rw [radix_mod hc, Nat.mod_eq_of_lt hc]

lemma ch_rel1 {a b c : ℕ} (ha : a < 4 * w) (hc : c < Q w) :
    ch w 1 (a, (b * (4 * w) + a) * Q w + c) = fin w b := by
  simp only [ch]
  rw [radix_div hc, radix_div ha]

lemma ch_chain (w : ℕ) [NeZero w] :
    ∀ i < 6, ∀ t ∈ rel w i, ∀ t' ∈ rel w i, ch w i t = ch w i t' → Comparable t t' := by
  intro i hi t ht t' ht' h
  unfold Comparable
  interval_cases i
  · obtain ⟨a, k, b, ⟨⟨ha, hk⟩, hb⟩, rfl⟩ := mem_rel0.mp ht
    obtain ⟨a', k', b', ⟨⟨ha', hk'⟩, hb'⟩, rfl⟩ := mem_rel0.mp ht'
    rw [ch_rel0 hb, ch_rel0 hb'] at h
    have hbb := fin_inj hb hb' h
    subst hbb
    dsimp only
    rcases lt_trichotomy a a' with h1 | rfl | h1
    · have e1 := radix_lt (b' := k') hk h1
      have e2 := radix_lt (b' := b) hb h1
      exact Or.inl ⟨e1.le, e2.le⟩
    · omega
    · have e1 := radix_lt (b' := k) hk' h1
      have e2 := radix_lt (b' := b) hb h1
      exact Or.inr ⟨e1.le, e2.le⟩
  · obtain ⟨a, c, u, ⟨⟨ha, hc⟩, hu⟩, rfl⟩ := mem_rel1.mp ht
    obtain ⟨a', c', u', ⟨⟨ha', hc'⟩, hu'⟩, rfl⟩ := mem_rel1.mp ht'
    rw [ch_rel1 ha hu, ch_rel1 ha' hu'] at h
    have hcc := fin_inj hc hc' h
    subst hcc
    dsimp only
    rcases lt_trichotomy a a' with h1 | rfl | h1
    · have e1 : c * (4 * w) + a < c * (4 * w) + a' := by omega
      have e2 := radix_lt (b' := u') hu e1
      exact Or.inl ⟨h1.le, e2.le⟩
    · omega
    · have e1 : c * (4 * w) + a' < c * (4 * w) + a := by omega
      have e2 := radix_lt (b' := u) hu' e1
      exact Or.inr ⟨h1.le, e2.le⟩
  · obtain ⟨j, b, ⟨hj, hb⟩, rfl⟩ := mem_rel2.mp ht
    obtain ⟨j', b', ⟨hj', hb'⟩, rfl⟩ := mem_rel2.mp ht'
    dsimp only
    rcases lt_trichotomy j j' with h1 | rfl | h1
    · exact Or.inl ⟨Nat.mul_le_mul_right _ (radix_lt (b' := b') hb h1).le, h1.le⟩
    · rcases le_total b b' with h2 | h2
      · exact Or.inl ⟨Nat.mul_le_mul_right _ (by omega), le_refl _⟩
      · exact Or.inr ⟨Nat.mul_le_mul_right _ (by omega), le_refl _⟩
    · exact Or.inr ⟨Nat.mul_le_mul_right _ (radix_lt (b' := b) hb' h1).le, h1.le⟩
  · obtain ⟨j, -, rfl⟩ := mem_rel3.mp ht
    obtain ⟨j', -, rfl⟩ := mem_rel3.mp ht'
    dsimp only
    rcases le_total j j' with h1 | h1
    · exact Or.inl ⟨h1, h1⟩
    · exact Or.inr ⟨h1, h1⟩
  · obtain ⟨j, k, ⟨hj, hk⟩, rfl⟩ := mem_rel4.mp ht
    obtain ⟨j', k', ⟨hj', hk'⟩, rfl⟩ := mem_rel4.mp ht'
    dsimp only
    rcases lt_trichotomy j j' with h1 | rfl | h1
    · exact Or.inl ⟨h1.le, Nat.mul_le_mul_right _ (radix_lt (b' := k') hk h1).le⟩
    · rcases le_total k k' with h2 | h2
      · exact Or.inl ⟨le_refl _, Nat.mul_le_mul_right _ (by omega)⟩
      · exact Or.inr ⟨le_refl _, Nat.mul_le_mul_right _ (by omega)⟩
    · exact Or.inr ⟨h1.le, Nat.mul_le_mul_right _ (radix_lt (b' := k) hk' h1).le⟩
  · obtain ⟨x, u, ⟨hx, hu⟩, rfl⟩ := mem_rel5.mp ht
    obtain ⟨x', u', ⟨hx', hu'⟩, rfl⟩ := mem_rel5.mp ht'
    dsimp only
    rcases lt_trichotomy x x' with h1 | rfl | h1
    · exact Or.inl ⟨(radix_lt (b' := u') hu h1).le, h1.le⟩
    · omega
    · exact Or.inr ⟨(radix_lt (b' := u) hu' h1).le, h1.le⟩

/-- The walker family as a chain graph with `w` chains. -/
abbrev graph (w : ℕ) [NeZero w] : ChainGraph ℕ ℕ w := SixDomains.graph (ch w) (ch_chain w)

/-- `N = 12 w^4 + 36 w^3 + 4 w^2 + 4 w + 4`. -/
theorem card_N : (graph w).E.card = 12 * w ^ 4 + 36 * w ^ 3 + 4 * w ^ 2 + 4 * w + 4 := by
  change (E (rel w)).card = _
  rw [card_E]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  have hw := NeZero.pos w
  have c0 : (rel w 0).card = 4 * (w * w) * w := by
    simp only [rel]
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_product, Finset.card_range,
      Finset.card_range, Finset.card_range]
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := radix_inj (a := x.1.1) (a' := y.1.1) hx.1.2 hy.1.2 hxy.1
    have h3 : x.2 = y.2 := by rw [h1] at hxy; omega
    exact Prod.ext (Prod.ext h1 h2) h3
  have c1 : (rel w 1).card = 4 * w * w * Q w := by
    simp only [rel]
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_product, Finset.card_range,
      Finset.card_range, Finset.card_range]
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := radix_inj (a := x.1.2 * (4 * w) + x.1.1) (a' := y.1.2 * (4 * w) + y.1.1)
      hx.2 hy.2 hxy.2
    have h3 := hxy.1
    rw [h3] at h1
    have h4 : x.1.2 = y.1.2 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < 4 * w) (by omega)
    exact Prod.ext (Prod.ext h3 h4) h2
  have c2 : (rel w 2).card = 4 * w := by
    simp only [rel]
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    have h1 := hxy.2
    have h2 : x.1 * w + x.2 = y.1 * w + y.2 := Nat.eq_of_mul_eq_mul_right Q_pos hxy.1
    rw [h1] at h2
    exact Prod.ext h1 (by omega)
  have c3 : (rel w 3).card = 4 := by
    simp only [rel]
    rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h), Finset.card_range]
  have c4 : (rel w 4).card = 4 * (w * w) := by
    simp only [rel]
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    have h1 := hxy.1
    rw [h1] at hxy
    have h2 := Nat.eq_of_mul_eq_mul_right L_pos hxy.2
    exact Prod.ext h1 (by omega)
  have c5 : (rel w 5).card = 4 * (w * w) * L w := by
    simp only [rel]
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    have h1 := hxy.2
    rw [h1] at hxy
    exact Prod.ext h1 (by omega)
  rw [c0, c1, c2, c3, c4, c5]
  unfold L Q
  ring

lemma t0 {j k b : ℕ} (hj : j < 4) (hk : k < w * w) (hb : b < w) :
    (6 * (j * (w * w) + k), 6 * (j * w + b) + 1) ∈ (graph w).E := by
  change _ ∈ E (rel w)
  simpa using mem_E_of (R := rel w) (i := 0) (a := j * (w * w) + k) (b := j * w + b)
    (by norm_num) (mem_rel0.mpr ⟨j, k, b, ⟨⟨hj, hk⟩, hb⟩, rfl⟩)

lemma t1 {y c u : ℕ} (hy : y < 4 * w) (hc : c < w) (hu : u < Q w) :
    (6 * y + 1, 6 * ((c * (4 * w) + y) * Q w + u) + 2) ∈ (graph w).E := by
  change _ ∈ E (rel w)
  simpa using mem_E_of (R := rel w) (i := 1) (a := y) (b := (c * (4 * w) + y) * Q w + u)
    (by norm_num) (mem_rel1.mpr ⟨y, c, u, ⟨⟨hy, hc⟩, hu⟩, rfl⟩)

lemma t2 {j b : ℕ} (hj : j < 4) (hb : b < w) :
    (6 * ((j * w + b) * Q w) + 2, 6 * j + 3) ∈ (graph w).E := by
  change _ ∈ E (rel w)
  simpa using mem_E_of (R := rel w) (i := 2) (a := (j * w + b) * Q w) (b := j)
    (by norm_num) (mem_rel2.mpr ⟨j, b, ⟨hj, hb⟩, rfl⟩)

lemma t3 {j : ℕ} (hj : j < 4) : (6 * j + 3, 6 * j + 4) ∈ (graph w).E := by
  change _ ∈ E (rel w)
  simpa using mem_E_of (R := rel w) (i := 3) (a := j) (b := j) (by norm_num)
    (mem_rel3.mpr ⟨j, hj, rfl⟩)

lemma t4 {j k : ℕ} (hj : j < 4) (hk : k < w * w) :
    (6 * j + 4, 6 * ((j * (w * w) + k) * L w) + 5) ∈ (graph w).E := by
  change _ ∈ E (rel w)
  simpa using mem_E_of (R := rel w) (i := 4) (a := j) (b := (j * (w * w) + k) * L w)
    (by norm_num) (mem_rel4.mpr ⟨j, k, ⟨hj, hk⟩, rfl⟩)

lemma t5 {x u : ℕ} (hx : x < 4 * (w * w)) (hu : u < L w) :
    (6 * (x * L w + u) + 5, 6 * x) ∈ (graph w).E := by
  change _ ∈ E (rel w)
  simpa using mem_E_of (R := rel w) (i := 5) (a := x * L w + u) (b := x)
    (by norm_num) (mem_rel5.mpr ⟨x, u, ⟨hx, hu⟩, rfl⟩)

lemma k0 {x j b : ℕ} (hb : b < w) :
    (graph w).chainOf (6 * x, 6 * (j * w + b) + 1) = fin w b := by
  rw [chainOf_eq]
  have h1 : 6 * x % 6 = 0 := by omega
  have h2 : 6 * x / 6 = x := by omega
  have h3 : (6 * (j * w + b) + 1) / 6 = j * w + b := by omega
  simp only [h1, h2, h3]
  exact ch_rel0 hb

lemma k1 {y c u : ℕ} (hy : y < 4 * w) (hu : u < Q w) :
    (graph w).chainOf (6 * y + 1, 6 * ((c * (4 * w) + y) * Q w + u) + 2) = fin w c := by
  rw [chainOf_eq]
  have h1 : (6 * y + 1) % 6 = 1 := by omega
  have h2 : (6 * y + 1) / 6 = y := by omega
  have h3 : (6 * ((c * (4 * w) + y) * Q w + u) + 2) / 6 = (c * (4 * w) + y) * Q w + u := by
    omega
  simp only [h1, h2, h3]
  exact ch_rel1 hy hu

lemma k2 (g y : ℕ) : (graph w).chainOf (6 * g + 2, 6 * y + 3) = fin w 0 := by
  rw [chainOf_eq]
  have h1 : (6 * g + 2) % 6 = 2 := by omega
  simp only [h1]
  rfl

lemma k3 (z y : ℕ) : (graph w).chainOf (6 * z + 3, 6 * y + 4) = fin w 0 := by
  rw [chainOf_eq]
  have h1 : (6 * z + 3) % 6 = 3 := by omega
  simp only [h1]
  rfl

lemma k4 (j y : ℕ) : (graph w).chainOf (6 * j + 4, 6 * y + 5) = fin w 0 := by
  rw [chainOf_eq]
  have h1 : (6 * j + 4) % 6 = 4 := by omega
  simp only [h1]
  rfl

lemma k5 (x u : ℕ) : (graph w).chainOf (6 * (x * L w + u) + 5, 6 * x) = fin w 0 := by
  rw [chainOf_eq]
  have h1 : (6 * (x * L w + u) + 5) % 6 = 5 := by omega
  simp only [h1]
  rfl

/-- The walker wedge of walker `j w^2 + k` and out-chain `b`. -/
abbrev walkerWedge (j k b : ℕ) : ℕ × Fin w × Fin w := (6 * (j * (w * w) + k), fin w 0, fin w b)

/-- The two-step states of `y1 = j w + b`: its run of `Q` values in each chain `c`. -/
def twoStep (w : ℕ) [NeZero w] (j b : ℕ) : Finset (ℕ × Fin w) :=
  (range w ×ˢ range (Q w)).image
    (fun x => (6 * ((x.1 * (4 * w) + (j * w + b)) * Q w + x.2) + 2, fin w x.1))

theorem card_twoStep (j b : ℕ) : (twoStep w j b).card = w * Q w := by
  unfold twoStep
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
  intro x hx y hy hxy
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
  simp only [Prod.mk.injEq] at hxy
  obtain ⟨h1, h2⟩ := radix_inj (a := x.1 * (4 * w) + (j * w + b))
    (a' := y.1 * (4 * w) + (j * w + b)) hx.2 hy.2 (by omega)
  have hw := NeZero.pos w
  have h3 : x.1 = y.1 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < 4 * w) (by omega)
  exact Prod.ext h3 h2

lemma outRun_walker {j k b : ℕ} (hj : j < 4) (hk : k < w * w) (hb : b < w) :
    (graph w).outRun (6 * (j * (w * w) + k)) (fin w b) = {6 * (j * w + b) + 1} := by
  ext y
  rw [(graph w).mem_outRun, Finset.mem_singleton]
  constructor
  · rintro ⟨hE, hc⟩
    have hd := decode (R := rel w) hE
    have h1 : 6 * (j * (w * w) + k) % 6 = 0 := by omega
    have h2 : 6 * (j * (w * w) + k) / 6 = j * (w * w) + k := by omega
    rw [h1, h2] at hd
    obtain ⟨a, k', c, ⟨⟨-, hk'⟩, hc'⟩, h⟩ := mem_rel0.mp hd.1
    have h3 : a * (w * w) + k' = j * (w * w) + k := congrArg Prod.fst h
    have h4 : a * w + c = y / 6 := congrArg Prod.snd h
    obtain ⟨h5, -⟩ := radix_inj (a := a) (a' := j) hk' hk h3
    have hy : y = 6 * (a * w + c) + 1 := by omega
    rw [hy, k0 hc'] at hc
    have h6 := fin_inj hc' hb hc
    rw [hy, h5, h6]
  · rintro rfl
    exact ⟨t0 hj hk hb, k0 hb⟩

lemma inRun_walker {j k : ℕ} (hj : j < 4) (hk : k < w * w) :
    (graph w).inRun (6 * (j * (w * w) + k)) (fin w 0) =
      (range (L w)).image (fun u => 6 * ((j * (w * w) + k) * L w + u) + 5) := by
  have hx : j * (w * w) + k < 4 * (w * w) := by
    have := radix_lt (b' := 0) hk hj
    omega
  ext y
  rw [(graph w).mem_inRun, Finset.mem_image]
  constructor
  · rintro ⟨hE, -⟩
    have hd := decode (R := rel w) hE
    have ha : y % 6 = 5 := by omega
    have h2 : 6 * (j * (w * w) + k) / 6 = j * (w * w) + k := by omega
    rw [ha, h2] at hd
    obtain ⟨x, u, ⟨-, hu⟩, h⟩ := mem_rel5.mp hd.1
    have h3 : x * L w + u = y / 6 := congrArg Prod.fst h
    have h4 : x = j * (w * w) + k := congrArg Prod.snd h
    rw [h4] at h3
    refine ⟨u, Finset.mem_range.mpr hu, ?_⟩
    omega
  · rintro ⟨u, hu, rfl⟩
    exact ⟨t5 hx (Finset.mem_range.mp hu), k5 _ _⟩

/-- A walker wedge has local degree `L + 1`. -/
lemma localDeg_walker {j k b : ℕ} (hj : j < 4) (hk : k < w * w) (hb : b < w) :
    (graph w).localDeg (6 * (j * (w * w) + k)) (fin w 0) (fin w b) = L w + 1 := by
  have hinj : Function.Injective (fun u : ℕ => 6 * ((j * (w * w) + k) * L w + u) + 5) := by
    intro a a' h
    have h' : 6 * ((j * (w * w) + k) * L w + a) + 5 = 6 * ((j * (w * w) + k) * L w + a') + 5 :=
      h
    omega
  unfold ChainGraph.localDeg
  rw [inRun_walker hj hk, outRun_walker hj hk hb, Finset.card_image_of_injective _ hinj,
    Finset.card_range, Finset.card_singleton]

section Walks

variable {D : Finset (ℕ × Fin w × Fin w)} (hD : ∀ p ∈ D, p.1 % 6 = 0) {j k b : ℕ}
  (hj : j < 4) (hk : k < w * w) (hb : b < w)

include hj hk hb in
lemma walk_f1 : (6 * (j * w + b) + 1, fin w b) ∈ (graph w).wf1 (walkerWedge j k b) := by
  unfold ChainGraph.wf1
  exact Finset.mem_image.mpr ⟨6 * (j * w + b) + 1, (graph w).mem_outRun.mpr ⟨t0 hj hk hb, k0 hb⟩,
    rfl⟩

include hD hj hk hb in
lemma walk_f2 {c u : ℕ} (hc : c < w) (hu : u < Q w) :
    (6 * ((c * (4 * w) + (j * w + b)) * Q w + u) + 2, fin w c) ∈
      (graph w).wf2 D (walkerWedge j k b) := by
  unfold ChainGraph.wf2
  rw [ChainGraph.mem_fstep]
  exact ⟨(6 * (j * w + b) + 1, fin w b), walk_f1 hj hk hb, t1 (col_lt hj hb) hc hu,
    k1 (col_lt hj hb) hu, ClosedWalker.notDone hD (by omega) _ _⟩

include hD hj hk hb in
/-- A walker wedge walks exactly the two-step states of its `y1`. -/
theorem wf2_walker : (graph w).wf2 D (walkerWedge j k b) = twoStep w j b := by
  apply Finset.Subset.antisymm
  · intro s hs
    unfold ChainGraph.wf2 at hs
    obtain ⟨s1, hs1, hE, hch, -⟩ := ChainGraph.mem_fstep.mp hs
    unfold ChainGraph.wf1 at hs1
    obtain ⟨y, hy, hys⟩ := Finset.mem_image.mp hs1
    rw [outRun_walker hj hk hb, Finset.mem_singleton] at hy
    have hs1y : s1.1 = 6 * (j * w + b) + 1 := by rw [← hys, hy]
    rw [hs1y] at hE hch
    have hd := decode (R := rel w) hE
    have h1 : (6 * (j * w + b) + 1) % 6 = 1 := by omega
    have h2 : (6 * (j * w + b) + 1) / 6 = j * w + b := by omega
    rw [h1, h2] at hd
    obtain ⟨a, c, u, ⟨⟨-, hc⟩, hu⟩, he⟩ := mem_rel1.mp hd.1
    have he1 : a = j * w + b := congrArg Prod.fst he
    have he2 : (c * (4 * w) + a) * Q w + u = s.1 / 6 := congrArg Prod.snd he
    have hs6 : s.1 % 6 = 2 := by omega
    have hs' : s.1 = 6 * ((c * (4 * w) + (j * w + b)) * Q w + u) + 2 := by
      rw [← he1]
      omega
    rw [hs', k1 (col_lt hj hb) hu] at hch
    refine Finset.mem_image.mpr ⟨(c, u), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hc, Finset.mem_range.mpr hu⟩, ?_⟩
    exact Prod.ext hs'.symm hch
  · intro s hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hc, hu⟩ := Finset.mem_product.mp hx
    rw [Finset.mem_range] at hc hu
    exact walk_f2 hD hj hk hb hc hu

include hD hj hk hb in
lemma walk_first :
    (6 * ((j * w + b) * Q w) + 2, fin w 0) ∈ (graph w).wf2 D (walkerWedge j k b) := by
  have h := walk_f2 (c := 0) (u := 0) hD hj hk hb (NeZero.pos w) Q_pos
  simpa using h

include hD hj hk hb in
lemma walk_f3 : (6 * j + 3, fin w 0) ∈ (graph w).wf3 D (walkerWedge j k b) := by
  unfold ChainGraph.wf3
  rw [ChainGraph.mem_fstep]
  exact ⟨_, walk_first hD hj hk hb, t2 hj hb, k2 _ _, ClosedWalker.notDone hD (by omega) _ _⟩

include hj hk in
lemma walk_b1 :
    (6 * ((j * (w * w) + k) * L w + 0) + 5, fin w 0) ∈ (graph w).wb1 (walkerWedge j k b) := by
  have hx : j * (w * w) + k < 4 * (w * w) := by
    have := radix_lt (b' := 0) hk hj
    omega
  unfold ChainGraph.wb1
  exact Finset.mem_image.mpr ⟨_, (graph w).mem_inRun.mpr ⟨t5 hx L_pos, k5 _ _⟩, rfl⟩

include hD hj hk in
lemma walk_b2 : (6 * j + 4, fin w 0) ∈ (graph w).wb2 D (walkerWedge j k b) := by
  unfold ChainGraph.wb2
  rw [ChainGraph.mem_bstep]
  exact ⟨_, walk_b1 hj hk, t4 hj hk, k4 _ _, ClosedWalker.notDone hD (by omega) _ _⟩

include hD hj hk in
lemma walk_b3 : (6 * j + 3, fin w 0) ∈ (graph w).wb3 D (walkerWedge j k b) := by
  unfold ChainGraph.wb3
  rw [ChainGraph.mem_bstep]
  exact ⟨_, walk_b2 hD hj hk, t3 hj, k3 _ _, ClosedWalker.notDone hD (by omega) _ _⟩

include hD hj hk hb in
lemma walk_meet : 6 * j + 3 ∈ (graph w).meetVals D (walkerWedge j k b) :=
  Finset.mem_image.mpr ⟨_, ChainGraph.mem_products (walk_f3 hD hj hk hb) (walk_b3 hD hj hk)
    (ClosedWalker.notDone hD (by omega) _ _), rfl⟩

include hD hj hk hb in
/-- Only one of a walker wedge's two-step states is useful: the first value of its `y1`'s run in
chain 0, which goes on to the block's meeting value. -/
theorem usefulF_walker :
    (graph w).usefulF D (walkerWedge j k b) = {(6 * ((j * w + b) * Q w) + 2, fin w 0)} := by
  apply Finset.Subset.antisymm
  · intro s hs
    unfold ChainGraph.usefulF at hs
    obtain ⟨hs2, e, he, he1, -, -⟩ := Finset.mem_filter.mp hs
    rw [wf2_walker hD hj hk hb] at hs2
    obtain ⟨⟨c, u⟩, hcu, rfl⟩ := Finset.mem_image.mp hs2
    simp only [Finset.mem_product, Finset.mem_range] at hcu
    have he' : (e.1, e.2) ∈ (graph w).E := he
    have he1' : e.1 = 6 * ((c * (4 * w) + (j * w + b)) * Q w + u) + 2 := he1
    have hd := decode (R := rel w) he'
    have h2 : e.1 % 6 = 2 := by rw [he1']; omega
    rw [h2] at hd
    obtain ⟨j', b', ⟨hj', hb'⟩, h⟩ := mem_rel2.mp hd.1
    have h3 : (j' * w + b') * Q w = e.1 / 6 := congrArg Prod.fst h
    have h4 : (j' * w + b') * Q w + 0 = (c * (4 * w) + (j * w + b)) * Q w + u := by
      rw [he1'] at h3
      omega
    obtain ⟨h5, h6⟩ := radix_inj (a := j' * w + b') (a' := c * (4 * w) + (j * w + b)) Q_pos
      hcu.2 h4
    have hcol := col_lt hj' hb'
    have hc0 : c = 0 := by
      by_contra hc
      have : 4 * w ≤ c * (4 * w) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    subst hc0
    rw [Finset.mem_singleton]
    simp only [Nat.zero_mul, Nat.zero_add, ← h6, Nat.add_zero]
  · intro s hs
    rw [Finset.mem_singleton] at hs
    subst hs
    unfold ChainGraph.usefulF
    refine Finset.mem_filter.mpr ⟨walk_first hD hj hk hb, _, t2 hj hb, rfl, ?_,
      walk_meet hD hj hk hb⟩
    rw [k2]
    exact ClosedWalker.notDone hD (by omega) _ _

end Walks

omit [NeZero w] in
lemma in1 (y : ℕ) : ((rel w 0).filter (fun t => t.2 = y)).card ≤ w * w := by
  have hsub : (rel w 0).filter (fun t => t.2 = y) ⊆
      (range (w * w)).image (fun k => ((y / w) * (w * w) + k, y)) := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
    obtain ⟨a, k, c, ⟨⟨-, hk⟩, hc⟩, rfl⟩ := mem_rel0.mp ht1
    have h1 : (a * w + c) / w = a := radix_div hc
    simp only at ht2
    rw [ht2] at h1
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, by rw [h1, ht2]⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range (w * w)).card := Finset.card_image_le
    _ = w * w := Finset.card_range _

lemma out1 {v : ℕ} (hv : v % 6 = 1) (b : Fin w) : ((graph w).outRun v b).card ≤ Q w := by
  have hsub : (graph w).outRun v b ⊆
      (range (Q w)).image (fun u => 6 * ((b.val * (4 * w) + v / 6) * Q w + u) + 2) := by
    intro z hz
    obtain ⟨hE, hc⟩ := (graph w).mem_outRun.mp hz
    have hd := decode (R := rel w) hE
    rw [hv] at hd
    obtain ⟨a, c, u, ⟨⟨ha, hc'⟩, hu⟩, h⟩ := mem_rel1.mp hd.1
    have h1 : a = v / 6 := congrArg Prod.fst h
    have h2 : (c * (4 * w) + a) * Q w + u = z / 6 := congrArg Prod.snd h
    have hv' : v = 6 * a + 1 := by omega
    have hz : z = 6 * ((c * (4 * w) + a) * Q w + u) + 2 := by omega
    rw [hv', hz, k1 ha hu] at hc
    have hb : b.val = c := by
      rw [← hc]
      simp only [fin]
      exact Nat.mod_eq_of_lt hc'
    refine Finset.mem_image.mpr ⟨u, Finset.mem_range.mpr hu, ?_⟩
    rw [hb, ← h1, hz]
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range (Q w)).card := Finset.card_image_le
    _ = Q w := Finset.card_range _

omit [NeZero w] in
lemma in2 (y : ℕ) : ((rel w 1).filter (fun t => t.2 = y)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro t ht t' ht'
  obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht1', ht2'⟩ := Finset.mem_filter.mp ht'
  obtain ⟨a, c, u, ⟨⟨ha, -⟩, hu⟩, rfl⟩ := mem_rel1.mp ht1
  obtain ⟨a', c', u', ⟨⟨ha', -⟩, hu'⟩, rfl⟩ := mem_rel1.mp ht1'
  simp only at ht2 ht2'
  obtain ⟨h1, h2⟩ := radix_inj (a := c * (4 * w) + a) (a' := c' * (4 * w) + a') hu hu'
    (by omega)
  obtain ⟨-, h4⟩ := radix_inj (a := c) (a' := c') ha ha' h1
  rw [h1, h2, h4]

lemma out2 (y : ℕ) : ((rel w 2).filter (fun t => t.1 = y)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro t ht t' ht'
  obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht1', ht2'⟩ := Finset.mem_filter.mp ht'
  obtain ⟨j, b, ⟨-, hb⟩, rfl⟩ := mem_rel2.mp ht1
  obtain ⟨j', b', ⟨-, hb'⟩, rfl⟩ := mem_rel2.mp ht1'
  simp only at ht2 ht2'
  have h1 : j * w + b = j' * w + b' := Nat.eq_of_mul_eq_mul_right Q_pos (ht2.trans ht2'.symm)
  obtain ⟨h2, h3⟩ := radix_inj (a := j) (a' := j') hb hb' h1
  rw [h2, h3]

omit [NeZero w] in
lemma in3 (y : ℕ) : ((rel w 2).filter (fun t => t.2 = y)).card ≤ w := by
  have hsub : (rel w 2).filter (fun t => t.2 = y) ⊆
      (range w).image (fun b => ((y * w + b) * Q w, y)) := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
    obtain ⟨j, b, ⟨-, hb⟩, rfl⟩ := mem_rel2.mp ht1
    simp only at ht2
    exact Finset.mem_image.mpr ⟨b, Finset.mem_range.mpr hb, by rw [ht2]⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range w).card := Finset.card_image_le
    _ = w := Finset.card_range _

omit [NeZero w] in
lemma out3 (y : ℕ) : ((rel w 3).filter (fun t => t.1 = y)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro t ht t' ht'
  obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht1', ht2'⟩ := Finset.mem_filter.mp ht'
  obtain ⟨j, -, rfl⟩ := mem_rel3.mp ht1
  obtain ⟨j', -, rfl⟩ := mem_rel3.mp ht1'
  simp only at ht2 ht2'
  rw [ht2, ht2']

omit [NeZero w] in
lemma in4 (y : ℕ) : ((rel w 3).filter (fun t => t.2 = y)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro t ht t' ht'
  obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht1', ht2'⟩ := Finset.mem_filter.mp ht'
  obtain ⟨j, -, rfl⟩ := mem_rel3.mp ht1
  obtain ⟨j', -, rfl⟩ := mem_rel3.mp ht1'
  simp only at ht2 ht2'
  rw [ht2, ht2']

omit [NeZero w] in
lemma out4 (j : ℕ) : ((rel w 4).filter (fun t => t.1 = j)).card ≤ w * w := by
  have hsub : (rel w 4).filter (fun t => t.1 = j) ⊆
      (range (w * w)).image (fun k => (j, (j * (w * w) + k) * L w)) := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
    obtain ⟨j', k, ⟨-, hk⟩, rfl⟩ := mem_rel4.mp ht1
    simp only at ht2
    exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, by rw [ht2]⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range (w * w)).card := Finset.card_image_le
    _ = w * w := Finset.card_range _

lemma in5 (v : ℕ) : ((rel w 4).filter (fun t => t.2 = v)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro t ht t' ht'
  obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht1', ht2'⟩ := Finset.mem_filter.mp ht'
  obtain ⟨j, k, ⟨-, hk⟩, rfl⟩ := mem_rel4.mp ht1
  obtain ⟨j', k', ⟨-, hk'⟩, rfl⟩ := mem_rel4.mp ht1'
  simp only at ht2 ht2'
  have h1 := Nat.eq_of_mul_eq_mul_right L_pos (ht2.trans ht2'.symm)
  obtain ⟨h2, h3⟩ := radix_inj (a := j) (a' := j') hk hk' h1
  rw [h2, h3]

omit [NeZero w] in
lemma out5 (v : ℕ) : ((rel w 5).filter (fun t => t.1 = v)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro t ht t' ht'
  obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht1', ht2'⟩ := Finset.mem_filter.mp ht'
  obtain ⟨x, u, ⟨-, hu⟩, rfl⟩ := mem_rel5.mp ht1
  obtain ⟨x', u', ⟨-, hu'⟩, rfl⟩ := mem_rel5.mp ht1'
  simp only at ht2 ht2'
  obtain ⟨h1, h2⟩ := radix_inj (a := x) (a' := x') hu hu' (by omega)
  rw [h1, h2]

/-- Every wedge outside the walkers' domain has local degree at most `L`: the walker wedges' in-runs
of `L` make them the highest. -/
theorem localDeg_le {v : ℕ} (hv : v % 6 ≠ 0) (a b : Fin w) : (graph w).localDeg v a b ≤ L w := by
  have hin : ((graph w).inRun v a).card ≤ (graph w).indeg v := by
    rw [← (graph w).sum_card_inRun v]
    exact Finset.single_le_sum (f := fun c => ((graph w).inRun v c).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  have hout : ((graph w).outRun v b).card ≤ (graph w).outdeg v := by
    rw [← (graph w).sum_card_outRun v]
    exact Finset.single_le_sum (f := fun c => ((graph w).outRun v c).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
  rw [indeg_eq] at hin
  rw [outdeg_eq] at hout
  have hLQ : L w = w * w + Q w := rfl
  have hQ : 4 * w ≤ Q w := by unfold Q; omega
  have hw := NeZero.pos w
  have hww : 1 ≤ w * w := Nat.mul_pos hw hw
  unfold ChainGraph.localDeg
  have h6 : v % 6 = 1 ∨ v % 6 = 2 ∨ v % 6 = 3 ∨ v % 6 = 4 ∨ v % 6 = 5 := by omega
  rcases h6 with h | h | h | h | h <;> rw [h] at hin hout <;>
    simp only [Nat.reduceAdd, Nat.reduceMod] at hin hout
  · have h1 := in1 (w := w) (v / 6)
    have h2 := out1 h b
    omega
  · have h1 := in2 (w := w) (v / 6)
    have h2 := out2 (w := w) (v / 6)
    omega
  · have h1 := in3 (w := w) (v / 6)
    have h2 := out3 (w := w) (v / 6)
    omega
  · have h1 := in4 (w := w) (v / 6)
    have h2 := out4 (w := w) (v / 6)
    omega
  · have h1 := in5 (w := w) (v / 6)
    have h2 := out5 (w := w) (v / 6)
    omega

/-- The walker wedges: `4 w^2` walkers, one wedge per out-chain. -/
def walkers (w : ℕ) [NeZero w] : Finset (ℕ × Fin w × Fin w) :=
  ((range 4 ×ˢ range (w * w)) ×ˢ range w).image (fun x => walkerWedge x.1.1 x.1.2 x.2)

theorem card_walkers : (walkers w).card = 4 * (w * w) * w := by
  unfold walkers
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_product, Finset.card_range,
    Finset.card_range, Finset.card_range]
  intro x hx y hy hxy
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
  simp only [walkerWedge, Prod.mk.injEq] at hxy
  obtain ⟨h1, -, h3⟩ := hxy
  obtain ⟨h4, h5⟩ := radix_inj (a := x.1.1) (a' := y.1.1) hx.1.2 hy.1.2 (by omega)
  exact Prod.ext (Prod.ext h4 h5) (fin_inj hx.2 hy.2 h3)

/-- In an order non-increasing in local degree, every wedge done before a walker wedge is at a
walker. -/
lemma done_at_walkers {H : Finset (ℕ × Fin w × Fin w)} {pos : ℕ × Fin w × Fin w → ℕ}
    (hH : walkers w ⊆ H)
    (hmono : ∀ q ∈ H, ∀ q' ∈ H, pos q < pos q' →
      (graph w).localDeg q'.1 q'.2.1 q'.2.2 ≤ (graph w).localDeg q.1 q.2.1 q.2.2)
    {q : ℕ × Fin w × Fin w} (hq : q ∈ walkers w) :
    ∀ p ∈ H.filter (fun p => pos p < pos q), p.1 % 6 = 0 := by
  intro p hp
  obtain ⟨hpH, hpq⟩ := Finset.mem_filter.mp hp
  have h1 := hmono p hpH q (hH hq) hpq
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
  simp only [Finset.mem_product, Finset.mem_range] at hx
  have h1' : (graph w).localDeg (6 * (x.1.1 * (w * w) + x.1.2)) (fin w 0) (fin w x.2) ≤
      (graph w).localDeg p.1 p.2.1 p.2.2 := h1
  rw [localDeg_walker hx.1.1 hx.1.2 hx.2] at h1'
  by_contra hne
  have h3 := localDeg_le hne p.2.1 p.2.2
  omega

/-- Theorem K's bound attained: in any order of a set `H` of wedges holding the walker wedges,
non-increasing in local degree, the walker wedges walk exactly `4 w^4 Q` two-step states. -/
theorem twoStep_in_order (H : Finset (ℕ × Fin w × Fin w)) (pos : ℕ × Fin w × Fin w → ℕ)
    (hH : walkers w ⊆ H)
    (hmono : ∀ q ∈ H, ∀ q' ∈ H, pos q < pos q' →
      (graph w).localDeg q'.1 q'.2.1 q'.2.2 ≤ (graph w).localDeg q.1 q.2.1 q.2.2) :
    ∑ q ∈ walkers w, ((graph w).wf2 (H.filter (fun p => pos p < pos q)) q).card =
      4 * (w * w) * w * (w * Q w) := by
  have hterm : ∀ q ∈ walkers w,
      ((graph w).wf2 (H.filter (fun p => pos p < pos q)) q).card = w * Q w := by
    intro q hq
    have hD := done_at_walkers hH hmono hq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
    simp only [Finset.mem_product, Finset.mem_range] at hx
    rw [wf2_walker hD hx.1.1 hx.1.2 hx.2, card_twoStep]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_walkers, smul_eq_mul]

/-- In any such order, each walker wedge has exactly one useful two-step state. -/
theorem usefulF_in_order {H : Finset (ℕ × Fin w × Fin w)} {pos : ℕ × Fin w × Fin w → ℕ}
    (hH : walkers w ⊆ H)
    (hmono : ∀ q ∈ H, ∀ q' ∈ H, pos q < pos q' →
      (graph w).localDeg q'.1 q'.2.1 q'.2.2 ≤ (graph w).localDeg q.1 q.2.1 q.2.2)
    {q : ℕ × Fin w × Fin w} (hq : q ∈ walkers w) :
    ((graph w).usefulF (H.filter (fun p => pos p < pos q)) q).card = 1 := by
  have hD := done_at_walkers hH hmono hq
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
  simp only [Finset.mem_product, Finset.mem_range] at hx
  rw [usefulF_walker hD hx.1.1 hx.1.2 hx.2, Finset.card_singleton]

/-- A bound on every raw value of the walker family. -/
def bound (w : ℕ) : ℕ := 4 * (w * w) * L w + 4 * w * Q w + 4 * w + 4

/-- The walker family's hexagons as raw value tuples: closed walks through its six relations. -/
def hexagons (w : ℕ) : Finset (Fin 6 → ℕ) :=
  FlatCycles.cycles 6 (by norm_num) (range (bound w)) (rel w)

omit [NeZero w] in
lemma mem_hexagons {x : Fin 6 → ℕ} :
    x ∈ hexagons w ↔ (∀ i, x i < bound w) ∧ (x 0, x 1) ∈ rel w 0 ∧ (x 1, x 2) ∈ rel w 1 ∧
      (x 2, x 3) ∈ rel w 2 ∧ (x 3, x 4) ∈ rel w 3 ∧ (x 4, x 5) ∈ rel w 4 ∧
      (x 5, x 0) ∈ rel w 5 := by
  unfold hexagons FlatCycles.cycles
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  simp only [Finset.mem_range]
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨hx, h 0, h 1, h 2, h 3, h 4, h 5⟩
  · rintro ⟨hx, h0, h1, h2, h3, h4, h5⟩
    refine ⟨hx, fun i => ?_⟩
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5

/-- The hexagon of walker `j w^2 + k` and out-chain `b`, `x = ((j, k), b)`: through its `y1`'s
first two-step state, the block's meeting value and `x4`, and its in-run's first value. -/
def hex (w : ℕ) (x : (ℕ × ℕ) × ℕ) : Fin 6 → ℕ :=
  ![x.1.1 * (w * w) + x.1.2, x.1.1 * w + x.2, (x.1.1 * w + x.2) * Q w, x.1.1, x.1.1,
    (x.1.1 * (w * w) + x.1.2) * L w]

/-- The hexagons are exactly one per walker and out-chain. -/
theorem hexagons_eq : hexagons w = ((range 4 ×ˢ range (w * w)) ×ˢ range w).image (hex w) := by
  have hw := NeZero.pos w
  ext x
  rw [mem_hexagons, Finset.mem_image]
  constructor
  · rintro ⟨-, h0, h1, h2, h3, h4, h5⟩
    obtain ⟨a, k, c0, ⟨⟨ha, hk⟩, hc0⟩, e0⟩ := mem_rel0.mp h0
    obtain ⟨y, c, u, ⟨⟨hy, hc⟩, hu⟩, e1⟩ := mem_rel1.mp h1
    obtain ⟨j, b, ⟨hj, hb⟩, e2⟩ := mem_rel2.mp h2
    obtain ⟨j', -, e3⟩ := mem_rel3.mp h3
    obtain ⟨j'', k'', ⟨-, hk''⟩, e4⟩ := mem_rel4.mp h4
    obtain ⟨x', u', ⟨-, hu'⟩, e5⟩ := mem_rel5.mp h5
    have x0 : a * (w * w) + k = x 0 := congrArg Prod.fst e0
    have x1 : a * w + c0 = x 1 := congrArg Prod.snd e0
    have x1' : y = x 1 := congrArg Prod.fst e1
    have x2 : (c * (4 * w) + y) * Q w + u = x 2 := congrArg Prod.snd e1
    have x2' : (j * w + b) * Q w = x 2 := congrArg Prod.fst e2
    have x3 : j = x 3 := congrArg Prod.snd e2
    have x3' : j' = x 3 := congrArg Prod.fst e3
    have x4 : j' = x 4 := congrArg Prod.snd e3
    have x4' : j'' = x 4 := congrArg Prod.fst e4
    have x5 : (j'' * (w * w) + k'') * L w = x 5 := congrArg Prod.snd e4
    have x5' : x' * L w + u' = x 5 := congrArg Prod.fst e5
    have x0' : x' = x 0 := congrArg Prod.snd e5
    obtain ⟨h21, h22⟩ := radix_inj (a := j * w + b) (a' := c * (4 * w) + y) Q_pos hu
      (by omega)
    have hcol := col_lt hj hb
    have hc' : c = 0 := by
      by_contra hcne
      have : 4 * w ≤ c * (4 * w) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    subst hc'
    obtain ⟨h11, h12⟩ := radix_inj (a := a) (a' := j) hc0 hb (by omega)
    obtain ⟨h51, -⟩ := radix_inj (a := x') (a' := j'' * (w * w) + k'') hu' L_pos (by omega)
    obtain ⟨h53, h54⟩ := radix_inj (a := a) (a' := j'') hk hk'' (by omega)
    refine ⟨((a, k), c0), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨⟨ha, hk⟩, hc0⟩
    · funext t
      fin_cases t
      · exact x0
      · exact x1
      · change (a * w + c0) * Q w = x 2
        rw [h11, h12]
        exact x2'
      · change a = x 3
        omega
      · change a = x 4
        omega
      · change (a * (w * w) + k) * L w = x 5
        rw [h53, h54]
        exact x5
  · rintro ⟨⟨⟨j, k⟩, b⟩, hx, rfl⟩
    simp only [Finset.mem_product, Finset.mem_range] at hx
    obtain ⟨⟨hj, hk⟩, hb⟩ := hx
    have hcol := col_lt hj hb
    have hx0 : j * (w * w) + k < 4 * (w * w) := by
      have := radix_lt (b' := 0) hk hj
      omega
    have e1 : (j * w + b) * Q w < 4 * w * Q w := Nat.mul_lt_mul_of_pos_right hcol Q_pos
    have e2 : (j * (w * w) + k) * L w < 4 * (w * w) * L w := Nat.mul_lt_mul_of_pos_right hx0 L_pos
    have e3 : j * (w * w) + k ≤ (j * (w * w) + k) * L w := Nat.le_mul_of_pos_right _ L_pos
    refine ⟨fun t => ?_, mem_rel0.mpr ⟨j, k, b, ⟨⟨hj, hk⟩, hb⟩, rfl⟩,
      mem_rel1.mpr ⟨j * w + b, 0, 0, ⟨⟨hcol, hw⟩, Q_pos⟩, by simp [hex]⟩,
      mem_rel2.mpr ⟨j, b, ⟨hj, hb⟩, rfl⟩, mem_rel3.mpr ⟨j, hj, rfl⟩,
      mem_rel4.mpr ⟨j, k, ⟨hj, hk⟩, rfl⟩,
      mem_rel5.mpr ⟨j * (w * w) + k, 0, ⟨hx0, L_pos⟩, by simp [hex]⟩⟩
    unfold bound
    fin_cases t <;> simp [hex] <;> omega

/-- The walker family has exactly `4 w^3` hexagons. -/
theorem card_hexagons : (hexagons w).card = 4 * (w * w) * w := by
  rw [hexagons_eq, Finset.card_image_of_injOn, Finset.card_product, Finset.card_product,
    Finset.card_range, Finset.card_range, Finset.card_range]
  intro a ha a' ha' h
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at ha ha'
  have h0 : a.1.1 * (w * w) + a.1.2 = a'.1.1 * (w * w) + a'.1.2 := congrFun h 0
  have h1 : a.1.1 * w + a.2 = a'.1.1 * w + a'.2 := congrFun h 1
  obtain ⟨h2, h3⟩ := radix_inj (a := a.1.1) (a' := a'.1.1) ha.1.2 ha'.1.2 h0
  obtain ⟨-, h4⟩ := radix_inj (a := a.1.1) (a' := a'.1.1) ha.2 ha'.2 h1
  exact Prod.ext (Prod.ext h2 h3) h4

/-- Theorem K's bound is attained up to a constant: the walker wedges' two-step states summed,
`4 w^4 Q`, over `w^2 N` tend to `1 / 3` as `w` grows. -/
theorem tendsto_twoStep :
    Tendsto (fun w : ℕ => ((4 * (w * w) * w * (w * (w * w + 4 * w)) : ℕ) : ℝ) /
      ((w : ℝ) ^ 2 * ((12 * w ^ 4 + 36 * w ^ 3 + 4 * w ^ 2 + 4 * w + 4 : ℕ) : ℝ))) atTop
      (𝓝 (1 / 3)) := by
  have hx : Tendsto (fun w : ℕ => (1 : ℝ) / w) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hnum := (tendsto_const_nhds (x := (4 : ℝ))).add ((tendsto_const_nhds (x := (16 : ℝ))).mul hx)
  have hden := ((((tendsto_const_nhds (x := (12 : ℝ))).add
    ((tendsto_const_nhds (x := (36 : ℝ))).mul hx)).add
    ((tendsto_const_nhds (x := (4 : ℝ))).mul (hx.pow 2))).add
    ((tendsto_const_nhds (x := (4 : ℝ))).mul (hx.pow 3))).add
    ((tendsto_const_nhds (x := (4 : ℝ))).mul (hx.pow 4))
  have h : Tendsto (fun w : ℕ => (4 + 16 * ((1 : ℝ) / w)) /
      (12 + 36 * ((1 : ℝ) / w) + 4 * ((1 : ℝ) / w) ^ 2 + 4 * ((1 : ℝ) / w) ^ 3 +
        4 * ((1 : ℝ) / w) ^ 4)) atTop (𝓝 (1 / 3)) := by
    have := hnum.div hden (by norm_num)
    have hv : ((4 + 16 * 0) / (12 + 36 * 0 + 4 * 0 ^ 2 + 4 * 0 ^ 3 + 4 * 0 ^ 4) : ℝ) = 1 / 3 := by
      norm_num
    rw [hv] at this
    exact this
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with w hw
  have hw0 : (w : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ w := by exact_mod_cast hw
    linarith
  have e1 : ((4 * (w * w) * w * (w * (w * w + 4 * w)) : ℕ) : ℝ) / (w : ℝ) ^ 6 =
      4 + 16 * ((1 : ℝ) / w) := by
    push_cast
    field_simp
    ring
  have e2 : (w : ℝ) ^ 2 * ((12 * w ^ 4 + 36 * w ^ 3 + 4 * w ^ 2 + 4 * w + 4 : ℕ) : ℝ) /
      (w : ℝ) ^ 6 = 12 + 36 * ((1 : ℝ) / w) + 4 * ((1 : ℝ) / w) ^ 2 + 4 * ((1 : ℝ) / w) ^ 3 +
        4 * ((1 : ℝ) / w) ^ 4 := by
    push_cast
    field_simp
  rw [← e1, ← e2, div_div_div_cancel_right₀ (pow_ne_zero 6 hw0)]

end PlainWalker

end BaseMonoidLattice
