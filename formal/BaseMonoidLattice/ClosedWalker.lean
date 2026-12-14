/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.WedgePhase

/-!
# R10: the wedge phase's useful two-step states are not `O(w N)`

`docs/MULTI_BASE_LATTICE.md`, refutation R10, on `closed_walker_instance(w)` of
`tools/multi_base/multi_base_hexagon_probe.py`, four blocks, with the chain cover stated directly
in place of the dead-end sentinels that steer the checker's greedy cover. Walker `x0 = j w^2 + k`
of block `j` has an in-run of `L = 2 w^2 + 4 w` and steps to `y1 = j w + b` in each chain `b`;
`y1` runs in chain `c` over the `Q = w^2 + 4 w` values of group `g = c (4 w) + y1`, each closing at
the meeting value `g`; `g` goes to the block's `x4 = j`, which reaches the first value of each
walker's in-run. Every walker wedge has local degree `L + 1` and every other wedge at most `L`, so
the walker wedges come first in any order non-increasing in local degree, and none of them is on
another's walks. Each finds all `w Q` two-step states of its `y1` useful, and its one backward
two-step state: at least `4 w^3 (w Q + 1)` useful states against `N = 16 w^4 + 52 w^3 + 8 w^2`.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ClosedWalker

open SixDomains

/-- A `y1`'s run in each chain, `R - K = w^2 + 4 w`. -/
def Q (w : ℕ) : ℕ := w * w + 4 * w

/-- A walker's in-run, `R = 2 w^2 + 4 w`. -/
def L (w : ℕ) : ℕ := w * w + Q w

/-- Relation `i` of the closed walker family with four blocks. -/
def rel (w : ℕ) : ℕ → Finset (ℕ × ℕ)
  | 0 => ((range 4 ×ˢ range (w * w)) ×ˢ range w).image
      (fun x => (x.1.1 * (w * w) + x.1.2, x.1.1 * w + x.2))
  | 1 => ((range (4 * w) ×ˢ range w) ×ˢ range (Q w)).image
      (fun x => (x.1.1, (x.1.2 * (4 * w) + x.1.1) * Q w + x.2))
  | 2 => (range (w * (4 * w)) ×ˢ range (Q w)).image (fun x => (x.1 * Q w + x.2, x.1))
  | 3 => ((range w ×ˢ range 4) ×ˢ range w).image
      (fun x => (x.1.1 * (4 * w) + (x.1.2 * w + x.2), x.1.2))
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
    ∃ a b, (a < w * (4 * w) ∧ b < Q w) ∧ (a * Q w + b, a) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel3 {w : ℕ} {t : ℕ × ℕ} : t ∈ rel w 3 ↔
    ∃ a b c, ((a < w ∧ b < 4) ∧ c < w) ∧ (a * (4 * w) + (b * w + c), b) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel4 {w : ℕ} {t : ℕ × ℕ} : t ∈ rel w 4 ↔
    ∃ a b, (a < 4 ∧ b < w * w) ∧ (a, (a * (w * w) + b) * L w) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel5 {w : ℕ} {t : ℕ × ℕ} : t ∈ rel w 5 ↔
    ∃ a b, (a < 4 * (w * w) ∧ b < L w) ∧ (a * L w + b, a) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma col_lt {w j b : ℕ} (hj : j < 4) (hb : b < w) : j * w + b < 4 * w := by
  calc j * w + b < j * w + w := by omega
    _ = (j + 1) * w := by ring
    _ ≤ 4 * w := Nat.mul_le_mul_right w hj

variable (w : ℕ) [NeZero w]

/-- `x` read as a chain, modulo `w`. -/
def fin (x : ℕ) : Fin w := ⟨x % w, Nat.mod_lt _ (NeZero.pos w)⟩

/-- The chains: relation 0 by the walker's column `b`, relations 1 and 3 by the group's chain
`c`, every other relation one chain. -/
def ch : ℕ → ℕ × ℕ → Fin w
  | 0, t => fin w t.2
  | 1, t => fin w (t.2 / Q w / (4 * w))
  | 3, t => fin w (t.1 / (4 * w))
  | _, _ => fin w 0

variable {w}

lemma fin_inj {x y : ℕ} (hx : x < w) (hy : y < w) (h : fin w x = fin w y) : x = y := by
  have h' := congrArg Fin.val h
  simp only [fin] at h'
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h'

lemma ch_rel0 {a b c : ℕ} (hc : c < w) : ch w 0 (a, b * w + c) = fin w c := by
  simp only [ch, fin]
  congr 1
  rw [radix_mod hc, Nat.mod_eq_of_lt hc]

lemma ch_rel1 {a b c : ℕ} (ha : a < 4 * w) (hc : c < Q w) :
    ch w 1 (a, (b * (4 * w) + a) * Q w + c) = fin w b := by
  simp only [ch]
  rw [radix_div hc, radix_div ha]

lemma ch_rel3 {a b c : ℕ} (hb : b < 4) (hc : c < w) :
    ch w 3 (a * (4 * w) + (b * w + c), b) = fin w a := by
  simp only [ch]
  rw [radix_div (col_lt hb hc)]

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
  · obtain ⟨g, u, ⟨hg, hu⟩, rfl⟩ := mem_rel2.mp ht
    obtain ⟨g', u', ⟨hg', hu'⟩, rfl⟩ := mem_rel2.mp ht'
    dsimp only
    rcases lt_trichotomy g g' with h1 | rfl | h1
    · exact Or.inl ⟨(radix_lt (b' := u') hu h1).le, h1.le⟩
    · omega
    · exact Or.inr ⟨(radix_lt (b' := u) hu' h1).le, h1.le⟩
  · obtain ⟨c, j, b, ⟨⟨hc, hj⟩, hb⟩, rfl⟩ := mem_rel3.mp ht
    obtain ⟨c', j', b', ⟨⟨hc', hj'⟩, hb'⟩, rfl⟩ := mem_rel3.mp ht'
    rw [ch_rel3 hj hb, ch_rel3 hj' hb'] at h
    have hcc := fin_inj hc hc' h
    subst hcc
    dsimp only
    rcases lt_trichotomy j j' with h1 | rfl | h1
    · have e1 := radix_lt (b' := b') hb h1
      exact Or.inl ⟨by omega, h1.le⟩
    · omega
    · have e1 := radix_lt (b' := b) hb' h1
      exact Or.inr ⟨by omega, h1.le⟩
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

/-- The closed walker family as a chain graph with `w` chains. -/
abbrev graph (w : ℕ) [NeZero w] : ChainGraph ℕ ℕ w := SixDomains.graph (ch w) (ch_chain w)

/-- `N = 16 w^4 + 52 w^3 + 8 w^2`. -/
theorem card_N : (graph w).E.card = 16 * w ^ 4 + 52 * w ^ 3 + 8 * w ^ 2 := by
  change (E (rel w)).card = _
  rw [card_E]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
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
    have hw := NeZero.pos w
    have h4 : x.1.2 = y.1.2 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < 4 * w)
      (by omega)
    exact Prod.ext (Prod.ext h3 h4) h2
  have c2 : (rel w 2).card = w * (4 * w) * Q w := by
    simp only [rel]
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    have h1 := hxy.2
    rw [h1] at hxy
    exact Prod.ext h1 (by omega)
  have c3 : (rel w 3).card = w * 4 * w := by
    simp only [rel]
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_product, Finset.card_range,
      Finset.card_range]
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := radix_inj (a := x.1.1) (a' := y.1.1) (col_lt hx.1.2 hx.2)
      (col_lt hy.1.2 hy.2) hxy.1
    have h3 := hxy.2
    rw [h3] at h2
    exact Prod.ext (Prod.ext h1 h3) (by omega)
  have c4 : (rel w 4).card = 4 * (w * w) := by
    simp only [rel]
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    have h1 := hxy.1
    rw [h1] at hxy
    have hL : 0 < L w := by
      have := NeZero.pos w
      unfold L Q
      omega
    have h2 := Nat.eq_of_mul_eq_mul_right hL hxy.2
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

omit [NeZero w] in
lemma group_lt {c y : ℕ} (hc : c < w) (hy : y < 4 * w) : c * (4 * w) + y < w * (4 * w) := by
  calc c * (4 * w) + y < c * (4 * w) + 4 * w := by omega
    _ = (c + 1) * (4 * w) := by ring
    _ ≤ w * (4 * w) := Nat.mul_le_mul_right _ hc

lemma Q_pos : 0 < Q w := by
  have := NeZero.pos w
  unfold Q
  omega

lemma L_pos : 0 < L w := by
  have := NeZero.pos w
  unfold L Q
  omega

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

lemma t2 {g u : ℕ} (hg : g < w * (4 * w)) (hu : u < Q w) :
    (6 * (g * Q w + u) + 2, 6 * g + 3) ∈ (graph w).E := by
  change _ ∈ E (rel w)
  simpa using mem_E_of (R := rel w) (i := 2) (a := g * Q w + u) (b := g)
    (by norm_num) (mem_rel2.mpr ⟨g, u, ⟨hg, hu⟩, rfl⟩)

lemma t3 {c j b : ℕ} (hc : c < w) (hj : j < 4) (hb : b < w) :
    (6 * (c * (4 * w) + (j * w + b)) + 3, 6 * j + 4) ∈ (graph w).E := by
  change _ ∈ E (rel w)
  simpa using mem_E_of (R := rel w) (i := 3) (a := c * (4 * w) + (j * w + b)) (b := j)
    (by norm_num) (mem_rel3.mpr ⟨c, j, b, ⟨⟨hc, hj⟩, hb⟩, rfl⟩)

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

lemma k2 (g u : ℕ) : (graph w).chainOf (6 * (g * Q w + u) + 2, 6 * g + 3) = fin w 0 := by
  rw [chainOf_eq]
  have h1 : (6 * (g * Q w + u) + 2) % 6 = 2 := by omega
  simp only [h1]
  rfl

lemma k3 {c j b : ℕ} (hj : j < 4) (hb : b < w) :
    (graph w).chainOf (6 * (c * (4 * w) + (j * w + b)) + 3, 6 * j + 4) = fin w c := by
  rw [chainOf_eq]
  have h1 : (6 * (c * (4 * w) + (j * w + b)) + 3) % 6 = 3 := by omega
  have h2 : (6 * (c * (4 * w) + (j * w + b)) + 3) / 6 = c * (4 * w) + (j * w + b) := by omega
  have h3 : (6 * j + 4) / 6 = j := by omega
  simp only [h1, h2, h3]
  exact ch_rel3 hj hb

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

section Walks

variable {D : Finset (ℕ × Fin w × Fin w)} (hD : ∀ p ∈ D, p.1 % 6 = 0) {j k b : ℕ}
  (hj : j < 4) (hk : k < w * w) (hb : b < w)

omit [NeZero w] in
include hD in
lemma notDone {v : ℕ} (hv : v % 6 ≠ 0) (c c' : Fin w) : (v, c, c') ∉ D := fun h => hv (hD _ h)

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
    k1 (col_lt hj hb) hu, notDone hD (by omega) _ _⟩

include hD hj hk hb in
lemma walk_f3 {c : ℕ} (hc : c < w) :
    (6 * (c * (4 * w) + (j * w + b)) + 3, fin w 0) ∈ (graph w).wf3 D (walkerWedge j k b) := by
  unfold ChainGraph.wf3
  rw [ChainGraph.mem_fstep]
  exact ⟨(6 * ((c * (4 * w) + (j * w + b)) * Q w + 0) + 2, fin w c),
    walk_f2 hD hj hk hb hc Q_pos, t2 (group_lt hc (col_lt hj hb)) Q_pos, k2 _ _,
    notDone hD (by omega) _ _⟩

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
  exact ⟨_, walk_b1 hj hk, t4 hj hk, k4 _ _, notDone hD (by omega) _ _⟩

include hD hj hk hb in
lemma walk_b3 {c : ℕ} (hc : c < w) :
    (6 * (c * (4 * w) + (j * w + b)) + 3, fin w c) ∈ (graph w).wb3 D (walkerWedge j k b) := by
  unfold ChainGraph.wb3
  rw [ChainGraph.mem_bstep]
  exact ⟨_, walk_b2 hD hj hk, t3 hc hj hb, k3 hj hb, notDone hD (by omega) _ _⟩

include hD hj hk hb in
lemma walk_meet {c : ℕ} (hc : c < w) :
    6 * (c * (4 * w) + (j * w + b)) + 3 ∈ (graph w).meetVals D (walkerWedge j k b) :=
  Finset.mem_image.mpr ⟨_, ChainGraph.mem_products (walk_f3 hD hj hk hb hc)
    (walk_b3 hD hj hk hb hc) (notDone hD (by omega) _ _), rfl⟩

include hD hj hk hb in
/-- Each walker wedge finds all `w Q` two-step states of its `y1` useful, and its one backward
two-step state. -/
theorem useful_walker : w * Q w + 1 ≤ (graph w).useful D (walkerWedge j k b) := by
  have hF : (range w ×ˢ range (Q w)).image
      (fun x => (6 * ((x.1 * (4 * w) + (j * w + b)) * Q w + x.2) + 2, fin w x.1)) ⊆
      (graph w).usefulF D (walkerWedge j k b) := by
    intro s hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hc, hu⟩ := Finset.mem_product.mp hx
    rw [Finset.mem_range] at hc hu
    unfold ChainGraph.usefulF
    refine Finset.mem_filter.mpr ⟨walk_f2 hD hj hk hb hc hu, _,
      t2 (group_lt hc (col_lt hj hb)) hu, rfl, ?_, walk_meet hD hj hk hb hc⟩
    rw [k2]
    exact notDone hD (by omega) _ _
  have hcard : ((range w ×ˢ range (Q w)).image
      (fun x => (6 * ((x.1 * (4 * w) + (j * w + b)) * Q w + x.2) + 2, fin w x.1))).card =
      w * Q w := by
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := radix_inj (a := x.1 * (4 * w) + (j * w + b))
      (a' := y.1 * (4 * w) + (j * w + b)) hx.2 hy.2 (by omega)
    have hw := NeZero.pos w
    have h3 : x.1 = y.1 := Nat.eq_of_mul_eq_mul_right (by omega : 0 < 4 * w) (by omega)
    exact Prod.ext h3 h2
  have hB : (6 * j + 4, fin w 0) ∈ (graph w).usefulB D (walkerWedge j k b) := by
    have hw := NeZero.pos w
    unfold ChainGraph.usefulB
    refine Finset.mem_filter.mpr ⟨walk_b2 hD hj hk, _, t3 hw hj hb, rfl, ?_,
      walk_meet hD hj hk hb hw⟩
    rw [k3 hj hb]
    exact notDone hD (by omega) _ _
  have h1 := Finset.card_le_card hF
  rw [hcard] at h1
  have h2 := Finset.card_pos.mpr ⟨_, hB⟩
  unfold ChainGraph.useful
  omega

end Walks

/-- The walker wedges: `4 w^2` walkers, one wedge per out-chain. -/
def walkers (w : ℕ) [NeZero w] : Finset (ℕ × Fin w × Fin w) :=
  ((range 4 ×ˢ range (w * w)) ×ˢ range w).image (fun x => walkerWedge x.1.1 x.1.2 x.2)

/-- When every wedge done before each walker wedge is at a walker, the walker wedges' useful
two-step states number at least `4 w^3 (w Q + 1)`. -/
theorem useful_sum (D : ℕ × Fin w × Fin w → Finset (ℕ × Fin w × Fin w))
    (hD : ∀ q ∈ walkers w, ∀ p ∈ D q, p.1 % 6 = 0) :
    4 * (w * w) * w * (w * Q w + 1) ≤ ∑ q ∈ walkers w, (graph w).useful (D q) q := by
  have hinj : Set.InjOn (fun x : (ℕ × ℕ) × ℕ => walkerWedge (w := w) x.1.1 x.1.2 x.2)
      ((range 4 ×ˢ range (w * w)) ×ˢ range w : Finset ((ℕ × ℕ) × ℕ)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [walkerWedge, Prod.mk.injEq] at hxy
    obtain ⟨h1, -, h3⟩ := hxy
    obtain ⟨h4, h5⟩ := radix_inj (a := x.1.1) (a' := y.1.1) hx.1.2 hy.1.2 (by omega)
    exact Prod.ext (Prod.ext h4 h5) (fin_inj hx.2 hy.2 h3)
  have hcard : ((range 4 ×ˢ range (w * w)) ×ˢ range w).card = 4 * (w * w) * w := by
    rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range,
      Finset.card_range]
  unfold walkers
  rw [Finset.sum_image hinj, ← hcard, ← smul_eq_mul]
  apply Finset.card_nsmul_le_sum
  intro x hx
  have hmem : walkerWedge x.1.1 x.1.2 x.2 ∈ walkers w := Finset.mem_image.mpr ⟨x, hx, rfl⟩
  simp only [Finset.mem_product, Finset.mem_range] at hx
  exact useful_walker (hD _ hmem) hx.1.1 hx.1.2 hx.2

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

omit [NeZero w] in
lemma out2 (y : ℕ) : ((rel w 2).filter (fun t => t.1 = y)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro t ht t' ht'
  obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht1', ht2'⟩ := Finset.mem_filter.mp ht'
  obtain ⟨g, u, ⟨-, hu⟩, rfl⟩ := mem_rel2.mp ht1
  obtain ⟨g', u', ⟨-, hu'⟩, rfl⟩ := mem_rel2.mp ht1'
  simp only at ht2 ht2'
  obtain ⟨h1, h2⟩ := radix_inj (a := g) (a' := g') hu hu' (by omega)
  rw [h1, h2]

omit [NeZero w] in
lemma in3 (g : ℕ) : ((rel w 2).filter (fun t => t.2 = g)).card ≤ Q w := by
  have hsub : (rel w 2).filter (fun t => t.2 = g) ⊆
      (range (Q w)).image (fun u => (g * Q w + u, g)) := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
    obtain ⟨g', u, ⟨-, hu⟩, rfl⟩ := mem_rel2.mp ht1
    simp only at ht2
    exact Finset.mem_image.mpr ⟨u, Finset.mem_range.mpr hu, by rw [ht2]⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range (Q w)).card := Finset.card_image_le
    _ = Q w := Finset.card_range _

omit [NeZero w] in
lemma out3 (g : ℕ) : ((rel w 3).filter (fun t => t.1 = g)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro t ht t' ht'
  obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht1', ht2'⟩ := Finset.mem_filter.mp ht'
  obtain ⟨c, j, b, ⟨⟨-, hj⟩, hb⟩, rfl⟩ := mem_rel3.mp ht1
  obtain ⟨c', j', b', ⟨⟨-, hj'⟩, hb'⟩, rfl⟩ := mem_rel3.mp ht1'
  simp only at ht2 ht2'
  obtain ⟨-, h2⟩ := radix_inj (a := c) (a' := c') (col_lt hj hb) (col_lt hj' hb') (by omega)
  obtain ⟨h3, h4⟩ := radix_inj (a := j) (a' := j') hb hb' h2
  simp only [Prod.mk.injEq]
  exact ⟨by omega, h3⟩

omit [NeZero w] in
lemma in4 (j : ℕ) : ((rel w 3).filter (fun t => t.2 = j)).card ≤ w * w := by
  have hsub : (rel w 3).filter (fun t => t.2 = j) ⊆
      (range w ×ˢ range w).image (fun x => (x.1 * (4 * w) + (j * w + x.2), j)) := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
    obtain ⟨c, j', b, ⟨⟨hc, -⟩, hb⟩, rfl⟩ := mem_rel3.mp ht1
    simp only at ht2
    refine Finset.mem_image.mpr ⟨(c, b), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hc, Finset.mem_range.mpr hb⟩, ?_⟩
    rw [ht2]
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range w ×ˢ range w).card := Finset.card_image_le
    _ = w * w := by rw [Finset.card_product, Finset.card_range]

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

/-- Every wedge outside the walkers' domain has local degree at most `L`. -/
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
  have hQ2 : w * w ≤ Q w := by unfold Q; omega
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

/-- R10: in any order of a set `H` of wedges holding the walker wedges, non-increasing in local
degree, every wedge done before a walker wedge is a walker's, so the walker wedges' useful two-step
states number at least `4 w^3 (w Q + 1)`. -/
theorem useful_in_order (H : Finset (ℕ × Fin w × Fin w)) (pos : ℕ × Fin w × Fin w → ℕ)
    (hH : walkers w ⊆ H)
    (hmono : ∀ q ∈ H, ∀ q' ∈ H, pos q < pos q' →
      (graph w).localDeg q'.1 q'.2.1 q'.2.2 ≤ (graph w).localDeg q.1 q.2.1 q.2.2) :
    4 * (w * w) * w * (w * Q w + 1) ≤
      ∑ q ∈ walkers w, (graph w).useful (H.filter (fun p => pos p < pos q)) q := by
  apply useful_sum
  intro q hq p hp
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

/-- The useful two-step states are not `O(w N)`: from `w ≥ 20 C + 20` they exceed `C w N`. -/
theorem useful_not_linear (C : ℕ) (hw : 20 * C + 20 ≤ w) (H : Finset (ℕ × Fin w × Fin w))
    (pos : ℕ × Fin w × Fin w → ℕ) (hH : walkers w ⊆ H)
    (hmono : ∀ q ∈ H, ∀ q' ∈ H, pos q < pos q' →
      (graph w).localDeg q'.1 q'.2.1 q'.2.2 ≤ (graph w).localDeg q.1 q.2.1 q.2.2) :
    C * w * (graph w).E.card <
      ∑ q ∈ walkers w, (graph w).useful (H.filter (fun p => pos p < pos q)) q := by
  have h1 := useful_in_order H pos hH hmono
  rw [card_N]
  unfold Q at h1
  have hw1 : 1 ≤ w := by omega
  have p3 : C * w ^ 3 ≤ C * w ^ 5 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hw1 (by norm_num))
  have p4 : C * w ^ 4 ≤ C * w ^ 5 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hw1 (by norm_num))
  have p6 : (20 * C + 20) * w ^ 5 ≤ w * w ^ 5 := Nat.mul_le_mul_right _ hw
  have p5 : 0 < w ^ 5 := by positivity
  have key : C * w * (16 * w ^ 4 + 52 * w ^ 3 + 8 * w ^ 2) <
      4 * (w * w) * w * (w * (w * w + 4 * w) + 1) := by
    nlinarith
  exact lt_of_lt_of_le key h1

end ClosedWalker

end BaseMonoidLattice
