/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.FanWalker

/-!
# R12: the wedge phase's meeting states are not `O(w N)`

`docs/MULTI_BASE_LATTICE.md`, refutation R12, on `merged_walker_instance(w, k, r_u)` of
`tools/multi_base/multi_base_hexagon_probe.py` with `k = r_u = n`, its chain cover stated directly
in place of the sentinels that steer the checker's greedy cover. Walker `i < n` has an in-run of
`r = 2 n + 1` and steps to each `y1 = b < w`; `b` runs in chain `c` over the `n` values
`y2 = (c w + b) n + t`, and `y2` goes, in chain `b`, to the meeting value `s = c n + t`, so every
`y1` reaches the same `w n` meeting values; `s` goes to `x4 = s / n`, which reaches the first
value of every walker's in-run. Every walker wedge has local degree `r + 1` and every other wedge
at most `r` (for `w ≤ n`), so the walker wedges come first in any order non-increasing in local
degree, and each meets all `w n` meeting values: at least `w^2 n^2` meeting values summed over the
walker wedges against `N = 2 n^2 + n (2 w^2 + 3 w + 1)`, more than `C w N` once `w ≥ 3 C + 1` and
`n ≥ 2 w^2 + 3 w + 1`.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace MergedWalker

open SixDomains

/-- A walker's in-run, `k + r_u + 1`. -/
def r (n : ℕ) : ℕ := 2 * n + 1

/-- Relation `i` of the merged walker family. -/
def rel (w n : ℕ) : ℕ → Finset (ℕ × ℕ)
  | 0 => range n ×ˢ range w
  | 1 => ((range w ×ˢ range w) ×ˢ range n).image
      (fun x => (x.1.1, (x.1.2 * w + x.1.1) * n + x.2))
  | 2 => ((range w ×ˢ range w) ×ˢ range n).image
      (fun x => ((x.1.2 * w + x.1.1) * n + x.2, x.1.2 * n + x.2))
  | 3 => (range w ×ˢ range n).image (fun x => (x.1 * n + x.2, x.1))
  | 4 => (range w ×ˢ range n).image (fun x => (x.1, x.2 * r n))
  | 5 => (range n ×ˢ range (r n)).image (fun x => (x.1 * r n + x.2, x.1))
  | _ => ∅

lemma mem_rel0 {w n : ℕ} {t : ℕ × ℕ} : t ∈ rel w n 0 ↔ t.1 < n ∧ t.2 < w := by
  simp only [rel, Finset.mem_product, Finset.mem_range]

lemma mem_rel1 {w n : ℕ} {t : ℕ × ℕ} : t ∈ rel w n 1 ↔
    ∃ a b c, ((a < w ∧ b < w) ∧ c < n) ∧ (a, (b * w + a) * n + c) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel2 {w n : ℕ} {t : ℕ × ℕ} : t ∈ rel w n 2 ↔
    ∃ a b c, ((a < w ∧ b < w) ∧ c < n) ∧ ((b * w + a) * n + c, b * n + c) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel3 {w n : ℕ} {t : ℕ × ℕ} : t ∈ rel w n 3 ↔
    ∃ a b, (a < w ∧ b < n) ∧ (a * n + b, a) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel4 {w n : ℕ} {t : ℕ × ℕ} : t ∈ rel w n 4 ↔
    ∃ a b, (a < w ∧ b < n) ∧ (a, b * r n) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel5 {w n : ℕ} {t : ℕ × ℕ} : t ∈ rel w n 5 ↔
    ∃ a b, (a < n ∧ b < r n) ∧ (a * r n + b, a) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

variable (w n : ℕ) [NeZero w] [NeZero n]

/-- The chains: relation 0 by the column `b`, relation 1 by `c`, relation 2 by `b`, relation 4
by `cc`, the others one chain. -/
def ch : ℕ → ℕ × ℕ → Fin w
  | 0, t => ClosedWalker.fin w t.2
  | 1, t => ClosedWalker.fin w (t.2 / n / w)
  | 2, t => ClosedWalker.fin w (t.1 / n % w)
  | 4, t => ClosedWalker.fin w t.1
  | _, _ => ClosedWalker.fin w 0

variable {w n}

omit [NeZero w] [NeZero n] in
lemma r_pos : 0 < r n := by
  unfold r
  omega

omit [NeZero n] in
lemma ch_rel1 {a b c : ℕ} (ha : a < w) (hc : c < n) :
    ch w n 1 (a, (b * w + a) * n + c) = ClosedWalker.fin w b := by
  simp only [ch]
  rw [radix_div hc, radix_div ha]

omit [NeZero n] in
lemma ch_rel2 {a b c y : ℕ} (ha : a < w) (hc : c < n) :
    ch w n 2 ((b * w + a) * n + c, y) = ClosedWalker.fin w a := by
  simp only [ch]
  rw [radix_div hc, radix_mod ha]

lemma ch_chain (w n : ℕ) [NeZero w] [NeZero n] :
    ∀ i < 6, ∀ t ∈ rel w n i, ∀ t' ∈ rel w n i, ch w n i t = ch w n i t' → Comparable t t' := by
  intro i hi t ht t' ht' h
  unfold Comparable
  interval_cases i
  · obtain ⟨-, hb⟩ := mem_rel0.mp ht
    obtain ⟨-, hb'⟩ := mem_rel0.mp ht'
    have hbb := ClosedWalker.fin_inj hb hb' h
    rcases le_total t.1 t'.1 with h1 | h1
    · exact Or.inl ⟨h1, hbb.le⟩
    · exact Or.inr ⟨h1, hbb.ge⟩
  · obtain ⟨a, c, u, ⟨⟨ha, hc⟩, hu⟩, rfl⟩ := mem_rel1.mp ht
    obtain ⟨a', c', u', ⟨⟨ha', hc'⟩, hu'⟩, rfl⟩ := mem_rel1.mp ht'
    rw [ch_rel1 ha hu, ch_rel1 ha' hu'] at h
    have hcc := ClosedWalker.fin_inj hc hc' h
    subst hcc
    dsimp only
    rcases lt_trichotomy a a' with h1 | rfl | h1
    · have e1 : c * w + a < c * w + a' := by omega
      exact Or.inl ⟨h1.le, (radix_lt (b' := u') hu e1).le⟩
    · rcases le_total u u' with h2 | h2
      · exact Or.inl ⟨le_refl _, by omega⟩
      · exact Or.inr ⟨le_refl _, by omega⟩
    · have e1 : c * w + a' < c * w + a := by omega
      exact Or.inr ⟨h1.le, (radix_lt (b' := u) hu' e1).le⟩
  · obtain ⟨a, c, u, ⟨⟨ha, hc⟩, hu⟩, rfl⟩ := mem_rel2.mp ht
    obtain ⟨a', c', u', ⟨⟨ha', hc'⟩, hu'⟩, rfl⟩ := mem_rel2.mp ht'
    rw [ch_rel2 ha hu, ch_rel2 ha' hu'] at h
    have haa := ClosedWalker.fin_inj ha ha' h
    subst haa
    dsimp only
    rcases lt_trichotomy c c' with h1 | rfl | h1
    · have e1 : c * w + a < c' * w + a := by
        have := Nat.mul_le_mul_right w (Nat.succ_le_of_lt h1)
        rw [Nat.succ_mul] at this
        omega
      exact Or.inl ⟨(radix_lt (b' := u') hu e1).le, (radix_lt (b' := u') hu h1).le⟩
    · rcases le_total u u' with h2 | h2
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
    · have e1 : c' * w + a < c * w + a := by
        have := Nat.mul_le_mul_right w (Nat.succ_le_of_lt h1)
        rw [Nat.succ_mul] at this
        omega
      exact Or.inr ⟨(radix_lt (b' := u) hu' e1).le, (radix_lt (b' := u) hu' h1).le⟩
  · obtain ⟨c, z, ⟨-, hz⟩, rfl⟩ := mem_rel3.mp ht
    obtain ⟨c', z', ⟨-, hz'⟩, rfl⟩ := mem_rel3.mp ht'
    dsimp only
    rcases lt_trichotomy c c' with h1 | rfl | h1
    · exact Or.inl ⟨(radix_lt (b' := z') hz h1).le, h1.le⟩
    · omega
    · exact Or.inr ⟨(radix_lt (b' := z) hz' h1).le, h1.le⟩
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

/-- The merged walker family as a chain graph with `w` chains. -/
abbrev graph (w n : ℕ) [NeZero w] [NeZero n] : ChainGraph ℕ ℕ w :=
  SixDomains.graph (ch w n) (ch_chain w n)

/-- `N = 2 n^2 + n (2 w^2 + 3 w + 1)`. -/
theorem card_N : (graph w n).E.card = 2 * n ^ 2 + n * (2 * w ^ 2 + 3 * w + 1) := by
  change (E (rel w n)).card = _
  rw [card_E]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  have hw := NeZero.pos w
  have hn := NeZero.pos n
  have hr := r_pos (n := n)
  have c0 : (rel w n 0).card = n * w := by
    simp only [rel]
    rw [Finset.card_product, Finset.card_range, Finset.card_range]
  have c1 : (rel w n 1).card = w * w * n := by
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
  have c2 : (rel w n 2).card = w * w * n := by
    simp only [rel]
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_product,
      Finset.card_range, Finset.card_range]
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := radix_inj (a := x.1.2 * w + x.1.1) (a' := y.1.2 * w + y.1.1)
      hx.2 hy.2 hxy.1
    obtain ⟨h3, h4⟩ := radix_inj (a := x.1.2) (a' := y.1.2) hx.1.1 hy.1.1 h1
    exact Prod.ext (Prod.ext h4 h3) h2
  have c3 : (rel w n 3).card = w * n := by
    simp only [rel]
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    have h1 := hxy.2
    rw [h1] at hxy
    exact Prod.ext h1 (by omega)
  have c4 : (rel w n 4).card = w * n := by
    simp only [rel]
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    exact Prod.ext hxy.1 (Nat.eq_of_mul_eq_mul_right hr hxy.2)
  have c5 : (rel w n 5).card = n * r n := by
    simp only [rel]
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    have h1 := hxy.2
    rw [h1] at hxy
    exact Prod.ext h1 (by omega)
  rw [c0, c1, c2, c3, c4, c5]
  unfold r
  ring

lemma t0 {i b : ℕ} (hi : i < n) (hb : b < w) : (6 * i, 6 * b + 1) ∈ (graph w n).E := by
  change _ ∈ E (rel w n)
  simpa using mem_E_of (R := rel w n) (i := 0) (a := i) (b := b) (by norm_num)
    (mem_rel0.mpr ⟨hi, hb⟩)

lemma t1 {b c u : ℕ} (hb : b < w) (hc : c < w) (hu : u < n) :
    (6 * b + 1, 6 * ((c * w + b) * n + u) + 2) ∈ (graph w n).E := by
  change _ ∈ E (rel w n)
  simpa using mem_E_of (R := rel w n) (i := 1) (a := b) (b := (c * w + b) * n + u)
    (by norm_num) (mem_rel1.mpr ⟨b, c, u, ⟨⟨hb, hc⟩, hu⟩, rfl⟩)

lemma t2 {b c u : ℕ} (hb : b < w) (hc : c < w) (hu : u < n) :
    (6 * ((c * w + b) * n + u) + 2, 6 * (c * n + u) + 3) ∈ (graph w n).E := by
  change _ ∈ E (rel w n)
  simpa using mem_E_of (R := rel w n) (i := 2) (a := (c * w + b) * n + u) (b := c * n + u)
    (by norm_num) (mem_rel2.mpr ⟨b, c, u, ⟨⟨hb, hc⟩, hu⟩, rfl⟩)

lemma t3 {c u : ℕ} (hc : c < w) (hu : u < n) :
    (6 * (c * n + u) + 3, 6 * c + 4) ∈ (graph w n).E := by
  change _ ∈ E (rel w n)
  simpa using mem_E_of (R := rel w n) (i := 3) (a := c * n + u) (b := c) (by norm_num)
    (mem_rel3.mpr ⟨c, u, ⟨hc, hu⟩, rfl⟩)

lemma t4 {c i : ℕ} (hc : c < w) (hi : i < n) :
    (6 * c + 4, 6 * (i * r n) + 5) ∈ (graph w n).E := by
  change _ ∈ E (rel w n)
  simpa using mem_E_of (R := rel w n) (i := 4) (a := c) (b := i * r n) (by norm_num)
    (mem_rel4.mpr ⟨c, i, ⟨hc, hi⟩, rfl⟩)

lemma t5 {i u : ℕ} (hi : i < n) (hu : u < r n) :
    (6 * (i * r n + u) + 5, 6 * i) ∈ (graph w n).E := by
  change _ ∈ E (rel w n)
  simpa using mem_E_of (R := rel w n) (i := 5) (a := i * r n + u) (b := i) (by norm_num)
    (mem_rel5.mpr ⟨i, u, ⟨hi, hu⟩, rfl⟩)

lemma k0 (i b : ℕ) : (graph w n).chainOf (6 * i, 6 * b + 1) = ClosedWalker.fin w b := by
  rw [chainOf_eq]
  have h1 : 6 * i % 6 = 0 := by omega
  have h3 : (6 * b + 1) / 6 = b := by omega
  simp only [h1, h3]
  rfl

lemma k1 {b c u : ℕ} (hb : b < w) (hu : u < n) :
    (graph w n).chainOf (6 * b + 1, 6 * ((c * w + b) * n + u) + 2) = ClosedWalker.fin w c := by
  rw [chainOf_eq]
  have h1 : (6 * b + 1) % 6 = 1 := by omega
  have h2 : (6 * b + 1) / 6 = b := by omega
  have h3 : (6 * ((c * w + b) * n + u) + 2) / 6 = (c * w + b) * n + u := by omega
  simp only [h1, h2, h3]
  exact ch_rel1 hb hu

lemma k2 {b c u : ℕ} (hb : b < w) (hu : u < n) :
    (graph w n).chainOf (6 * ((c * w + b) * n + u) + 2, 6 * (c * n + u) + 3) =
      ClosedWalker.fin w b := by
  rw [chainOf_eq]
  have h1 : (6 * ((c * w + b) * n + u) + 2) % 6 = 2 := by omega
  have h2 : (6 * ((c * w + b) * n + u) + 2) / 6 = (c * w + b) * n + u := by omega
  simp only [h1, h2]
  exact ch_rel2 hb hu

lemma k3 (z c : ℕ) : (graph w n).chainOf (6 * z + 3, 6 * c + 4) = ClosedWalker.fin w 0 := by
  rw [chainOf_eq]
  have h1 : (6 * z + 3) % 6 = 3 := by omega
  simp only [h1]
  rfl

lemma k4 (c y : ℕ) : (graph w n).chainOf (6 * c + 4, 6 * y + 5) = ClosedWalker.fin w c := by
  rw [chainOf_eq]
  have h1 : (6 * c + 4) % 6 = 4 := by omega
  have h2 : (6 * c + 4) / 6 = c := by omega
  simp only [h1, h2]
  rfl

lemma k5 (y i : ℕ) : (graph w n).chainOf (6 * y + 5, 6 * i) = ClosedWalker.fin w 0 := by
  rw [chainOf_eq]
  have h1 : (6 * y + 5) % 6 = 5 := by omega
  simp only [h1]
  rfl

/-- The walker wedge of walker `i` and out-chain `b`. -/
abbrev walkerWedge (i b : ℕ) : ℕ × Fin w × Fin w :=
  (6 * i, ClosedWalker.fin w 0, ClosedWalker.fin w b)

section Walks

variable {D : Finset (ℕ × Fin w × Fin w)} (hD : ∀ p ∈ D, p.1 % 6 = 0) {i b : ℕ}
  (hi : i < n) (hb : b < w)

include hD hi hb in
/-- Each walker wedge meets every meeting value `c n + u`. -/
lemma walk_meet {c u : ℕ} (hc : c < w) (hu : u < n) :
    6 * (c * n + u) + 3 ∈ (graph w n).meetVals D (walkerWedge i b) := by
  have f1 : (6 * b + 1, ClosedWalker.fin w b) ∈ (graph w n).wf1 (walkerWedge i b) := by
    unfold ChainGraph.wf1
    exact Finset.mem_image.mpr ⟨6 * b + 1, (graph w n).mem_outRun.mpr ⟨t0 hi hb, k0 i b⟩, rfl⟩
  have f2 : (6 * ((c * w + b) * n + u) + 2, ClosedWalker.fin w c) ∈
      (graph w n).wf2 D (walkerWedge i b) := by
    unfold ChainGraph.wf2
    rw [ChainGraph.mem_fstep]
    exact ⟨_, f1, t1 hb hc hu, k1 hb hu, ClosedWalker.notDone hD (by omega) _ _⟩
  have f3 : (6 * (c * n + u) + 3, ClosedWalker.fin w b) ∈
      (graph w n).wf3 D (walkerWedge i b) := by
    unfold ChainGraph.wf3
    rw [ChainGraph.mem_fstep]
    exact ⟨_, f2, t2 hb hc hu, k2 hb hu, ClosedWalker.notDone hD (by omega) _ _⟩
  have b1 : (6 * (i * r n + 0) + 5, ClosedWalker.fin w 0) ∈
      (graph w n).wb1 (walkerWedge i b) := by
    unfold ChainGraph.wb1
    exact Finset.mem_image.mpr ⟨_, (graph w n).mem_inRun.mpr ⟨t5 hi r_pos, k5 _ _⟩, rfl⟩
  have b2 : (6 * c + 4, ClosedWalker.fin w c) ∈ (graph w n).wb2 D (walkerWedge i b) := by
    unfold ChainGraph.wb2
    rw [ChainGraph.mem_bstep]
    exact ⟨_, b1, t4 hc hi, k4 _ _, ClosedWalker.notDone hD (by omega) _ _⟩
  have b3 : (6 * (c * n + u) + 3, ClosedWalker.fin w 0) ∈
      (graph w n).wb3 D (walkerWedge i b) := by
    unfold ChainGraph.wb3
    rw [ChainGraph.mem_bstep]
    exact ⟨_, b2, t3 hc hu, k3 _ _, ClosedWalker.notDone hD (by omega) _ _⟩
  exact Finset.mem_image.mpr ⟨_, ChainGraph.mem_products f3 b3
    (ClosedWalker.notDone hD (by omega) _ _), rfl⟩

include hD hi hb in
theorem meet_walker : w * n ≤ ((graph w n).meetVals D (walkerWedge i b)).card := by
  have hsub : (range w ×ˢ range n).image (fun x => 6 * (x.1 * n + x.2) + 3) ⊆
      (graph w n).meetVals D (walkerWedge i b) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    simp only [Finset.mem_product, Finset.mem_range] at hx
    exact walk_meet hD hi hb hx.1 hx.2
  have hinj : Set.InjOn (fun x : ℕ × ℕ => 6 * (x.1 * n + x.2) + 3)
      (range w ×ˢ range n : Finset (ℕ × ℕ)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    have h : x.1 * n + x.2 = y.1 * n + y.2 := by
      have h' : 6 * (x.1 * n + x.2) + 3 = 6 * (y.1 * n + y.2) + 3 := hxy
      omega
    obtain ⟨h1, h2⟩ := radix_inj (a := x.1) (a' := y.1) hx.2 hy.2 h
    exact Prod.ext h1 h2
  have := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range,
    Finset.card_range] at this

end Walks

/-- The walker wedges: `n` walkers, one wedge per out-chain. -/
def walkers (w n : ℕ) [NeZero w] [NeZero n] : Finset (ℕ × Fin w × Fin w) :=
  (range n ×ˢ range w).image (fun x => walkerWedge x.1 x.2)

/-- When every wedge done before each walker wedge is at a walker, the walker wedges meet at
least `w^2 n^2` meeting values. -/
theorem meet_sum (D : ℕ × Fin w × Fin w → Finset (ℕ × Fin w × Fin w))
    (hD : ∀ q ∈ walkers w n, ∀ p ∈ D q, p.1 % 6 = 0) :
    w ^ 2 * n ^ 2 ≤ ∑ q ∈ walkers w n, ((graph w n).meetVals (D q) q).card := by
  have hinj : Set.InjOn (fun x : ℕ × ℕ => walkerWedge (w := w) x.1 x.2)
      (range n ×ˢ range w : Finset (ℕ × ℕ)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [walkerWedge, Prod.mk.injEq] at hxy
    obtain ⟨h1, -, h3⟩ := hxy
    exact Prod.ext (by omega) (ClosedWalker.fin_inj hx.2 hy.2 h3)
  have hcard : (range n ×ˢ range w).card = n * w := by
    rw [Finset.card_product, Finset.card_range, Finset.card_range]
  have key : n * w * (w * n) ≤ ∑ q ∈ walkers w n, ((graph w n).meetVals (D q) q).card := by
    unfold walkers
    rw [Finset.sum_image hinj, ← hcard, ← smul_eq_mul]
    apply Finset.card_nsmul_le_sum
    intro x hx
    have hmem : walkerWedge x.1 x.2 ∈ walkers w n := Finset.mem_image.mpr ⟨x, hx, rfl⟩
    simp only [Finset.mem_product, Finset.mem_range] at hx
    exact meet_walker (hD _ hmem) hx.1 hx.2
  have e : n * w * (w * n) = w ^ 2 * n ^ 2 := by ring
  rw [← e]
  exact key

lemma inRun_walker {i : ℕ} (hi : i < n) :
    (graph w n).inRun (6 * i) (ClosedWalker.fin w 0) =
      (range (r n)).image (fun u => 6 * (i * r n + u) + 5) := by
  ext y
  rw [(graph w n).mem_inRun, Finset.mem_image]
  constructor
  · rintro ⟨hE, -⟩
    have hd := decode (R := rel w n) hE
    have ha : y % 6 = 5 := by omega
    have h2 : 6 * i / 6 = i := by omega
    rw [ha, h2] at hd
    obtain ⟨x, u, ⟨-, hu⟩, h⟩ := mem_rel5.mp hd.1
    have h3 : x * r n + u = y / 6 := congrArg Prod.fst h
    have h4 : x = i := congrArg Prod.snd h
    rw [h4] at h3
    refine ⟨u, Finset.mem_range.mpr hu, ?_⟩
    omega
  · rintro ⟨u, hu, rfl⟩
    exact ⟨t5 hi (Finset.mem_range.mp hu), k5 _ _⟩

lemma outRun_walker {i b : ℕ} (hi : i < n) (hb : b < w) :
    (graph w n).outRun (6 * i) (ClosedWalker.fin w b) = {6 * b + 1} := by
  ext y
  rw [(graph w n).mem_outRun, Finset.mem_singleton]
  constructor
  · rintro ⟨hE, hc⟩
    have hd := decode (R := rel w n) hE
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

/-- A walker wedge has local degree `r + 1`. -/
lemma localDeg_walker {i b : ℕ} (hi : i < n) (hb : b < w) :
    (graph w n).localDeg (6 * i) (ClosedWalker.fin w 0) (ClosedWalker.fin w b) = r n + 1 := by
  have hinj : Function.Injective (fun u : ℕ => 6 * (i * r n + u) + 5) := by
    intro a a' h
    have h' : 6 * (i * r n + a) + 5 = 6 * (i * r n + a') + 5 := h
    omega
  unfold ChainGraph.localDeg
  rw [inRun_walker hi, outRun_walker hi hb, Finset.card_image_of_injective _ hinj,
    Finset.card_range, Finset.card_singleton]

omit [NeZero w] [NeZero n] in
lemma in1 (y : ℕ) : ((rel w n 0).filter (fun t => t.2 = y)).card ≤ n := by
  have hsub : (rel w n 0).filter (fun t => t.2 = y) ⊆ (range n).image (fun i => (i, y)) := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
    obtain ⟨hi, -⟩ := mem_rel0.mp ht1
    exact Finset.mem_image.mpr ⟨t.1, Finset.mem_range.mpr hi, Prod.ext rfl ht2.symm⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range n).card := Finset.card_image_le
    _ = n := Finset.card_range _

lemma out1 {v : ℕ} (hv : v % 6 = 1) (c : Fin w) : ((graph w n).outRun v c).card ≤ n := by
  have hsub : (graph w n).outRun v c ⊆
      (range n).image (fun u => 6 * ((c.val * w + v / 6) * n + u) + 2) := by
    intro z hz
    obtain ⟨hE, hc⟩ := (graph w n).mem_outRun.mp hz
    have hd := decode (R := rel w n) hE
    rw [hv] at hd
    obtain ⟨a, c', u, ⟨⟨ha, hc'⟩, hu⟩, h⟩ := mem_rel1.mp hd.1
    have h1 : a = v / 6 := congrArg Prod.fst h
    have h2 : (c' * w + a) * n + u = z / 6 := congrArg Prod.snd h
    have hv' : v = 6 * a + 1 := by omega
    have hz' : z = 6 * ((c' * w + a) * n + u) + 2 := by omega
    rw [hv', hz', k1 ha hu] at hc
    have hcv : c.val = c' := by
      rw [← hc]
      simp only [ClosedWalker.fin]
      exact Nat.mod_eq_of_lt hc'
    refine Finset.mem_image.mpr ⟨u, Finset.mem_range.mpr hu, ?_⟩
    rw [hcv, ← h1, hz']
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range n).card := Finset.card_image_le
    _ = n := Finset.card_range _

omit [NeZero w] [NeZero n] in
lemma in2 (y : ℕ) : ((rel w n 1).filter (fun t => t.2 = y)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro t ht t' ht'
  obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht1', ht2'⟩ := Finset.mem_filter.mp ht'
  obtain ⟨a, c, u, ⟨⟨ha, -⟩, hu⟩, rfl⟩ := mem_rel1.mp ht1
  obtain ⟨a', c', u', ⟨⟨ha', -⟩, hu'⟩, rfl⟩ := mem_rel1.mp ht1'
  simp only at ht2 ht2'
  obtain ⟨h1, h2⟩ := radix_inj (a := c * w + a) (a' := c' * w + a') hu hu' (by omega)
  obtain ⟨h3, h4⟩ := radix_inj (a := c) (a' := c') ha ha' h1
  rw [h3, h4, h2]

omit [NeZero w] [NeZero n] in
lemma out2 (y : ℕ) : ((rel w n 2).filter (fun t => t.1 = y)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro t ht t' ht'
  obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht1', ht2'⟩ := Finset.mem_filter.mp ht'
  obtain ⟨a, c, u, ⟨⟨ha, -⟩, hu⟩, rfl⟩ := mem_rel2.mp ht1
  obtain ⟨a', c', u', ⟨⟨ha', -⟩, hu'⟩, rfl⟩ := mem_rel2.mp ht1'
  simp only at ht2 ht2'
  obtain ⟨h1, h2⟩ := radix_inj (a := c * w + a) (a' := c' * w + a') hu hu' (by omega)
  obtain ⟨h3, h4⟩ := radix_inj (a := c) (a' := c') ha ha' h1
  rw [h3, h4, h2]

omit [NeZero w] [NeZero n] in
lemma in3 (y : ℕ) : ((rel w n 2).filter (fun t => t.2 = y)).card ≤ w := by
  have hsub : (rel w n 2).filter (fun t => t.2 = y) ⊆
      (range w).image (fun b => (((y / n) * w + b) * n + y % n, y)) := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
    obtain ⟨b, c, u, ⟨⟨hb, -⟩, hu⟩, rfl⟩ := mem_rel2.mp ht1
    simp only at ht2
    have h1 : (c * n + u) / n = c := radix_div hu
    have h2 : (c * n + u) % n = u := radix_mod hu
    rw [ht2] at h1 h2
    exact Finset.mem_image.mpr ⟨b, Finset.mem_range.mpr hb, by rw [h1, h2, ht2]⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range w).card := Finset.card_image_le
    _ = w := Finset.card_range _

omit [NeZero w] [NeZero n] in
lemma out3 (y : ℕ) : ((rel w n 3).filter (fun t => t.1 = y)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro t ht t' ht'
  obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht1', ht2'⟩ := Finset.mem_filter.mp ht'
  obtain ⟨c, z, ⟨-, hz⟩, rfl⟩ := mem_rel3.mp ht1
  obtain ⟨c', z', ⟨-, hz'⟩, rfl⟩ := mem_rel3.mp ht1'
  simp only at ht2 ht2'
  obtain ⟨h1, h2⟩ := radix_inj (a := c) (a' := c') hz hz' (by omega)
  rw [h1, h2]

omit [NeZero w] [NeZero n] in
lemma in4 (y : ℕ) : ((rel w n 3).filter (fun t => t.2 = y)).card ≤ n := by
  have hsub : (rel w n 3).filter (fun t => t.2 = y) ⊆
      (range n).image (fun z => (y * n + z, y)) := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
    obtain ⟨c, z, ⟨-, hz⟩, rfl⟩ := mem_rel3.mp ht1
    simp only at ht2
    exact Finset.mem_image.mpr ⟨z, Finset.mem_range.mpr hz, by rw [ht2]⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range n).card := Finset.card_image_le
    _ = n := Finset.card_range _

omit [NeZero w] [NeZero n] in
lemma out4 (y : ℕ) : ((rel w n 4).filter (fun t => t.1 = y)).card ≤ n := by
  have hsub : (rel w n 4).filter (fun t => t.1 = y) ⊆
      (range n).image (fun i => (y, i * r n)) := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
    obtain ⟨c, i, ⟨-, hi⟩, rfl⟩ := mem_rel4.mp ht1
    simp only at ht2
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, by rw [ht2]⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range n).card := Finset.card_image_le
    _ = n := Finset.card_range _

omit [NeZero w] [NeZero n] in
lemma in5 (y : ℕ) : ((rel w n 4).filter (fun t => t.2 = y)).card ≤ w := by
  have hsub : (rel w n 4).filter (fun t => t.2 = y) ⊆ (range w).image (fun c => (c, y)) := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
    obtain ⟨c, i, ⟨hc, -⟩, rfl⟩ := mem_rel4.mp ht1
    simp only at ht2
    exact Finset.mem_image.mpr ⟨c, Finset.mem_range.mpr hc, by rw [ht2]⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range w).card := Finset.card_image_le
    _ = w := Finset.card_range _

omit [NeZero w] [NeZero n] in
lemma out5 (y : ℕ) : ((rel w n 5).filter (fun t => t.1 = y)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro t ht t' ht'
  obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht1', ht2'⟩ := Finset.mem_filter.mp ht'
  obtain ⟨i, u, ⟨-, hu⟩, rfl⟩ := mem_rel5.mp ht1
  obtain ⟨i', u', ⟨-, hu'⟩, rfl⟩ := mem_rel5.mp ht1'
  simp only at ht2 ht2'
  obtain ⟨h1, h2⟩ := radix_inj (a := i) (a' := i') hu hu' (by omega)
  rw [h1, h2]

/-- With `w ≤ n`, every wedge outside the walkers' domain has local degree at most `r`. -/
theorem localDeg_le (hwn : w ≤ n) {v : ℕ} (hv : v % 6 ≠ 0) (a b : Fin w) :
    (graph w n).localDeg v a b ≤ r n := by
  have hin : ((graph w n).inRun v a).card ≤ (graph w n).indeg v := by
    rw [← (graph w n).sum_card_inRun v]
    exact Finset.single_le_sum (f := fun c => ((graph w n).inRun v c).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  have hout : ((graph w n).outRun v b).card ≤ (graph w n).outdeg v := by
    rw [← (graph w n).sum_card_outRun v]
    exact Finset.single_le_sum (f := fun c => ((graph w n).outRun v c).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
  rw [indeg_eq] at hin
  rw [outdeg_eq] at hout
  have hr : r n = 2 * n + 1 := rfl
  have hn0 := NeZero.pos n
  unfold ChainGraph.localDeg
  have h6 : v % 6 = 1 ∨ v % 6 = 2 ∨ v % 6 = 3 ∨ v % 6 = 4 ∨ v % 6 = 5 := by omega
  rcases h6 with h | h | h | h | h <;> rw [h] at hin hout <;>
    simp only [Nat.reduceAdd, Nat.reduceMod] at hin hout
  · have h1 := in1 (w := w) (n := n) (v / 6)
    have h2 := out1 (n := n) h b
    omega
  · have h1 := in2 (w := w) (n := n) (v / 6)
    have h2 := out2 (w := w) (n := n) (v / 6)
    omega
  · have h1 := in3 (w := w) (n := n) (v / 6)
    have h2 := out3 (w := w) (n := n) (v / 6)
    omega
  · have h1 := in4 (w := w) (n := n) (v / 6)
    have h2 := out4 (w := w) (n := n) (v / 6)
    omega
  · have h1 := in5 (w := w) (n := n) (v / 6)
    have h2 := out5 (w := w) (n := n) (v / 6)
    omega

/-- R12: with `w ≤ n`, in any order of a set `H` of wedges holding the walker wedges,
non-increasing in local degree, every wedge done before a walker wedge is a walker's, so the
walker wedges meet at least `w^2 n^2` meeting values. -/
theorem meet_in_order (hwn : w ≤ n) (H : Finset (ℕ × Fin w × Fin w))
    (pos : ℕ × Fin w × Fin w → ℕ) (hH : walkers w n ⊆ H)
    (hmono : ∀ q ∈ H, ∀ q' ∈ H, pos q < pos q' →
      (graph w n).localDeg q'.1 q'.2.1 q'.2.2 ≤ (graph w n).localDeg q.1 q.2.1 q.2.2) :
    w ^ 2 * n ^ 2 ≤
      ∑ q ∈ walkers w n, ((graph w n).meetVals (H.filter (fun p => pos p < pos q)) q).card := by
  apply meet_sum
  intro q hq p hp
  obtain ⟨hpH, hpq⟩ := Finset.mem_filter.mp hp
  have h1 := hmono p hpH q (hH hq) hpq
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
  simp only [Finset.mem_product, Finset.mem_range] at hx
  have h1' : (graph w n).localDeg (6 * x.1) (ClosedWalker.fin w 0) (ClosedWalker.fin w x.2) ≤
      (graph w n).localDeg p.1 p.2.1 p.2.2 := h1
  rw [localDeg_walker hx.1 hx.2] at h1'
  by_contra hne
  have h3 := localDeg_le hwn hne p.2.1 p.2.2
  omega

/-- The meeting states are not `O(w N)`: with `w ≥ 3 C + 1` and `n ≥ 2 w^2 + 3 w + 1` they
exceed `C w N`. -/
theorem meet_not_linear (C : ℕ) (hw : 3 * C + 1 ≤ w) (hn : 2 * w ^ 2 + 3 * w + 1 ≤ n)
    (H : Finset (ℕ × Fin w × Fin w)) (pos : ℕ × Fin w × Fin w → ℕ) (hH : walkers w n ⊆ H)
    (hmono : ∀ q ∈ H, ∀ q' ∈ H, pos q < pos q' →
      (graph w n).localDeg q'.1 q'.2.1 q'.2.2 ≤ (graph w n).localDeg q.1 q.2.1 q.2.2) :
    C * w * (graph w n).E.card <
      ∑ q ∈ walkers w n, ((graph w n).meetVals (H.filter (fun p => pos p < pos q)) q).card := by
  have hwn : w ≤ n := by nlinarith
  have h1 := meet_in_order hwn H pos hH hmono
  rw [card_N]
  have hn0 : 0 < n := NeZero.pos n
  have hw0 : 0 < w := NeZero.pos w
  have hN : 2 * n ^ 2 + n * (2 * w ^ 2 + 3 * w + 1) ≤ 3 * n ^ 2 := by
    have := Nat.mul_le_mul_left n hn
    nlinarith
  have hpos : 0 < w * n ^ 2 := Nat.mul_pos hw0 (pow_pos hn0 2)
  have k1 : C * w * (2 * n ^ 2 + n * (2 * w ^ 2 + 3 * w + 1)) ≤ C * w * (3 * n ^ 2) :=
    Nat.mul_le_mul_left _ hN
  have k2 : (3 * C + 1) * (w * n ^ 2) ≤ w * (w * n ^ 2) := Nat.mul_le_mul_right _ hw
  have key : C * w * (2 * n ^ 2 + n * (2 * w ^ 2 + 3 * w + 1)) < w ^ 2 * n ^ 2 := by
    have e1 : C * w * (3 * n ^ 2) = 3 * C * (w * n ^ 2) := by ring
    have e2 : w ^ 2 * n ^ 2 = w * (w * n ^ 2) := by ring
    rw [e2]
    calc C * w * (2 * n ^ 2 + n * (2 * w ^ 2 + 3 * w + 1)) ≤ 3 * C * (w * n ^ 2) := e1 ▸ k1
      _ < (3 * C + 1) * (w * n ^ 2) := by nlinarith
      _ ≤ w * (w * n ^ 2) := k2
  exact lt_of_lt_of_le key h1

end MergedWalker

end BaseMonoidLattice
