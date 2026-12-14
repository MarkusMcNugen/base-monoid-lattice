/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.BipartiteWidth

/-!
# The pooled case (c) family's widths

`docs/MULTI_BASE_LATTICE.md`, O4: the pooled case (c) family (`pooled_casec_instance` in
`tools/multi_base/multi_base_hexagon_probe.py`) has `k = w^2` rest starts `i`, each with
`s = 2 w + 1` holders `(i, a)`, the holders in Lemma G's block order: holder `(i, a)` sits at
`pos w i a = (i / w) (s w) + a w + i % w`. Its relation from first steps to two-step values (`r1`)
is exactly `w` wide: one chain per block `i / w`, against the antichain of `a = 2 w - b` across
blocks `b` (`width_r1`). Its relation from rest starts to holders (`r5`) is exactly `w` wide: one
chain per `i % w`, against the antichain of rest start `c` with `a = 2 w - c` in the first block
(`width_r5`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace Pooled

open FlatCycles

/-- The holders per rest start. -/
def s (w : ℕ) : ℕ := 2 * w + 1

/-- Holder `(i, a)`'s place in Lemma G's block order. -/
def pos (w i a : ℕ) : ℕ := (i / w) * (s w * w) + (a * w + i % w)

/-- From first steps to two-step values: holder `(i, a)`'s first step `2 pos` to `a`. -/
def r1 (w : ℕ) : Finset (ℕ × ℕ) :=
  (range (w * w) ×ˢ range (s w)).image (fun x => (2 * pos w x.1 x.2, x.2))

/-- From rest starts to holders: rest start `i` to its holders. -/
def r5 (w : ℕ) : Finset (ℕ × ℕ) :=
  (range (w * w) ×ˢ range (s w)).image (fun x => (x.1, pos w x.1 x.2))

lemma inner_lt {w i a : ℕ} (hw : 0 < w) (ha : a < s w) : a * w + i % w < s w * w := by
  have h1 : i % w < w := Nat.mod_lt _ hw
  have h2 : a * w + w ≤ s w * w := by
    have : (a + 1) * w ≤ s w * w := Nat.mul_le_mul_right w (by omega)
    rw [Nat.add_mul, one_mul] at this
    exact this
  omega

/-- `pos w` gives each holder a place of its own. -/
lemma pos_inj {w i i' a a' : ℕ} (hw : 0 < w) (ha : a < s w) (ha' : a' < s w)
    (h : pos w i a = pos w i' a') : i = i' ∧ a = a' := by
  unfold pos at h
  obtain ⟨h1, h2⟩ := radix_inj (inner_lt (i := i) hw ha) (inner_lt (i := i') hw ha') h
  obtain ⟨h3, h4⟩ := radix_inj (Nat.mod_lt i hw) (Nat.mod_lt i' hw) h2
  have e1 := Nat.div_add_mod i w
  have e2 := Nat.div_add_mod i' w
  rw [h1, h4] at e1
  exact ⟨by omega, h3⟩

/-- `r1` is covered by one chain per block. -/
lemma coveredBy_r1 (w : ℕ) : CoveredBy (r1 w) w := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · refine ⟨fun c => ∅, fun p hp => ?_, fun _ => by simp [IsChain']⟩
    simp [r1] at hp
  refine ⟨fun b => (r1 w).filter (fun p => p.1 / 2 / (s w * w) = b.val), fun p hp => ?_,
    fun b p hp q hq => ?_⟩
  · obtain ⟨⟨i, a⟩, hx, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hi, ha⟩ := Finset.mem_product.mp hx
    rw [Finset.mem_range] at hi ha
    have hb : 2 * pos w i a / 2 / (s w * w) = i / w := by
      rw [Nat.mul_div_cancel_left _ (by norm_num)]
      exact radix_div (inner_lt hw ha)
    have hiw : i / w < w := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hi)
    exact Finset.mem_biUnion.mpr ⟨⟨i / w, hiw⟩, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨hp, hb⟩⟩
  · obtain ⟨hp, hpb⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq, hqb⟩ := Finset.mem_filter.mp hq
    obtain ⟨⟨i, a⟩, hx, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨⟨i', a'⟩, hx', rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨-, ha⟩ := Finset.mem_product.mp hx
    obtain ⟨-, ha'⟩ := Finset.mem_product.mp hx'
    rw [Finset.mem_range] at ha ha'
    dsimp only at hpb hqb
    rw [Nat.mul_div_cancel_left _ (by norm_num), pos, radix_div (inner_lt hw ha)] at hpb
    rw [Nat.mul_div_cancel_left _ (by norm_num), pos, radix_div (inner_lt hw ha')] at hqb
    have hbb : i / w = i' / w := hpb.trans hqb.symm
    unfold Comparable pos
    dsimp only
    rw [hbb]
    have h1 : i % w < w := Nat.mod_lt _ hw
    have h2 : i' % w < w := Nat.mod_lt _ hw
    rcases lt_trichotomy a a' with h | rfl | h
    · have := radix_lt (B := w) (b' := i' % w) h1 h
      exact Or.inl ⟨by omega, h.le⟩
    · rcases le_total (i % w) (i' % w) with h | h
      · exact Or.inl ⟨by omega, le_rfl⟩
      · exact Or.inr ⟨by omega, le_rfl⟩
    · have := radix_lt (B := w) (b' := i % w) h2 h
      exact Or.inr ⟨by omega, h.le⟩

/-- `r1` is exactly `w` wide. -/
theorem width_r1 (w : ℕ) : width (r1 w) = w := by
  apply le_antisymm (width_le (coveredBy_r1 w))
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · exact Nat.zero_le _
  refine Bipartite.le_of_antichain (coveredBy_width _)
    (fun b : Fin w => (2 * pos w (b.val * w) (2 * w - b.val), 2 * w - b.val))
    (fun b => Finset.mem_image.mpr ⟨(b.val * w, 2 * w - b.val), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.mul_lt_mul_of_pos_right b.isLt hw),
        Finset.mem_range.mpr (by unfold s; omega)⟩, rfl⟩)
    (fun b b' h => ?_)
  have hb := b.isLt
  have hb' := b'.isLt
  unfold Comparable pos at h
  dsimp only at h
  have e1 : b.val * w / w = b.val := Nat.mul_div_cancel _ hw
  have e2 : b'.val * w / w = b'.val := Nat.mul_div_cancel _ hw
  have e3 : b.val * w % w = 0 := Nat.mul_mod_left _ _
  have e4 : b'.val * w % w = 0 := Nat.mul_mod_left _ _
  rw [e1, e2, e3, e4] at h
  apply Fin.ext
  rcases lt_trichotomy b.val b'.val with hlt | heq | hlt
  · have := radix_lt (B := s w * w) (b' := (2 * w - b'.val) * w + 0)
      (inner_lt (i := 0) hw (show 2 * w - b.val < s w by unfold s; omega)) hlt
    omega
  · exact heq
  · have := radix_lt (B := s w * w) (b' := (2 * w - b.val) * w + 0)
      (inner_lt (i := 0) hw (show 2 * w - b'.val < s w by unfold s; omega)) hlt
    omega

/-- Two holders of rest starts with one residue mod `w` are comparable. -/
lemma comparable_r5 {w i i' a a' : ℕ} (hw : 0 < w) (ha : a < s w) (ha' : a' < s w)
    (hm : i % w = i' % w) : Comparable (i, pos w i a) (i', pos w i' a') := by
  have hdi := Nat.div_add_mod i w
  have hdi' := Nat.div_add_mod i' w
  unfold Comparable pos
  dsimp only
  rcases lt_trichotomy (i / w) (i' / w) with h | h | h
  · have := radix_lt (B := s w * w) (b' := a' * w + i' % w) (inner_lt (i := i) hw ha) h
    have : w * (i / w) < w * (i' / w) := Nat.mul_lt_mul_of_pos_left h hw
    exact Or.inl ⟨by omega, by omega⟩
  · have hii : i = i' := by
      have : w * (i / w) = w * (i' / w) := by rw [h]
      omega
    subst hii
    rcases le_total a a' with h' | h'
    · have : a * w ≤ a' * w := Nat.mul_le_mul_right w h'
      exact Or.inl ⟨le_rfl, by omega⟩
    · have : a' * w ≤ a * w := Nat.mul_le_mul_right w h'
      exact Or.inr ⟨le_rfl, by omega⟩
  · have := radix_lt (B := s w * w) (b' := a * w + i % w) (inner_lt (i := i') hw ha') h
    have : w * (i' / w) < w * (i / w) := Nat.mul_lt_mul_of_pos_left h hw
    exact Or.inr ⟨by omega, by omega⟩

/-- `r5` is covered by one chain per residue `i % w`. -/
lemma coveredBy_r5 (w : ℕ) : CoveredBy (r5 w) w := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · refine ⟨fun c => ∅, fun p hp => ?_, fun _ => by simp [IsChain']⟩
    simp [r5] at hp
  refine ⟨fun c => (r5 w).filter (fun p => p.1 % w = c.val), fun p hp => ?_,
    fun c p hp q hq => ?_⟩
  · obtain ⟨⟨i, a⟩, -, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_biUnion.mpr ⟨⟨i % w, Nat.mod_lt _ hw⟩, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
  · obtain ⟨hp, hpc⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq, hqc⟩ := Finset.mem_filter.mp hq
    obtain ⟨⟨i, a⟩, hx, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨⟨i', a'⟩, hx', rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨-, ha⟩ := Finset.mem_product.mp hx
    obtain ⟨-, ha'⟩ := Finset.mem_product.mp hx'
    rw [Finset.mem_range] at ha ha'
    dsimp only at ha ha' hpc hqc
    exact comparable_r5 hw ha ha' (hpc.trans hqc.symm)

/-- `r5` is exactly `w` wide. -/
theorem width_r5 (w : ℕ) : width (r5 w) = w := by
  apply le_antisymm (width_le (coveredBy_r5 w))
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · exact Nat.zero_le _
  refine Bipartite.le_of_antichain (coveredBy_width _)
    (fun c : Fin w => (c.val, pos w c.val (2 * w - c.val)))
    (fun c => Finset.mem_image.mpr ⟨(c.val, 2 * w - c.val), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (lt_of_lt_of_le c.isLt (Nat.le_mul_self w)),
        Finset.mem_range.mpr (by unfold s; omega)⟩, rfl⟩)
    (fun c c' h => ?_)
  have hc := c.isLt
  have hc' := c'.isLt
  unfold Comparable pos at h
  dsimp only at h
  rw [Nat.div_eq_of_lt hc, Nat.div_eq_of_lt hc', Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hc']
    at h
  apply Fin.ext
  rcases lt_trichotomy c.val c'.val with hlt | heq | hlt
  · have e : (2 * w - c.val) * w = (2 * w - c'.val) * w + (c'.val - c.val) * w := by
      rw [← Nat.add_mul]
      congr 1
      omega
    have h2 : 2 * (c'.val - c.val) ≤ (c'.val - c.val) * w := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    omega
  · exact heq
  · have e : (2 * w - c'.val) * w = (2 * w - c.val) * w + (c.val - c'.val) * w := by
      rw [← Nat.add_mul]
      congr 1
      omega
    have h2 : 2 * (c.val - c'.val) ≤ (c.val - c'.val) * w := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    omega

/-- From holders to first steps: holder `p` to its first step `2 p` and the dead end
`2 p + 1`. -/
def r0 (w : ℕ) : Finset (ℕ × ℕ) :=
  (range (w * w * s w) ×ˢ range 2).image (fun x => (x.1, 2 * x.1 + x.2))

/-- From two-step values to meeting values: complete. -/
def r2 (w : ℕ) : Finset (ℕ × ℕ) := range (s w) ×ˢ range w

/-- From meeting values to `x4` values: complete. -/
def r3 (w : ℕ) : Finset (ℕ × ℕ) := range w ×ˢ range (w * w)

/-- From `x4` values to rest starts: `x4_i` to `x5_i`. -/
def r4 (w : ℕ) : Finset (ℕ × ℕ) := (range (w * w)).image (fun i => (i, i))

/-- The family's six relations, `R0` to `R5`. -/
def rel (w : ℕ) : ℕ → Finset (ℕ × ℕ)
  | 0 => r0 w
  | 1 => r1 w
  | 2 => r2 w
  | 3 => r3 w
  | 4 => r4 w
  | 5 => r5 w
  | _ => ∅

/-- A nonempty relation that is one chain is exactly one wide. -/
lemma width_eq_one {R : Finset (ℕ × ℕ)} (h : IsChain' R) (hne : R.Nonempty) : width R = 1 := by
  apply le_antisymm (width_le ⟨fun _ => R, fun _ hx => Finset.mem_biUnion.mpr
    ⟨0, Finset.mem_univ _, hx⟩, fun _ => h⟩)
  obtain ⟨x, hx⟩ := hne
  exact Bipartite.le_of_antichain (coveredBy_width R) (fun _ : Fin 1 => x) (fun _ => hx)
    (fun i j _ => Subsingleton.elim i j)

/-- `r0` is one chain. -/
theorem width_r0 {w : ℕ} (hw : 0 < w) : width (r0 w) = 1 := by
  have hk : 0 < w * w * s w := Nat.mul_pos (Nat.mul_pos hw hw) (by unfold s; omega)
  refine width_eq_one (fun p hp q hq => ?_) ⟨(0, 0), Finset.mem_image.mpr ⟨(0, 0),
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk, Finset.mem_range.mpr (by norm_num)⟩, rfl⟩⟩
  obtain ⟨⟨x, e⟩, hx, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨⟨x', e'⟩, hx', rfl⟩ := Finset.mem_image.mp hq
  have he := Finset.mem_range.mp (Finset.mem_product.mp hx).2
  have he' := Finset.mem_range.mp (Finset.mem_product.mp hx').2
  unfold Comparable
  dsimp only at he he' ⊢
  omega

/-- `r2` is complete with `w` meeting values on one side: exactly `w` wide. -/
theorem width_r2 (w : ℕ) : width (r2 w) = w := by
  unfold r2
  rw [Bipartite.width_product, Finset.card_range, Finset.card_range]
  unfold s
  omega

/-- `r3` is complete with `w` meeting values on one side: exactly `w` wide. -/
theorem width_r3 (w : ℕ) : width (r3 w) = w := by
  unfold r3
  rw [Bipartite.width_product, Finset.card_range, Finset.card_range]
  exact min_eq_left (Nat.le_mul_self w)

/-- `r4` is one chain. -/
theorem width_r4 {w : ℕ} (hw : 0 < w) : width (r4 w) = 1 := by
  refine width_eq_one (fun p hp q hq => ?_) ⟨(0, 0), Finset.mem_image.mpr ⟨0,
    Finset.mem_range.mpr (Nat.mul_pos hw hw), rfl⟩⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨i', -, rfl⟩ := Finset.mem_image.mp hq
  unfold Comparable
  dsimp only
  omega

lemma card_r0 (w : ℕ) : (r0 w).card = w * w * s w * 2 := by
  unfold r0
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
  intro x hx y hy h
  have hx2 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_coe.mp hx)).2
  have hy2 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_coe.mp hy)).2
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.1 (by omega)

lemma card_r1 {w : ℕ} (hw : 0 < w) : (r1 w).card = w * w * s w := by
  unfold r1
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
  intro x hx y hy h
  have hxa := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_coe.mp hx)).2
  have hya := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_coe.mp hy)).2
  simp only [Prod.mk.injEq] at h
  exact Prod.ext (pos_inj hw hxa hya (by omega)).1 h.2

lemma card_r2 (w : ℕ) : (r2 w).card = s w * w := by
  unfold r2
  rw [Finset.card_product, Finset.card_range, Finset.card_range]

lemma card_r3 (w : ℕ) : (r3 w).card = w * (w * w) := by
  unfold r3
  rw [Finset.card_product, Finset.card_range, Finset.card_range]

lemma card_r4 (w : ℕ) : (r4 w).card = w * w := by
  unfold r4
  rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Finset.card_range]

lemma card_r5 {w : ℕ} (hw : 0 < w) : (r5 w).card = w * w * s w := by
  unfold r5
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
  intro x hx y hy h
  have hxa := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_coe.mp hx)).2
  have hya := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_coe.mp hy)).2
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [← h1] at h2
  exact Prod.ext h1 (pos_inj hw hxa hya h2).2

/-- `N`: the six relations hold `9 w^3 + 7 w^2 + w` tuples. -/
theorem card_rel {w : ℕ} (hw : 0 < w) :
    ∑ j ∈ range 6, (rel w j).card = 9 * w ^ 3 + 7 * w ^ 2 + w := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, rel, card_r0, card_r1 hw, card_r2,
    card_r3, card_r4, card_r5 hw]
  unfold s
  ring

end Pooled

end BaseMonoidLattice
