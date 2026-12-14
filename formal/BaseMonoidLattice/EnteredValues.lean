/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.EnteredMeet

/-!
# R13's meeting values, exactly

`docs/MULTI_BASE_LATTICE.md`, refutation R13: a walker wedge `(i, b)` of the entered walker family
meets exactly the values of its forward meeting states (`meetVals_eq`), the interval
`[b s - 2 (w - 1), b s + n)` (`MV_eq`): `n + 2 (w - 1)` of them when `b ≥ 1` and `n` when `b = 0`
(`card_MV_pos`, `card_MV_zero`), `w n + 2 (w - 1)^2` per walker (`sum_MV`), and with `w^2 ≤ k` and
`s ≥ 2 w`, in any order non-increasing in local degree, `k (w n + 2 (w - 1)^2)` over the walker
wedges (`meetVals_in_order`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace EnteredWalker

/-- The meeting values of a walker wedge's forward meeting states, `b s + t' - 2 d`. -/
def MV (w s b : ℕ) : Finset ℕ := (PT w s b).image (fun x => b * s + x.1 - 2 * x.2)

variable {w k s : ℕ} [NeZero w] [NeZero s]

section Walks

variable {D : Finset (ℕ × Fin w × Fin w)} (hD : ∀ p ∈ D, p.1 % 6 = 0) {i b : ℕ}
  (hi : i < k) (hb : b < w)

include hD hi hb in
/-- A walker wedge meets exactly the values of its forward meeting states. -/
theorem meetVals_eq :
    (graph w k s).meetVals D (walkerWedge i b) = (MV w s b).image (fun z => 6 * z + 3) := by
  apply Finset.Subset.antisymm
  · intro y hy
    obtain ⟨⟨y', c, c'⟩, hp, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨⟨f, bk⟩, hfb, he⟩ := Finset.mem_image.mp hp
    obtain ⟨hfb', -, -⟩ := Finset.mem_filter.mp hfb
    obtain ⟨hf, -⟩ := Finset.mem_product.mp hfb'
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp (wf3_sub hi hb hf)
    simp only [Prod.mk.injEq] at he
    refine Finset.mem_image.mpr ⟨b * s + x.1 - 2 * x.2, Finset.mem_image.mpr ⟨x, hx, rfl⟩, ?_⟩
    dsimp only
    rw [← he.1]
    have := congrArg Prod.fst hxe
    simpa using this
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    have hn : (6 * (b * s + x.1 - 2 * x.2) + 3, ClosedWalker.fin w x.2) ∈
        (graph w k s).needF D (walkerWedge i b) := by
      rw [needF_eq hD hi hb]
      exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
    unfold ChainGraph.needF at hn
    obtain ⟨hf, bk, hbk, h1, h2⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨(_, bk), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hf, hbk⟩, h1.symm, h2⟩, rfl⟩, rfl⟩

end Walks

omit [NeZero s] in
/-- The meeting values form the interval `[b s - 2 (w - 1), b s + w s)`. -/
theorem MV_eq (hs : 2 * w ≤ s) (b : ℕ) :
    MV w s b = Ico (b * s - 2 * (w - 1)) (b * s + w * s) := by
  have hw := NeZero.pos w
  have hws : s ≤ w * s := Nat.le_mul_of_pos_left s hw
  ext v
  rw [MV, Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨t', d⟩, hx, rfl⟩
    simp only [PT, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
    dsimp only
    omega
  · rintro ⟨h1, h2⟩
    by_cases hv : b * s ≤ v
    · refine ⟨(v - b * s, 0), ?_, by dsimp only; omega⟩
      simp only [PT, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · refine ⟨(v + 2 * ((b * s - v + 1) / 2) - b * s, (b * s - v + 1) / 2), ?_, ?_⟩
      · simp only [PT, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
      · dsimp only
        omega

omit [NeZero s] in
theorem card_MV_pos (hs : 2 * w ≤ s) {b : ℕ} (hb : 1 ≤ b) :
    (MV w s b).card = w * s + 2 * (w - 1) := by
  rw [MV_eq hs, Nat.card_Ico]
  have : s ≤ b * s := Nat.le_mul_of_pos_left s hb
  omega

omit [NeZero s] in
theorem card_MV_zero (hs : 2 * w ≤ s) : (MV w s 0).card = w * s := by
  rw [MV_eq hs, Nat.card_Ico]
  simp

omit [NeZero s] in
/-- A walker's `w` wedges meet `w n + 2 (w - 1)^2` values. -/
theorem sum_MV (hs : 2 * w ≤ s) :
    ∑ b ∈ range w, (MV w s b).card = w * (w * s) + 2 * (w - 1) ^ 2 := by
  have hw := NeZero.pos w
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hw]
  rw [Finset.sum_congr rfl (fun b hb => card_MV_pos hs (Finset.mem_Ico.mp hb).1),
    Finset.sum_const, Nat.card_Ico, smul_eq_mul, card_MV_zero hs]
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

/-- R13's meeting values: with `w^2 ≤ k` and `s ≥ 2 w`, in any order of a set `H` of wedges
holding the walker wedges, non-increasing in local degree, the walker wedges meet exactly
`k (w n + 2 (w - 1)^2)` values. -/
theorem meetVals_in_order (hkw : w * w ≤ k) (hs : 2 * w ≤ s) (H : Finset (ℕ × Fin w × Fin w))
    (pos : ℕ × Fin w × Fin w → ℕ) (hH : walkers w k s ⊆ H)
    (hmono : ∀ q ∈ H, ∀ q' ∈ H, pos q < pos q' →
      (graph w k s).localDeg q'.1 q'.2.1 q'.2.2 ≤ (graph w k s).localDeg q.1 q.2.1 q.2.2) :
    ∑ q ∈ walkers w k s, ((graph w k s).meetVals (H.filter (fun p' => pos p' < pos q)) q).card =
      k * (w * (w * s) + 2 * (w - 1) ^ 2) := by
  have hinj : Set.InjOn (fun x : ℕ × ℕ => walkerWedge (w := w) x.1 x.2)
      (range k ×ˢ range w : Finset (ℕ × ℕ)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [walkerWedge, Prod.mk.injEq] at hxy
    obtain ⟨h1, -, h3⟩ := hxy
    exact Prod.ext (by omega) (ClosedWalker.fin_inj hx.2 hy.2 h3)
  have hterm : ∀ x ∈ range k ×ˢ range w,
      ((graph w k s).meetVals (H.filter (fun p' => pos p' < pos (walkerWedge x.1 x.2)))
        (walkerWedge x.1 x.2)).card = (MV w s x.2).card := by
    intro x hx
    have hmem : walkerWedge x.1 x.2 ∈ walkers w k s := Finset.mem_image.mpr ⟨x, hx, rfl⟩
    simp only [Finset.mem_product, Finset.mem_range] at hx
    rw [meetVals_eq _ hx.1 hx.2, Finset.card_image_of_injective _ (fun a b h => by omega)]
    intro p hp
    obtain ⟨hpH, hppos⟩ := Finset.mem_filter.mp hp
    have h1 := hmono p hpH _ (hH hmem) hppos
    have h1' : (graph w k s).localDeg (6 * x.1) (ClosedWalker.fin w 0)
        (ClosedWalker.fin w x.2) ≤ (graph w k s).localDeg p.1 p.2.1 p.2.2 := h1
    rw [localDeg_walker hx.1 hx.2] at h1'
    by_contra hne
    have h3 := localDeg_le (s := s) hkw hne p.2.1 p.2.2
    omega
  unfold walkers
  rw [Finset.sum_image hinj, Finset.sum_congr rfl hterm, Finset.sum_product]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [sum_MV hs]

end EnteredWalker

end BaseMonoidLattice
