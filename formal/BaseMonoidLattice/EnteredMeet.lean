/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.EnteredExact

/-!
# R13's meeting states over the walker wedges

`docs/MULTI_BASE_LATTICE.md`, refutation R13: with `w^2 ≤ k` and `s ≥ 2 w`, in any order
non-increasing in local degree only walker wedges come before a walker wedge, so each needs
exactly its forward meeting states (`EnteredExact.lean`), and the walker wedges need exactly
`k w (w n - w + 1)` meeting states (`needF_in_order`), `w (w n - w + 1)` per walker (`sum_PT`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace EnteredWalker

variable {w k s : ℕ} [NeZero w] [NeZero s]

omit [NeZero s] in
/-- A walker's `w` wedges have `w (w n - w + 1)` forward meeting states. -/
theorem sum_PT (hs : 2 * w ≤ s) :
    ∑ b ∈ range w, (PT w s b).card = w * (w * (w * s) - w + 1) := by
  have hw := NeZero.pos w
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hw]
  rw [Finset.sum_congr rfl (fun b hb => card_PT_pos hs (Finset.mem_Ico.mp hb).1),
    Finset.sum_const, Nat.card_Ico, smul_eq_mul, card_PT_zero hs]
  have hsp : 0 < s := by omega
  have h1 : w * (w - 1) ≤ w * s * w := by
    have : w - 1 ≤ s * w := le_trans (Nat.sub_le w 1) (Nat.le_mul_of_pos_left w hsp)
    calc w * (w - 1) ≤ w * (s * w) := Nat.mul_le_mul_left _ this
      _ = w * s * w := by ring
  have hX : w ≤ w * (w * s) := Nat.le_mul_of_pos_right w (Nat.mul_pos hw hsp)
  have hw1 : 1 ≤ w := hw
  zify [h1, hX, hw1]
  ring

/-- R13's meeting states: with `w^2 ≤ k` and `s ≥ 2 w`, in any order of a set `H` of wedges
holding the walker wedges, non-increasing in local degree, the walker wedges need exactly
`k w (w n - w + 1)` forward meeting states. -/
theorem needF_in_order (hkw : w * w ≤ k) (hs : 2 * w ≤ s) (H : Finset (ℕ × Fin w × Fin w))
    (pos : ℕ × Fin w × Fin w → ℕ) (hH : walkers w k s ⊆ H)
    (hmono : ∀ q ∈ H, ∀ q' ∈ H, pos q < pos q' →
      (graph w k s).localDeg q'.1 q'.2.1 q'.2.2 ≤ (graph w k s).localDeg q.1 q.2.1 q.2.2) :
    ∑ q ∈ walkers w k s, ((graph w k s).needF (H.filter (fun p' => pos p' < pos q)) q).card =
      k * (w * (w * (w * s) - w + 1)) := by
  have hinj : Set.InjOn (fun x : ℕ × ℕ => walkerWedge (w := w) x.1 x.2)
      (range k ×ˢ range w : Finset (ℕ × ℕ)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [walkerWedge, Prod.mk.injEq] at hxy
    obtain ⟨h1, -, h3⟩ := hxy
    exact Prod.ext (by omega) (ClosedWalker.fin_inj hx.2 hy.2 h3)
  have hterm : ∀ x ∈ range k ×ˢ range w,
      ((graph w k s).needF (H.filter (fun p' => pos p' < pos (walkerWedge x.1 x.2)))
        (walkerWedge x.1 x.2)).card = (PT w s x.2).card := by
    intro x hx
    have hmem : walkerWedge x.1 x.2 ∈ walkers w k s := Finset.mem_image.mpr ⟨x, hx, rfl⟩
    simp only [Finset.mem_product, Finset.mem_range] at hx
    rw [needF_eq _ hx.1 hx.2, card_FS]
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
  rw [sum_PT hs]

end EnteredWalker

end BaseMonoidLattice
