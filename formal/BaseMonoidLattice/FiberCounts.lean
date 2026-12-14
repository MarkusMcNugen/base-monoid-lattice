/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import Mathlib

/-!
# Counting images through fibers

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`. The image of a finite set through `g` is at most the sum, over its image
through `f`, of a bound on the image through `g` of each fiber of `f` (`card_image_le_sum_fiber`),
so at most the image through `f` times a common bound (`card_image_le_mul_fiber`). The values a
weight puts above `t` number at most the weights' sum over `t` (`mul_card_filter_lt_le_sum`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

variable {α β γ : Type*} [DecidableEq β] [DecidableEq γ]

/-- The image through `g` is at most the sum, over the image through `f`, of a bound on each
fiber's image through `g`. -/
theorem card_image_le_sum_fiber (S : Finset α) (f : α → β) (g : α → γ) (D : β → ℕ)
    (hD : ∀ y ∈ S.image f, ((S.filter (fun x => f x = y)).image g).card ≤ D y) :
    (S.image g).card ≤ ∑ y ∈ S.image f, D y := by
  have hsub : S.image g ⊆
      (S.image f).biUnion (fun y => (S.filter (fun x => f x = y)).image g) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_biUnion.mpr ⟨f x, Finset.mem_image_of_mem f hx,
      Finset.mem_image_of_mem g (Finset.mem_filter.mpr ⟨hx, rfl⟩)⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum hD))

/-- The image through `g` is at most the image through `f` times a bound on each fiber's image
through `g`. -/
theorem card_image_le_mul_fiber (S : Finset α) (f : α → β) (g : α → γ) (D : ℕ)
    (hD : ∀ y ∈ S.image f, ((S.filter (fun x => f x = y)).image g).card ≤ D) :
    (S.image g).card ≤ (S.image f).card * D := by
  have h := card_image_le_sum_fiber S f g (fun _ => D) hD
  rwa [Finset.sum_const, smul_eq_mul] at h

omit [DecidableEq β] [DecidableEq γ] in
/-- The values a weight puts above `t`, times `t`, are at most the weights' sum. -/
theorem mul_card_filter_lt_le_sum (X : Finset α) (τ : α → ℕ) (t : ℕ) :
    t * (X.filter (fun x => t < τ x)).card ≤ ∑ x ∈ X, τ x := by
  classical
  calc t * (X.filter (fun x => t < τ x)).card
      = ∑ _x ∈ X.filter (fun x => t < τ x), t := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ X.filter (fun x => t < τ x), τ x :=
        Finset.sum_le_sum (fun x hx => (Finset.mem_filter.mp hx).2.le)
    _ ≤ ∑ x ∈ X, τ x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Nat.zero_le _)

end BaseMonoidLattice
