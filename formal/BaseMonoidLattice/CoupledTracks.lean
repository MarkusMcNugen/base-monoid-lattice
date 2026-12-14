/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import Mathlib

/-!
# Coupled tracks: the semidirect product

`docs/MULTI_BASE_LATTICE.md`, "Coupled tracks": a track that acts on another combines with it by
semidirect product, not by pair, and a reading of the acted-on track lifts only when it respects
the action. In `N ⋊[φ] G`, with `G` acting on `N` by `φ`, a letter of `G` moved past a letter of `N`
acts on it (`inr_mul_inl`), which a pair never does. A reading `f` of `N` lifts to a reading of the
coupled base that reads nothing of `G` exactly when `f (φ g n) = f n` for every `g` and `n`
(`lifts_iff`).
-/

@[expose] public section

namespace BaseMonoidLattice

namespace CoupledTracks

variable {N G M : Type*} [Group N] [Group G] [Group M] {φ : G →* MulAut N}

/-- In the coupled base a letter of `G` moved past a letter of `N` acts on it. -/
theorem inr_mul_inl (g : G) (n : N) :
    (SemidirectProduct.inr g * SemidirectProduct.inl n : N ⋊[φ] G) =
      SemidirectProduct.inl (φ g n) * SemidirectProduct.inr g := by
  rw [SemidirectProduct.inl_aut, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]

/-- A reading of the acted-on track lifts to the coupled base, reading nothing of the acting
track, exactly when it respects the action. -/
theorem lifts_iff (f : N →* M) :
    (∃ F : N ⋊[φ] G →* M, F.comp SemidirectProduct.inl = f ∧
      F.comp SemidirectProduct.inr = 1) ↔ ∀ g n, f (φ g n) = f n := by
  constructor
  · rintro ⟨F, hF1, hF2⟩ g n
    have e := congrArg F (inr_mul_inl (φ := φ) g n)
    rw [map_mul, map_mul] at e
    have h1 : F (SemidirectProduct.inl n) = f n := by rw [← hF1]; rfl
    have h2 : F (SemidirectProduct.inl (φ g n)) = f (φ g n) := by rw [← hF1]; rfl
    have h3 : F (SemidirectProduct.inr g) = 1 := by
      have := congrArg (fun H : G →* M => H g) hF2
      simpa using this
    rw [h1, h2, h3, one_mul, mul_one] at e
    exact e.symm
  · intro h
    refine ⟨SemidirectProduct.lift f 1 (fun g => ?_), ?_, ?_⟩
    · ext n
      simp [h g n]
    · exact SemidirectProduct.lift_comp_inl _ _ _
    · exact SemidirectProduct.lift_comp_inr _ _ _

end CoupledTracks

end BaseMonoidLattice
