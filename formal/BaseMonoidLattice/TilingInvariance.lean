/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import Mathlib

/-!
# Tiling invariance

`docs/MULTI_BASE_LATTICE.md`, "Keeping and routing across tracks": every tiling of a span gives the
same value, so any kept span is a reusable piece whatever its extent. A reading is a homomorphism
out of the base, a monoid `B` (one track's free monoid or the combined base), so the value of a span
tiled by pieces is the join of the pieces' values (`value_tiling`), and two tilings of one span give
the same value (`tilings_agree`), whatever the pieces' extents. Joining kept pieces' values in any
bracketing gives that value too (`value_tiling_bracket`).
-/

@[expose] public section

namespace BaseMonoidLattice

namespace TilingInvariance

variable {B M : Type*} [Monoid B] [Monoid M]

/-- A span tiled by pieces reads as the join of the pieces' values. -/
theorem value_tiling (f : B →* M) (tiles : List B) : f tiles.prod = (tiles.map f).prod :=
  map_list_prod f tiles

/-- Two tilings of one span give the same value. -/
theorem tilings_agree (f : B →* M) {t₁ t₂ : List B} (h : t₁.prod = t₂.prod) :
    (t₁.map f).prod = (t₂.map f).prod := by
  rw [← value_tiling, ← value_tiling, h]

/-- Splitting the tiling anywhere and joining the two parts' values gives the same value. -/
theorem value_tiling_bracket (f : B →* M) (t₁ t₂ : List B) :
    f (t₁ ++ t₂).prod = (t₁.map f).prod * (t₂.map f).prod := by
  rw [value_tiling, List.map_append, List.prod_append]

end TilingInvariance

end BaseMonoidLattice
