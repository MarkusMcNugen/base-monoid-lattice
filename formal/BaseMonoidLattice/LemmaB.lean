/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.LemmaA

/-!
# Lemma B (runs)

`docs/MULTI_BASE_LATTICE.md`, appendix: in one chain the out-runs of
distinct values are intervals that share at most one value, and in-runs
likewise. A value strictly inside `y`'s in-run, neither its first nor its
last value, has `y` as its only out-neighbour in that chain.
-/

@[expose] public section

namespace BaseMonoidLattice

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- B1: in a chain, a smaller value's out-neighbours lie at or below a
larger value's. -/
theorem run_le {c : Finset (α × β)} (hc : IsChain' c) {x x' : α} {y y' : β}
    (h : (x, y) ∈ c) (h' : (x', y') ∈ c) (hx : x < x') : y ≤ y' := by
  rcases hc _ h _ h' with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact h2
  · exact absurd h1 (not_le.mpr hx)

/-- B2: the out-runs of two distinct values share at most one value. -/
theorem runs_share_le_one {c : Finset (α × β)} (hc : IsChain' c) {x x' : α} (hx : x ≠ x')
    {y y₂ : β} (h1 : (x, y) ∈ c) (h2 : (x', y) ∈ c) (h3 : (x, y₂) ∈ c) (h4 : (x', y₂) ∈ c) :
    y = y₂ := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · exact le_antisymm (run_le hc h1 h4 hlt) (run_le hc h3 h2 hlt)
  · exact le_antisymm (run_le hc h2 h3 hgt) (run_le hc h4 h1 hgt)

/-- B2 for in-runs: two distinct values' in-runs share at most one value. -/
theorem in_run_le {c : Finset (α × β)} (hc : IsChain' c) {x x' : α} {y y' : β}
    (h : (x, y) ∈ c) (h' : (x', y') ∈ c) (hy : y < y') : x ≤ x' := by
  rcases hc _ h _ h' with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact h1
  · exact absurd h2 (not_le.mpr hy)

/-- B3: a value strictly inside `y`'s in-run has `y` as its only
out-neighbour in the chain. -/
theorem inside_run_single {c : Finset (α × β)} (hc : IsChain' c) {x₁ x x₂ : α} {y y' : β}
    (h1 : (x₁, y) ∈ c) (h2 : (x₂, y) ∈ c) (hlo : x₁ < x) (hhi : x < x₂) (hx : (x, y') ∈ c) :
    y' = y :=
  le_antisymm (run_le hc hx h2 hhi) (run_le hc h1 hx hlo)

end BaseMonoidLattice
