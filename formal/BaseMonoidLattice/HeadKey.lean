/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import Mathlib.Data.Finset.Image

/-!
# Keying the wedge phase below the forward head is not a value

`docs/MULTI_BASE_LATTICE.md`, O1: the two-phase keyed backward value keys its forward state groups
by the wedge's forward head. A state group stands for the paths from the head's first steps
through `R1` (`headPaths`); their second values are the head's two-step level (`twoLevel`). When
every first step of two heads has a path, the paths give back the first steps
(`fst_headPaths`), so heads whose first steps differ have different path sets even when their
two-step levels match (`headPaths_ne`). Hence no key reading only the relation and the two-step
level gives every head its paths (`no_key_below_head`): a node keyed below the head would merge
the distinct path sets of two first steps into one two-step value.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace HeadKey

/-- The paths from a forward head's first steps `F` through `R1`. -/
def headPaths (R1 : Finset (ℕ × ℕ)) (F : Finset ℕ) : Finset (ℕ × ℕ) := R1.filter (fun t => t.1 ∈ F)

/-- A forward head's two-step level: the second values of its paths. -/
def twoLevel (R1 : Finset (ℕ × ℕ)) (F : Finset ℕ) : Finset ℕ := (headPaths R1 F).image Prod.snd

/-- When each first step has a path, the paths' first values are the first steps. -/
lemma fst_headPaths {R1 : Finset (ℕ × ℕ)} {F : Finset ℕ} (h : ∀ y ∈ F, ∃ t ∈ R1, t.1 = y) :
    (headPaths R1 F).image Prod.fst = F := by
  ext y
  rw [Finset.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact (Finset.mem_filter.mp ht).2
  · intro hy
    obtain ⟨t, ht, rfl⟩ := h y hy
    exact ⟨t, Finset.mem_filter.mpr ⟨ht, hy⟩, rfl⟩

/-- Heads whose first steps differ, each first step with a path, have different path sets. -/
theorem headPaths_ne {R1 : Finset (ℕ × ℕ)} {F F' : Finset ℕ} (hF : F ≠ F')
    (h : ∀ y ∈ F, ∃ t ∈ R1, t.1 = y) (h' : ∀ y ∈ F', ∃ t ∈ R1, t.1 = y) :
    headPaths R1 F ≠ headPaths R1 F' := by
  intro e
  apply hF
  rw [← fst_headPaths h, ← fst_headPaths h', e]

/-- No key reading only the relation and the two-step level gives every head its paths: first
steps `0` and `1` both step to two-step value `0`, with different paths. -/
theorem no_key_below_head :
    ¬ ∃ key : Finset (ℕ × ℕ) → Finset ℕ → Finset (ℕ × ℕ),
      ∀ R1 F, key R1 (twoLevel R1 F) = headPaths R1 F := by
  rintro ⟨key, hkey⟩
  have hlevel : twoLevel {(0, 0), (1, 0)} {0} = twoLevel {(0, 0), (1, 0)} {1} := by decide
  have hne : headPaths {(0, 0), (1, 0)} {0} ≠ headPaths {(0, 0), (1, 0)} {1} := by decide
  apply hne
  rw [← hkey, ← hkey, hlevel]

end HeadKey

end BaseMonoidLattice
