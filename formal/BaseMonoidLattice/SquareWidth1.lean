/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.Pyramid
public import BaseMonoidLattice.LemmaA

/-!
# The width-1 square: partner intervals

`docs/MULTI_BASE_LATTICE.md`, the width-1 construction
(`square_chain_dag` of `tools/multi_base/multi_base_square_proof.py`): after
the semijoin pass, the cycles through one alpha are paths whose ends lie in
alpha's partner intervals. In a chain, a value's out-run is an interval of
the values the chain uses: any value between the run's ends that the chain
uses is in the run.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace SquareWidth1

/-- In a chain, a second value lying between the two ends of `a`'s run and
used by the chain is in `a`'s run. -/
theorem chain_run_interval {A B : Type*} [LinearOrder A] [LinearOrder B] {C : Finset (A × B)}
    (hC : IsChain' C) {a a' : A} {b lo hi : B} (hlo : (a, lo) ∈ C) (hhi : (a, hi) ∈ C)
    (h1 : lo ≤ b) (h2 : b ≤ hi) (hb : (a', b) ∈ C) : (a, b) ∈ C := by
  rcases lt_trichotomy a' a with h | rfl | h
  · rcases hC _ hb _ hlo with ⟨-, h3⟩ | ⟨h3, -⟩
    · have : b = lo := le_antisymm h3 h1
      rw [this]
      exact hlo
    · exact absurd h3 (not_le.mpr h)
  · exact hb
  · rcases hC _ hhi _ hb with ⟨-, h3⟩ | ⟨h3, -⟩
    · have : b = hi := le_antisymm h2 h3
      rw [this]
      exact hhi
    · exact absurd h3 (not_le.mpr h)

/-- In a chain, a first value lying between the two ends of `a`'s in-run and
used by the chain is in `a`'s in-run. -/
theorem chain_inrun_interval {A B : Type*} [LinearOrder A] [LinearOrder B]
    {C : Finset (B × A)} (hC : IsChain' C) {a a' : A} {d lo hi : B} (hlo : (lo, a) ∈ C)
    (hhi : (hi, a) ∈ C) (h1 : lo ≤ d) (h2 : d ≤ hi) (hd : (d, a') ∈ C) : (d, a) ∈ C := by
  rcases lt_trichotomy a' a with h | rfl | h
  · rcases hC _ hd _ hlo with ⟨h3, -⟩ | ⟨-, h3⟩
    · have : d = lo := le_antisymm h3 h1
      rw [this]
      exact hlo
    · exact absurd h3 (not_le.mpr h)
  · exact hd
  · rcases hC _ hhi _ hd with ⟨h3, -⟩ | ⟨-, h3⟩
    · have : d = hi := le_antisymm h2 h3
      rw [this]
      exact hhi
    · exact absurd h3 (not_le.mpr h)

/-- In a chain, the values joined to a later value all lie at or above those
joined to an earlier one: the per-gamma lists are ordered blocks. -/
theorem chain_blocks {A B : Type*} [LinearOrder A] [LinearOrder B] {C : Finset (A × B)}
    (hC : IsChain' C) {b b' : A} {g g' : B} (h : (b, g) ∈ C) (h' : (b', g') ∈ C)
    (hg : g < g') : b ≤ b' := by
  rcases hC _ h _ h' with ⟨h1, -⟩ | ⟨-, h2⟩
  · exact h1
  · exact absurd h2 (not_le.mpr hg)

/-- The factorization by partner intervals: after the semijoin, with `c1`
and `c0` chains, the cycles `a -> b -> g -> d -> a` through alpha `a` are
exactly the paths `b -> g -> d` of `c2` and `c3` whose beta lies between the
ends `[ilo, ihi]` of `a`'s run in `c1` and whose delta lies between the ends
`[jlo, jhi]` of `a`'s in-run in `c0`. -/
theorem cycles_through_alpha {Al Be Ga De : Type*} [LinearOrder Al] [LinearOrder Be]
    [LinearOrder De] {c1 : Finset (Al × Be)} {c2 : Finset (Be × Ga)} {c3 : Finset (Ga × De)}
    {c0 : Finset (De × Al)} (h1 : IsChain' c1) (h0 : IsChain' c0) {a : Al} {ilo ihi : Be}
    {jlo jhi : De} (hilo : (a, ilo) ∈ c1) (hihi : (a, ihi) ∈ c1)
    (hmin1 : ∀ b, (a, b) ∈ c1 → ilo ≤ b) (hmax1 : ∀ b, (a, b) ∈ c1 → b ≤ ihi)
    (hjlo : (jlo, a) ∈ c0) (hjhi : (jhi, a) ∈ c0)
    (hmin0 : ∀ d, (d, a) ∈ c0 → jlo ≤ d) (hmax0 : ∀ d, (d, a) ∈ c0 → d ≤ jhi)
    (hsemi2 : ∀ b g, (b, g) ∈ c2 → ∃ a', (a', b) ∈ c1)
    (hsemi3 : ∀ g d, (g, d) ∈ c3 → ∃ a', (d, a') ∈ c0) {b : Be} {g : Ga} {d : De}
    (hbg : (b, g) ∈ c2) (hgd : (g, d) ∈ c3) :
    ((a, b) ∈ c1 ∧ (d, a) ∈ c0) ↔ (ilo ≤ b ∧ b ≤ ihi) ∧ (jlo ≤ d ∧ d ≤ jhi) := by
  constructor
  · rintro ⟨hab, hda⟩
    exact ⟨⟨hmin1 b hab, hmax1 b hab⟩, ⟨hmin0 d hda, hmax0 d hda⟩⟩
  · rintro ⟨⟨hb1, hb2⟩, ⟨hd1, hd2⟩⟩
    obtain ⟨a', ha'⟩ := hsemi2 b g hbg
    obtain ⟨a'', ha''⟩ := hsemi3 g d hgd
    exact ⟨chain_run_interval h1 hilo hihi hb1 hb2 ha',
      chain_inrun_interval h0 hjlo hjhi hd1 hd2 ha''⟩

/-- At most one gamma straddles the low end of a range: holds a beta below
it and a beta at or above it. -/
theorem straddle_low_unique {Be Ga : Type*} [LinearOrder Be] [LinearOrder Ga]
    {c2 : Finset (Be × Ga)} (hc2 : IsChain' c2) {lo : Be} {g g' : Ga} {b1 b2 b1' b2' : Be}
    (h1 : (b1, g) ∈ c2) (h2 : (b2, g) ∈ c2) (h1' : (b1', g') ∈ c2) (h2' : (b2', g') ∈ c2)
    (hb1 : b1 < lo) (hb2 : lo ≤ b2) (hb1' : b1' < lo) (hb2' : lo ≤ b2') : g = g' := by
  rcases lt_trichotomy g g' with h | h | h
  · exact absurd (lt_of_le_of_lt (le_trans hb2 (chain_blocks hc2 h2 h1' h)) hb1') (lt_irrefl _)
  · exact h
  · exact absurd (lt_of_le_of_lt (le_trans hb2' (chain_blocks hc2 h2' h1 h)) hb1) (lt_irrefl _)

/-- At most one gamma straddles the high end of a range. -/
theorem straddle_high_unique {Be Ga : Type*} [LinearOrder Be] [LinearOrder Ga]
    {c2 : Finset (Be × Ga)} (hc2 : IsChain' c2) {hi : Be} {g g' : Ga} {b1 b2 b1' b2' : Be}
    (h1 : (b1, g) ∈ c2) (h2 : (b2, g) ∈ c2) (h1' : (b1', g') ∈ c2) (h2' : (b2', g') ∈ c2)
    (hb1 : b1 ≤ hi) (hb2 : hi < b2) (hb1' : b1' ≤ hi) (hb2' : hi < b2') : g = g' := by
  rcases lt_trichotomy g g' with h | h | h
  · exact absurd (lt_of_lt_of_le hb2 (le_trans (chain_blocks hc2 h2 h1' h) hb1')) (lt_irrefl _)
  · exact h
  · exact absurd (lt_of_lt_of_le hb2' (le_trans (chain_blocks hc2 h2' h1 h) hb1)) (lt_irrefl _)

end SquareWidth1

end BaseMonoidLattice
