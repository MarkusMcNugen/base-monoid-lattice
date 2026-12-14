/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.LemmaA

/-!
# Lemma P (composite chains)

`docs/MULTI_BASE_LATTICE.md`, appendix: let `c` be a chain of `Ri`, and
`e'` the tuples of a chain `e` of `R(i+1)` that are thin at their first
value. The pairs `(x, z)` with `(x, y)` in `c` and `(y, z)` in `e'` for
some `y` form a chain. Thin at the first value means each `y` has at most
one tuple in `e'`. Mirrored, the pairs form a chain as well when `c` is thin
at its second value instead (`lemmaP_mirror`): two O steps in a row, a hub's
run followed by each target's own run, compose into one chain per pair of
chains.
-/

@[expose] public section

namespace BaseMonoidLattice

variable {α β γ : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder γ]

/-- The pairs `(x, z)` joined through some `y` by `c` and then `e`. -/
def compose (c : Finset (α × β)) (e : Finset (β × γ)) : Finset (α × γ) :=
  ((c ×ˢ e).filter (fun p => p.1.2 = p.2.1)).image (fun p => (p.1.1, p.2.2))

lemma mem_compose {c : Finset (α × β)} {e : Finset (β × γ)} {t : α × γ} :
    t ∈ compose c e ↔ ∃ y, (t.1, y) ∈ c ∧ (y, t.2) ∈ e := by
  unfold compose
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hprod, hy⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hprod
    refine ⟨p.1.2, ?_, ?_⟩
    · simpa using h1
    · rw [hy]
      simpa using h2
  · rintro ⟨y, h1, h2⟩
    refine Finset.mem_image.mpr ⟨((t.1, y), (y, t.2)), ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h2⟩, rfl⟩

/-- Lemma P. -/
theorem lemmaP (c : Finset (α × β)) (e : Finset (β × γ)) (hc : IsChain' c) (he : IsChain' e)
    (hthin : ∀ y z z', (y, z) ∈ e → (y, z') ∈ e → z = z') :
    IsChain' (compose c e) := by
  intro a ha b hb
  obtain ⟨y, hay, hye⟩ := mem_compose.mp ha
  obtain ⟨y', hby, hye'⟩ := mem_compose.mp hb
  rcases lt_trichotomy y y' with hlt | heq | hgt
  · -- y < y': the c tuples force a.1 ≤ b.1, the e tuples a.2 ≤ b.2
    left
    have hx : a.1 ≤ b.1 := by
      rcases hc _ hay _ hby with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · exact absurd h2 (not_le.mpr hlt)
    have hz : a.2 ≤ b.2 := by
      rcases he _ hye _ hye' with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exact absurd h1 (not_le.mpr hlt)
    exact ⟨hx, hz⟩
  · subst heq
    have hz : a.2 = b.2 := hthin y _ _ hye hye'
    rcases hc _ hay _ hby with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Or.inl ⟨h1, le_of_eq hz⟩
    · exact Or.inr ⟨h1, le_of_eq hz.symm⟩
  · right
    have hx : b.1 ≤ a.1 := by
      rcases hc _ hby _ hay with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · exact absurd h2 (not_le.mpr hgt)
    have hz : b.2 ≤ a.2 := by
      rcases he _ hye' _ hye with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exact absurd h1 (not_le.mpr hgt)
    exact ⟨hx, hz⟩

/-- Lemma P mirrored: when `c` is thin at its second value, each `y` having at most one tuple in
`c`, the pairs joined through some `y` by `c` and then `e` form a chain. -/
theorem lemmaP_mirror (c : Finset (α × β)) (e : Finset (β × γ)) (hc : IsChain' c)
    (he : IsChain' e) (hthin : ∀ x x' y, (x, y) ∈ c → (x', y) ∈ c → x = x') :
    IsChain' (compose c e) := by
  intro a ha b hb
  obtain ⟨y, hay, hye⟩ := mem_compose.mp ha
  obtain ⟨y', hby, hye'⟩ := mem_compose.mp hb
  rcases lt_trichotomy y y' with hlt | heq | hgt
  · left
    have hx : a.1 ≤ b.1 := by
      rcases hc _ hay _ hby with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · exact absurd h2 (not_le.mpr hlt)
    have hz : a.2 ≤ b.2 := by
      rcases he _ hye _ hye' with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exact absurd h1 (not_le.mpr hlt)
    exact ⟨hx, hz⟩
  · subst heq
    have hx : a.1 = b.1 := hthin _ _ y hay hby
    rcases he _ hye _ hye' with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact Or.inl ⟨le_of_eq hx, h2⟩
    · exact Or.inr ⟨le_of_eq hx.symm, h2⟩
  · right
    have hx : b.1 ≤ a.1 := by
      rcases hc _ hby _ hay with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact h1
      · exact absurd h2 (not_le.mpr hgt)
    have hz : b.2 ≤ a.2 := by
      rcases he _ hye' _ hye with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · exact absurd h1 (not_le.mpr hgt)
    exact ⟨hx, hz⟩

end BaseMonoidLattice
