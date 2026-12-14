/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import Mathlib

/-!
# Consistent cuts form a distributive lattice in `ℕ^k`

`docs/MULTI_BASE_LATTICE.md`, "Tracks and the combined base": a cut of a combined input is one cut
in every track, with every shared letter on the same side in each; the consistent cuts form a
distributive lattice that embeds in `ℕ^k` for `k` tracks. Here an input is a word `u` over letters
`α`, track `i` holds the letters of `A i`, and track `i`'s position of the letter at `p` is the
number of track `i`'s letters before it (`pos`). A cut `c : ι → ℕ` is consistent when each `c i`
is within track `i`'s word and every letter of two tracks lies on the same side of both cuts
(`Consistent`). Below both cuts and below either cut keep that, so the consistent cuts are closed
under the coordinatewise meet and join (`Consistent.inf`, `Consistent.sup`): they form a sublattice
of `ι → ℕ` (`cuts`), hence a distributive lattice (`cuts_distrib`) embedded in `ℕ^k` by inclusion,
with the empty and the full cut at its ends (`consistent_bot`, `consistent_top`).
-/

@[expose] public section

namespace BaseMonoidLattice

namespace ConsistentCuts

variable {α ι : Type*} [DecidableEq α]

/-- Track `i`'s position of the letter at `p`: track `i`'s letters before it. -/
def pos (A : ι → Finset α) (u : List α) (i : ι) (p : ℕ) : ℕ :=
  ((u.take p).filter (· ∈ A i)).length

/-- Track `i`'s word's length. -/
def len (A : ι → Finset α) (u : List α) (i : ι) : ℕ := (u.filter (· ∈ A i)).length

/-- A consistent cut: one cut in every track, every letter of two tracks on the same side in
each. -/
def Consistent (A : ι → Finset α) (u : List α) (c : ι → ℕ) : Prop :=
  (∀ i, c i ≤ len A u i) ∧
    ∀ p (hp : p < u.length) i j, u[p] ∈ A i → u[p] ∈ A j →
      (pos A u i p < c i ↔ pos A u j p < c j)

variable {A : ι → Finset α} {u : List α}

/-- Below both cuts is consistent. -/
theorem Consistent.inf {c c' : ι → ℕ} (hc : Consistent A u c) (hc' : Consistent A u c') :
    Consistent A u (c ⊓ c') := by
  refine ⟨fun i => le_trans (min_le_left _ _) (hc.1 i), fun p hp i j hi hj => ?_⟩
  have h1 := hc.2 p hp i j hi hj
  have h2 := hc'.2 p hp i j hi hj
  simp only [Pi.inf_apply, lt_min_iff]
  exact and_congr h1 h2

/-- Below either cut is consistent. -/
theorem Consistent.sup {c c' : ι → ℕ} (hc : Consistent A u c) (hc' : Consistent A u c') :
    Consistent A u (c ⊔ c') := by
  refine ⟨fun i => max_le (hc.1 i) (hc'.1 i), fun p hp i j hi hj => ?_⟩
  have h1 := hc.2 p hp i j hi hj
  have h2 := hc'.2 p hp i j hi hj
  simp only [Pi.sup_apply, lt_max_iff]
  exact or_congr h1 h2

/-- The consistent cuts as a sublattice of `ι → ℕ`. -/
def cuts (A : ι → Finset α) (u : List α) : Sublattice (ι → ℕ) where
  carrier := {c | Consistent A u c}
  supClosed' := fun _ hc _ hc' => Consistent.sup hc hc'
  infClosed' := fun _ hc _ hc' => Consistent.inf hc hc'

theorem mem_cuts {c : ι → ℕ} : c ∈ cuts A u ↔ Consistent A u c := Iff.rfl

/-- The consistent cuts form a distributive lattice. -/
instance cuts_distrib : DistribLattice (cuts A u) := inferInstance

/-- The empty cut is consistent. -/
theorem consistent_bot : Consistent A u (fun _ => 0) :=
  ⟨fun _ => Nat.zero_le _, fun _ _ _ _ _ _ => by simp⟩

lemma pos_lt_len {i : ι} {p : ℕ} (hp : p < u.length) (hi : u[p] ∈ A i) :
    pos A u i p < len A u i := by
  unfold pos len
  conv_rhs => rw [← List.take_append_drop p u]
  rw [List.filter_append, List.length_append]
  have hd : (u.drop p).filter (· ∈ A i) ≠ [] := by
    intro h
    have hmem : u[p] ∈ u.drop p := by
      rw [List.mem_iff_getElem]
      exact ⟨0, by simp; omega, by simp⟩
    have := List.filter_eq_nil_iff.mp h u[p] hmem
    simp [hi] at this
  have := List.length_pos_of_ne_nil hd
  omega

/-- The full cut is consistent. -/
theorem consistent_top : Consistent A u (len A u) :=
  ⟨fun _ => le_refl _, fun _ hp _ _ hi hj => by
    simp only [pos_lt_len hp hi, pos_lt_len hp hj]⟩

end ConsistentCuts

end BaseMonoidLattice
