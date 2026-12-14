/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.ProjectionLemma

/-!
# Commuting letter values make a reading of the trace monoid

`docs/MULTI_BASE_LATTICE.md`, "Joint readings are automata": matrices of symbols on tracks that
share nothing commute, so the automaton is a reading of the trace monoid itself. In general, a
reading of words whose values on letters no track carries together commute takes the same value on
trace-equivalent words (`reads_trace`), hence, over the tracks' letters, on words with equal
projections onto every track (`reads_combined_base`): it is a reading of the combined base.
-/

@[expose] public section

namespace BaseMonoidLattice

namespace ReadsTrace

open ProjectionLemma

variable {α ι M : Type*} [DecidableEq α] [Monoid M] {A : ι → Finset α}

omit [DecidableEq α] in
/-- A reading whose independent letters' values commute is constant on trace classes. -/
theorem reads_trace (f : List α → M) (hmul : ∀ u v, f (u ++ v) = f u * f v)
    (hcomm : ∀ a b, Indep A a b → f [a] * f [b] = f [b] * f [a]) {u v : List α}
    (h : Relation.EqvGen (Swap A) u v) : f u = f v := by
  induction h with
  | rel x y hxy =>
    obtain ⟨p, s, hab⟩ := hxy
    rename_i a b
    have e1 : p ++ a :: b :: s = p ++ ([a] ++ ([b] ++ s)) := by simp
    have e2 : p ++ b :: a :: s = p ++ ([b] ++ ([a] ++ s)) := by simp
    rw [e1, e2, hmul, hmul, hmul, hmul, hmul, hmul, ← mul_assoc (f [a]), hcomm a b hab,
      mul_assoc]
  | refl => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-- Over the tracks' letters it takes one value on words with equal projections: a reading of the
combined base. -/
theorem reads_combined_base (f : List α → M) (hmul : ∀ u v, f (u ++ v) = f u * f v)
    (hcomm : ∀ a b, Indep A a b → f [a] * f [b] = f [b] * f [a]) {u v : List α}
    (hu : ∀ a ∈ u, ∃ i, a ∈ A i) (hv : ∀ a ∈ v, ∃ i, a ∈ A i)
    (h : ∀ i, proj A i u = proj A i v) : f u = f v :=
  reads_trace f hmul hcomm (equiv_of_proj u v hu hv h)

end ReadsTrace

end BaseMonoidLattice
