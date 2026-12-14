/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import Mathlib

/-!
# The projection lemma: the combined base is the trace monoid

`docs/MULTI_BASE_LATTICE.md`, "Tracks and the combined base": the combined base is the trace monoid
over the union of the alphabets, two letters commuting exactly when no track carries both
(`Indep`, `Swap`, trace equivalence the equivalence the swaps generate), and an input is determined
by its tuple of tracks. A swap keeps every projection (`swap_proj`), so equivalent words have equal
projections (`proj_of_equiv`). Conversely, words over the tracks' letters with equal projections
are equivalent (`equiv_of_proj`): the first letter `a` of one occurs in the other after only
letters no track shares with `a` (`indep_before`), so swaps move it to the front (`move_front`),
and the rest follows by induction. So words up to equal projections, the base of
`Containment.lean`, are exactly the trace monoid's elements (`equiv_iff_proj`).
-/

@[expose] public section

namespace BaseMonoidLattice

namespace ProjectionLemma

variable {α ι : Type*} [DecidableEq α] (A : ι → Finset α)

/-- Track `i`'s projection of a word. -/
def proj (i : ι) (u : List α) : List α := u.filter (· ∈ A i)

/-- No track carries both letters. -/
def Indep (a b : α) : Prop := ∀ i, ¬ (a ∈ A i ∧ b ∈ A i)

/-- A swap of two adjacent letters no track carries together. -/
inductive Swap : List α → List α → Prop
  | mk (u v : List α) {a b : α} (h : Indep A a b) : Swap (u ++ a :: b :: v) (u ++ b :: a :: v)

variable {A}

lemma proj_append (i : ι) (u v : List α) : proj A i (u ++ v) = proj A i u ++ proj A i v :=
  List.filter_append u v

/-- A swap keeps every projection. -/
theorem swap_proj {u v : List α} (h : Swap A u v) (i : ι) : proj A i u = proj A i v := by
  obtain ⟨p, s, hab⟩ := h
  rename_i a b
  rw [proj_append, proj_append]
  congr 1
  have hi := hab i
  by_cases ha : a ∈ A i <;> by_cases hb : b ∈ A i
  · exact absurd ⟨ha, hb⟩ hi
  · simp [proj, ha, hb]
  · simp [proj, ha, hb]
  · simp [proj, ha, hb]

/-- Equivalent words have equal projections. -/
theorem proj_of_equiv {u v : List α} (h : Relation.EqvGen (Swap A) u v) (i : ι) :
    proj A i u = proj A i v := by
  induction h with
  | rel x y hxy => exact swap_proj hxy i
  | refl => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

omit [DecidableEq α] in
lemma equiv_cons {u v : List α} (a : α) (h : Relation.EqvGen (Swap A) u v) :
    Relation.EqvGen (Swap A) (a :: u) (a :: v) := by
  induction h with
  | rel x y hxy =>
    obtain ⟨p, s, hab⟩ := hxy
    exact Relation.EqvGen.rel _ _ (by simpa using Swap.mk (a :: p) s hab)
  | refl => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

omit [DecidableEq α] in
/-- A letter moves to the front past letters independent of it. -/
lemma move_front (a : α) (v₂ : List α) : ∀ v₁ : List α, (∀ c ∈ v₁, Indep A c a) →
    Relation.EqvGen (Swap A) (v₁ ++ a :: v₂) (a :: (v₁ ++ v₂)) := by
  intro v₁
  induction v₁ with
  | nil => intro _; exact Relation.EqvGen.refl _
  | cons c v₁ ih =>
    intro h
    have h1 := equiv_cons c (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))
    have h2 : Swap A (c :: a :: (v₁ ++ v₂)) (a :: c :: (v₁ ++ v₂)) := by
      simpa using Swap.mk [] (v₁ ++ v₂) (h c (by simp))
    exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.rel _ _ h2)

omit [DecidableEq α] in
lemma first_split {a : α} : ∀ {l : List α}, a ∈ l → ∃ s t, l = s ++ a :: t ∧ a ∉ s := by
  classical
  intro l
  induction l with
  | nil => intro h; simp at h
  | cons c l ih =>
    intro h
    by_cases hc : c = a
    · exact ⟨[], l, by simp [hc], by simp⟩
    · have hl : a ∈ l := by
        rcases List.mem_cons.mp h with h' | h'
        · exact absurd h'.symm hc
        · exact h'
      obtain ⟨s, t, rfl, hs⟩ := ih hl
      exact ⟨c :: s, t, rfl, by simp [Ne.symm hc, hs]⟩

/-- Before the first `a` in a word whose projections start with `a`, every letter is
independent of `a`. -/
lemma indep_before {a : α} {u v₁ v₂ : List α} (hv : a ∉ v₁)
    (h : ∀ i, proj A i (a :: u) = proj A i (v₁ ++ a :: v₂)) : ∀ c ∈ v₁, Indep A c a := by
  intro c hc i ⟨hci, hai⟩
  have e := h i
  rw [proj_append] at e
  simp only [proj, List.filter_cons, hai, decide_true, ↓reduceIte] at e
  have hne : v₁.filter (· ∈ A i) ≠ [] := by
    intro h0
    have := List.filter_eq_nil_iff.mp h0 c hc
    simp [hci] at this
  obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
  rw [hx] at e
  have hxa : x = a := (List.cons_eq_cons.mp e).1.symm
  have hxmem : x ∈ v₁ := (List.mem_filter.mp (hx ▸ List.mem_cons_self : x ∈ _)).1
  exact hv (hxa ▸ hxmem)

/-- Words over the tracks' letters with equal projections are equivalent. -/
theorem equiv_of_proj : ∀ (u v : List α), (∀ a ∈ u, ∃ i, a ∈ A i) → (∀ a ∈ v, ∃ i, a ∈ A i) →
    (∀ i, proj A i u = proj A i v) → Relation.EqvGen (Swap A) u v := by
  intro u
  induction u with
  | nil =>
    intro v _ hv h
    cases v with
    | nil => exact Relation.EqvGen.refl _
    | cons c v =>
      obtain ⟨i, hi⟩ := hv c (by simp)
      have := h i
      simp [proj, hi] at this
  | cons a u ih =>
    intro v hu hv h
    obtain ⟨i₀, hi₀⟩ := hu a (by simp)
    have ha : a ∈ v := by
      have e := h i₀
      have : a ∈ proj A i₀ v := by
        rw [← e]
        simp [proj, hi₀]
      exact (List.mem_filter.mp this).1
    obtain ⟨v₁, v₂, rfl, hav⟩ := first_split ha
    have hind := indep_before hav h
    have hrest : ∀ i, proj A i u = proj A i (v₁ ++ v₂) := by
      intro i
      have e := h i
      rw [proj_append] at e ⊢
      by_cases hai : a ∈ A i
      · have h0 : proj A i v₁ = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro c hc hci
          exact hind c hc i ⟨by simpa using hci, hai⟩
        simp only [proj, List.filter_cons, hai, decide_true, ↓reduceIte] at e
        rw [proj] at h0
        rw [h0, List.nil_append, List.cons_eq_cons] at e
        simp only [proj]
        rw [h0, List.nil_append]
        exact e.2
      · simp only [proj, List.filter_cons, hai, decide_false, Bool.false_eq_true,
          ↓reduceIte] at e
        exact e
    have h1 := ih (v₁ ++ v₂) (fun x hx => hu x (List.mem_cons_of_mem _ hx))
      (fun x hx => by
        rcases List.mem_append.mp hx with hx | hx
        · exact hv x (List.mem_append_left _ hx)
        · exact hv x (List.mem_append_right _ (List.mem_cons_of_mem _ hx))) hrest
    exact Relation.EqvGen.trans _ _ _ (equiv_cons a h1)
      (Relation.EqvGen.symm _ _ (move_front a v₂ v₁ hind))

/-- The projection lemma: over the tracks' letters, two words are trace-equivalent exactly when
their projections onto every track agree. -/
theorem equiv_iff_proj {u v : List α} (hu : ∀ a ∈ u, ∃ i, a ∈ A i)
    (hv : ∀ a ∈ v, ∃ i, a ∈ A i) :
    Relation.EqvGen (Swap A) u v ↔ ∀ i, proj A i u = proj A i v :=
  ⟨fun h i => proj_of_equiv h i, equiv_of_proj u v hu hv⟩

end ProjectionLemma

end BaseMonoidLattice
