/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.Containment

/-!
# Shared readings: what two tracks have in common

`docs/MULTI_BASE_LATTICE.md`, "Shared readings": for two tracks, the readings in both filters are
exactly the readings of the shared letters. Words over two tracks that agree on their shared
letters merge into one word over both (`merge`): emit a head private to its track first, and when
both heads are shared, agreement makes them the same letter. A track's projection of words keeps
its letters (`filterHom`, `filterHom_toList`, `ker_rel_iff`), so two inputs with the same shared
letters are joined through a third that agrees with the first on track 1 and with the second on
track 2 (`sup_ker`): the join of the two projections' kernels is the kernel of the projection onto
the shared letters. A congruence lies above both kernels exactly when it lies above that one
(`both_filters_iff`), and a reading lies there exactly when it factors through the shared letters'
projection (`factors_iff`).
-/

@[expose] public section

namespace BaseMonoidLattice

namespace SharedReadings

variable {α : Type*} [DecidableEq α]

/-- Words over two tracks that agree on their shared letters come from one word over both. -/
theorem merge (A₁ A₂ : Finset α) : ∀ (n : ℕ) (u₁ u₂ : List α), u₁.length + u₂.length ≤ n →
    (∀ a ∈ u₁, a ∈ A₁) → (∀ a ∈ u₂, a ∈ A₂) →
    u₁.filter (· ∈ A₂) = u₂.filter (· ∈ A₁) →
    ∃ v : List α, v.filter (· ∈ A₁) = u₁ ∧ v.filter (· ∈ A₂) = u₂ := by
  intro n
  induction n with
  | zero =>
    intro u₁ u₂ hn _ _ _
    have h1 : u₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h2 : u₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
    exact ⟨[], by simp [h1], by simp [h2]⟩
  | succ n ih =>
    intro u₁ u₂ hn h₁ h₂ hs
    match u₁, u₂ with
    | [], u₂ =>
      refine ⟨u₂, ?_, List.filter_eq_self.mpr (fun a ha => by simpa using h₂ a ha)⟩
      have : u₂.filter (· ∈ A₁) = [] := by simpa using hs.symm
      exact this
    | a :: u₁, [] =>
      refine ⟨a :: u₁, List.filter_eq_self.mpr (fun x hx => by simpa using h₁ x hx), ?_⟩
      simpa using hs
    | a :: u₁, b :: u₂ =>
      by_cases ha : a ∈ A₂
      · by_cases hb : b ∈ A₁
        · have hab : a = b := by
            have := congrArg List.head? hs
            simpa [ha, hb] using this
          subst hab
          have hs' : u₁.filter (· ∈ A₂) = u₂.filter (· ∈ A₁) := by
            simpa [ha, hb] using hs
          obtain ⟨v, hv1, hv2⟩ := ih u₁ u₂ (by simp at hn; omega)
            (fun x hx => h₁ x (List.mem_cons_of_mem _ hx))
            (fun x hx => h₂ x (List.mem_cons_of_mem _ hx)) hs'
          exact ⟨a :: v, by simp [hb, hv1], by simp [ha, hv2]⟩
        · have hs' : (a :: u₁).filter (· ∈ A₂) = u₂.filter (· ∈ A₁) := by
            simpa [hb] using hs
          obtain ⟨v, hv1, hv2⟩ := ih (a :: u₁) u₂ (by simp at hn ⊢; omega) h₁
            (fun x hx => h₂ x (List.mem_cons_of_mem _ hx)) hs'
          exact ⟨b :: v, by simp [hb, hv1], by simp [h₂ b (by simp), hv2]⟩
      · have hs' : u₁.filter (· ∈ A₂) = (b :: u₂).filter (· ∈ A₁) := by
          simpa [ha] using hs
        obtain ⟨v, hv1, hv2⟩ := ih u₁ (b :: u₂) (by simp at hn ⊢; omega)
          (fun x hx => h₁ x (List.mem_cons_of_mem _ hx)) h₂ hs'
        exact ⟨a :: v, by simp [h₁ a (by simp), hv1], by simp [ha, hv2]⟩

/-- A track's projection of words: its letters, in order. -/
def filterHom (A : Finset α) : FreeMonoid α →* FreeMonoid α :=
  FreeMonoid.lift (fun a => if a ∈ A then FreeMonoid.of a else 1)

theorem filterHom_toList (A : Finset α) (x : FreeMonoid α) :
    (filterHom A x).toList = x.toList.filter (· ∈ A) := by
  induction x using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul a x ih =>
    rw [map_mul, FreeMonoid.toList_mul, ih, filterHom, FreeMonoid.lift_eval_of]
    by_cases ha : a ∈ A <;> simp [ha]

lemma ker_rel_iff (A : Finset α) (x y : FreeMonoid α) :
    Con.ker (filterHom A) x y ↔ x.toList.filter (· ∈ A) = y.toList.filter (· ∈ A) := by
  rw [Con.ker_rel, ← filterHom_toList, ← filterHom_toList]
  constructor
  · intro h
    rw [h]
  · intro h
    rw [← FreeMonoid.ofList_toList (filterHom A x), h, FreeMonoid.ofList_toList]

/-- The join of two tracks' kernels is the kernel of the projection onto their shared letters. -/
theorem sup_ker (A₁ A₂ : Finset α) :
    Con.ker (filterHom A₁) ⊔ Con.ker (filterHom A₂) = Con.ker (filterHom (A₁ ∩ A₂)) := by
  apply le_antisymm
  · apply sup_le
    · intro x y h
      rw [ker_rel_iff] at h ⊢
      have e : ∀ z : FreeMonoid α, z.toList.filter (· ∈ A₁ ∩ A₂) =
          (z.toList.filter (· ∈ A₁)).filter (· ∈ A₂) := by
        intro z
        rw [List.filter_filter]
        congr 1
        funext a
        simp [Finset.mem_inter, Bool.and_comm]
      rw [e x, e y, h]
    · intro x y h
      rw [ker_rel_iff] at h ⊢
      have e : ∀ z : FreeMonoid α, z.toList.filter (· ∈ A₁ ∩ A₂) =
          (z.toList.filter (· ∈ A₂)).filter (· ∈ A₁) := by
        intro z
        rw [List.filter_filter]
        congr 1
        funext a
        simp [Finset.mem_inter]
      rw [e x, e y, h]
  · intro x y h
    rw [ker_rel_iff] at h
    set u₁ := x.toList.filter (· ∈ A₁)
    set u₂ := y.toList.filter (· ∈ A₂)
    have hs : u₁.filter (· ∈ A₂) = u₂.filter (· ∈ A₁) := by
      simp only [u₁, u₂, List.filter_filter]
      have e1 : x.toList.filter (fun a => decide (a ∈ A₂) && decide (a ∈ A₁)) =
          x.toList.filter (· ∈ A₁ ∩ A₂) := by
        congr 1
        funext a
        simp [Finset.mem_inter, Bool.and_comm]
      have e2 : y.toList.filter (fun a => decide (a ∈ A₁) && decide (a ∈ A₂)) =
          y.toList.filter (· ∈ A₁ ∩ A₂) := by
        congr 1
        funext a
        simp [Finset.mem_inter]
      rw [e1, e2, h]
    obtain ⟨v, hv1, hv2⟩ := merge A₁ A₂ (u₁.length + u₂.length) u₁ u₂ le_rfl
      (fun a ha => by simpa using (List.mem_filter.mp ha).2)
      (fun a ha => by simpa using (List.mem_filter.mp ha).2) hs
    have h1 : Con.ker (filterHom A₁) x (FreeMonoid.ofList v) := by
      rw [ker_rel_iff, FreeMonoid.toList_ofList, hv1]
    have h2 : Con.ker (filterHom A₂) (FreeMonoid.ofList v) y := by
      rw [ker_rel_iff, FreeMonoid.toList_ofList, hv2]
    exact (Con.ker (filterHom A₁) ⊔ Con.ker (filterHom A₂)).trans
      (le_sup_left (a := Con.ker (filterHom A₁)) (b := Con.ker (filterHom A₂)) h1)
      (le_sup_right (a := Con.ker (filterHom A₁)) (b := Con.ker (filterHom A₂)) h2)

/-- A congruence lies above both tracks' kernels exactly when it lies above the shared letters'
kernel: the readings in both filters are the readings of the shared letters. -/
theorem both_filters_iff (A₁ A₂ : Finset α) (d : Con (FreeMonoid α)) :
    (Con.ker (filterHom A₁) ≤ d ∧ Con.ker (filterHom A₂) ≤ d) ↔
      Con.ker (filterHom (A₁ ∩ A₂)) ≤ d := by
  rw [← sup_ker, sup_le_iff]

/-- A reading lies above the shared letters' kernel exactly when it factors through their
projection. -/
theorem factors_iff {M : Type*} [Monoid M] (A : Finset α) (f : FreeMonoid α →* M) :
    Con.ker (filterHom A) ≤ Con.ker f ↔ ∃ g : FreeMonoid α →* M, f = g.comp (filterHom A) := by
  constructor
  · intro h
    refine ⟨f, ?_⟩
    ext a
    have hrel : Con.ker (filterHom A) (FreeMonoid.of a) (filterHom A (FreeMonoid.of a)) := by
      rw [ker_rel_iff, filterHom_toList, List.filter_filter]
      congr 1
      funext b
      simp
    exact h hrel
  · rintro ⟨g, rfl⟩ x y hxy
    rw [Con.ker_rel] at hxy ⊢
    simp only [MonoidHom.comp_apply, hxy]

end SharedReadings

end BaseMonoidLattice
