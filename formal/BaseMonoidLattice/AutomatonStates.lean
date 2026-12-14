/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.AutomatonRuns

/-!
# The automaton's states: at most `2^k`, attained, at linear cost

`docs/MULTI_BASE_LATTICE.md`, "Joint readings are automata": whether a cell has already seen its
letter is a function of the input, the same in every run; the cost is linear in the input for
every pattern, cyclic or not, the pattern entering only through at most `2^k` states, and that
bound is attained.

The runs from a state end in the states `reach` lists, with multiplicity, and their accepting ones
are the count `runs` (`runs_eq_count`). Every run carries the same record of cells that have seen
their letter, a function of the input (`flagsFrom`, `reach_flags`), so the states after a prefix
differ only in their placed relations: at most `2^k` of them (`card_states_le`). For every pattern
the input with each relation's letter once reaches all `2^k` (`reach_letters`,
`states_attained`). The sweep steps the distinct states event by event (`states_snoc`), visiting at
most `2^k` per event, so its work is at most `2^k` times the input's length for every pattern
(`work`, `work_le`).
-/

@[expose] public section

namespace BaseMonoidLattice

namespace JointAutomaton

variable {k : ℕ} {Ch : Type*} [DecidableEq Ch] (C : Fin k → Finset Ch)

/-- The end states of the runs from a state, with multiplicity. -/
def reach : List (Fin k ⊕ Ch) → Finset (Fin k) × Finset (Fin k) →
    List (Finset (Fin k) × Finset (Fin k))
  | [], s => [s]
  | e :: u, s => (step C e s).flatMap (reach u)

theorem reach_append (v w : List (Fin k ⊕ Ch)) (s : Finset (Fin k) × Finset (Fin k)) :
    reach C (v ++ w) s = (reach C v s).flatMap (reach C w) := by
  induction v generalizing s with
  | nil => simp [reach]
  | cons e v ih =>
    simp only [List.cons_append, reach, List.flatMap_assoc]
    congr 1
    funext t
    exact ih t

/-- The accepting runs are the end states with every relation placed. -/
theorem runs_eq_count (u : List (Fin k ⊕ Ch)) (s : Finset (Fin k) × Finset (Fin k)) :
    runs C u s = ((reach C u s).filter (fun t => t.1 = Finset.univ)).length := by
  induction u generalizing s with
  | nil =>
    simp only [runs, reach]
    by_cases h : s.1 = Finset.univ <;> simp [h]
  | cons e u ih =>
    simp only [runs, reach, List.filter_flatMap, List.length_flatMap]
    congr 2
    funext t
    exact ih t

/-- The record of cells that have seen their letter: a function of the input. -/
def flagsFrom : List (Fin k ⊕ Ch) → Finset (Fin k) → Finset (Fin k)
  | [], us => us
  | .inr c :: u, us => flagsFrom u (us \ carriers C c)
  | .inl i :: u, us => flagsFrom u (insert i us)

/-- Every run carries the same record. -/
theorem reach_flags : ∀ (u : List (Fin k ⊕ Ch)) (pl us : Finset (Fin k)),
    ∀ s ∈ reach C u (pl, us), s.2 = flagsFrom C u us := by
  intro u
  induction u with
  | nil =>
    intro pl us s hs
    simp only [reach, List.mem_singleton] at hs
    subst hs
    rfl
  | cons e u ih =>
    intro pl us s hs
    simp only [reach, List.mem_flatMap] at hs
    obtain ⟨t, ht, hs⟩ := hs
    cases e with
    | inr c =>
      simp only [step] at ht
      split_ifs at ht
      · simp only [List.mem_singleton] at ht
        subst ht
        exact ih _ _ s hs
      · simp at ht
    | inl i =>
      simp only [step] at ht
      split_ifs at ht
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl <;> exact ih _ _ s hs
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        subst ht
        exact ih _ _ s hs

/-- The distinct states after an input. -/
def states (u : List (Fin k ⊕ Ch)) : Finset (Finset (Fin k) × Finset (Fin k)) :=
  (reach C u (∅, ∅)).toFinset

/-- At most `2^k` states after any input: they differ only in their placed relations. -/
theorem card_states_le (u : List (Fin k ⊕ Ch)) : (states C u).card ≤ 2 ^ k := by
  have hinj : Set.InjOn Prod.fst (states C u : Set (Finset (Fin k) × Finset (Fin k))) := by
    intro s hs t ht hst
    have h1 := reach_flags C u ∅ ∅ s (List.mem_toFinset.mp hs)
    have h2 := reach_flags C u ∅ ∅ t (List.mem_toFinset.mp ht)
    exact Prod.ext hst (h1.trans h2.symm)
  calc (states C u).card ≤ (Finset.univ : Finset (Finset (Fin k))).card :=
        Finset.card_le_card_of_injOn Prod.fst (by intro _ _; exact Finset.mem_univ _) hinj
    _ = 2 ^ k := by simp [Finset.card_univ, Fintype.card_finset]

/-- Letters of distinct unplaced relations, each the first of its cell, reach every way of placing
some of them. -/
theorem reach_letters : ∀ (L : List (Fin k)), L.Nodup → ∀ pl us : Finset (Fin k),
    (∀ i ∈ L, i ∉ pl ∧ i ∉ us) → ∀ P ⊆ L.toFinset,
      (pl ∪ P, us ∪ L.toFinset) ∈ reach C (L.map Sum.inl) (pl, us) := by
  intro L
  induction L with
  | nil =>
    intro _ pl us _ P hP
    rw [List.toFinset_nil, Finset.subset_empty] at hP
    subst hP
    simp [reach]
  | cons i L ih =>
    intro hnd pl us hfree P hP
    rw [List.nodup_cons] at hnd
    obtain ⟨hiL, hnd⟩ := hnd
    obtain ⟨hipl, hius⟩ := hfree i List.mem_cons_self
    have hfree' : ∀ j ∈ L, j ∉ insert i pl ∧ j ∉ insert i us := by
      intro j hj
      have hji : j ≠ i := fun h => hiL (h ▸ hj)
      obtain ⟨h1, h2⟩ := hfree j (List.mem_cons_of_mem i hj)
      simp [hji, h1, h2]
    have hfree'' : ∀ j ∈ L, j ∉ pl ∧ j ∉ insert i us := by
      intro j hj
      have hji : j ≠ i := fun h => hiL (h ▸ hj)
      obtain ⟨h1, h2⟩ := hfree j (List.mem_cons_of_mem i hj)
      simp [hji, h1, h2]
    have hus : us ∪ (i :: L).toFinset = insert i us ∪ L.toFinset := by
      ext x
      simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons, Finset.mem_insert]
      tauto
    simp only [List.map_cons, reach, step, hipl, hius, not_false_eq_true, and_self, ↓reduceIte,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]
    rw [hus]
    by_cases hiP : i ∈ P
    · right
      have hP' : P.erase i ⊆ L.toFinset := by
        intro x hx
        obtain ⟨hxi, hxP⟩ := Finset.mem_erase.mp hx
        have := hP hxP
        simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at this
        rw [List.mem_toFinset]
        exact this.resolve_left hxi
      have hpl : pl ∪ P = insert i pl ∪ P.erase i := by
        ext x
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
        by_cases hx : x = i
        · subst hx
          simp [hiP]
        · simp [hx]
      rw [hpl]
      exact ih hnd _ _ hfree' _ hP'
    · left
      have hP' : P ⊆ L.toFinset := by
        intro x hx
        have := hP hx
        simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at this
        rw [List.mem_toFinset]
        exact this.resolve_left fun h => hiP (h ▸ hx)
      exact ih hnd _ _ hfree'' _ hP'

/-- The bound is attained for every pattern: each relation's letter once reaches all `2^k`
states. -/
theorem states_attained :
    (states C ((List.finRange k).map Sum.inl : List (Fin k ⊕ Ch))).card = 2 ^ k := by
  refine le_antisymm (card_states_le C _) ?_
  have hmem : ∀ P : Finset (Fin k),
      (P, Finset.univ) ∈ states C ((List.finRange k).map Sum.inl : List (Fin k ⊕ Ch)) := by
    intro P
    have h := reach_letters C (List.finRange k) (List.nodup_finRange k) ∅ ∅
      (fun _ _ => ⟨Finset.notMem_empty _, Finset.notMem_empty _⟩) P (by simp)
    simp only [Finset.empty_union, List.toFinset_finRange] at h
    exact List.mem_toFinset.mpr h
  calc 2 ^ k = (Finset.univ : Finset (Finset (Fin k))).card := by
        simp [Finset.card_univ, Fintype.card_finset]
    _ ≤ _ := Finset.card_le_card_of_injOn (fun P => (P, Finset.univ))
        (by intro P _; exact hmem P)
        (fun P _ Q _ h => (Prod.ext_iff.mp h).1)

/-- The sweep steps the distinct states: the next ones come from the current ones, each once. -/
theorem states_snoc (v : List (Fin k ⊕ Ch)) (e : Fin k ⊕ Ch) :
    states C (v ++ [e]) = (states C v).biUnion (fun s => (step C e s).toFinset) := by
  ext t
  simp [states, reach_append, reach, List.mem_flatMap]

/-- The sweep's work: the distinct states it steps through at each event. -/
def work (u : List (Fin k ⊕ Ch)) : ℕ :=
  ∑ p ∈ Finset.range u.length, (states C (u.take p)).card

/-- Linear cost for every pattern: at most `2^k` states per event. -/
theorem work_le (u : List (Fin k ⊕ Ch)) : work C u ≤ 2 ^ k * u.length := by
  unfold work
  calc ∑ p ∈ Finset.range u.length, (states C (u.take p)).card
      ≤ ∑ _p ∈ Finset.range u.length, 2 ^ k :=
        Finset.sum_le_sum fun p _ => card_states_le C _
    _ = 2 ^ k * u.length := by simp [mul_comm]

end JointAutomaton

end BaseMonoidLattice
