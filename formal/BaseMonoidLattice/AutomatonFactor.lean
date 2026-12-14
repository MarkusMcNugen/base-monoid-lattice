/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.AutomatonStates

/-!
# The factorized joint value and its Cut law

`docs/MULTI_BASE_LATTICE.md`, "Joint readings are automata": over unions and products of event
atoms the same automaton builds the factorized joint value, and at any cut the value is the
disjoint union, over the automaton states there, of the left partial matches times the right
completions.

A run is the list of states it passes (`paths`), ending where `reach` says (`reach_eq_ends`), and
the accepting ones are the count `runs` (`runs_eq_paths`). A run's witness is the set of positions
where it placed a relation (`wit`); it determines the run within its input (`wit_inj`), since a
tick has one next state and a letter's two choices differ in the placed relations (`step_det`).
The value is the set of witnesses of the accepting runs (`fam`): one per accepting run
(`card_fam`), so one per joint tuple (`card_fam_joint`), built event by event as a union over the
next states of the event's atom, where it places, joined with the rest (`fam_cons`). At a cut the
value is the union, over the states the automaton can be in there, of the left partial matches
(`left`) times the right completions (`fam_cut`), and the parts are disjoint
(`fam_cut_disjoint`).
-/

@[expose] public section

namespace BaseMonoidLattice

namespace JointAutomaton

variable {k : ℕ} {Ch : Type*} [DecidableEq Ch] (C : Fin k → Finset Ch)

/-- The runs from a state: the states each passes, event by event. -/
def paths : List (Fin k ⊕ Ch) → Finset (Fin k) × Finset (Fin k) →
    List (List (Finset (Fin k) × Finset (Fin k)))
  | [], _ => [[]]
  | e :: u, s => (step C e s).flatMap (fun t => (paths u t).map (t :: ·))

theorem length_of_mem_paths : ∀ {u : List (Fin k ⊕ Ch)} {s : Finset (Fin k) × Finset (Fin k)}
    {r : List (Finset (Fin k) × Finset (Fin k))}, r ∈ paths C u s → r.length = u.length
  | [], s, r, h => by
    simp only [paths, List.mem_singleton] at h
    simp [h]
  | e :: u, s, r, h => by
    simp only [paths, List.mem_flatMap, List.mem_map] at h
    obtain ⟨t, -, q, hq, rfl⟩ := h
    simp [length_of_mem_paths hq]

/-- The runs end where `reach` says. -/
theorem reach_eq_ends (u : List (Fin k ⊕ Ch)) (s : Finset (Fin k) × Finset (Fin k)) :
    reach C u s = (paths C u s).map (fun r => r.getLastD s) := by
  induction u generalizing s with
  | nil => simp [reach, paths]
  | cons e u ih =>
    simp only [reach, paths, List.map_flatMap, List.map_map]
    congr 1
    funext t
    rw [ih]
    simp [Function.comp_def, List.getLast?_cons]

/-- The accepting runs are those ending with every relation placed. -/
theorem runs_eq_paths (u : List (Fin k ⊕ Ch)) (s : Finset (Fin k) × Finset (Fin k)) :
    runs C u s = ((paths C u s).filter (fun r => (r.getLastD s).1 = Finset.univ)).length := by
  rw [runs_eq_count, reach_eq_ends, List.filter_map, List.length_map]
  rfl

omit [DecidableEq Ch] in
/-- A run's witness: the positions where it placed a relation. -/
def wit : Finset (Fin k) × Finset (Fin k) → List (Finset (Fin k) × Finset (Fin k)) → Finset ℕ
  | _, [] => ∅
  | s, t :: r => (if t.1 = s.1 then ∅ else {0}) ∪ (wit t r).image (· + 1)

omit [DecidableEq Ch] in
theorem wit_lt : ∀ (s : Finset (Fin k) × Finset (Fin k))
    (r : List (Finset (Fin k) × Finset (Fin k))), ∀ x ∈ wit s r, x < r.length
  | _, [], x, h => by simp [wit] at h
  | s, t :: r, x, h => by
    simp only [wit, Finset.mem_union, Finset.mem_image] at h
    rcases h with h | ⟨y, hy, rfl⟩
    · split_ifs at h <;> simp_all
    · have := wit_lt t r y hy
      simp only [List.length_cons]
      omega

omit [DecidableEq Ch] in
lemma getLastD_append' (r q : List (Finset (Fin k) × Finset (Fin k)))
    (s : Finset (Fin k) × Finset (Fin k)) : (r ++ q).getLastD s = q.getLastD (r.getLastD s) := by
  induction r generalizing s with
  | nil => rfl
  | cons t r ih => simp only [List.cons_append, List.getLastD_cons, ih]

omit [DecidableEq Ch] in
/-- A joined run's witness: the first part's, and the second's shifted past it. -/
theorem wit_append (r q : List (Finset (Fin k) × Finset (Fin k)))
    (s : Finset (Fin k) × Finset (Fin k)) :
    wit s (r ++ q) = wit s r ∪ (wit (r.getLastD s) q).image (· + r.length) := by
  induction r generalizing s with
  | nil => simp [wit]
  | cons t r ih =>
    simp only [List.cons_append, wit, ih, Finset.image_union, Finset.image_image,
      List.getLastD_cons, List.length_cons, Finset.union_assoc]
    congr 2

/-- One step: a tick has at most one next state, and a letter's two differ in the placed
relations. -/
theorem step_det {e : Fin k ⊕ Ch} {s t₁ t₂ : Finset (Fin k) × Finset (Fin k)}
    (h₁ : t₁ ∈ step C e s) (h₂ : t₂ ∈ step C e s) (h : t₁.1 = s.1 ↔ t₂.1 = s.1) : t₁ = t₂ := by
  obtain ⟨pl, us⟩ := s
  cases e with
  | inr c =>
    simp only [step] at h₁ h₂
    split_ifs at h₁ h₂
    · simp only [List.mem_singleton] at h₁ h₂
      rw [h₁, h₂]
    · simp at h₁
  | inl i =>
    simp only [step] at h₁ h₂
    have key : ∀ t, t ∈ (pl, insert i us) ::
        (if i ∉ pl ∧ i ∉ us then [(insert i pl, insert i us)] else []) →
        (t = (pl, insert i us) ↔ t.1 = pl) := by
      intro t ht
      split_ifs at ht with hc
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · simp
        · have : insert i pl ≠ pl := fun he => hc.1 (he ▸ Finset.mem_insert_self i pl)
          simp [this]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        subst ht
        simp
    have k₁ := key t₁ h₁
    have k₂ := key t₂ h₂
    by_cases ht : t₁.1 = pl
    · rw [k₁.mpr ht, k₂.mpr (h.mp ht)]
    · have ht₂ : ¬ t₂.1 = pl := fun h' => ht (h.mpr h')
      split_ifs at h₁ h₂ with hc
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
        rcases h₁ with rfl | rfl
        · exact absurd rfl ht
        · rcases h₂ with rfl | rfl
          · exact absurd rfl ht₂
          · rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h₁
        subst h₁
        exact absurd rfl ht

omit [DecidableEq Ch] in
lemma erase_zero_wit (s t : Finset (Fin k) × Finset (Fin k))
    (r : List (Finset (Fin k) × Finset (Fin k))) :
    ((if t.1 = s.1 then ∅ else {0}) ∪ (wit t r).image (· + 1)).erase 0 =
      (wit t r).image (· + 1) := by
  ext x
  simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨hx, h | h⟩
    · split_ifs at h <;> simp_all
    · exact h
  · rintro ⟨y, hy, rfl⟩
    exact ⟨by omega, Or.inr ⟨y, hy, rfl⟩⟩

/-- A run's witness determines it within its input. -/
theorem wit_inj : ∀ (u : List (Fin k ⊕ Ch)) (s : Finset (Fin k) × Finset (Fin k)),
    ∀ r₁ ∈ paths C u s, ∀ r₂ ∈ paths C u s, wit s r₁ = wit s r₂ → r₁ = r₂ := by
  intro u
  induction u with
  | nil =>
    intro s r₁ h₁ r₂ h₂ _
    simp only [paths, List.mem_singleton] at h₁ h₂
    rw [h₁, h₂]
  | cons e u ih =>
    intro s r₁ h₁ r₂ h₂ h
    simp only [paths, List.mem_flatMap, List.mem_map] at h₁ h₂
    obtain ⟨t₁, ht₁, q₁, hq₁, rfl⟩ := h₁
    obtain ⟨t₂, ht₂, q₂, hq₂, rfl⟩ := h₂
    have h0 : t₁.1 = s.1 ↔ t₂.1 = s.1 := by
      have e0 : ∀ t q, (0 ∈ wit s (t :: q) ↔ ¬ t.1 = s.1) := by
        intro t q
        simp only [wit, Finset.mem_union, Finset.mem_image]
        split_ifs with hts <;> simp [hts]
      have := congrArg (fun W => 0 ∈ W) h
      simp only [e0] at this
      exact not_iff_not.mp (iff_of_eq this)
    have ht := step_det C ht₁ ht₂ h0
    subst ht
    have himg : (wit t₁ q₁).image (· + 1) = (wit t₁ q₂).image (· + 1) := by
      rw [← erase_zero_wit s t₁ q₁, ← erase_zero_wit s t₁ q₂]
      exact congrArg (fun W => W.erase 0) h
    have hw := Finset.image_injective (add_left_injective 1) himg
    rw [ih t₁ q₁ hq₁ q₂ hq₂ hw]

lemma step_nodup (e : Fin k ⊕ Ch) (s : Finset (Fin k) × Finset (Fin k)) : (step C e s).Nodup := by
  obtain ⟨pl, us⟩ := s
  cases e with
  | inr c =>
    simp only [step]
    split_ifs <;> simp
  | inl i =>
    simp only [step]
    split_ifs with hc
    · have : insert i pl ≠ pl := fun he => hc.1 (he ▸ Finset.mem_insert_self i pl)
      simp [Ne.symm this]
    · simp

/-- Distinct runs. -/
theorem paths_nodup (u : List (Fin k ⊕ Ch)) (s : Finset (Fin k) × Finset (Fin k)) :
    (paths C u s).Nodup := by
  induction u generalizing s with
  | nil => simp [paths]
  | cons e u ih =>
    simp only [paths]
    refine List.nodup_flatMap.mpr ⟨fun t _ => (ih t).map List.cons_injective, ?_⟩
    refine (step_nodup C e s).pairwise_of_forall_ne fun a _ b _ hab => ?_
    rw [Function.onFun, List.disjoint_left]
    intro r hra hrb
    simp only [List.mem_map] at hra hrb
    obtain ⟨q, -, rfl⟩ := hra
    obtain ⟨q', -, he⟩ := hrb
    exact hab (List.cons.inj he).1.symm

/-- The factorized joint value: the witnesses of the accepting runs. -/
def fam (u : List (Fin k ⊕ Ch)) (s : Finset (Fin k) × Finset (Fin k)) : Finset (Finset ℕ) :=
  (((paths C u s).filter (fun r => (r.getLastD s).1 = Finset.univ)).map (wit s)).toFinset

/-- One witness per accepting run. -/
theorem card_fam (u : List (Fin k ⊕ Ch)) (s : Finset (Fin k) × Finset (Fin k)) :
    (fam C u s).card = runs C u s := by
  rw [fam, List.toFinset_card_of_nodup, List.length_map, runs_eq_paths]
  exact List.Nodup.map_on (fun r₁ h₁ r₂ h₂ h => wit_inj C u s r₁ (List.mem_of_mem_filter h₁) r₂
    (List.mem_of_mem_filter h₂) h) ((paths_nodup C u s).filter _)

/-- So one witness per joint tuple. -/
theorem card_fam_joint [Finite Ch] (hC : ∀ c, ∃ i, c ∈ C i) (u : List (Fin k ⊕ Ch)) :
    (fam C u (∅, ∅)).card = {τ | Joint C u τ}.ncard := by
  rw [card_fam, one_run_per_tuple C hC]

/-- The value is built event by event: a union over the next states of the event's atom, where it
places, joined with the rest. -/
theorem fam_cons (e : Fin k ⊕ Ch) (u : List (Fin k ⊕ Ch)) (s : Finset (Fin k) × Finset (Fin k)) :
    fam C (e :: u) s = (step C e s).toFinset.biUnion (fun t =>
      (fam C u t).image (fun W => (if t.1 = s.1 then ∅ else {0}) ∪ W.image (· + 1))) := by
  ext W
  simp only [fam, paths, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_flatMap,
    Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨r, ⟨⟨t, ht, q, hq, rfl⟩, hacc⟩, rfl⟩
    rw [List.getLastD_cons] at hacc
    exact ⟨t, ht, wit t q, ⟨q, ⟨hq, hacc⟩, rfl⟩, rfl⟩
  · rintro ⟨t, ht, W', ⟨q, ⟨hq, hacc⟩, rfl⟩, rfl⟩
    refine ⟨t :: q, ⟨⟨t, ht, q, hq, rfl⟩, ?_⟩, rfl⟩
    rw [List.getLastD_cons]
    exact hacc

/-- The runs of a joined input are runs of the first part followed by runs of the second. -/
theorem paths_append (v w : List (Fin k ⊕ Ch)) (s : Finset (Fin k) × Finset (Fin k)) :
    paths C (v ++ w) s =
      (paths C v s).flatMap (fun r => (paths C w (r.getLastD s)).map (r ++ ·)) := by
  induction v generalizing s with
  | nil => simp [paths]
  | cons e v ih =>
    simp only [List.cons_append, paths, List.flatMap_assoc, List.flatMap_map]
    congr 1
    funext t
    rw [ih, List.map_flatMap]
    congr 1
    funext r
    simp [List.map_map, Function.comp_def, List.getLast?_cons]

/-- The left partial matches: the witnesses of the runs of the first part ending at `m`. -/
def left (v : List (Fin k ⊕ Ch)) (s m : Finset (Fin k) × Finset (Fin k)) : Finset (Finset ℕ) :=
  (((paths C v s).filter (fun r => r.getLastD s = m)).map (wit s)).toFinset

/-- At a cut the value is the union, over the states there, of the left partial matches times the
right completions. -/
theorem fam_cut (v w : List (Fin k ⊕ Ch)) (s : Finset (Fin k) × Finset (Fin k)) :
    fam C (v ++ w) s = (reach C v s).toFinset.biUnion (fun m =>
      Finset.image₂ (fun W₁ W₂ => W₁ ∪ W₂.image (· + v.length)) (left C v s m) (fam C w m)) := by
  ext W
  simp only [fam, left, paths_append, reach_eq_ends, List.mem_toFinset, List.mem_map,
    List.mem_filter, List.mem_flatMap, Finset.mem_biUnion, Finset.mem_image₂]
  constructor
  · rintro ⟨x, ⟨⟨r, hr, q, hq, rfl⟩, hacc⟩, rfl⟩
    refine ⟨r.getLastD s, ⟨r, hr, rfl⟩, wit s r, ⟨r, ⟨hr, by simp⟩, rfl⟩, wit (r.getLastD s) q,
      ⟨q, ⟨hq, by rwa [getLastD_append'] at hacc⟩, rfl⟩, ?_⟩
    rw [wit_append, length_of_mem_paths C hr]
  · rintro ⟨m, ⟨r₀, -, -⟩, W₁, ⟨r, ⟨hr, hrm⟩, rfl⟩, W₂, ⟨q, ⟨hq, hacc⟩, rfl⟩, rfl⟩
    have hrm' : r.getLastD s = m := by simpa using hrm
    subst hrm'
    refine ⟨r ++ q, ⟨⟨r, hr, q, hq, rfl⟩, by rwa [getLastD_append']⟩, ?_⟩
    rw [wit_append, length_of_mem_paths C hr]

/-- ... and the parts for different states at the cut are disjoint. -/
theorem fam_cut_disjoint (v w : List (Fin k ⊕ Ch)) (s : Finset (Fin k) × Finset (Fin k)) :
    ((reach C v s).toFinset : Set (Finset (Fin k) × Finset (Fin k))).PairwiseDisjoint
      (fun m => Finset.image₂ (fun W₁ W₂ => W₁ ∪ W₂.image (· + v.length))
        (left C v s m) (fam C w m)) := by
  intro m _ m' _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro W h1 h2
  simp only [left, Finset.mem_image₂, List.mem_toFinset, List.mem_map, List.mem_filter] at h1 h2
  obtain ⟨_, ⟨r, ⟨hr, hrm⟩, rfl⟩, W₂, -, hW⟩ := h1
  obtain ⟨_, ⟨r', ⟨hr', hrm'⟩, rfl⟩, W₂', -, hW'⟩ := h2
  have hcut : ∀ (r : List (Finset (Fin k) × Finset (Fin k))) (X : Finset ℕ),
      r ∈ paths C v s → (wit s r ∪ X.image (· + v.length)).filter (· < v.length) = wit s r := by
    intro r X hr
    ext x
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨h | ⟨y, -, rfl⟩, hx⟩
      · exact h
      · omega
    · intro h
      refine ⟨Or.inl h, ?_⟩
      have := wit_lt s r x h
      rwa [length_of_mem_paths C hr] at this
  have hwit : wit s r = wit s r' := by
    rw [← hcut r W₂ hr, ← hcut r' W₂' hr', hW, hW']
  have := wit_inj C v s r hr r' hr' hwit
  subst this
  exact hne ((of_decide_eq_true hrm).symm.trans (of_decide_eq_true hrm'))

end JointAutomaton

end BaseMonoidLattice
