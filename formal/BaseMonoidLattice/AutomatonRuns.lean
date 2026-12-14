/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import Mathlib

/-!
# Joint readings are automata: one run per joint tuple

`docs/MULTI_BASE_LATTICE.md`, "Joint readings are automata": in one ordered input, a pattern of `k`
relations, each a track's letter carrying some shared channels; a joint tuple gives every channel
an interval so that each relation has an event of its letter in the cell its channels' intervals
cut out, and the distinct joint tuples are the accepting runs of an automaton whose state is the
set of placed relations.

An event is the letter of relation `i` (`Sum.inl i`) or a tick of channel `c` (`Sum.inr c`);
relation `i` carries the channels `C i`. A state holds the placed relations and the relations whose
current cell has already seen their letter (`step`): a tick of `c` kills a state in which some but
not all of `c`'s relations are placed, and opens new cells for them; the letter of `i` may place
`i` at the first event of its cell. A joint tuple gives every channel an interval, the ticks of it
before an event (`ival`, `Joint`). Every channel being carried by some relation, the accepting
runs from a state count the joint tuples still open from it (`Open`, `runs_eq`): a tick of a
channel no placed relation carries shifts its interval by one (`wit_tick_shift`), any other live
tick changes nothing (`wit_tick_off`), a dead tick leaves none, and a letter splits the tuples by
whether its relation's cell is the current one (`wit_letter`). From the empty state these are all
the joint tuples, one run each (`one_run_per_tuple`).
-/

@[expose] public section

namespace BaseMonoidLattice

namespace JointAutomaton

variable {k : ℕ} {Ch : Type*} [DecidableEq Ch] (C : Fin k → Finset Ch)

/-- The relations carrying channel `c`. -/
def carriers (c : Ch) : Finset (Fin k) := Finset.univ.filter (fun i => c ∈ C i)

lemma mem_carriers {c : Ch} {i : Fin k} : i ∈ carriers C c ↔ c ∈ C i := by
  simp [carriers]

/-- One step: a tick of `c` kills a state with some but not all of `c`'s relations placed and opens
new cells for them; the letter of `i` either passes or, at the first event of `i`'s cell with `i`
unplaced, places it. -/
def step : Fin k ⊕ Ch → Finset (Fin k) × Finset (Fin k) → List (Finset (Fin k) × Finset (Fin k))
  | .inr c, s =>
    if s.1 ∩ carriers C c = ∅ ∨ carriers C c ⊆ s.1 then [(s.1, s.2 \ carriers C c)] else []
  | .inl i, s =>
    (s.1, insert i s.2) :: if i ∉ s.1 ∧ i ∉ s.2 then [(insert i s.1, insert i s.2)] else []

/-- The accepting runs from a state: those that end with every relation placed. -/
def runs : List (Fin k ⊕ Ch) → Finset (Fin k) × Finset (Fin k) → ℕ
  | [], s => if s.1 = Finset.univ then 1 else 0
  | e :: u, s => ((step C e s).map (runs u)).sum

/-- The interval of channel `c` at position `p`: the ticks of `c` before it. -/
def ival (u : List (Fin k ⊕ Ch)) (c : Ch) (p : ℕ) : ℕ := (u.take p).count (.inr c)

/-- Relation `i` has an event of its letter in the cell that `τ` cuts out. -/
def Wit (u : List (Fin k ⊕ Ch)) (i : Fin k) (τ : Ch → ℕ) : Prop :=
  ∃ p, ∃ h : p < u.length, u[p] = .inl i ∧ ∀ c ∈ C i, ival u c p = τ c

/-- A joint tuple: an interval of every channel with an event of every relation's letter in the
cell its channels' intervals cut out. -/
def Joint (u : List (Fin k ⊕ Ch)) (τ : Ch → ℕ) : Prop := ∀ i, Wit C u i τ

/-- The joint tuples still open from a state: the channels of placed relations in their current
interval, every unplaced relation with an event in its cell, and none in a current cell that has
already seen its letter. -/
def Open (u : List (Fin k ⊕ Ch)) (pl us : Finset (Fin k)) (τ : Ch → ℕ) : Prop :=
  (∀ c, (∃ i ∈ pl, c ∈ C i) → τ c = 0) ∧
    ∀ i ∉ pl, Wit C u i τ ∧ (i ∈ us → ¬ ∀ c ∈ C i, τ c = 0)

omit [DecidableEq Ch] in
lemma ival_zero [DecidableEq Ch] (u : List (Fin k ⊕ Ch)) (c : Ch) : ival u c 0 = 0 := by
  simp [ival]

omit [DecidableEq Ch] in
lemma ival_succ [DecidableEq Ch] (e : Fin k ⊕ Ch) (u : List (Fin k ⊕ Ch)) (c : Ch) (p : ℕ) :
    ival (e :: u) c (p + 1) = ival u c p + if e = .inr c then 1 else 0 := by
  simp only [ival, List.take_succ_cons, List.count_cons, beq_iff_eq]

omit [DecidableEq Ch] in
lemma ival_le [DecidableEq Ch] (u : List (Fin k ⊕ Ch)) (c : Ch) (p : ℕ) : ival u c p ≤ p :=
  le_trans (List.count_le_length) (List.length_take_le p u)

/-- An event of `i` in `e :: u` is the first event or one of `u`'s. -/
lemma wit_cons (e : Fin k ⊕ Ch) (u : List (Fin k ⊕ Ch)) (i : Fin k) (τ : Ch → ℕ) :
    Wit C (e :: u) i τ ↔ (e = .inl i ∧ ∀ c ∈ C i, τ c = 0) ∨
      ∃ p, ∃ h : p < u.length, u[p] = .inl i ∧ ∀ c ∈ C i, ival (e :: u) c (p + 1) = τ c := by
  constructor
  · rintro ⟨p, hp, he, hτ⟩
    cases p with
    | zero =>
      left
      refine ⟨he, fun c hc => ?_⟩
      rw [← hτ c hc, ival_zero]
    | succ p => exact Or.inr ⟨p, by simpa using hp, he, hτ⟩
  · rintro (⟨he, hτ⟩ | ⟨p, hp, he, hτ⟩)
    · exact ⟨0, by simp, he, fun c hc => by rw [ival_zero, hτ c hc]⟩
    · exact ⟨p + 1, by simpa using hp, he, hτ⟩

/-- After a tick of a channel, shifting its interval by one keeps every witness. -/
lemma wit_tick_shift (c : Ch) (u : List (Fin k ⊕ Ch)) (i : Fin k) (τ : Ch → ℕ) :
    Wit C (.inr c :: u) i (Function.update τ c (τ c + 1)) ↔ Wit C u i τ := by
  rw [wit_cons]
  have e : ∀ p, (∀ d ∈ C i, ival (.inr c :: u) d (p + 1) = Function.update τ c (τ c + 1) d) ↔
      ∀ d ∈ C i, ival u d p = τ d := by
    intro p
    refine forall₂_congr fun d _ => ?_
    rw [ival_succ]
    by_cases hd : d = c
    · subst hd
      simp
    · simp [hd, Ne.symm hd]
  simp only [reduceCtorEq, false_and, false_or, e]
  rfl

/-- A tick of a channel the relation does not carry changes nothing for it. -/
lemma wit_tick_off {c : Ch} {i : Fin k} (hc : c ∉ C i) (u : List (Fin k ⊕ Ch)) (τ : Ch → ℕ) :
    Wit C (.inr c :: u) i τ ↔ Wit C u i τ := by
  rw [wit_cons]
  have e : ∀ p, (∀ d ∈ C i, ival (.inr c :: u) d (p + 1) = τ d) ↔ ∀ d ∈ C i, ival u d p = τ d := by
    intro p
    refine forall₂_congr fun d hd => ?_
    have hdc : d ≠ c := fun h => hc (h ▸ hd)
    rw [ival_succ]
    simp [Ne.symm hdc]
  simp only [reduceCtorEq, false_and, false_or, e]
  rfl

/-- After a tick of a channel the relation carries, its cell is past that channel's first
interval. -/
lemma wit_tick_pos {c : Ch} {i : Fin k} (hc : c ∈ C i) {u : List (Fin k ⊕ Ch)} {τ : Ch → ℕ}
    (h : Wit C (.inr c :: u) i τ) : 1 ≤ τ c := by
  rw [wit_cons] at h
  rcases h with ⟨he, -⟩ | ⟨p, -, -, hτ⟩
  · exact absurd he (by simp)
  · rw [← hτ c hc, ival_succ]
    simp

/-- A letter of `j`: an event of `i` is the letter itself, when `i = j` and the cell is the
current one, or an event of the rest. -/
lemma wit_letter (j : Fin k) (u : List (Fin k ⊕ Ch)) (i : Fin k) (τ : Ch → ℕ) :
    Wit C (.inl j :: u) i τ ↔ (j = i ∧ ∀ c ∈ C i, τ c = 0) ∨ Wit C u i τ := by
  rw [wit_cons]
  have e : ∀ p, (∀ d ∈ C i, ival (.inl j :: u) d (p + 1) = τ d) ↔ ∀ d ∈ C i, ival u d p = τ d := by
    intro p
    refine forall₂_congr fun d _ => ?_
    rw [ival_succ]
    simp
  simp only [Sum.inl.injEq, e]
  rfl

/-- The open joint tuples are bounded, so finitely many. -/
lemma open_bound (hC : ∀ c, ∃ i, c ∈ C i) {u : List (Fin k ⊕ Ch)} {pl us : Finset (Fin k)}
    {τ : Ch → ℕ} (h : Open C u pl us τ) (c : Ch) : τ c ≤ u.length := by
  obtain ⟨i, hi⟩ := hC c
  by_cases hip : i ∈ pl
  · rw [h.1 c ⟨i, hip, hi⟩]
    exact Nat.zero_le _
  · obtain ⟨p, hp, -, hτ⟩ := (h.2 i hip).1
    rw [← hτ c hi]
    exact le_trans (ival_le u c p) hp.le

lemma open_finite [Finite Ch] (hC : ∀ c, ∃ i, c ∈ C i) (u : List (Fin k ⊕ Ch))
    (pl us : Finset (Fin k)) : {τ | Open C u pl us τ}.Finite :=
  (Set.Finite.pi (t := fun _ => Set.Iic u.length) (fun _ => Set.finite_Iic _)).subset
    (fun _ h c _ => open_bound C hC h c)

/-- The accepting runs from a state count the joint tuples still open from it. -/
theorem runs_eq [Finite Ch] (hC : ∀ c, ∃ i, c ∈ C i) :
    ∀ (u : List (Fin k ⊕ Ch)) (pl us : Finset (Fin k)),
      runs C u (pl, us) = {τ | Open C u pl us τ}.ncard := by
  intro u
  induction u with
  | nil =>
    intro pl us
    simp only [runs]
    by_cases hpl : pl = Finset.univ
    · have hset : {τ | Open C [] pl us τ} = {fun _ => 0} := by
        ext τ
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · intro h
          funext c
          obtain ⟨i, hi⟩ := hC c
          exact h.1 c ⟨i, hpl ▸ Finset.mem_univ i, hi⟩
        · rintro rfl
          exact ⟨fun _ _ => rfl, fun i hi => absurd (hpl ▸ Finset.mem_univ i) hi⟩
      rw [hset, Set.ncard_singleton]
      simp [hpl]
    · have hset : {τ | Open C [] pl us τ} = ∅ := by
        ext τ
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        obtain ⟨i, hi⟩ : ∃ i, i ∉ pl := by
          by_contra hall
          push Not at hall
          exact hpl (Finset.eq_univ_iff_forall.mpr hall)
        obtain ⟨p, hp, -⟩ := (h.2 i hi).1
        simp at hp
      rw [hset, Set.ncard_empty]
      simp [hpl]
  | cons e u ih =>
    intro pl us
    cases e with
    | inr c =>
      simp only [runs, step]
      set m := carriers C c with hm
      by_cases hlive : pl ∩ m = ∅ ∨ m ⊆ pl
      · simp only [hlive, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero]
        rw [ih]
        by_cases h0 : pl ∩ m = ∅
        · have hnp : ∀ i ∈ pl, c ∉ C i := fun i hi hci => by
            have : i ∈ pl ∩ m := Finset.mem_inter.mpr ⟨hi, (mem_carriers C).mpr hci⟩
            rw [h0] at this
            simp at this
          have hset : {τ | Open C (.inr c :: u) pl us τ} =
              (fun τ' => Function.update τ' c (τ' c + 1)) '' {τ | Open C u pl (us \ m) τ} := by
            ext τ
            simp only [Set.mem_ofPred_eq, Set.mem_image]
            constructor
            · intro h
              obtain ⟨i₀, hi₀⟩ := hC c
              have hi₀p : i₀ ∉ pl := fun hp => hnp i₀ hp hi₀
              have hpos := wit_tick_pos C hi₀ (h.2 i₀ hi₀p).1
              refine ⟨Function.update τ c (τ c - 1), ⟨fun d ⟨i, hi, hd⟩ => ?_, fun i hi => ?_⟩, ?_⟩
              · have hdc : d ≠ c := fun hdc => hnp i hi (hdc ▸ hd)
                rw [Function.update_of_ne hdc]
                exact h.1 d ⟨i, hi, hd⟩
              · refine ⟨?_, fun hus hz => ?_⟩
                · rw [← wit_tick_shift C c u i]
                  have e : Function.update (Function.update τ c (τ c - 1)) c
                      (Function.update τ c (τ c - 1) c + 1) = τ := by
                    funext d
                    by_cases hd : d = c
                    · subst hd
                      simp only [Function.update_self]
                      omega
                    · simp [Function.update_of_ne hd]
                  rw [e]
                  exact (h.2 i hi).1
                · obtain ⟨hus', him⟩ := Finset.mem_sdiff.mp hus
                  have hci : c ∉ C i := fun hci => him ((mem_carriers C).mpr hci)
                  refine (h.2 i hi).2 hus' fun d hd => ?_
                  have hdc : d ≠ c := fun hdc => hci (hdc ▸ hd)
                  have := hz d hd
                  rwa [Function.update_of_ne hdc] at this
              · funext d
                by_cases hd : d = c
                · subst hd
                  simp only [Function.update_self]
                  omega
                · simp [Function.update_of_ne hd]
            · rintro ⟨τ', ⟨h1, h2⟩, rfl⟩
              refine ⟨fun d ⟨i, hi, hd⟩ => ?_, fun i hi => ⟨?_, fun hus hz => ?_⟩⟩
              · have hdc : d ≠ c := fun hdc => hnp i hi (hdc ▸ hd)
                rw [Function.update_of_ne hdc]
                exact h1 d ⟨i, hi, hd⟩
              · exact (wit_tick_shift C c u i τ').mpr (h2 i hi).1
              · by_cases hci : c ∈ C i
                · have := hz c hci
                  simp at this
                · have him : i ∉ m := fun h => hci ((mem_carriers C).mp h)
                  refine (h2 i hi).2 (Finset.mem_sdiff.mpr ⟨hus, him⟩) fun d hd => ?_
                  have hdc : d ≠ c := fun hdc => hci (hdc ▸ hd)
                  have := hz d hd
                  rwa [Function.update_of_ne hdc] at this
          rw [hset, Set.ncard_image_of_injective]
          intro τ₁ τ₂ heq
          funext d
          have h1 := congrFun heq d
          by_cases hd : d = c
          · subst hd
            simp only [Function.update_self] at h1
            omega
          · simpa [Function.update_of_ne hd] using h1
        · have hsub : m ⊆ pl := hlive.resolve_left h0
          have hoff : ∀ i ∉ pl, c ∉ C i := fun i hi hci => hi (hsub ((mem_carriers C).mpr hci))
          have hset : {τ | Open C (.inr c :: u) pl us τ} = {τ | Open C u pl (us \ m) τ} := by
            ext τ
            simp only [Set.mem_ofPred_eq, Open]
            refine and_congr Iff.rfl (forall₂_congr fun i hi => and_congr
              (wit_tick_off C (hoff i hi) u τ) ?_)
            have him : i ∉ m := fun h => hoff i hi ((mem_carriers C).mp h)
            simp [Finset.mem_sdiff, him]
          rw [hset]
      · simp only [hlive, ↓reduceIte, List.map_nil, List.sum_nil]
        push Not at hlive
        obtain ⟨hne, hnsub⟩ := hlive
        obtain ⟨i₁, hi₁⟩ := hne
        obtain ⟨i₂, hi₂m, hi₂p⟩ := Finset.not_subset.mp hnsub
        have hset : {τ | Open C (.inr c :: u) pl us τ} = ∅ := by
          ext τ
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro h
          obtain ⟨hi₁p, hi₁m⟩ := Finset.mem_inter.mp hi₁
          have h0 := h.1 c ⟨i₁, hi₁p, (mem_carriers C).mp hi₁m⟩
          have hpos := wit_tick_pos C ((mem_carriers C).mp hi₂m) (h.2 i₂ hi₂p).1
          omega
        rw [hset, Set.ncard_empty]
    | inl j =>
      simp only [runs, step]
      by_cases hj : j ∉ pl ∧ j ∉ us
      · simp only [hj, not_false_eq_true, and_self, ↓reduceIte, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, add_zero, ih]
        have hset : {τ | Open C (.inl j :: u) pl us τ} =
            {τ | Open C u pl (insert j us) τ} ∪ {τ | Open C u (insert j pl) (insert j us) τ} := by
          ext τ
          simp only [Set.mem_ofPred_eq, Set.mem_union]
          constructor
          · intro h
            by_cases hz : ∀ c ∈ C j, τ c = 0
            · right
              refine ⟨fun c ⟨i, hi, hc⟩ => ?_, fun i hi => ?_⟩
              · rcases Finset.mem_insert.mp hi with rfl | hi
                · exact hz c hc
                · exact h.1 c ⟨i, hi, hc⟩
              · have hij : i ≠ j := fun hij => hi (hij ▸ Finset.mem_insert_self j pl)
                have hip : i ∉ pl := fun hp => hi (Finset.mem_insert_of_mem hp)
                refine ⟨?_, fun hus => ?_⟩
                · rcases (wit_letter C j u i τ).mp (h.2 i hip).1 with ⟨hji, -⟩ | hw
                  · exact absurd hji.symm hij
                  · exact hw
                · exact (h.2 i hip).2 ((Finset.mem_insert.mp hus).resolve_left hij)
            · left
              refine ⟨h.1, fun i hi => ⟨?_, fun hus => ?_⟩⟩
              · rcases (wit_letter C j u i τ).mp (h.2 i hi).1 with ⟨rfl, hzi⟩ | hw
                · exact absurd hzi hz
                · exact hw
              · rcases Finset.mem_insert.mp hus with rfl | hus
                · exact hz
                · exact (h.2 i hi).2 hus
          · rintro (h | h)
            · exact ⟨h.1, fun i hi => ⟨(wit_letter C j u i τ).mpr (Or.inr (h.2 i hi).1),
                fun hus => (h.2 i hi).2 (Finset.mem_insert_of_mem hus)⟩⟩
            · refine ⟨fun c ⟨i, hi, hc⟩ => h.1 c ⟨i, Finset.mem_insert_of_mem hi, hc⟩,
                fun i hi => ?_⟩
              by_cases hij : i = j
              · subst hij
                refine ⟨(wit_letter C i u i τ).mpr (Or.inl ⟨rfl, fun c hc => ?_⟩),
                  fun hus => absurd hus hj.2⟩
                exact h.1 c ⟨i, Finset.mem_insert_self i pl, hc⟩
              · have hi' : i ∉ insert j pl := by simp [hij, hi]
                exact ⟨(wit_letter C j u i τ).mpr (Or.inr (h.2 i hi').1),
                  fun hus => (h.2 i hi').2 (Finset.mem_insert_of_mem hus)⟩
        have hdisj : Disjoint {τ | Open C u pl (insert j us) τ}
            {τ | Open C u (insert j pl) (insert j us) τ} := by
          rw [Set.disjoint_left]
          intro τ h1 h2
          exact (h1.2 j hj.1).2 (Finset.mem_insert_self j us)
            fun c hc => h2.1 c ⟨j, Finset.mem_insert_self j pl, hc⟩
        rw [hset, Set.ncard_union_eq hdisj (open_finite C hC u pl _)
          (open_finite C hC u _ _)]
      · simp only [hj, ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero, ih]
        have hset : {τ | Open C (.inl j :: u) pl us τ} = {τ | Open C u pl (insert j us) τ} := by
          ext τ
          simp only [Set.mem_ofPred_eq]
          constructor
          · intro h
            refine ⟨h.1, fun i hi => ⟨?_, fun hus => ?_⟩⟩
            · rcases (wit_letter C j u i τ).mp (h.2 i hi).1 with ⟨rfl, hzi⟩ | hw
              · have hjus : j ∈ us := by
                  by_contra hjus
                  exact hj ⟨hi, hjus⟩
                exact absurd hzi ((h.2 j hi).2 hjus)
              · exact hw
            · rcases Finset.mem_insert.mp hus with rfl | hus
              · have hjus : i ∈ us := by
                  by_contra hjus
                  exact hj ⟨hi, hjus⟩
                exact (h.2 i hi).2 hjus
              · exact (h.2 i hi).2 hus
          · intro h
            exact ⟨h.1, fun i hi => ⟨(wit_letter C j u i τ).mpr (Or.inr (h.2 i hi).1),
              fun hus => (h.2 i hi).2 (Finset.mem_insert_of_mem hus)⟩⟩
        rw [hset]

/-- One run per joint tuple: the accepting runs from the empty state are exactly as many as the
joint tuples. -/
theorem one_run_per_tuple [Finite Ch] (hC : ∀ c, ∃ i, c ∈ C i) (u : List (Fin k ⊕ Ch)) :
    runs C u (∅, ∅) = {τ | Joint C u τ}.ncard := by
  rw [runs_eq C hC]
  congr 1
  ext τ
  simp [Open, Joint]

end JointAutomaton

end BaseMonoidLattice
