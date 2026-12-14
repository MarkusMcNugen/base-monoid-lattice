/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.AutomatonStates
public import BaseMonoidLattice.SynchronizedCuts
public import BaseMonoidLattice.QueryRoute

/-!
# Transfer matrices: counts are readings, and the automaton reads the trace monoid

`docs/MULTI_BASE_LATTICE.md`, "Joint readings are automata": counts and existence are readings, a
span's value is its transfer matrix and the Cut law is matrix multiplication; matrices of symbols
on tracks that share nothing commute, so the automaton is a reading of the trace monoid itself and
the k-track Pyramid can keep it at every consistent cut.

A symbol's transfer matrix counts the ways it steps one state to another (`M`), and a span's is
the product of its symbols' (`T`), so the Cut law is matrix multiplication (`T_append`). A state's
accepting runs are its row of the transfer matrix against the accepting states (`runs_eq_T`), and
existence is read off the matrices' supports, which compose (`T_append_ne_zero`,
`runs_ne_zero_iff`). The Pyramid keeps the matrices of the dyadic spans of an input, and every span
reads as the product of at most `2 ⌈log2 n⌉` of them (`slice_append`, `pyramid_matrices`).
Relation `i`'s track holds its letter and the ticks of its channels
(`tracks`). Two symbols no track carries together step independently (`step_comm`), so their
matrices commute (`M_comm`), and the transfer matrix takes one value on trace-equivalent inputs
(`T_trace`) and, every channel being carried, is the product of its values on the two sides of
every consistent cut (`T_cut`).
-/

@[expose] public section

namespace BaseMonoidLattice

namespace JointAutomaton

open ProjectionLemma

variable {k : ℕ} {Ch : Type*} [DecidableEq Ch] (C : Fin k → Finset Ch)

/-- A symbol's transfer matrix: the ways it steps one state to another. -/
def M (e : Fin k ⊕ Ch) :
    Matrix (Finset (Fin k) × Finset (Fin k)) (Finset (Fin k) × Finset (Fin k)) ℕ :=
  fun s t => (step C e s).count t

/-- A span's transfer matrix: its symbols' matrices joined in order. -/
def T (u : List (Fin k ⊕ Ch)) :
    Matrix (Finset (Fin k) × Finset (Fin k)) (Finset (Fin k) × Finset (Fin k)) ℕ :=
  (u.map (M C)).prod

/-- The Cut law is matrix multiplication. -/
theorem T_append (u v : List (Fin k ⊕ Ch)) : T C (u ++ v) = T C u * T C v := by
  simp only [T, List.map_append, List.prod_append]

omit [DecidableEq Ch] in
lemma sum_count_mul (l : List (Finset (Fin k) × Finset (Fin k)))
    (f : Finset (Fin k) × Finset (Fin k) → ℕ) : ∑ t, l.count t * f t = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.count_cons, beq_iff_eq, add_mul, Finset.sum_add_distrib, ih, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, List.map_cons,
      List.sum_cons]
    ring

/-- The accepting states. -/
def acc (s : Finset (Fin k) × Finset (Fin k)) : ℕ := if s.1 = Finset.univ then 1 else 0

/-- Counts are readings: a state's accepting runs are its row of the transfer matrix against the
accepting states. -/
theorem runs_eq_T (u : List (Fin k ⊕ Ch)) (s : Finset (Fin k) × Finset (Fin k)) :
    runs C u s = ∑ t, T C u s t * acc t := by
  induction u generalizing s with
  | nil =>
    simp only [runs, T, List.map_nil, List.prod_nil, Matrix.one_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, acc]
  | cons e u ih =>
    simp only [runs]
    have hT : T C (e :: u) = M C e * T C u := by simp only [T, List.map_cons, List.prod_cons]
    simp only [hT, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, ← ih]
    exact (sum_count_mul (step C e s) (runs C u)).symm

/-- Existence is read off the supports, which compose. -/
theorem T_append_ne_zero (u v : List (Fin k ⊕ Ch)) (s t : Finset (Fin k) × Finset (Fin k)) :
    T C (u ++ v) s t ≠ 0 ↔ ∃ m, T C u s m ≠ 0 ∧ T C v m t ≠ 0 := by
  rw [T_append, Matrix.mul_apply, Ne, Finset.sum_eq_zero_iff]
  simp only [Finset.mem_univ, true_implies, mul_eq_zero, not_forall, not_or]

/-- A state has an accepting run exactly when its row of the transfer matrix reaches an accepting
state. -/
theorem runs_ne_zero_iff (u : List (Fin k ⊕ Ch)) (s : Finset (Fin k) × Finset (Fin k)) :
    runs C u s ≠ 0 ↔ ∃ t, T C u s t ≠ 0 ∧ t.1 = Finset.univ := by
  rw [runs_eq_T, Ne, Finset.sum_eq_zero_iff]
  simp only [Finset.mem_univ, true_implies, mul_eq_zero, not_forall, not_or, acc]
  refine exists_congr fun t => and_congr Iff.rfl ?_
  by_cases h : t.1 = Finset.univ <;> simp [h]

omit [DecidableEq Ch] in
/-- The input's events from position `p` up to `q`. -/
def slice (u : List (Fin k ⊕ Ch)) (p q : ℕ) : List (Fin k ⊕ Ch) := (u.drop p).take (q - p)

omit [DecidableEq Ch] in
theorem slice_append (u : List (Fin k ⊕ Ch)) {p q r : ℕ} (hpq : p ≤ q) (hqr : q ≤ r) :
    slice u p r = slice u p q ++ slice u q r := by
  unfold slice
  rw [show r - p = (q - p) + (r - q) by omega, List.take_add, List.drop_drop,
    show p + (q - p) = q by omega]

/-- The Pyramid keeps the matrices: over `n ≥ 2` positions, every span's transfer matrix is the
product of at most `2 ⌈log2 n⌉` matrices of dyadic spans, along a route through Pyramid nodes. -/
theorem pyramid_matrices (u : List (Fin k ⊕ Ch)) {n l r : ℕ} (hn : 2 ≤ n) (hlr : l ≤ r)
    (hr : r ≤ n) :
    ∃ ps : List ℕ, QueryRoute.IsRoute ∅ l ps r ∧ ps.length ≤ 2 * Nat.clog 2 n ∧
      QueryRoute.routeVal (fun p q => T C (slice u p q)) l ps = T C (slice u l r) := by
  obtain ⟨ps, hps, hlen⟩ := QueryRoute.dyadic_route hn hlr hr
  refine ⟨ps, hps, hlen, ?_⟩
  refine (QueryRoute.routeVal_eq (fun p q => T C (slice u p q)) (fun p => ?_)
    (fun p q s hpq hqs => ?_) (by simp) ps l r hps).1
  · simp [slice, T]
  · rw [slice_append u hpq hqs, T_append]

/-- Relation `i`'s track: its letter and the ticks of its channels. -/
def tracks (i : Fin k) : Finset (Fin k ⊕ Ch) :=
  insert (.inl i) ((C i).map ⟨Sum.inr, Sum.inr_injective⟩)

lemma mem_tracks {e : Fin k ⊕ Ch} {i : Fin k} :
    e ∈ tracks C i ↔ e = .inl i ∨ ∃ c ∈ C i, e = .inr c := by
  simp only [tracks, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro (h | ⟨c, hc, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨c, hc, rfl⟩
  · rintro (h | ⟨c, hc, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨c, hc, rfl⟩

lemma live_insert {i : Fin k} {c : Ch} (hc : c ∉ C i) (pl : Finset (Fin k)) :
    (insert i pl ∩ carriers C c = ∅ ∨ carriers C c ⊆ insert i pl) ↔
      (pl ∩ carriers C c = ∅ ∨ carriers C c ⊆ pl) := by
  have him : i ∉ carriers C c := fun h => hc ((mem_carriers C).mp h)
  rw [Finset.insert_inter_of_notMem him, Finset.subset_insert_iff_of_notMem him]

/-- A letter and a tick of a channel its relation does not carry step independently. -/
lemma step_letter_tick {i : Fin k} {c : Ch} (hc : c ∉ C i) (s : Finset (Fin k) × Finset (Fin k)) :
    (step C (.inl i) s).flatMap (step C (.inr c)) =
      (step C (.inr c) s).flatMap (step C (.inl i)) := by
  obtain ⟨pl, us⟩ := s
  have him : i ∉ carriers C c := fun h => hc ((mem_carriers C).mp h)
  have h2 : insert i us \ carriers C c = insert i (us \ carriers C c) :=
    Finset.insert_sdiff_of_notMem _ him
  have h3 : i ∈ us \ carriers C c ↔ i ∈ us := by simp [Finset.mem_sdiff, him]
  by_cases hl : pl ∩ carriers C c = ∅ ∨ carriers C c ⊆ pl <;>
    by_cases hi : i ∈ pl <;> by_cases hu : i ∈ us <;>
    simp [step, live_insert C hc, h2, h3, hl, hi, hu]

/-- Two ticks step independently. -/
lemma step_tick_tick (c d : Ch) (s : Finset (Fin k) × Finset (Fin k)) :
    (step C (.inr c) s).flatMap (step C (.inr d)) =
      (step C (.inr d) s).flatMap (step C (.inr c)) := by
  obtain ⟨pl, us⟩ := s
  by_cases hc : pl ∩ carriers C c = ∅ ∨ carriers C c ⊆ pl <;>
    by_cases hd : pl ∩ carriers C d = ∅ ∨ carriers C d ⊆ pl <;>
    simp [step, hc, hd, sdiff_sdiff_comm]

/-- Letters of two relations step independently. -/
lemma step_letter_letter {i j : Fin k} (hij : i ≠ j) (s : Finset (Fin k) × Finset (Fin k))
    (t : Finset (Fin k) × Finset (Fin k)) :
    ((step C (.inl i) s).flatMap (step C (.inl j))).count t =
      ((step C (.inl j) s).flatMap (step C (.inl i))).count t := by
  obtain ⟨pl, us⟩ := s
  have hji : j ≠ i := Ne.symm hij
  by_cases a : i ∈ pl <;> by_cases b : i ∈ us <;> by_cases c : j ∈ pl <;> by_cases d : j ∈ us <;>
    simp [step, a, b, c, d, hij, hji, Finset.insert_comm i j, List.count_cons]
  ring

/-- Symbols no track carries together step independently. -/
theorem step_comm {e₁ e₂ : Fin k ⊕ Ch} (h : Indep (tracks C) e₁ e₂)
    (s t : Finset (Fin k) × Finset (Fin k)) :
    ((step C e₁ s).flatMap (step C e₂)).count t = ((step C e₂ s).flatMap (step C e₁)).count t := by
  cases e₁ with
  | inl i =>
    cases e₂ with
    | inl j =>
      have hij : i ≠ j := by
        rintro rfl
        exact h i ⟨(mem_tracks C).mpr (Or.inl rfl), (mem_tracks C).mpr (Or.inl rfl)⟩
      exact step_letter_letter C hij s t
    | inr c =>
      have hc : c ∉ C i := fun hc =>
        h i ⟨(mem_tracks C).mpr (Or.inl rfl), (mem_tracks C).mpr (Or.inr ⟨c, hc, rfl⟩)⟩
      rw [step_letter_tick C hc]
  | inr c =>
    cases e₂ with
    | inl j =>
      have hc : c ∉ C j := fun hc =>
        h j ⟨(mem_tracks C).mpr (Or.inr ⟨c, hc, rfl⟩), (mem_tracks C).mpr (Or.inl rfl)⟩
      rw [step_letter_tick C hc]
    | inr d => rw [step_tick_tick]

/-- Matrices of symbols on tracks that share nothing commute. -/
theorem M_comm {e₁ e₂ : Fin k ⊕ Ch} (h : Indep (tracks C) e₁ e₂) :
    M C e₁ * M C e₂ = M C e₂ * M C e₁ := by
  ext s t
  simp only [Matrix.mul_apply, M]
  rw [sum_count_mul (step C e₁ s) (fun m => (step C e₂ m).count t),
    sum_count_mul (step C e₂ s) (fun m => (step C e₁ m).count t)]
  have h' := step_comm C h s t
  rw [List.count_flatMap, List.count_flatMap] at h'
  exact h'

lemma T_singleton (e : Fin k ⊕ Ch) : T C [e] = M C e := by
  simp only [T, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

/-- The automaton is a reading of the trace monoid: one transfer matrix per trace class. -/
theorem T_trace {u v : List (Fin k ⊕ Ch)} (h : Relation.EqvGen (Swap (tracks C)) u v) :
    T C u = T C v :=
  ReadsTrace.reads_trace (T C) (T_append C)
    (fun a b hab => by rw [T_singleton, T_singleton]; exact M_comm C hab) h

/-- Every channel being carried, the transfer matrix is the product of its values on the two sides
of every consistent cut, so the k-track Pyramid can keep it there. -/
theorem T_cut (hC : ∀ c, ∃ i, c ∈ C i) {u v₁ v₂ : List (Fin k ⊕ Ch)} {c : Fin k → ℕ}
    (h₁ : ∀ i, proj (tracks C) i v₁ = (proj (tracks C) i u).take (c i))
    (h₂ : ∀ i, proj (tracks C) i v₂ = (proj (tracks C) i u).drop (c i)) :
    T C u = T C v₁ * T C v₂ := by
  have hin : ∀ e : Fin k ⊕ Ch, ∃ i, e ∈ tracks C i := by
    rintro (i | d)
    · exact ⟨i, (mem_tracks C).mpr (Or.inl rfl)⟩
    · obtain ⟨i, hi⟩ := hC d
      exact ⟨i, (mem_tracks C).mpr (Or.inr ⟨d, hi, rfl⟩)⟩
  exact SynchronizedCuts.cut_law (T C) (T_append C)
    (fun a b hab => by rw [T_singleton, T_singleton]; exact M_comm C hab)
    (fun e _ => hin e) (fun e _ => hin e) h₁ h₂

end JointAutomaton

end BaseMonoidLattice
