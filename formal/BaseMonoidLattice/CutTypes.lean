/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.EdgeExtension

/-!
# Cut types and the Cut law on faces

`docs/MULTI_BASE_LATTICE.md`, "Geometry of tracks": a cut's type is the set of tracks aligned at
it; a joint reading over the tracks `S` obeys the Cut law exactly on the cuts aligned on `S` or on
any set containing `S`, and readings and cut types sit on the same cube.

The tracks share a clock: shared letters `T` that every track carries. At a consistent cut,
track `i` may be cut just after a shared letter or at its start (`After`), and just before one or
at its end (`Before`). The cut has two types, the tracks cut just after the shared letter below
it and the tracks cut just before the one above it, and it is aligned on `S` when one of them
contains `S` (`Aligned`, `aligned_iff`), hence also on every subset of `S` (`Aligned.mono`). A
joint reading over `S` reads the content through the tracks of `S` alone
(`EdgeExtension.trackContent`, trivial off `S`). It obeys the Cut law at every cut aligned on `S`
(`cut_law_aligned`), and at every other cut some joint reading over `S` fails: the count of pairs
of a letter of one track of `S` and a letter of another, or of the same, in one interval
(`not_aligned_fails`). Underneath, with cancellation the Cut law holds at a cut exactly when the
interval value adds over the two open intervals that meet there (`read_mul_iff`).
-/

@[expose] public section

namespace BaseMonoidLattice

namespace CutTypes

open ProjectionLemma EdgeExtension EdgeExtension.Ext

variable {α ι B M : Type*} [DecidableEq α] [Monoid B]

/-- The open interval at the right edge of an extended value. -/
def rightEdge {φ : B → M} : Ext φ → B
  | edge b => b
  | span _ _ r => r

/-- The open interval at the left edge of an extended value. -/
def leftEdge {φ : B → M} : Ext φ → B
  | edge b => b
  | span l _ _ => l

omit [DecidableEq α] in
/-- With cancellation, the Cut law holds at a cut exactly when the interval value adds over the
two open intervals that meet there. -/
theorem read_mul_iff [CancelMonoid M] {φ : B → M} (e₁ e₂ : Ext φ) :
    read (e₁ * e₂) = read e₁ * read e₂ ↔
      φ (rightEdge e₁ * leftEdge e₂) = φ (rightEdge e₁) * φ (leftEdge e₂) := by
  rcases e₁ with b₁ | ⟨l₁, x₁, r₁⟩ <;> rcases e₂ with b₂ | ⟨l₂, x₂, r₂⟩
  · exact Iff.rfl
  · change φ (b₁ * l₂) * x₂ * φ r₂ = φ b₁ * (φ l₂ * x₂ * φ r₂) ↔ φ (b₁ * l₂) = φ b₁ * φ l₂
    rw [show φ (b₁ * l₂) * x₂ * φ r₂ = φ (b₁ * l₂) * (x₂ * φ r₂) from mul_assoc _ _ _,
      show φ b₁ * (φ l₂ * x₂ * φ r₂) = φ b₁ * φ l₂ * (x₂ * φ r₂) by simp only [mul_assoc]]
    exact mul_right_cancel_iff
  · change φ l₁ * x₁ * φ (r₁ * b₂) = φ l₁ * x₁ * φ r₁ * φ b₂ ↔ φ (r₁ * b₂) = φ r₁ * φ b₂
    rw [show φ l₁ * x₁ * φ r₁ * φ b₂ = φ l₁ * x₁ * (φ r₁ * φ b₂) from mul_assoc _ _ _]
    exact mul_left_cancel_iff
  · change φ l₁ * (x₁ * φ (r₁ * l₂) * x₂) * φ r₂ = φ l₁ * x₁ * φ r₁ * (φ l₂ * x₂ * φ r₂) ↔
      φ (r₁ * l₂) = φ r₁ * φ l₂
    rw [show φ l₁ * (x₁ * φ (r₁ * l₂) * x₂) * φ r₂ = φ l₁ * x₁ * (φ (r₁ * l₂) * (x₂ * φ r₂)) by
        simp only [mul_assoc],
      show φ l₁ * x₁ * φ r₁ * (φ l₂ * x₂ * φ r₂) = φ l₁ * x₁ * (φ r₁ * φ l₂ * (x₂ * φ r₂)) by
        simp only [mul_assoc],
      mul_left_cancel_iff, mul_right_cancel_iff]

omit [DecidableEq α] in
/-- A word holding a letter of `T` splits at the last one. -/
lemma split_last {T : Finset α} : ∀ v : List α, (∃ a ∈ v, a ∈ T) →
    ∃ W s R, s ∈ T ∧ v = W ++ s :: R ∧ ∀ a ∈ R, a ∉ T := by
  intro v
  induction v with
  | nil =>
    intro h
    obtain ⟨a, ha, _⟩ := h
    simp at ha
  | cons b v ih =>
    intro h
    by_cases h' : ∃ a ∈ v, a ∈ T
    · obtain ⟨W, s, R, hs, hv, hR⟩ := ih h'
      exact ⟨b :: W, s, R, hs, by simp [hv], hR⟩
    · push Not at h'
      obtain ⟨a, ha, haT⟩ := h
      have hb : b ∈ T := by
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact haT
        · exact absurd haT (h' a ha')
      exact ⟨[], b, v, hb, by simp, h'⟩

omit [DecidableEq α] in
/-- ... and at the first. -/
lemma split_first {T : Finset α} : ∀ v : List α, (∃ a ∈ v, a ∈ T) →
    ∃ L s W, s ∈ T ∧ v = L ++ s :: W ∧ ∀ a ∈ L, a ∉ T := by
  intro v
  induction v with
  | nil =>
    intro h
    obtain ⟨a, ha, _⟩ := h
    simp at ha
  | cons b v ih =>
    intro h
    by_cases hb : b ∈ T
    · exact ⟨[], b, v, hb, by simp, by simp⟩
    · obtain ⟨a, ha, haT⟩ := h
      have h' : ∃ a ∈ v, a ∈ T := by
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact absurd haT hb
        · exact ⟨a, ha', haT⟩
      obtain ⟨L, s, W, hs, hv, hL⟩ := ih h'
      refine ⟨b :: L, s, W, hs, by simp [hv], ?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact hb
      · exact hL a ha'

variable (A : ι → Finset α) (T : Finset α)

/-- Track `i` is cut just after a shared letter, or at its start. -/
def After (u : List α) (c : ι → ℕ) (i : ι) : Prop :=
  ∀ x ∈ ((proj A i u).take (c i)).getLast?, x ∈ T

/-- Track `i` is cut just before a shared letter, or at its end. -/
def Before (u : List α) (c : ι → ℕ) (i : ι) : Prop :=
  ∀ x ∈ ((proj A i u).drop (c i)).head?, x ∈ T

/-- The cut is aligned on the tracks `S`: all of them are cut just after the shared letter below
it, or all just before the one above it. -/
def Aligned (u : List α) (c : ι → ℕ) (S : Set ι) : Prop :=
  (∀ i ∈ S, After A T u c i) ∨ ∀ i ∈ S, Before A T u c i

/-- The cut's two types: aligned on `S` when one of them contains `S`. -/
theorem aligned_iff (u : List α) (c : ι → ℕ) (S : Set ι) :
    Aligned A T u c S ↔ S ⊆ {i | After A T u c i} ∨ S ⊆ {i | Before A T u c i} := Iff.rfl

variable {A T}

/-- A cut aligned on a set of tracks is aligned on each of its subsets. -/
theorem Aligned.mono {u : List α} {c : ι → ℕ} {S S' : Set ι} (h : Aligned A T u c S')
    (hS : S ⊆ S') : Aligned A T u c S := by
  rcases h with h | h
  · exact Or.inl fun i hi => h i (hS hi)
  · exact Or.inr fun i hi => h i (hS hi)

variable {N : ι → Type*} [∀ i, Monoid (N i)]

omit [Monoid B] in
/-- Content read through the tracks of `S` is trivial on a word none of them sees. -/
lemma content_one {S : Set ι} (σ : ∀ i, α → N i) (hσ : ∀ i ∉ S, ∀ a, σ i a = 1) {R : List α}
    (hR : ∀ i ∈ S, proj A i R = []) : (R.map (trackContent A σ)).prod = 1 := by
  rw [trackContent_prod]
  funext i
  by_cases hi : i ∈ S
  · simp [hR i hi]
  · have e : σ i = fun _ => 1 := funext (hσ i hi)
    simp [e]

omit [Monoid B] in
/-- A track cut just after a shared letter sees nothing of the last interval below the cut. -/
lemma after_last {u v₁ W R : List α} {c : ι → ℕ} {i : ι} {s : α} (hT : ∀ a ∈ T, ∀ i, a ∈ A i)
    (h₁ : proj A i v₁ = (proj A i u).take (c i)) (hv : v₁ = W ++ s :: R) (hs : s ∈ T)
    (hR : ∀ a ∈ R, a ∉ T) (hA : After A T u c i) : proj A i R = [] := by
  unfold After at hA
  rw [← h₁, hv, proj_append, SynchronizedCuts.proj_cons_of_mem (hT s hs i)] at hA
  rcases List.eq_nil_or_concat (proj A i R) with h | ⟨R', y, h⟩
  · exact h
  · exfalso
    rw [List.concat_eq_append] at h
    rw [h, show proj A i W ++ s :: (R' ++ [y]) = (proj A i W ++ s :: R') ++ [y] by simp] at hA
    have hy : y ∈ proj A i R := by rw [h]; simp
    exact hR y (List.mem_of_mem_filter hy)
      (hA y (by simp only [List.getLast?_concat, Option.mem_some_iff]))

omit [Monoid B] in
/-- A track cut just before a shared letter sees nothing of the first interval above the cut. -/
lemma before_first {u v₂ L W : List α} {c : ι → ℕ} {i : ι} {s : α} (hT : ∀ a ∈ T, ∀ i, a ∈ A i)
    (h₂ : proj A i v₂ = (proj A i u).drop (c i)) (hv : v₂ = L ++ s :: W) (hs : s ∈ T)
    (hL : ∀ a ∈ L, a ∉ T) (hB : Before A T u c i) : proj A i L = [] := by
  unfold Before at hB
  rw [← h₂, hv, proj_append, SynchronizedCuts.proj_cons_of_mem (hT s hs i)] at hB
  rcases h : proj A i L with _ | ⟨y, L'⟩
  · rfl
  · exfalso
    rw [h] at hB
    have hy : y ∈ proj A i L := by rw [h]; simp
    exact hL y (List.mem_of_mem_filter hy) (hB y (by simp))

omit [Monoid B] in
/-- A track cut just after a shared letter, or at its start, of a word with no shared letter sees
none of it. -/
lemma after_free {u v₁ : List α} {c : ι → ℕ} {i : ι}
    (h₁ : proj A i v₁ = (proj A i u).take (c i)) (hv : ∀ a ∈ v₁, a ∉ T)
    (hA : After A T u c i) : proj A i v₁ = [] := by
  unfold After at hA
  rw [← h₁] at hA
  rcases List.eq_nil_or_concat (proj A i v₁) with h | ⟨R', y, h⟩
  · exact h
  · exfalso
    rw [h] at hA
    have hy : y ∈ proj A i v₁ := by rw [h]; simp
    exact hv y (List.mem_of_mem_filter hy) (hA y (by simp))

omit [Monoid B] in
/-- A track cut just before a shared letter, or at its end, of a word with no shared letter sees
none of it. -/
lemma before_free {u v₂ : List α} {c : ι → ℕ} {i : ι}
    (h₂ : proj A i v₂ = (proj A i u).drop (c i)) (hv : ∀ a ∈ v₂, a ∉ T)
    (hB : Before A T u c i) : proj A i v₂ = [] := by
  unfold Before at hB
  rw [← h₂] at hB
  rcases h : proj A i v₂ with _ | ⟨y, L'⟩
  · rfl
  · exfalso
    rw [h] at hB
    have hy : y ∈ proj A i v₂ := by rw [h]; simp
    exact hv y (List.mem_of_mem_filter hy) (hB y (by simp))

omit [Monoid B] in
/-- Every joint reading over `S` obeys the Cut law at every cut aligned on `S`. -/
theorem cut_law_aligned [Monoid M] (hα : ∀ a, ∃ i, a ∈ A i) (hT : ∀ a ∈ T, ∀ i, a ∈ A i)
    {S : Set ι} (σ : ∀ i, α → N i) (hσ : ∀ i ∉ S, ∀ a, σ i a = 1) (φ : (∀ i, N i) → M)
    (hφ : φ 1 = 1) (ψ : α → M) {u v₁ v₂ : List α} {c : ι → ℕ}
    (h₁ : ∀ i, proj A i v₁ = (proj A i u).take (c i))
    (h₂ : ∀ i, proj A i v₂ = (proj A i u).drop (c i)) (hal : Aligned A T u c S) :
    joint T (trackContent A σ) φ ψ u =
      joint T (trackContent A σ) φ ψ v₁ * joint T (trackContent A σ) φ ψ v₂ := by
  have hext := ext_cut_law T (trackContent A σ) φ ψ hα hT (trackContent_comm σ) h₁ h₂
  rw [← read_ext, ← read_ext, ← read_ext, hext]
  rcases hal with hal | hal
  · by_cases hv : ∃ a ∈ v₁, a ∈ T
    · obtain ⟨W, s, R, hs, hv₁, hR⟩ := split_last v₁ hv
      obtain ⟨l, x, he⟩ := ext_right T (trackContent A σ) φ ψ W R hs hR
      rw [← hv₁, content_one σ hσ (fun i hi => after_last hT (h₁ i) hv₁ hs hR (hal i hi))] at he
      rw [he, read_span_one_mul hφ]
    · push Not at hv
      rw [ext_edge T (trackContent A σ) φ ψ v₁ hv,
        content_one σ hσ (fun i hi => after_free (h₁ i) hv (hal i hi)), ← one_def, one_mul]
      change _ = φ 1 * _
      rw [hφ, one_mul]
  · by_cases hv : ∃ a ∈ v₂, a ∈ T
    · obtain ⟨L, s, W, hs, hv₂, hL⟩ := split_first v₂ hv
      obtain ⟨x, r, he⟩ := ext_left T (trackContent A σ) φ ψ L W hs hL
      rw [← hv₂, content_one σ hσ (fun i hi => before_first hT (h₂ i) hv₂ hs hL (hal i hi))] at he
      rw [he, read_mul_span hφ]
    · push Not at hv
      rw [ext_edge T (trackContent A σ) φ ψ v₂ hv,
        content_one σ hσ (fun i hi => before_free (h₂ i) hv (hal i hi)), ← one_def, mul_one]
      change _ = _ * φ 1
      rw [hφ, mul_one]

omit [DecidableEq α] [Monoid B] in
lemma prod_ofAdd_one (l : List α) :
    (l.map fun _ => Multiplicative.ofAdd (1 : ℕ)).prod = Multiplicative.ofAdd l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons, ih, ← ofAdd_add, List.length_cons, Nat.add_comm]

omit [Monoid B] in
/-- The right edge of a word's extension is the content after its last shared letter. -/
lemma right_content (β : α → B') [Monoid B'] (φ : B' → M) (ψ : α → M) [Monoid M]
    (v : List α) : ∃ P R, v = P ++ R ∧ (∀ a ∈ R, a ∉ T) ∧
      (P = [] ∨ ∃ P' s, s ∈ T ∧ P = P' ++ [s]) ∧ rightEdge (ext T β φ ψ v) = (R.map β).prod := by
  by_cases h : ∃ a ∈ v, a ∈ T
  · obtain ⟨W, s, R, hs, hv, hR⟩ := split_last v h
    obtain ⟨l, x, he⟩ := ext_right T β φ ψ W R hs hR
    refine ⟨W ++ [s], R, by simp [hv], hR, Or.inr ⟨W, s, hs, rfl⟩, ?_⟩
    rw [hv, he]
    rfl
  · push Not at h
    refine ⟨[], v, by simp, h, Or.inl rfl, ?_⟩
    rw [ext_edge T β φ ψ v h]
    rfl

omit [Monoid B] in
/-- The left edge of a word's extension is the content before its first shared letter. -/
lemma left_content (β : α → B') [Monoid B'] (φ : B' → M) (ψ : α → M) [Monoid M]
    (v : List α) : ∃ L W, v = L ++ W ∧ (∀ a ∈ L, a ∉ T) ∧
      (W = [] ∨ ∃ s W', s ∈ T ∧ W = s :: W') ∧ leftEdge (ext T β φ ψ v) = (L.map β).prod := by
  by_cases h : ∃ a ∈ v, a ∈ T
  · obtain ⟨L, s, W, hs, hv, hL⟩ := split_first v h
    obtain ⟨x, r, he⟩ := ext_left T β φ ψ L W hs hL
    refine ⟨L, s :: W, hv, hL, Or.inr ⟨s, W, hs, rfl⟩, ?_⟩
    rw [hv, he]
    rfl
  · push Not at h
    refine ⟨v, [], by simp, h, Or.inl rfl, ?_⟩
    rw [ext_edge T β φ ψ v h]
    rfl

omit [Monoid B] in
/-- At every cut not aligned on `S` some joint reading over `S` fails: the count of pairs of a
letter of a track `i` of `S` cut inside an interval below and a letter of a track `j` of `S` cut
inside it above, in one interval. -/
theorem not_aligned_fails (hα : ∀ a, ∃ i, a ∈ A i) (hT : ∀ a ∈ T, ∀ i, a ∈ A i) {S : Set ι}
    {u v₁ v₂ : List α} {c : ι → ℕ}
    (h₁ : ∀ i, proj A i v₁ = (proj A i u).take (c i))
    (h₂ : ∀ i, proj A i v₂ = (proj A i u).drop (c i)) (hal : ¬ Aligned A T u c S) :
    ∃ (σ : ι → α → Multiplicative ℕ) (φ : (ι → Multiplicative ℕ) → Multiplicative ℕ),
      (∀ i ∉ S, ∀ a, σ i a = 1) ∧ φ 1 = 1 ∧
      joint T (trackContent A σ) φ (fun _ => 1) u ≠
        joint T (trackContent A σ) φ (fun _ => 1) v₁ *
          joint T (trackContent A σ) φ (fun _ => 1) v₂ := by
  classical
  simp only [Aligned, not_or] at hal
  obtain ⟨hA, hB⟩ := hal
  push Not at hA hB
  obtain ⟨i, hiS, hi⟩ := hA
  obtain ⟨j, hjS, hj⟩ := hB
  let σ : ι → α → Multiplicative ℕ := fun k _ => if k ∈ S then Multiplicative.ofAdd 1 else 1
  let φ : (ι → Multiplicative ℕ) → Multiplicative ℕ :=
    fun b => Multiplicative.ofAdd (Multiplicative.toAdd (b i) * Multiplicative.toAdd (b j))
  refine ⟨σ, φ, fun k hk a => by simp [σ, hk], by simp [φ], ?_⟩
  obtain ⟨P, R, hv₁, hR, hP, hr⟩ := right_content (T := T) (trackContent A σ) φ (fun _ => 1) v₁
  obtain ⟨L, W, hv₂, hL, hW, hl⟩ := left_content (T := T) (trackContent A σ) φ (fun _ => 1) v₂
  have hRne : proj A i R ≠ [] := by
    intro hR0
    apply hi
    unfold After
    rw [← h₁ i, hv₁, proj_append, hR0, List.append_nil]
    rcases hP with rfl | ⟨P', s, hs, rfl⟩
    · simp [proj]
    · rw [proj_append, SynchronizedCuts.proj_cons_of_mem (hT s hs i)]
      simp [proj, hs]
  have hLne : proj A j L ≠ [] := by
    intro hL0
    apply hj
    unfold Before
    rw [← h₂ j, hv₂, proj_append, hL0, List.nil_append]
    rcases hW with rfl | ⟨s, W', hs, rfl⟩
    · simp [proj]
    · rw [SynchronizedCuts.proj_cons_of_mem (hT s hs j)]
      simp [hs]
  have hext := ext_cut_law T (trackContent A σ) φ (fun _ => 1) hα hT (trackContent_comm σ) h₁ h₂
  rw [← read_ext, ← read_ext, ← read_ext, hext]
  intro heq
  rw [read_mul_iff, hr, hl, trackContent_prod, trackContent_prod] at heq
  simp only [φ, σ, Pi.mul_apply, hiS, hjS, ↓reduceIte, prod_ofAdd_one, toAdd_ofAdd,
    ← ofAdd_add] at heq
  have h1 := List.length_pos_of_ne_nil hRne
  have h2 := List.length_pos_of_ne_nil hLne
  have := Multiplicative.ofAdd.injective heq
  nlinarith

end CutTypes

end BaseMonoidLattice
