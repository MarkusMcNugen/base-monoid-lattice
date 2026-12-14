/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.ConsistentCuts
public import BaseMonoidLattice.ReadsTrace

/-!
# The synchronized Cut law: consistent cuts are factorizations

`docs/MULTI_BASE_LATTICE.md`, the Synchronized Cut law: `of(u . v) == join(of(u), of(v))` at every
consistent cut. A consistent cut `c` of an input `u` splits it: two words `u₁` and `u₂`, together
a rearrangement of `u`, have as track `i`'s projections the first `c i` letters of track `i`'s
word and the rest (`cut_factor`), so `u₁ ++ u₂` and `u` are one element of the combined base.
Conversely the track lengths of the first part of any factorization form a consistent cut
(`factor_cut`): the consistent cuts are exactly the factorizations (`consistent_iff`). A reading
of the combined base obeys the Cut law at every consistent cut, whichever words carry its two
sides (`cut_law`).
-/

@[expose] public section

namespace BaseMonoidLattice

namespace SynchronizedCuts

open ProjectionLemma ConsistentCuts

variable {α ι : Type*} [DecidableEq α] {A : ι → Finset α}

lemma proj_cons_of_mem {a : α} {i : ι} (h : a ∈ A i) (t : List α) :
    proj A i (a :: t) = a :: proj A i t := by
  simp [proj, h]

lemma proj_cons_of_not_mem {a : α} {i : ι} (h : a ∉ A i) (t : List α) :
    proj A i (a :: t) = proj A i t := by
  simp [proj, h]

lemma len_eq (u : List α) (i : ι) : len A u i = (proj A i u).length := rfl

lemma pos_zero (u : List α) (i : ι) : pos A u i 0 = 0 := by
  simp [pos]

lemma pos_succ (a : α) (t : List α) (i : ι) (p : ℕ) :
    pos A (a :: t) i (p + 1) = pos A t i p + (if a ∈ A i then 1 else 0) := by
  by_cases h : a ∈ A i <;> simp [pos, h]

lemma len_cons (a : α) (t : List α) (i : ι) :
    len A (a :: t) i = len A t i + (if a ∈ A i then 1 else 0) := by
  by_cases h : a ∈ A i <;> simp [len, h]

/-- A consistent cut splits the input: two words, together a rearrangement of it, whose track `i`
projections are the first `c i` letters of track `i`'s word and the rest. -/
theorem cut_factor : ∀ (u : List α) (c : ι → ℕ), Consistent A u c →
    ∃ u₁ u₂ : List α, (u₁ ++ u₂).Perm u ∧ (∀ i, proj A i u₁ = (proj A i u).take (c i)) ∧
      ∀ i, proj A i u₂ = (proj A i u).drop (c i) := by
  intro u
  induction u with
  | nil =>
    intro c _
    exact ⟨[], [], List.Perm.refl _, fun i => by simp [proj], fun i => by simp [proj]⟩
  | cons a t ih =>
    intro c hc
    have hget : ∀ p (hp : p < t.length), (a :: t)[p + 1]'(by simp; omega) = t[p] :=
      fun _ _ => rfl
    by_cases hb : ∀ i, a ∈ A i → 0 < c i
    · have hcons : Consistent A t (fun i => if a ∈ A i then c i - 1 else c i) := by
        refine ⟨fun i => ?_, fun p hp i j hi hj => ?_⟩
        · have h1 := hc.1 i
          rw [len_cons] at h1
          by_cases h : a ∈ A i <;> simp only [h, ↓reduceIte] at h1 ⊢ <;> omega
        · have key := hc.2 (p + 1) (by simp; omega) i j (by rw [hget p hp]; exact hi)
            (by rw [hget p hp]; exact hj)
          rw [pos_succ, pos_succ] at key
          have e : ∀ k, (pos A t k p < (if a ∈ A k then c k - 1 else c k) ↔
              pos A t k p + (if a ∈ A k then 1 else 0) < c k) := by
            intro k
            by_cases h : a ∈ A k <;> simp only [h, ↓reduceIte] <;> constructor <;> intro <;> omega
          rw [e i, e j]
          exact key
      obtain ⟨t₁, t₂, hperm, h₁, h₂⟩ := ih _ hcons
      refine ⟨a :: t₁, t₂, hperm.cons a, fun i => ?_, fun i => ?_⟩
      · by_cases h : a ∈ A i
        · obtain ⟨n, hn⟩ : ∃ n, c i = n + 1 := ⟨c i - 1, by have := hb i h; omega⟩
          simp only [proj_cons_of_mem h, h₁ i]
          simp [h, hn]
        · simp only [proj_cons_of_not_mem h, h₁ i]
          simp [h]
      · by_cases h : a ∈ A i
        · obtain ⟨n, hn⟩ : ∃ n, c i = n + 1 := ⟨c i - 1, by have := hb i h; omega⟩
          simp only [proj_cons_of_mem h, h₂ i]
          simp [h, hn]
        · simp only [proj_cons_of_not_mem h, h₂ i]
          simp [h]
    · push Not at hb
      obtain ⟨i₀, hi₀, hc₀⟩ := hb
      have hzero : ∀ j, a ∈ A j → c j = 0 := by
        intro j hj
        have key := hc.2 0 (by simp) i₀ j (by simpa using hi₀) (by simpa using hj)
        rw [pos_zero, pos_zero] at key
        by_contra hne
        exact absurd (key.mpr (Nat.pos_of_ne_zero hne)) (by omega)
      have hcons : Consistent A t c := by
        refine ⟨fun i => ?_, fun p hp i j hi hj => ?_⟩
        · have h1 := hc.1 i
          rw [len_cons] at h1
          by_cases h : a ∈ A i
          · rw [hzero i h]
            exact Nat.zero_le _
          · simp only [h, ↓reduceIte] at h1
            omega
        · have key := hc.2 (p + 1) (by simp; omega) i j (by rw [hget p hp]; exact hi)
            (by rw [hget p hp]; exact hj)
          rw [pos_succ, pos_succ] at key
          have e : ∀ k, (pos A t k p < c k ↔ pos A t k p + (if a ∈ A k then 1 else 0) < c k) := by
            intro k
            by_cases h : a ∈ A k
            · simp only [h, ↓reduceIte, hzero k h]
              constructor <;> intro <;> omega
            · simp only [h, ↓reduceIte, add_zero]
          rw [e i, e j]
          exact key
      obtain ⟨t₁, t₂, hperm, h₁, h₂⟩ := ih c hcons
      refine ⟨t₁, a :: t₂, List.perm_middle.trans (hperm.cons a), fun i => ?_, fun i => ?_⟩
      · by_cases h : a ∈ A i
        · rw [h₁ i, proj_cons_of_mem h, hzero i h]
          simp
        · rw [h₁ i, proj_cons_of_not_mem h]
      · by_cases h : a ∈ A i
        · simp only [proj_cons_of_mem h, h₂ i, hzero i h]
          simp
        · simp only [proj_cons_of_not_mem h, h₂ i]

/-- In `P ++ a :: Q = X ++ Y`, the letter after `P` lies in `X` exactly when `P` holds fewer `a`s
than `X`. -/
lemma lt_length_iff_count {P Q X Y : List α} {a : α} (h : P ++ a :: Q = X ++ Y) :
    P.length < X.length ↔ P.count a < X.count a := by
  rcases List.append_eq_append_iff.mp h with ⟨a', hX, hQ⟩ | ⟨c', hP, -⟩
  · subst hX
    rcases a' with _ | ⟨b, a''⟩
    · simp
    · have hb : a = b := by
        simp only [List.cons_append, List.cons.injEq] at hQ
        exact hQ.1
      subst hb
      simp [List.count_append]
  · subst hP
    simp [List.count_append]

/-- A letter of track `i` lies below the track lengths of `u₁` exactly when fewer copies of it come
before it in `u` than lie in `u₁`. -/
lemma pos_lt_iff {u u₁ u₂ : List α} {i : ι} (h : proj A i (u₁ ++ u₂) = proj A i u) {p : ℕ}
    (hp : p < u.length) (hi : u[p] ∈ A i) :
    pos A u i p < (proj A i u₁).length ↔ (u.take p).count u[p] < u₁.count u[p] := by
  have hsplit : proj A i u = proj A i (u.take p) ++ u[p] :: proj A i (u.drop (p + 1)) := by
    conv_lhs => rw [← List.take_append_drop p u, List.drop_eq_getElem_cons hp]
    rw [proj_append, proj_cons_of_mem hi]
  have e : proj A i (u.take p) ++ u[p] :: proj A i (u.drop (p + 1)) =
      proj A i u₁ ++ proj A i u₂ := by
    rw [← hsplit, ← h, proj_append]
  have hcount : ∀ w : List α, (proj A i w).count u[p] = w.count u[p] := fun w =>
    List.count_filter (by simpa using hi)
  rw [show pos A u i p = (proj A i (u.take p)).length from rfl, lt_length_iff_count e,
    hcount, hcount]

/-- The track lengths of the first part of a factorization form a consistent cut. -/
theorem factor_cut {u u₁ u₂ : List α} (h : ∀ i, proj A i (u₁ ++ u₂) = proj A i u) :
    Consistent A u (fun i => (proj A i u₁).length) := by
  refine ⟨fun i => ?_, fun p hp i j hi hj => ?_⟩
  · have := congrArg List.length (h i)
    rw [proj_append, List.length_append] at this
    change (proj A i u₁).length ≤ len A u i
    rw [len_eq]
    omega
  · dsimp only
    rw [pos_lt_iff (h i) hp hi, pos_lt_iff (h j) hp hj]

/-- The consistent cuts are exactly the track lengths of factorizations. -/
theorem consistent_iff {u : List α} {c : ι → ℕ} :
    Consistent A u c ↔ ∃ u₁ u₂ : List α, (∀ i, proj A i (u₁ ++ u₂) = proj A i u) ∧
      ∀ i, (proj A i u₁).length = c i := by
  constructor
  · intro hc
    obtain ⟨u₁, u₂, -, h₁, h₂⟩ := cut_factor u c hc
    refine ⟨u₁, u₂, fun i => by rw [proj_append, h₁, h₂, List.take_append_drop], fun i => ?_⟩
    rw [h₁, List.length_take]
    exact min_eq_left (hc.1 i)
  · rintro ⟨u₁, u₂, h, hl⟩
    have e : (fun i => (proj A i u₁).length) = c := funext hl
    rw [← e]
    exact factor_cut h

variable {M : Type*} [Monoid M]

/-- The Cut law at every consistent cut: a reading of the combined base takes on the input the join
of its values on the two sides, whichever words carry them. -/
theorem cut_law (f : List α → M) (hmul : ∀ u v, f (u ++ v) = f u * f v)
    (hcomm : ∀ a b, Indep A a b → f [a] * f [b] = f [b] * f [a]) {u v₁ v₂ : List α}
    {c : ι → ℕ} (hu : ∀ a ∈ u, ∃ i, a ∈ A i) (hv : ∀ a ∈ v₁ ++ v₂, ∃ i, a ∈ A i)
    (h₁ : ∀ i, proj A i v₁ = (proj A i u).take (c i))
    (h₂ : ∀ i, proj A i v₂ = (proj A i u).drop (c i)) : f u = f v₁ * f v₂ := by
  rw [← hmul]
  exact ReadsTrace.reads_combined_base f hmul hcomm hu hv
    (fun i => by rw [proj_append, h₁, h₂, List.take_append_drop])

end SynchronizedCuts

end BaseMonoidLattice
