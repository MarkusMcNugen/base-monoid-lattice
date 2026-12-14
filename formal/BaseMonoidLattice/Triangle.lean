/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.FatThin

/-!
# The triangle bound

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: the generic join of
a triangle `R0 ⊆ A × B`, `R1 ⊆ B × C`, `R2 ⊆ C × A` with outer relation
`R1` costs at most `|R1| + w(R1) (2 |R0| + |R2|)`. Its work is the sum,
over outer tuples `(b, c)`, of the smaller intersected degree: the `a`
with `(a, b) ∈ R0` against the `a` with `(c, a) ∈ R2`. In each chain of
`R1` every tuple is the first of its out-run or of its in-run, so the
chain's work is at most the `R0` degrees of its `b` plus the `R2` degrees
of its `c`, each at most the relation's size; over `w` chains the work is
at most `w (|R0| + |R2|)`.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

variable {A B C : Type*} [DecidableEq A] [LinearOrder B] [LinearOrder C]

omit [DecidableEq A] [LinearOrder C] in
/-- The `R0` degrees of a set of values sum to at most `|R0|`. -/
lemma sum_card_fiber_le (R0 : Finset (A × B)) (S : Finset B) :
    ∑ b ∈ S, (R0.filter (fun e => e.2 = b)).card ≤ R0.card := by
  classical
  calc ∑ b ∈ S, (R0.filter (fun e => e.2 = b)).card
      = ∑ b ∈ S, ((R0.filter (fun e => e.2 ∈ S)).filter (fun e => e.2 = b)).card := by
        apply Finset.sum_congr rfl
        intro b hb
        congr 1
        ext e
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨he, rfl⟩
          exact ⟨⟨he, hb⟩, rfl⟩
        · rintro ⟨⟨he, _⟩, h⟩
          exact ⟨he, h⟩
    _ = (R0.filter (fun e => e.2 ∈ S)).card :=
        (Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := S)
          (fun e he => (Finset.mem_filter.mp he).2)).symm
    _ ≤ R0.card := Finset.card_filter_le _ _

omit [DecidableEq A] [LinearOrder B] in
lemma sum_card_fiber_le' (R2 : Finset (C × A)) (S : Finset C) :
    ∑ c ∈ S, (R2.filter (fun e => e.1 = c)).card ≤ R2.card := by
  classical
  calc ∑ c ∈ S, (R2.filter (fun e => e.1 = c)).card
      = ∑ c ∈ S, ((R2.filter (fun e => e.1 ∈ S)).filter (fun e => e.1 = c)).card := by
        apply Finset.sum_congr rfl
        intro c hc
        congr 1
        ext e
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨he, rfl⟩
          exact ⟨⟨he, hc⟩, rfl⟩
        · rintro ⟨⟨he, _⟩, h⟩
          exact ⟨he, h⟩
    _ = (R2.filter (fun e => e.1 ∈ S)).card :=
        (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := S)
          (fun e he => (Finset.mem_filter.mp he).2)).symm
    _ ≤ R2.card := Finset.card_filter_le _ _

omit [DecidableEq A] in
/-- The triangle bound: the generic join with outer relation `R1`, covered
by `w` chains, costs at most `|R1| + w (2 |R0| + |R2|)`. -/
theorem triangle_join {w : ℕ} (R0 : Finset (A × B)) (R1 : Finset (B × C))
    (R2 : Finset (C × A)) (chains : Fin w → Finset (B × C))
    (hcover : R1 ⊆ Finset.univ.biUnion chains) (hch : ∀ i, IsChain' (chains i)) :
    R1.card + ∑ t ∈ R1, min (R0.filter (fun e => e.2 = t.1)).card
        (R2.filter (fun e => e.1 = t.2)).card
      ≤ R1.card + w * (2 * R0.card + R2.card) := by
  classical
  set f : B × C → ℕ := fun t => min (R0.filter (fun e => e.2 = t.1)).card
    (R2.filter (fun e => e.1 = t.2)).card with hf
  have hpt : ∀ t ∈ R1, f t ≤ ∑ i, (if t ∈ chains i then f t else 0) := by
    intro t ht
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (hcover ht)
    calc f t = (if t ∈ chains i then f t else 0) := by simp only [hi, ↓reduceIte]
      _ ≤ ∑ j, (if t ∈ chains j then f t else 0) :=
          Finset.single_le_sum (f := fun j => if t ∈ chains j then f t else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hchain : ∀ i, ∑ t ∈ R1.filter (fun t => t ∈ chains i), f t ≤ R0.card + R2.card := by
    intro i
    have hC : IsChain' (R1.filter (fun t => t ∈ chains i)) := by
      intro a ha b hb
      exact hch i a (Finset.mem_filter.mp ha).2 b (Finset.mem_filter.mp hb).2
    calc ∑ t ∈ R1.filter (fun t => t ∈ chains i), f t
        ≤ ∑ b ∈ (R1.filter (fun t => t ∈ chains i)).image Prod.fst,
            (R0.filter (fun e => e.2 = b)).card
          + ∑ c ∈ (R1.filter (fun t => t ∈ chains i)).image Prod.snd,
            (R2.filter (fun e => e.1 = c)).card :=
          chain_sum_min_le hC (fun b => (R0.filter (fun e => e.2 = b)).card)
            (fun c => (R2.filter (fun e => e.1 = c)).card)
      _ ≤ R0.card + R2.card :=
          Nat.add_le_add (sum_card_fiber_le R0 _) (sum_card_fiber_le' R2 _)
  have hwork : ∑ t ∈ R1, f t ≤ w * (R0.card + R2.card) := by
    calc ∑ t ∈ R1, f t ≤ ∑ t ∈ R1, ∑ i, (if t ∈ chains i then f t else 0) :=
          Finset.sum_le_sum hpt
      _ = ∑ i, ∑ t ∈ R1, (if t ∈ chains i then f t else 0) := Finset.sum_comm
      _ = ∑ i, ∑ t ∈ R1.filter (fun t => t ∈ chains i), f t := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_filter]
      _ ≤ ∑ _i : Fin w, (R0.card + R2.card) := Finset.sum_le_sum (fun i _ => hchain i)
      _ = w * (R0.card + R2.card) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have : w * (R0.card + R2.card) ≤ w * (2 * R0.card + R2.card) :=
    Nat.mul_le_mul_left w (by omega)
  change R1.card + ∑ t ∈ R1, f t ≤ R1.card + w * (2 * R0.card + R2.card)
  omega

/-- The pair lemma: the square `α → β → γ → δ → α` grouped by its `p`
pairs `(α, γ)` that carry a cycle (`P`, read from `γ` to `α`). The B sides
are the generic join of the triangle `(α, β, γ)` with outer relation `R1`
(`α → β`) against `P` and `R2` (`β → γ`); the D sides that of `(α, δ, γ)`
with outer relation `R0` read from `α` (`α → δ`) against `P` and `R3`
read from `δ` (`δ → γ`). With the two keys per pair, the triangle bound
twice gives `2p + |R1| + |R0| + w (2p + |R2|) + w (2p + |R3|)`. -/
theorem pair_lemma {Al Be Ga De : Type*} [LinearOrder Al] [LinearOrder Be]
    [LinearOrder De] {w : ℕ} (P : Finset (Ga × Al))
    (R1 : Finset (Al × Be)) (c1 : Fin w → Finset (Al × Be))
    (hc1 : R1 ⊆ Finset.univ.biUnion c1) (hch1 : ∀ i, IsChain' (c1 i)) (R2 : Finset (Be × Ga))
    (R0 : Finset (Al × De)) (c0 : Fin w → Finset (Al × De))
    (hc0 : R0 ⊆ Finset.univ.biUnion c0) (hch0 : ∀ i, IsChain' (c0 i)) (R3 : Finset (De × Ga)) :
    2 * P.card
      + (R1.card + ∑ t ∈ R1, min (P.filter (fun e => e.2 = t.1)).card
          (R2.filter (fun e => e.1 = t.2)).card)
      + (R0.card + ∑ t ∈ R0, min (P.filter (fun e => e.2 = t.1)).card
          (R3.filter (fun e => e.1 = t.2)).card)
      ≤ 2 * P.card + R1.card + R0.card + w * (2 * P.card + R2.card)
        + w * (2 * P.card + R3.card) := by
  classical
  have h1 := triangle_join P R1 R2 c1 hc1 hch1
  have h2 := triangle_join P R0 R3 c0 hc0 hch0
  omega

end BaseMonoidLattice
