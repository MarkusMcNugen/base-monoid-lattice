/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import Mathlib

/-!
# Lemma A (width)

`docs/MULTI_BASE_LATTICE.md`, appendix: for `P` in `Xi` and `Q` in
`X(i+1)`, a relation of width `w` holds at most `w (|P| + |Q| - 1)` tuples
of `P × Q`. One chain's tuples in `P × Q` are pairwise comparable, so they
form a monotone path in the `|P|` by `|Q|` grid; here that is shown by
sending each tuple `(x, y)` to `rank P x + rank Q y`, which strictly
increases along the chain.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- The members of `P` strictly below `x`. -/
def rank (P : Finset α) (x : α) : ℕ := (P.filter (· < x)).card

lemma rank_lt_card {P : Finset α} {x : α} (hx : x ∈ P) : rank P x < P.card := by
  unfold rank
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro h
  have := h hx
  simp at this

lemma rank_mono (P : Finset α) {x y : α} (h : x ≤ y) : rank P x ≤ rank P y := by
  unfold rank
  apply Finset.card_le_card
  intro z hz
  simp only [Finset.mem_filter] at hz ⊢
  exact ⟨hz.1, lt_of_lt_of_le hz.2 h⟩

lemma rank_strictMono {P : Finset α} {x y : α} (hx : x ∈ P) (h : x < y) :
    rank P x < rank P y := by
  unfold rank
  apply Finset.card_lt_card
  refine ⟨?_, ?_⟩
  · intro z hz
    simp only [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, lt_trans hz.2 h⟩
  · intro hsub
    have hmem : x ∈ P.filter (· < y) := by simp [hx, h]
    have := hsub hmem
    simp at this

/-- Two tuples are comparable in the product order. -/
def Comparable (a b : α × β) : Prop :=
  (a.1 ≤ b.1 ∧ a.2 ≤ b.2) ∨ (b.1 ≤ a.1 ∧ b.2 ≤ a.2)

/-- A chain: a set of pairwise comparable tuples. -/
def IsChain' (C : Finset (α × β)) : Prop := ∀ a ∈ C, ∀ b ∈ C, Comparable a b

/-- Lemma A for one chain: a chain inside `P ×ˢ Q` has at most
`|P| + |Q| - 1` tuples. -/
theorem chain_card_le (P : Finset α) (Q : Finset β) (C : Finset (α × β))
    (hC : C ⊆ P ×ˢ Q) (hchain : IsChain' C) :
    C.card ≤ P.card + Q.card - 1 := by
  classical
  have key : ∀ a ∈ C, ∀ b ∈ C, a.1 ≤ b.1 → a.2 ≤ b.2 → a ≠ b →
      rank P a.1 + rank Q a.2 < rank P b.1 + rank Q b.2 := by
    intro a ha b _hb h1 h2 hne
    have haP : a.1 ∈ P := (Finset.mem_product.mp (hC ha)).1
    have haQ : a.2 ∈ Q := (Finset.mem_product.mp (hC ha)).2
    rcases lt_or_eq_of_le h1 with h1' | h1'
    · have := rank_strictMono haP h1'
      have := rank_mono Q h2
      omega
    · rcases lt_or_eq_of_le h2 with h2' | h2'
      · have := rank_strictMono haQ h2'
        have := rank_mono P h1
        omega
      · exact absurd (Prod.ext h1' h2') hne
  have hmaps : ∀ c ∈ C, rank P c.1 + rank Q c.2 ∈ Finset.range (P.card + Q.card - 1) := by
    intro c hc
    have h1 := rank_lt_card (Finset.mem_product.mp (hC hc)).1
    have h2 := rank_lt_card (Finset.mem_product.mp (hC hc)).2
    rw [Finset.mem_range]
    omega
  have hinj : Set.InjOn (fun c : α × β => rank P c.1 + rank Q c.2) (C : Set (α × β)) := by
    intro a ha b hb hab
    by_contra hne
    dsimp only at hab
    rcases hchain a ha b hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := key a ha b hb h1 h2 hne
      omega
    · have := key b hb a ha h1 h2 (Ne.symm hne)
      omega
  calc C.card ≤ (Finset.range (P.card + Q.card - 1)).card :=
        Finset.card_le_card_of_injOn _ (fun c hc => hmaps c hc) hinj
    _ = P.card + Q.card - 1 := Finset.card_range _

/-- Lemma A: a relation covered by `w` chains holds at most
`w (|P| + |Q| - 1)` tuples of `P ×ˢ Q`. -/
theorem lemmaA {w : ℕ} (P : Finset α) (Q : Finset β) (R : Finset (α × β))
    (chains : Fin w → Finset (α × β)) (hcover : R ⊆ Finset.univ.biUnion chains)
    (hchains : ∀ i, IsChain' (chains i)) :
    (R.filter (fun t => t ∈ P ×ˢ Q)).card ≤ w * (P.card + Q.card - 1) := by
  classical
  calc (R.filter (fun t => t ∈ P ×ˢ Q)).card
      ≤ (Finset.univ.biUnion (fun i => (chains i).filter (fun t => t ∈ P ×ˢ Q))).card := by
        apply Finset.card_le_card
        intro t ht
        rw [Finset.mem_filter] at ht
        have := hcover ht.1
        rw [Finset.mem_biUnion] at this ⊢
        obtain ⟨i, hi, hti⟩ := this
        exact ⟨i, hi, Finset.mem_filter.mpr ⟨hti, ht.2⟩⟩
    _ ≤ ∑ i, ((chains i).filter (fun t => t ∈ P ×ˢ Q)).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin w, (P.card + Q.card - 1) := by
        apply Finset.sum_le_sum
        intro i _
        apply chain_card_le P Q
        · intro t ht
          exact (Finset.mem_filter.mp ht).2
        · intro a ha b hb
          exact hchains i a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
    _ = w * (P.card + Q.card - 1) := by simp

end BaseMonoidLattice
