/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.FatThin

/-!
# The colorings

`docs/MULTI_BASE_LATTICE.md`: for a cycle of `k` relations, the `w^k`
choices of one chain per relation are width-1 instances that partition the
cycles. For the hexagon (`k = 6`) the value over them is `O(w^5 N)`; for
the square (`k = 4`) it is `O(w^3 N log N)`, by the `w^4` chain
combinations. A coloring `κ` picks a chain `κ r` for each relation `r`;
its instance holds the tuples of each relation `r` in chain `κ r`. A tuple
lies in exactly the colorings that pick its own chain for its relation, so
a cycle's tuples lie together in exactly one coloring. Each instance's
tuples of one relation form one chain, so the instance has width 1. And a
tuple lies in `w^(k-1)` colorings, so the instances total `w^(k-1) N`
tuples, and a value of size at most `f` of each instance's size, `f`
monotone and superadditive enough to be bounded by `K` per tuple, is at
most `K w^(k-1) N` over all of them.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

variable {V : Type*} [LinearOrder V] {k w : ℕ}
variable (G : ChainGraph V (Fin k) w)

/-- The instance of coloring `κ`: the tuples of each relation in its
chosen chain. -/
def coloring (κ : Fin k → Fin w) : Finset (V × V) :=
  G.E.filter (fun e => G.chainOf e = κ (G.rel e))

/-- A set of tuples lies in coloring `κ` exactly when `κ` picks each
tuple's own chain: so a cycle lies in exactly one coloring, the one its
tuples choose. -/
lemma subset_coloring_iff (C : Finset (V × V)) (hC : C ⊆ G.E) (κ : Fin k → Fin w) :
    C ⊆ G.coloring κ ↔ ∀ e ∈ C, κ (G.rel e) = G.chainOf e := by
  constructor
  · intro h e he
    exact ((Finset.mem_filter.mp (h he)).2).symm
  · intro h e he
    exact Finset.mem_filter.mpr ⟨hC he, (h e he).symm⟩

/-- Each coloring instance has width 1: its tuples of one relation form one
chain. -/
lemma coloring_rel_chain (κ : Fin k → Fin w) (r : Fin k) :
    IsChain' ((G.coloring κ).filter (fun e => G.rel e = r)) := by
  intro a ha b hb
  obtain ⟨ha1, har⟩ := Finset.mem_filter.mp ha
  obtain ⟨haE, hac⟩ := Finset.mem_filter.mp ha1
  obtain ⟨hb1, hbr⟩ := Finset.mem_filter.mp hb
  obtain ⟨hbE, hbc⟩ := Finset.mem_filter.mp hb1
  apply G.isChain r (κ r) a (Finset.mem_filter.mpr ⟨haE, har, by rw [hac, har]⟩) b
    (Finset.mem_filter.mpr ⟨hbE, hbr, by rw [hbc, hbr]⟩)

omit [LinearOrder V] in
/-- The colorings that pick a given chain for a given relation number
`w^(k-1)`. -/
lemma card_colorings_fixed (r : Fin k) (c : Fin w) :
    (Finset.univ.filter (fun κ : Fin k → Fin w => κ r = c)).card = w ^ (k - 1) := by
  classical
  have h : (Finset.univ.filter (fun κ : Fin k → Fin w => κ r = c))
      = Fintype.piFinset (fun i => if i = r then {c} else Finset.univ) := by
    ext κ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hκ i
      split_ifs with hi
      · subst hi
        exact Finset.mem_singleton.mpr hκ
      · exact Finset.mem_univ _
    · intro h
      have := h r
      simp only [↓reduceIte, Finset.mem_singleton] at this
      exact this
  rw [h, Fintype.card_piFinset]
  have hcard : ∀ i : Fin k, (if i = r then ({c} : Finset (Fin w)) else Finset.univ).card
      = if i = r then 1 else w := by
    intro i
    split_ifs <;> simp
  simp only [hcard]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  congr 1
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
    (fun i => i = r)
  have h2 : (Finset.univ.filter (fun i : Fin k => i = r)).card = 1 := by
    rw [Finset.filter_eq' Finset.univ r]
    simp
  rw [Finset.card_univ, Fintype.card_fin] at h1
  omega

/-- The coloring instances' tuples total `w^(k-1) N`. -/
theorem sum_card_coloring :
    ∑ κ : Fin k → Fin w, (G.coloring κ).card = w ^ (k - 1) * G.E.card := by
  classical
  calc ∑ κ : Fin k → Fin w, (G.coloring κ).card
      = ∑ κ : Fin k → Fin w, ∑ e ∈ G.E, (if G.chainOf e = κ (G.rel e) then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro κ _
        unfold coloring
        rw [Finset.card_filter]
    _ = ∑ e ∈ G.E, ∑ κ : Fin k → Fin w, (if G.chainOf e = κ (G.rel e) then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ e ∈ G.E, w ^ (k - 1) := by
        apply Finset.sum_congr rfl
        intro e _
        rw [← Finset.card_filter]
        rw [← card_colorings_fixed (w := w) (G.rel e) (G.chainOf e)]
        congr 1
        ext κ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact eq_comm
    _ = w ^ (k - 1) * G.E.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]

/-- So a value of size at most `K` times its instance's tuples on every
width-1 instance is at most `K w^(k-1) N` over all the colorings: `O(w^5 N)`
for the hexagon. -/
theorem colorings_value_le (K : ℕ) (val : (Fin k → Fin w) → ℕ)
    (hval : ∀ κ, val κ ≤ K * (G.coloring κ).card) :
    ∑ κ : Fin k → Fin w, val κ ≤ K * (w ^ (k - 1) * G.E.card) := by
  calc ∑ κ : Fin k → Fin w, val κ ≤ ∑ κ : Fin k → Fin w, K * (G.coloring κ).card :=
        Finset.sum_le_sum (fun κ _ => hval κ)
    _ = K * (w ^ (k - 1) * G.E.card) := by rw [← Finset.mul_sum, G.sum_card_coloring]

/-- For the square, a value of size at most `K n log2 n` on each width-1
instance of `n` tuples is at most `K w^3 N log2 N` over the `w^4` chain
combinations. -/
theorem colorings_nlogn_le (K : ℕ) (val : (Fin k → Fin w) → ℕ)
    (hval : ∀ κ, val κ ≤ K * ((G.coloring κ).card * Nat.log 2 (G.coloring κ).card)) :
    ∑ κ : Fin k → Fin w, val κ ≤ K * (w ^ (k - 1) * G.E.card) * Nat.log 2 G.E.card := by
  have hlog : ∀ κ, Nat.log 2 (G.coloring κ).card ≤ Nat.log 2 G.E.card := fun κ =>
    Nat.log_mono_right (Finset.card_le_card (Finset.filter_subset _ _))
  calc ∑ κ : Fin k → Fin w, val κ
      ≤ ∑ κ : Fin k → Fin w, K * ((G.coloring κ).card * Nat.log 2 G.E.card) :=
        Finset.sum_le_sum (fun κ _ => le_trans (hval κ)
          (Nat.mul_le_mul_left K (Nat.mul_le_mul_left _ (hlog κ))))
    _ = K * (∑ κ : Fin k → Fin w, (G.coloring κ).card) * Nat.log 2 G.E.card := by
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro κ _
        ring
    _ = K * (w ^ (k - 1) * G.E.card) * Nat.log 2 G.E.card := by rw [G.sum_card_coloring]

end ChainGraph

end BaseMonoidLattice
