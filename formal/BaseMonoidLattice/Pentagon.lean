/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.Square
public import BaseMonoidLattice.TheoremG

/-!
# The pentagon value

`docs/MULTI_BASE_LATTICE.md`, Longer cycles: a pentagon through `v`
closes by a tuple of the opposite relation between `v`'s two-step
frontiers; keyed by that tuple, with the two-step sides as shared nodes,
the value is `O(N w^2)`. Under degree-ordered elimination the sides are
the live two-step paths from and into `v`, which the square's count bounds
by `4 w N` in all. With five domains `dom : V → ZMod 5` the closing tuples
at `v` lie in one relation, so Lemma A bounds them by `w` times the two
frontiers, each at most the paths into it: at most `4 w N + 4 w^2 N`.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

variable {V : Type*} [LinearOrder V] [Fintype V] {w : ℕ}
variable (G : ChainGraph V (ZMod 5) w)

/-- `v`'s forward two-step frontier under elimination. -/
def F2e (pos : V → ℕ) (v : V) : Finset V := Finset.univ.filter (fun u => (G.S1 pos v u).Nonempty)

/-- `v`'s backward two-step frontier under elimination. -/
def B2e (pos : V → ℕ) (v : V) : Finset V := Finset.univ.filter (fun u => (G.S2 pos v u).Nonempty)

/-- The tuples closing a pentagon through `v`: from the forward frontier to
the backward one. -/
def closingP (pos : V → ℕ) (v : V) : Finset (V × V) :=
  G.E.filter (fun e => e.1 ∈ G.F2e pos v ∧ e.2 ∈ G.B2e pos v)

/-- The pentagon value's size: at each `v`, its keys (the closing tuples)
and its two-step sides. -/
def pentagonSize (pos : V → ℕ) : ℕ :=
  ∑ v, ((G.closingP pos v).card + ∑ u, ((G.S1 pos v u).card + (G.S2 pos v u).card))

lemma card_F2e_le (pos : V → ℕ) (v : V) : (G.F2e pos v).card ≤ ∑ u, (G.S1 pos v u).card := by
  classical
  calc (G.F2e pos v).card = ∑ u ∈ G.F2e pos v, 1 := by rw [Finset.card_eq_sum_ones]
    _ ≤ ∑ u ∈ G.F2e pos v, (G.S1 pos v u).card := by
        apply Finset.sum_le_sum
        intro u hu
        exact Finset.card_pos.mpr (Finset.mem_filter.mp hu).2
    _ ≤ ∑ u, (G.S1 pos v u).card := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

lemma card_B2e_le (pos : V → ℕ) (v : V) : (G.B2e pos v).card ≤ ∑ u, (G.S2 pos v u).card := by
  classical
  calc (G.B2e pos v).card = ∑ u ∈ G.B2e pos v, 1 := by rw [Finset.card_eq_sum_ones]
    _ ≤ ∑ u ∈ G.B2e pos v, (G.S2 pos v u).card := by
        apply Finset.sum_le_sum
        intro u hu
        exact Finset.card_pos.mpr (Finset.mem_filter.mp hu).2
    _ ≤ ∑ u, (G.S2 pos v u).card := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- The pentagon value is at most `4 w N + 4 w^2 N`. -/
theorem pentagonSize_le (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u) (hloop : ∀ e ∈ G.E, e.1 ≠ e.2)
    (dom : V → ZMod 5) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (hrel : ∀ e ∈ G.E, ∀ e' ∈ G.E, dom e.1 = dom e'.1 → G.rel e = G.rel e') :
    G.pentagonSize pos ≤ 4 * w * G.E.card + 4 * w ^ 2 * G.E.card := by
  classical
  have hv : ∀ v, (G.closingP pos v).card
      ≤ w * ∑ u, ((G.S1 pos v u).card + (G.S2 pos v u).card) := by
    intro v
    set C := G.closingP pos v with hC
    rcases C.eq_empty_or_nonempty with h0 | ⟨e0, he0⟩
    · rw [h0, Finset.card_empty]
      exact Nat.zero_le _
    · have hmemC : ∀ e ∈ C, e ∈ G.E ∧ e.1 ∈ G.F2e pos v ∧ e.2 ∈ G.B2e pos v :=
        fun e he => Finset.mem_filter.mp he
      have hdom1 : ∀ e ∈ C, dom e.1 = dom v + 1 + 1 := by
        intro e he
        obtain ⟨_, hF, _⟩ := hmemC e he
        obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hF).2
        obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hx
        have e1 := hdom _ (Finset.mem_filter.mp h1).1
        have e2 := hdom _ (Finset.mem_filter.mp h2).1
        have e1' : dom x = dom v + 1 := e1
        have e2' : dom e.1 = dom x + 1 := e2
        rw [e2', e1']
      have hsame : ∀ e ∈ C, G.rel e = G.rel e0 := by
        intro e he
        exact hrel _ (hmemC e he).1 _ (hmemC e0 he0).1 ((hdom1 e he).trans (hdom1 e0 he0).symm)
      have hA := lemmaA (G.F2e pos v) (G.B2e pos v) C (fun c => G.cls (G.rel e0) c)
        (by
          intro e he
          exact Finset.mem_biUnion.mpr ⟨G.chainOf e, Finset.mem_univ _,
            G.mem_cls.mpr ⟨(hmemC e he).1, hsame e he, rfl⟩⟩)
        (fun c => G.isChain (G.rel e0) c)
      have hfilt : C.filter (fun t => t ∈ G.F2e pos v ×ˢ G.B2e pos v) = C := by
        apply Finset.filter_true_of_mem
        intro e he
        obtain ⟨_, h1, h2⟩ := hmemC e he
        exact Finset.mem_product.mpr ⟨h1, h2⟩
      rw [hfilt] at hA
      have hF := G.card_F2e_le pos v
      have hB := G.card_B2e_le pos v
      calc C.card ≤ w * ((G.F2e pos v).card + (G.B2e pos v).card - 1) := hA
        _ ≤ w * ∑ u, ((G.S1 pos v u).card + (G.S2 pos v u).card) := by
            apply Nat.mul_le_mul_left
            rw [Finset.sum_add_distrib]
            omega
  have hsq := G.squareSize_le pos hpos hdeg hloop
  unfold squareSize at hsq
  have hcl : ∑ v, (G.closingP pos v).card ≤ w * (4 * w * G.E.card) := by
    calc ∑ v, (G.closingP pos v).card
        ≤ ∑ v, w * ∑ u, ((G.S1 pos v u).card + (G.S2 pos v u).card) :=
          Finset.sum_le_sum (fun v _ => hv v)
      _ = w * ∑ v, ∑ u, ((G.S1 pos v u).card + (G.S2 pos v u).card) := by
          rw [Finset.mul_sum]
      _ ≤ w * (4 * w * G.E.card) := Nat.mul_le_mul_left w hsq
  unfold pentagonSize
  rw [Finset.sum_add_distrib]
  nlinarith [hcl, hsq]

end ChainGraph

end BaseMonoidLattice
