/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.Square
public import BaseMonoidLattice.TheoremG

/-!
# Triangles under degree-ordered elimination

`docs/MULTI_BASE_LATTICE.md`, Longer cycles: a triangle through `v` closes
by a tuple between `v`'s live forward and backward neighbours, so the
triangles number at most `w N`. With three domains `dom : V → ZMod 3`,
the closing tuples at `v` lie in one relation, and Lemma A bounds them by
`w` times `v`'s live neighbours. A tuple is a live neighbour of only its
first end, so the live neighbours sum to at most `N`.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

variable {V : Type*} [LinearOrder V] [Fintype V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

/-- The tuples closing a triangle through `v` when `v` is taken: from a
live forward neighbour to a live backward neighbour. -/
def closing (pos : V → ℕ) (v : V) : Finset (V × V) :=
  G.E.filter (fun e => (v, e.1) ∈ G.elimLive pos v ∧ (e.2, v) ∈ G.elimLive pos v)

/-- `v`'s live neighbours, out and in, when `v` is taken. -/
def liveNbrs (pos : V → ℕ) (v : V) : ℕ :=
  ((G.elimLive pos v).filter (fun e => e.1 = v)).card
    + ((G.elimLive pos v).filter (fun e => e.2 = v)).card

/-- Each tuple is a live neighbour of only its first end: the live
neighbours sum to at most `N`. -/
theorem sum_liveNbrs_le (pos : V → ℕ) (hpos : Function.Injective pos)
    (hloop : ∀ e ∈ G.E, e.1 ≠ e.2) : ∑ v, G.liveNbrs pos v ≤ G.E.card := by
  classical
  have hout : ∑ v, ((G.elimLive pos v).filter (fun e => e.1 = v)).card
      = (G.E.filter (fun e => pos e.1 ≤ pos e.2)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro v _
    congr 1
    ext e
    unfold elimLive
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hE, _, h2⟩, rfl⟩
      exact ⟨⟨hE, h2⟩, rfl⟩
    · rintro ⟨⟨hE, h2⟩, rfl⟩
      exact ⟨⟨hE, le_refl _, h2⟩, rfl⟩
  have hin : ∑ v, ((G.elimLive pos v).filter (fun e => e.2 = v)).card
      = (G.E.filter (fun e => pos e.2 ≤ pos e.1)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro v _
    congr 1
    ext e
    unfold elimLive
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hE, h1, _⟩, rfl⟩
      exact ⟨⟨hE, h1⟩, rfl⟩
    · rintro ⟨⟨hE, h1⟩, rfl⟩
      exact ⟨⟨hE, h1, le_refl _⟩, rfl⟩
  have hdisj : (G.E.filter (fun e => pos e.1 ≤ pos e.2)).card
      + (G.E.filter (fun e => pos e.2 ≤ pos e.1)).card ≤ G.E.card := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := G.E)
      (fun e => pos e.1 ≤ pos e.2)
    have hsub : G.E.filter (fun e => pos e.2 ≤ pos e.1)
        ⊆ G.E.filter (fun e => ¬ pos e.1 ≤ pos e.2) := by
      intro e he
      obtain ⟨hE, h21⟩ := Finset.mem_filter.mp he
      refine Finset.mem_filter.mpr ⟨hE, fun h12 => ?_⟩
      exact hloop e hE (hpos (le_antisymm h12 h21))
    have := Finset.card_le_card hsub
    omega
  unfold liveNbrs
  rw [Finset.sum_add_distrib, hout, hin]
  exact hdisj

end ChainGraph

namespace ChainGraph

variable {V : Type*} [LinearOrder V] [Fintype V] {w : ℕ}
variable (G : ChainGraph V (ZMod 3) w)

/-- The triangles under degree-ordered elimination, counted by their
closing tuples at their first value, number at most `w N`. -/
theorem triangles_le (pos : V → ℕ) (hpos : Function.Injective pos)
    (hloop : ∀ e ∈ G.E, e.1 ≠ e.2)
    (dom : V → ZMod 3) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (hrel : ∀ e ∈ G.E, ∀ e' ∈ G.E, dom e.1 = dom e'.1 → G.rel e = G.rel e') :
    ∑ v, (G.closing pos v).card ≤ w * G.E.card := by
  classical
  have hv : ∀ v, (G.closing pos v).card ≤ w * G.liveNbrs pos v := by
    intro v
    set C := G.closing pos v with hC
    set P := ((G.elimLive pos v).filter (fun e => e.1 = v)).image Prod.snd with hP
    set Q := ((G.elimLive pos v).filter (fun e => e.2 = v)).image Prod.fst with hQ
    rcases C.eq_empty_or_nonempty with h0 | ⟨e0, he0⟩
    · rw [h0, Finset.card_empty]
      exact Nat.zero_le _
    · have hmemC : ∀ e ∈ C, e ∈ G.E ∧ (v, e.1) ∈ G.elimLive pos v ∧ (e.2, v) ∈ G.elimLive pos v :=
        fun e he => Finset.mem_filter.mp he
      have hdom1 : ∀ e ∈ C, dom e.1 = dom v + 1 := by
        intro e he
        obtain ⟨_, h1, _⟩ := hmemC e he
        exact hdom _ (Finset.mem_filter.mp h1).1
      have hsame : ∀ e ∈ C, G.rel e = G.rel e0 := by
        intro e he
        exact hrel _ (hmemC e he).1 _ (hmemC e0 he0).1 ((hdom1 e he).trans (hdom1 e0 he0).symm)
      have hA := lemmaA P Q C (fun c => G.cls (G.rel e0) c)
        (by
          intro e he
          exact Finset.mem_biUnion.mpr ⟨G.chainOf e, Finset.mem_univ _,
            G.mem_cls.mpr ⟨(hmemC e he).1, hsame e he, rfl⟩⟩)
        (fun c => G.isChain (G.rel e0) c)
      have hfilt : C.filter (fun t => t ∈ P ×ˢ Q) = C := by
        apply Finset.filter_true_of_mem
        intro e he
        obtain ⟨_, h1, h2⟩ := hmemC e he
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · exact Finset.mem_image.mpr ⟨(v, e.1), Finset.mem_filter.mpr ⟨h1, rfl⟩, rfl⟩
        · exact Finset.mem_image.mpr ⟨(e.2, v), Finset.mem_filter.mpr ⟨h2, rfl⟩, rfl⟩
      rw [hfilt] at hA
      have hPle : P.card ≤ ((G.elimLive pos v).filter (fun e => e.1 = v)).card :=
        Finset.card_image_le
      have hQle : Q.card ≤ ((G.elimLive pos v).filter (fun e => e.2 = v)).card :=
        Finset.card_image_le
      calc C.card ≤ w * (P.card + Q.card - 1) := hA
        _ ≤ w * G.liveNbrs pos v := by
            apply Nat.mul_le_mul_left
            unfold liveNbrs
            omega
  calc ∑ v, (G.closing pos v).card ≤ ∑ v, w * G.liveNbrs pos v :=
        Finset.sum_le_sum (fun v _ => hv v)
    _ = w * ∑ v, G.liveNbrs pos v := by rw [Finset.mul_sum]
    _ ≤ w * G.E.card := Nat.mul_le_mul_left w (G.sum_liveNbrs_le pos hpos hloop)

end ChainGraph

end BaseMonoidLattice
