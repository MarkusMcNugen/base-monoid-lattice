/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.LemmaP
public import BaseMonoidLattice.TheoremLM

/-!
# Theorem Q, the chain-pair count

`docs/MULTI_BASE_LATTICE.md`, appendix, Theorem Q. Fix a forward two-step
value `y2` and let `Z` be the meeting values after it. A first content's
entries are pairs `(z, x5)`, `z ∈ Z`, with `x5` reached from `z` through a
chain `c` of `R3` and the tuples of a chain `e` of `R4` thin at their first
value. For one chain pair `(c, e)` those pairs form a chain (Lemma P), so by
Lemma A they number at most their `z` plus their `x5`, less one. Summed
over the `w^2` chain pairs, the pairs number at most one per `x5` and chain
pair plus `w^2 |Z|`: the entries beyond one per chain pair through which
`x5` is reached are at most `w^2` times `y2`'s out-degree.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

variable {α β γ : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder γ]

/-- The tuples of chain `i` of a relation partitioned by `ch`. -/
def chainPart (R : Finset (β × γ)) (ch : β × γ → ℕ) (i : ℕ) : Finset (β × γ) :=
  R.filter (fun t => ch t = i)

/-- The tuples of a chain thin at their first value: the only tuple of
their first value in the chain. -/
def thinPart (e : Finset (β × γ)) : Finset (β × γ) :=
  e.filter (fun t => ∀ t' ∈ e, t'.1 = t.1 → t' = t)

omit [LinearOrder α] in
lemma thinPart_thin (e : Finset (β × γ)) :
    ∀ y z z', (y, z) ∈ thinPart e → (y, z') ∈ thinPart e → z = z' := by
  intro y z z' h1 h2
  obtain ⟨_, hu⟩ := Finset.mem_filter.mp h1
  obtain ⟨h2e, _⟩ := Finset.mem_filter.mp h2
  have := hu (y, z') h2e rfl
  exact ((Prod.mk.inj this).2).symm

/-- Theorem Q for one chain pair: the pairs `(z, x5)` with `z ∈ Z`, joined
through `c` and the thin tuples of `e`, number at most `|Z|` plus their
`x5`, less one. -/
theorem theoremQ_pair (c : Finset (α × β)) (e : Finset (β × γ)) (hc : IsChain' c)
    (he : IsChain' e) (Z : Finset α) :
    ((compose c (thinPart e)).filter (fun p => p.1 ∈ Z)).card
      ≤ Z.card + (((compose c (thinPart e)).filter (fun p => p.1 ∈ Z)).image Prod.snd).card
        - 1 := by
  have hthinchain : IsChain' (thinPart e) := by
    intro a ha b hb
    exact he a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
  have hP := lemmaP c (thinPart e) hc hthinchain (thinPart_thin e)
  apply chain_card_le
  · intro p hp
    obtain ⟨_, hz⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_product.mpr ⟨hz, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩
  · intro a ha b hb
    exact hP a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1

/-- Theorem Q, summed over chain pairs: with `R3` partitioned into `w`
chains by `ch3` and `R4` by `ch4`, the pairs `(z, x5)` with `z ∈ Z` reached
through a tuple of `R4` thin at its first value number at most one per `x5`
and chain pair plus `w^2 |Z|`. -/
theorem theoremQ {w : ℕ} (Z : Finset α) (R3 : Finset (α × β)) (ch3 : α × β → ℕ)
    (hch3w : ∀ t ∈ R3, ch3 t < w) (hch3 : ∀ i, IsChain' (chainPart R3 ch3 i))
    (R4 : Finset (β × γ)) (ch4 : β × γ → ℕ) (hch4w : ∀ t ∈ R4, ch4 t < w)
    (hch4 : ∀ i, IsChain' (chainPart R4 ch4 i)) (T : Finset (α × γ))
    (hT : ∀ p ∈ T, p.1 ∈ Z ∧ ∃ y, (p.1, y) ∈ R3 ∧ (y, p.2) ∈ R4 ∧
      ∀ z', (y, z') ∈ R4 → ch4 (y, z') = ch4 (y, p.2) → z' = p.2) :
    T.card ≤ ∑ i ∈ Finset.range w, ∑ j ∈ Finset.range w,
        (((compose (chainPart R3 ch3 i) (thinPart (chainPart R4 ch4 j))).filter
          (fun p => p.1 ∈ Z)).image Prod.snd).card + w * w * Z.card := by
  classical
  set P : ℕ → ℕ → Finset (α × γ) := fun i j =>
    (compose (chainPart R3 ch3 i) (thinPart (chainPart R4 ch4 j))).filter
      (fun p => p.1 ∈ Z) with hP
  have hsub : T ⊆ (Finset.range w ×ˢ Finset.range w).biUnion (fun ij => P ij.1 ij.2) := by
    intro p hp
    obtain ⟨hz, y, h3, h4, hthin⟩ := hT p hp
    refine Finset.mem_biUnion.mpr ⟨(ch3 (p.1, y), ch4 (y, p.2)), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (hch3w _ h3), Finset.mem_range.mpr (hch4w _ h4)⟩, ?_⟩
    refine Finset.mem_filter.mpr ⟨mem_compose.mpr ⟨y, ?_, ?_⟩, hz⟩
    · exact Finset.mem_filter.mpr ⟨h3, rfl⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h4, rfl⟩, ?_⟩
      intro t' ht' h1
      obtain ⟨ht'R, ht'c⟩ := Finset.mem_filter.mp ht'
      have h1' : t'.1 = y := h1
      have hz' := hthin t'.2 (by rw [← h1']; exact ht'R) (by
        have : (y, t'.2) = t' := Prod.ext h1'.symm rfl
        rw [this]
        exact ht'c)
      exact Prod.ext h1' hz'
  have hpair : ∀ i j, (P i j).card ≤ Z.card + ((P i j).image Prod.snd).card := by
    intro i j
    have := theoremQ_pair (chainPart R3 ch3 i) (chainPart R4 ch4 j) (hch3 i) (hch4 j) Z
    simp only [hP]
    omega
  calc T.card ≤ ((Finset.range w ×ˢ Finset.range w).biUnion (fun ij => P ij.1 ij.2)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ ij ∈ Finset.range w ×ˢ Finset.range w, (P ij.1 ij.2).card := Finset.card_biUnion_le
    _ ≤ ∑ ij ∈ Finset.range w ×ˢ Finset.range w,
          (Z.card + ((P ij.1 ij.2).image Prod.snd).card) :=
        Finset.sum_le_sum (fun ij _ => hpair ij.1 ij.2)
    _ = ∑ i ∈ Finset.range w, ∑ j ∈ Finset.range w, ((P i j).image Prod.snd).card
          + w * w * Z.card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_product, Finset.card_range,
          smul_eq_mul, Finset.sum_product' (f := fun i j => ((P i j).image Prod.snd).card)]
        ring

namespace ChainGraph

variable {V : Type*} [LinearOrder V] [Fintype V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

/-- Theorem Q's rest entries: each G content of `v` holds at most one rest
entry per thin backward start of `v`, at most `w` of them, so over all pairs
`(v, y2)` at most `5 w^2 N` (Lemma D). -/
theorem theoremQ_rest_entries [Finite ι] (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u) (hloop : ∀ e ∈ G.E, e.1 ≠ e.2) :
    ∑ v, (G.F2 pos v).card * (G.thinIn pos v).card ≤ 5 * w ^ 2 * G.E.card := by
  calc ∑ v, (G.F2 pos v).card * (G.thinIn pos v).card
      ≤ ∑ v, (G.F2 pos v).card * w := by
        apply Finset.sum_le_sum
        intro v _
        exact Nat.mul_le_mul_left _ (G.card_thinIn_le pos v)
    _ = w * ∑ v, (G.F2 pos v).card := by rw [Finset.mul_sum]; simp only [Nat.mul_comm]
    _ ≤ w * (5 * w * G.E.card) := Nat.mul_le_mul_left w (G.lemmaD_forward pos hpos hdeg hloop)
    _ = 5 * w ^ 2 * G.E.card := by ring

/-- Theorem Q's first contents, summed over the two-step values: with the
meeting values `Z y2` after `y2` among its out-neighbours and, for each
`y2`, the pairs `T y2` at most one per `x5` and chain pair (`X y2` in all)
plus `w^2 |Z y2|` (`theoremQ`), the entries beyond one per chain pair
number at most `w^2 N`. -/
theorem theoremQ_first_contents (Z : V → Finset V)
    (hZ : ∀ y2, Z y2 ⊆ (G.E.filter (fun e => e.1 = y2)).image Prod.snd)
    (T : V → Finset (V × V)) (X : V → ℕ)
    (hQ : ∀ y2, (T y2).card ≤ X y2 + w * w * (Z y2).card) :
    ∑ y2, (T y2).card ≤ ∑ y2, X y2 + w * w * G.E.card := by
  have hZc : ∀ y2, (Z y2).card ≤ G.outdeg y2 := fun y2 =>
    le_trans (Finset.card_le_card (hZ y2)) Finset.card_image_le
  calc ∑ y2, (T y2).card ≤ ∑ y2, (X y2 + w * w * (Z y2).card) :=
        Finset.sum_le_sum (fun y2 _ => hQ y2)
    _ = ∑ y2, X y2 + w * w * ∑ y2, (Z y2).card := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ ∑ y2, X y2 + w * w * ∑ y2, G.outdeg y2 :=
        Nat.add_le_add_left (Nat.mul_le_mul_left _ (Finset.sum_le_sum (fun y2 _ => hZc y2))) _
    _ = ∑ y2, X y2 + w * w * G.E.card := by rw [G.sum_outdeg]

end ChainGraph

end BaseMonoidLattice
