/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.TheoremV

/-!
# Theorem Q, the opposite-rest value

`docs/MULTI_BASE_LATTICE.md`, appendix, Theorem Q. The opposite-rest value keeps the start-keyed
value except that the rest starts leave the `U` nodes: each forward two-step value's `G` node holds
one entry per rest start `x5`, pointing at a node `B(y2, x5)` of the pairs `(z, R(z, x5))`, with
`B` and `R` hash-consed by content alone. Its parts other than the `B` contents are Theorem N's
bounded parts less the `U` nodes' `R` entries, and the `G` nodes' rest entries, one per value,
forward two-step value and thin backward start (`theoremQ_rest_entries`): at most
`31 w^2 N + 16 w N` (`theoremQ`). A `B` content of one entry is a meeting value `z` with a
version of `R(z, x5)` for some rest start `x5`, shared by every two-step value above `z`; the
versions of `R(z, x5)` are at most twice its fat candidates plus two (`card_Rnode_versions`), so
these contents are at most four per 2-path `z, x4, x5` joined thin at `x4`, `4 w N` in all
(`card_oneEntryContents_le`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

section OneEntry

variable {V : Type*} [LinearOrder V] [Fintype V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

/-- The `B` contents of one entry: a meeting value `z` with the content of `R(z, x5)` at a time
`x5` is used, over the rest starts `x5` with a candidate, `T z x5` the times. -/
noncomputable def oneEntryContents (pos : V → ℕ) (T : V → V → Finset ℕ) :
    Finset (V × Finset V) := by
  classical
  exact (Finset.univ : Finset (V × V)).biUnion (fun p => if (G.Rbase p.1 p.2).Nonempty then
    (T p.1 p.2).image (fun t => (p.1, G.Rnode pos t p.1 p.2)) else ∅)

/-- Theorem Q's contents of one entry number at most `4 w N`: each is a version of some
`R(z, x5)`, at most `2 (|Rfat| + 1)` of them, at most four per first-content candidate. -/
theorem card_oneEntryContents_le (pos : V → ℕ) (T : V → V → Finset ℕ)
    (hT : ∀ z x5, ∀ t ∈ T z x5, t ≤ pos x5) :
    (G.oneEntryContents pos T).card ≤ 4 * w * G.E.card := by
  classical
  have hver : ∀ p : V × V, (if (G.Rbase p.1 p.2).Nonempty then
      (T p.1 p.2).image (fun t => (p.1, G.Rnode pos t p.1 p.2)) else ∅).card
      ≤ 4 * (G.Rbase p.1 p.2).card := by
    intro p
    split_ifs with hne
    · have himg : (T p.1 p.2).image (fun t => (p.1, G.Rnode pos t p.1 p.2))
          = ((T p.1 p.2).image (fun t => G.Rnode pos t p.1 p.2)).image (fun c => (p.1, c)) := by
        rw [Finset.image_image]
        rfl
      rw [himg, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]
      have h1 := G.card_Rnode_versions pos p.1 p.2 (T p.1 p.2) (hT p.1 p.2)
      have h2 : (G.Rfat p.1 p.2).card ≤ (G.Rbase p.1 p.2).card :=
        Finset.card_le_card (fun x hx => (G.mem_Rfat_iff.mp hx).1)
      have h3 : 1 ≤ (G.Rbase p.1 p.2).card := Finset.card_pos.mpr hne
      omega
    · rw [Finset.card_empty]
      exact Nat.zero_le _
  calc (G.oneEntryContents pos T).card
      ≤ ∑ p : V × V, (if (G.Rbase p.1 p.2).Nonempty then
          (T p.1 p.2).image (fun t => (p.1, G.Rnode pos t p.1 p.2)) else ∅).card := by
        unfold oneEntryContents
        exact Finset.card_biUnion_le
    _ ≤ ∑ p : V × V, 4 * (G.Rbase p.1 p.2).card := Finset.sum_le_sum (fun p _ => hver p)
    _ = 4 * ∑ z, ∑ x5, (G.Rbase z x5).card := by
        rw [← Finset.mul_sum, Fintype.sum_prod_type]
    _ ≤ 4 * (w * G.E.card) := Nat.mul_le_mul_left 4 G.sum_card_Rbase_le
    _ = 4 * w * G.E.card := by ring

end OneEntry

variable {V : Type*} [LinearOrder V] [Fintype V] {w : ℕ}
variable (G : ChainGraph V (ZMod 6) w)

/-- Theorem Q: the opposite-rest value's parts other than its `B` contents, Theorem N's bounded
parts less the `U` nodes' `R` entries with the `G` nodes' rest entries, are at most
`31 w^2 N + 16 w N`. -/
theorem theoremQ (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u) (hloop : ∀ e ∈ G.E, e.1 ≠ e.2)
    (dom : V → ZMod 6) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (hrel : ∀ e ∈ G.E, ∀ e' ∈ G.E, dom e.1 = dom e'.1 → G.rel e = G.rel e')
    (T : V → V → Finset ℕ) (hT : ∀ z x5, ∀ t ∈ T z x5, t ≤ pos x5) :
    (∑ v, ∑ y2 ∈ G.FF2 pos v, ((G.live pos v).filter (fun e => e.1 = y2)).card)
    + (∑ v, ∑ x4 ∈ G.BF2 pos v, ((G.live pos v).filter (fun e => e.2 = x4)).card)
    + (∑ v, (G.F2 pos v).card)
    + (∑ v, ∑ e ∈ (G.live pos v).filter (fun e => e.2 = v),
        ((G.live pos v).filter (fun e' => e'.2 = e.1)).card)
    + (∑ v, ∑ x4 ∈ G.BF2 pos v, G.rcount pos v (G.meet pos v) x4)
    + (∑ v, ∑ x4 ∈ G.nonRest pos v (G.meet pos v), G.rcount pos v (G.meet pos v) x4)
    + (∑ z, ∑ x5, (if (G.Rbase z x5).Nonempty then
        2 * (G.Rbase z x5).card + ((T z x5).image (fun t => G.Rnode pos t z x5)).card else 0))
    + (∑ v, (G.F2 pos v).card * (G.thinIn pos v).card)
    ≤ 31 * w ^ 2 * G.E.card + 16 * w * G.E.card := by
  have hN := G.theoremN pos hpos hdeg hloop dom hdom hrel T hT
  have hQ := G.theoremQ_rest_entries pos hpos hdeg hloop
  have hm : 0 ≤ ∑ v, (G.meet pos v).card := Nat.zero_le _
  linarith

end ChainGraph

end BaseMonoidLattice
