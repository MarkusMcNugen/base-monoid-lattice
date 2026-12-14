/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.TheoremN

/-!
# Theorem N, the U contents

`docs/MULTI_BASE_LATTICE.md`, appendix, Theorem N. In the start-keyed
value a U content holds plain entries, the backward meeting edges into
values outside Theorem M's rest class, and R entries. The rest class is a
heavy `x4` joined only thin at `x4` to starts joined fat at their own end,
neither fat at `x4` nor behind a start thin at both ends. Outside it,
Theorem M's charge applies without its rest term: light values `w` each,
values joined fat at `x4` `d(v)` each and `2 w^2` per `v`, values behind a
start thin at both ends their in-degree, each tuple into them charged at
most `w^2` times. So the plain entries number at most
`w ∑ |B2(v)| + 5 w^2 N`, with no sharing at all.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

variable {V : Type*} [LinearOrder V] [Fintype V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

/-- `x4` is in the rest class at `v`: heavy for `Z`, behind a thin start
joined fat at its own end, and neither joined fat at `x4` to a thin start
nor behind a thin start through two tuples thin at their first values. -/
def RestOnly (pos : V → ℕ) (v : V) (Z : Finset V) (x4 : V) : Prop :=
  ¬ G.rcount pos v Z x4 ≤ w ∧
  ¬ (∃ e ∈ G.thinIn pos v, (x4, e.1) ∈ G.live pos v ∧ G.FatOut (x4, e.1)) ∧
  ¬ (∃ x5, (x4, x5) ∈ G.E ∧ ¬ G.FatOut (x4, x5) ∧ (x5, v) ∈ G.E ∧ ¬ G.FatOut (x5, v))

/-- The values behind `v`'s thin backward starts outside the rest class. -/
noncomputable def nonRest (pos : V → ℕ) (v : V) (Z : Finset V) : Finset V := by
  classical
  exact (G.behindThin pos v).filter (fun x4 => ¬ G.RestOnly pos v Z x4)

lemma mem_nonRest {pos : V → ℕ} {v : V} {Z : Finset V} {x4 : V} :
    x4 ∈ G.nonRest pos v Z ↔ x4 ∈ G.behindThin pos v ∧ ¬ G.RestOnly pos v Z x4 := by
  classical
  unfold nonRest
  rw [Finset.mem_filter]

/-- Theorem N's plain entries: the meeting edges from `Z v` into the values
behind `v`'s thin backward starts that lie outside the rest class number at
most `w ∑ |B2| + 5 w^2 N`. -/
theorem theoremN_plain (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u) (Z : V → Finset V) :
    ∑ v, ∑ x4 ∈ G.nonRest pos v (Z v), G.rcount pos v (Z v) x4
      ≤ w * ∑ v, (G.B2 pos v).card + 5 * w ^ 2 * G.E.card := by
  classical
  obtain ⟨A, hA⟩ : ∃ A : V → V → Prop, ∀ v x4, A v x4 ↔
      ∃ e ∈ G.thinIn pos v, (x4, e.1) ∈ G.live pos v ∧ G.FatOut (x4, e.1) :=
    ⟨_, fun _ _ => Iff.rfl⟩
  obtain ⟨Bp, hB⟩ : ∃ Bp : V → V → Prop, ∀ v x4, Bp v x4 ↔
      ∃ x5, (x4, x5) ∈ G.E ∧ ¬ G.FatOut (x4, x5) ∧ (x5, v) ∈ G.E ∧ ¬ G.FatOut (x5, v) :=
    ⟨_, fun _ _ => Iff.rfl⟩
  set NR : V → Finset V := fun v => G.nonRest pos v (Z v) with hNR
  have hpt : ∀ v, ∀ x4 ∈ NR v, G.rcount pos v (Z v) x4
      ≤ (if G.rcount pos v (Z v) x4 ≤ w then w else 0) + (if A v x4 then G.deg v else 0)
        + (if Bp v x4 then G.indeg x4 else 0) := by
    intro v x4 hx4
    have hnr := (G.mem_nonRest.mp hx4).2
    by_cases hl : G.rcount pos v (Z v) x4 ≤ w
    · simp only [hl, ↓reduceIte]
      omega
    · simp only [hl, ↓reduceIte]
      have hlive := G.rcount_le pos v (Z v) x4
      have hnot : ¬ pos x4 < pos v := by
        intro hlt
        have := G.lemmaC_in (G.live pos v) (G.live_subset pos v) x4
          (fun t ht => G.not_fat_of_live ht hlt)
        omega
      have hdx : G.deg x4 ≤ G.deg v := by
        rcases lt_or_eq_of_le (not_lt.mp hnot) with h | h
        · exact hdeg v x4 h
        · rw [hpos h]
      have hin : ((G.live pos v).filter (fun e => e.2 = x4)).card ≤ G.indeg x4 :=
        Finset.card_le_card (Finset.filter_subset_filter _ (G.live_subset pos v))
      have hid : G.indeg x4 ≤ G.deg x4 := Nat.le_add_left _ _
      by_cases hAv : A v x4
      · simp only [hAv, ↓reduceIte]
        omega
      · by_cases hBv : Bp v x4
        · simp only [hBv, ↓reduceIte]
          omega
        · exfalso
          apply hnr
          exact ⟨hl, fun h => hAv ((hA v x4).mpr h), fun h => hBv ((hB v x4).mpr h)⟩
  have hAcard : ∀ v, ((NR v).filter (fun x4 => A v x4)).card ≤ 2 * w * w := by
    intro v
    calc ((NR v).filter (fun x4 => A v x4)).card
        ≤ ((G.thinIn pos v).biUnion (fun e => Finset.univ.filter
            (fun x4 => (x4, e.1) ∈ G.E ∧ G.FatOut (x4, e.1)))).card := by
          apply Finset.card_le_card
          intro x4 hx4
          obtain ⟨e, he, hx4e, hfx⟩ := (hA v x4).mp (Finset.mem_filter.mp hx4).2
          exact Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, G.live_subset pos v hx4e, hfx⟩⟩
      _ ≤ ∑ e ∈ G.thinIn pos v, (Finset.univ.filter
            (fun x4 => (x4, e.1) ∈ G.E ∧ G.FatOut (x4, e.1))).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ G.thinIn pos v, 2 * w := by
          apply Finset.sum_le_sum
          intro e _
          exact G.card_fat_into_le e.1 _ (fun x4 hx4 => (Finset.mem_filter.mp hx4).2)
      _ = (G.thinIn pos v).card * (2 * w) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ w * (2 * w) := Nat.mul_le_mul_right _ (G.card_thinIn_le pos v)
      _ = 2 * w * w := by ring
  have hlight : ∀ v, ((NR v).filter
      (fun x4 => G.rcount pos v (Z v) x4 ≤ w)).card ≤ (G.B2 pos v).card := by
    intro v
    apply Finset.card_le_card
    intro x4 hx4
    obtain ⟨e, he, hx4e⟩ :=
      G.mem_behindThin.mp (G.mem_nonRest.mp (Finset.mem_filter.mp hx4).1).1
    obtain ⟨heL, he2, _⟩ := G.mem_thinIn.mp he
    apply G.mem_B2.mpr
    refine ⟨e.1, hx4e, ?_⟩
    have hee : (e.1, v) = e := Prod.ext rfl he2.symm
    rw [hee]
    exact heL
  have hv : ∀ v, ∑ x4 ∈ NR v, G.rcount pos v (Z v) x4
      ≤ w * (G.B2 pos v).card + 2 * w * w * G.deg v
        + ∑ x4, (if Bp v x4 then G.indeg x4 else 0) := by
    intro v
    have hBsub : ∑ x4 ∈ NR v, (if Bp v x4 then G.indeg x4 else 0)
        ≤ ∑ x4, (if Bp v x4 then G.indeg x4 else 0) :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    calc ∑ x4 ∈ NR v, G.rcount pos v (Z v) x4
        ≤ ∑ x4 ∈ NR v, ((if G.rcount pos v (Z v) x4 ≤ w then w else 0)
            + (if A v x4 then G.deg v else 0) + (if Bp v x4 then G.indeg x4 else 0)) :=
          Finset.sum_le_sum (hpt v)
      _ = (∑ x4 ∈ NR v, (if G.rcount pos v (Z v) x4 ≤ w then w else 0))
          + (∑ x4 ∈ NR v, (if A v x4 then G.deg v else 0))
          + (∑ x4 ∈ NR v, (if Bp v x4 then G.indeg x4 else 0)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = ((NR v).filter (fun x4 => G.rcount pos v (Z v) x4 ≤ w)).card * w
          + ((NR v).filter (fun x4 => A v x4)).card * G.deg v
          + (∑ x4 ∈ NR v, (if Bp v x4 then G.indeg x4 else 0)) := by
          rw [sum_ite_const_zero, sum_ite_const_zero]
      _ ≤ w * (G.B2 pos v).card + 2 * w * w * G.deg v
          + ∑ x4, (if Bp v x4 then G.indeg x4 else 0) := by
          have h1 := Nat.mul_le_mul_right w (hlight v)
          have h2 := Nat.mul_le_mul_right (G.deg v) (hAcard v)
          have h3 : (G.B2 pos v).card * w = w * (G.B2 pos v).card := Nat.mul_comm _ _
          omega
  have hBsum : ∑ v, ∑ x4, (if Bp v x4 then G.indeg x4 else 0) ≤ w * w * G.E.card := by
    rw [Finset.sum_comm]
    calc ∑ x4, ∑ v, (if Bp v x4 then G.indeg x4 else 0)
        = ∑ x4, (Finset.univ.filter (fun v => Bp v x4)).card * G.indeg x4 := by
          apply Finset.sum_congr rfl
          intro x4 _
          rw [sum_ite_const_zero]
      _ ≤ ∑ x4, w * w * G.indeg x4 := by
          apply Finset.sum_le_sum
          intro x4 _
          apply Nat.mul_le_mul_right
          exact G.card_thin_two_le x4 _ (fun v hv => (hB v x4).mp (Finset.mem_filter.mp hv).2)
      _ = w * w * G.E.card := by rw [← Finset.mul_sum, G.sum_indeg]
  calc ∑ v, ∑ x4 ∈ NR v, G.rcount pos v (Z v) x4
      ≤ ∑ v, (w * (G.B2 pos v).card + 2 * w * w * G.deg v
          + ∑ x4, (if Bp v x4 then G.indeg x4 else 0)) :=
        Finset.sum_le_sum (fun v _ => hv v)
    _ = w * ∑ v, (G.B2 pos v).card + 2 * w * w * ∑ v, G.deg v
          + ∑ v, ∑ x4, (if Bp v x4 then G.indeg x4 else 0) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ w * ∑ v, (G.B2 pos v).card + 2 * w * w * (2 * G.E.card) + w * w * G.E.card := by
        rw [G.sum_deg]
        omega
    _ = w * ∑ v, (G.B2 pos v).card + 5 * w ^ 2 * G.E.card := by ring

end ChainGraph

namespace ChainGraph

variable {V : Type*} [LinearOrder V] [Fintype V] {w : ℕ}
variable (G : ChainGraph V (ZMod 6) w)

/-- Theorem N: the start-keyed value is at most `26 w^2 N + 16 w N` plus
the R entries beyond the first in its distinct U contents. The bounded
parts are its G nodes and their mirror (Lemmas E and F), its joins and P
nodes (Lemma D), its U contents' plain entries through fat starts
(Lemma F) and through thin starts outside the rest class, the first R
entry of each U content (at most one per meeting value), and its R nodes
kept as a fixed part and a shared suffix list. -/
theorem theoremN (pos : V → ℕ) (hpos : Function.Injective pos)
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
    + (∑ v, (G.meet pos v).card)
    + (∑ z, ∑ x5, (if (G.Rbase z x5).Nonempty then
        2 * (G.Rbase z x5).card + ((T z x5).image (fun t => G.Rnode pos t z x5)).card else 0))
    ≤ 26 * w ^ 2 * G.E.card + 16 * w * G.E.card := by
  have s1 := G.lemmaE pos hpos hdeg dom hdom hrel
  have s2 := G.lemmaF pos hpos hdeg dom hdom hrel
  have s3 := G.lemmaD_forward pos hpos hdeg hloop
  have s4 := G.lemmaD_paths pos hpos hdeg hloop
  have s5 : ∑ v, ∑ x4 ∈ G.BF2 pos v, G.rcount pos v (G.meet pos v) x4
      ≤ 4 * w ^ 2 * G.E.card :=
    le_trans (Finset.sum_le_sum (fun v _ => Finset.sum_le_sum (fun x4 _ =>
      G.rcount_le pos v (G.meet pos v) x4))) s2
  have s6 := G.theoremN_plain pos hpos hdeg (G.meet pos)
  have s6' := Nat.mul_le_mul_left w (G.lemmaD pos hpos hdeg hloop)
  have s7 := G.sum_card_meet_le pos hpos hdeg dom hdom hrel
  have s8 := G.R_nodes_cost pos T hT
  linarith

end ChainGraph

end BaseMonoidLattice
