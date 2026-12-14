/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.CorollaryH
public import BaseMonoidLattice.LemmaT

/-!
# Theorem M (where fat-thin exceeds w^2) and Theorem L (split pass)

`docs/MULTI_BASE_LATTICE.md`, appendix. Theorem M splits the meeting
edges into the values `x4` behind `v`'s thin backward starts `x5`:
- light `x4`, with `r(v, x4) ≤ w`: at most `w |B2(v)|`;
- `x4` joined fat at `x4` to its start: `x4` is the first or last of
  `x5`'s in-run in its chain (Lemma B), so at most `2 w` per start and
  `2 w^2` per `v`, a heavy one receiving at most `d(v)`: `4 w^2 N`;
- `x4` joined thin at `x4` to a start joined thin at both ends: at most
  `w` such `x5` per `x4` and `w` such `v` per `x5`, so each tuple into `x4`
  is charged at most `w^2` times: `w^2 N`;
- the rest, behind starts joined fat at their own end: with `D` bounding
  those starts' in-degree, at most `w D d(v)` per `v`, `2 w D N`.
So the thin-start meeting edges are at most `w ∑ |B2| + 5 w^2 N + 2 w D N`,
and Corollary H holds with `D` ranging over thin starts joined fat at
their own end only.

Theorem L: the split value's pass runs on the tuples left after splitting,
with the original runs. Splitting every tuple thin at its far end whose
near value has degree at least `τ` on that side leaves thin starts of
degree below `τ`, and Corollary H bounds the pass. Splitting only those
also fat at their near end leaves the rest class's starts below `τ`, and
Theorem M bounds the pass.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

/-- A sum of a constant over the members of `s` satisfying `p`. -/
lemma sum_ite_const_zero {β : Type*} (s : Finset β) (p : β → Prop) [DecidablePred p] (c : ℕ) :
    ∑ x ∈ s, (if p x then c else 0) = (s.filter p).card * c := by
  rw [Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const, smul_eq_mul, Nat.add_zero]

namespace ChainGraph

variable {V : Type*} [LinearOrder V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

/-- At most `2 w` values reach `x5` by a tuple fat at their own end. -/
lemma card_fat_into_le (x5 : V) (S : Finset V)
    (hS : ∀ x4 ∈ S, (x4, x5) ∈ G.E ∧ G.FatOut (x4, x5)) : S.card ≤ 2 * w := by
  classical
  rcases S.eq_empty_or_nonempty with h0 | ⟨x0, hx0⟩
  · rw [h0, Finset.card_empty]
    exact Nat.zero_le _
  · have h0E := (hS x0 hx0).1
    refine fat_reach_card_le (G.E.filter (fun t => G.rel t = G.rel (x0, x5))) G.chainOf ?_ x5 S ?_
    · intro i a ha b hb
      obtain ⟨ha1, hai⟩ := Finset.mem_filter.mp ha
      obtain ⟨haE, har⟩ := Finset.mem_filter.mp ha1
      obtain ⟨hb1, hbi⟩ := Finset.mem_filter.mp hb
      obtain ⟨hbE, hbr⟩ := Finset.mem_filter.mp hb1
      exact G.isChain (G.rel (x0, x5)) i a (Finset.mem_filter.mpr ⟨haE, har, hai⟩) b
        (Finset.mem_filter.mpr ⟨hbE, hbr, hbi⟩)
    · intro x4 hx4
      obtain ⟨hE, e', he'E, he'1, he'2, he'c⟩ := hS x4 hx4
      have hr : G.rel (x4, x5) = G.rel (x0, x5) := G.rel_in _ hE _ h0E rfl
      have he' : (x4, e'.2) = e' := Prod.ext he'1.symm rfl
      refine ⟨Finset.mem_filter.mpr ⟨hE, hr⟩, e'.2, he'2, ?_, ?_⟩
      · rw [he']
        exact Finset.mem_filter.mpr ⟨he'E, (G.rel_out _ he'E _ hE he'1).trans hr⟩
      · rw [he']
        exact he'c

/-- A value has at most one out-tuple thin at it per chain. -/
lemma card_thin_out_le (x : V) (S : Finset V)
    (hS : ∀ y ∈ S, (x, y) ∈ G.E ∧ ¬ G.FatOut (x, y)) : S.card ≤ w := by
  calc S.card ≤ (Finset.univ : Finset (Fin w)).card := by
        apply Finset.card_le_card_of_injOn (fun y => G.chainOf (x, y))
          (fun _ _ => Finset.mem_univ _)
        intro a ha b hb hab
        by_contra hne
        obtain ⟨_, hathin⟩ := hS a (Finset.mem_coe.mp ha)
        obtain ⟨hbE, _⟩ := hS b (Finset.mem_coe.mp hb)
        exact hathin ⟨(x, b), hbE, rfl, fun h => hne h.symm, hab.symm⟩
    _ = w := by simp

/-- The values two thin steps after `x4`, each step thin at its first
value, number at most `w^2`. -/
lemma card_thin_two_le (x4 : V) (T : Finset V)
    (hT : ∀ v ∈ T, ∃ x5, (x4, x5) ∈ G.E ∧ ¬ G.FatOut (x4, x5) ∧ (x5, v) ∈ G.E ∧
      ¬ G.FatOut (x5, v)) : T.card ≤ w * w := by
  classical
  obtain ⟨next, hmem⟩ : ∃ next : V → Finset V,
      ∀ x y, y ∈ next x ↔ (x, y) ∈ G.E ∧ ¬ G.FatOut (x, y) := by
    refine ⟨fun x => (G.E.filter (fun t => t.1 = x ∧ ¬ G.FatOut t)).image Prod.snd, ?_⟩
    intro x y
    rw [Finset.mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨htE, ht1, htf⟩ := Finset.mem_filter.mp ht
      have htx : (x, t.2) = t := Prod.ext ht1.symm rfl
      rw [htx]
      exact ⟨htE, htf⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(x, y), Finset.mem_filter.mpr ⟨h1, rfl, h2⟩, rfl⟩
  calc T.card ≤ ((next x4).biUnion next).card := by
        apply Finset.card_le_card
        intro v hv
        obtain ⟨x5, h1, h2, h3, h4⟩ := hT v hv
        exact Finset.mem_biUnion.mpr ⟨x5, (hmem x4 x5).mpr ⟨h1, h2⟩, (hmem x5 v).mpr ⟨h3, h4⟩⟩
    _ ≤ ∑ x5 ∈ next x4, (next x5).card := Finset.card_biUnion_le
    _ ≤ ∑ _x5 ∈ next x4, w :=
        Finset.sum_le_sum (fun x5 _ => G.card_thin_out_le x5 _ (fun v hv => (hmem x5 v).mp hv))
    _ = (next x4).card * w := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ w * w := Nat.mul_le_mul_right _
        (G.card_thin_out_le x4 _ (fun x5 hx5 => (hmem x4 x5).mp hx5))

variable [Fintype V]

/-- Theorem M: with `D` bounding the in-degree of every thin backward start
joined fat at its own end, the meeting edges from `Z v` into the values
behind `v`'s thin backward starts sum to at most
`w ∑ |B2| + 5 w^2 N + 2 w D N`. -/
theorem theoremM (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u)
    (D : ℕ) (hD : ∀ v, ∀ e ∈ G.thinIn pos v, G.FatOut e → G.indeg e.1 ≤ D)
    (Z : V → Finset V) :
    ∑ v, ∑ x4 ∈ G.behindThin pos v, G.rcount pos v (Z v) x4
      ≤ w * ∑ v, (G.B2 pos v).card + 5 * w ^ 2 * G.E.card + 2 * w * D * G.E.card := by
  classical
  obtain ⟨A, hA⟩ : ∃ A : V → V → Prop, ∀ v x4, A v x4 ↔
      ∃ e ∈ G.thinIn pos v, (x4, e.1) ∈ G.live pos v ∧ G.FatOut (x4, e.1) :=
    ⟨_, fun _ _ => Iff.rfl⟩
  obtain ⟨Bp, hB⟩ : ∃ Bp : V → V → Prop, ∀ v x4, Bp v x4 ↔
      ∃ x5, (x4, x5) ∈ G.E ∧ ¬ G.FatOut (x4, x5) ∧ (x5, v) ∈ G.E ∧ ¬ G.FatOut (x5, v) :=
    ⟨_, fun _ _ => Iff.rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : V → V → Prop, ∀ v x4, R v x4 ↔
      ∃ e ∈ G.thinIn pos v, (x4, e.1) ∈ G.live pos v ∧ G.FatOut e :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have hpt : ∀ v, ∀ x4 ∈ G.behindThin pos v, G.rcount pos v (Z v) x4
      ≤ (if G.rcount pos v (Z v) x4 ≤ w then w else 0) + (if A v x4 then G.deg v else 0)
        + (if Bp v x4 then G.indeg x4 else 0) + (if R v x4 then G.deg v else 0) := by
    intro v x4 hx4
    obtain ⟨e, he, hx4e⟩ := G.mem_behindThin.mp hx4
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
      by_cases hfx : G.FatOut (x4, e.1)
      · have hAv : A v x4 := (hA v x4).mpr ⟨e, he, hx4e, hfx⟩
        simp only [hAv, ↓reduceIte]
        omega
      · by_cases hfe : G.FatOut e
        · have hRv : R v x4 := (hR v x4).mpr ⟨e, he, hx4e, hfe⟩
          simp only [hRv, ↓reduceIte]
          omega
        · obtain ⟨heL, he2, _⟩ := G.mem_thinIn.mp he
          have hee : (e.1, v) = e := Prod.ext rfl he2.symm
          have hBv : Bp v x4 := (hB v x4).mpr ⟨e.1, G.live_subset pos v hx4e, hfx,
            by rw [hee]; exact G.live_subset pos v heL, by rw [hee]; exact hfe⟩
          simp only [hBv, ↓reduceIte]
          omega
  have hAcard : ∀ v, ((G.behindThin pos v).filter (fun x4 => A v x4)).card ≤ 2 * w * w := by
    intro v
    calc ((G.behindThin pos v).filter (fun x4 => A v x4)).card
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
  have hRcard : ∀ v, ((G.behindThin pos v).filter (fun x4 => R v x4)).card ≤ w * D := by
    intro v
    calc ((G.behindThin pos v).filter (fun x4 => R v x4)).card
        ≤ (((G.thinIn pos v).filter (fun e => G.FatOut e)).biUnion
            (fun e => (G.E.filter (fun t => t.2 = e.1)).image Prod.fst)).card := by
          apply Finset.card_le_card
          intro x4 hx4
          obtain ⟨e, he, hx4e, hfe⟩ := (hR v x4).mp (Finset.mem_filter.mp hx4).2
          exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hfe⟩,
            Finset.mem_image.mpr ⟨(x4, e.1), Finset.mem_filter.mpr
              ⟨G.live_subset pos v hx4e, rfl⟩, rfl⟩⟩
      _ ≤ ∑ e ∈ (G.thinIn pos v).filter (fun e => G.FatOut e),
            ((G.E.filter (fun t => t.2 = e.1)).image Prod.fst).card := Finset.card_biUnion_le
      _ ≤ ∑ e ∈ (G.thinIn pos v).filter (fun e => G.FatOut e), G.indeg e.1 :=
          Finset.sum_le_sum (fun e _ => Finset.card_image_le)
      _ ≤ ∑ _e ∈ (G.thinIn pos v).filter (fun e => G.FatOut e), D := by
          apply Finset.sum_le_sum
          intro e he
          obtain ⟨he', hfe⟩ := Finset.mem_filter.mp he
          exact hD v e he' hfe
      _ = ((G.thinIn pos v).filter (fun e => G.FatOut e)).card * D := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (G.thinIn pos v).card * D := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
      _ ≤ w * D := Nat.mul_le_mul_right _ (G.card_thinIn_le pos v)
  have hlight : ∀ v, ((G.behindThin pos v).filter
      (fun x4 => G.rcount pos v (Z v) x4 ≤ w)).card ≤ (G.B2 pos v).card := by
    intro v
    apply Finset.card_le_card
    intro x4 hx4
    obtain ⟨e, he, hx4e⟩ := G.mem_behindThin.mp (Finset.mem_filter.mp hx4).1
    obtain ⟨heL, he2, _⟩ := G.mem_thinIn.mp he
    apply G.mem_B2.mpr
    refine ⟨e.1, hx4e, ?_⟩
    have hee : (e.1, v) = e := Prod.ext rfl he2.symm
    rw [hee]
    exact heL
  have hv : ∀ v, ∑ x4 ∈ G.behindThin pos v, G.rcount pos v (Z v) x4
      ≤ w * (G.B2 pos v).card + 2 * w * w * G.deg v
        + ∑ x4, (if Bp v x4 then G.indeg x4 else 0) + w * D * G.deg v := by
    intro v
    have hBsub : ∑ x4 ∈ G.behindThin pos v, (if Bp v x4 then G.indeg x4 else 0)
        ≤ ∑ x4, (if Bp v x4 then G.indeg x4 else 0) :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    calc ∑ x4 ∈ G.behindThin pos v, G.rcount pos v (Z v) x4
        ≤ ∑ x4 ∈ G.behindThin pos v, ((if G.rcount pos v (Z v) x4 ≤ w then w else 0)
            + (if A v x4 then G.deg v else 0) + (if Bp v x4 then G.indeg x4 else 0)
            + (if R v x4 then G.deg v else 0)) := Finset.sum_le_sum (hpt v)
      _ = (∑ x4 ∈ G.behindThin pos v, (if G.rcount pos v (Z v) x4 ≤ w then w else 0))
          + (∑ x4 ∈ G.behindThin pos v, (if A v x4 then G.deg v else 0))
          + (∑ x4 ∈ G.behindThin pos v, (if Bp v x4 then G.indeg x4 else 0))
          + (∑ x4 ∈ G.behindThin pos v, (if R v x4 then G.deg v else 0)) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = ((G.behindThin pos v).filter (fun x4 => G.rcount pos v (Z v) x4 ≤ w)).card * w
          + ((G.behindThin pos v).filter (fun x4 => A v x4)).card * G.deg v
          + (∑ x4 ∈ G.behindThin pos v, (if Bp v x4 then G.indeg x4 else 0))
          + ((G.behindThin pos v).filter (fun x4 => R v x4)).card * G.deg v := by
          rw [sum_ite_const_zero, sum_ite_const_zero, sum_ite_const_zero]
      _ ≤ (G.B2 pos v).card * w + 2 * w * w * G.deg v
          + ∑ x4, (if Bp v x4 then G.indeg x4 else 0) + w * D * G.deg v := by
          have h1 := Nat.mul_le_mul_right w (hlight v)
          have h2 := Nat.mul_le_mul_right (G.deg v) (hAcard v)
          have h4 := Nat.mul_le_mul_right (G.deg v) (hRcard v)
          omega
      _ = w * (G.B2 pos v).card + 2 * w * w * G.deg v
          + ∑ x4, (if Bp v x4 then G.indeg x4 else 0) + w * D * G.deg v := by ring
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
  calc ∑ v, ∑ x4 ∈ G.behindThin pos v, G.rcount pos v (Z v) x4
      ≤ ∑ v, (w * (G.B2 pos v).card + 2 * w * w * G.deg v
          + ∑ x4, (if Bp v x4 then G.indeg x4 else 0) + w * D * G.deg v) :=
        Finset.sum_le_sum (fun v _ => hv v)
    _ = w * ∑ v, (G.B2 pos v).card + 2 * w * w * ∑ v, G.deg v
          + ∑ v, ∑ x4, (if Bp v x4 then G.indeg x4 else 0) + w * D * ∑ v, G.deg v := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ w * ∑ v, (G.B2 pos v).card + 2 * w * w * (2 * G.E.card)
          + w * w * G.E.card + w * D * (2 * G.E.card) := by
        rw [G.sum_deg]
        omega
    _ = w * ∑ v, (G.B2 pos v).card + 5 * w ^ 2 * G.E.card + 2 * w * D * G.E.card := by ring

/-- Theorem M with Lemma D: at most `10 w^2 N + 2 w D N`. -/
theorem theoremM_bound [Finite ι] (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u) (hloop : ∀ e ∈ G.E, e.1 ≠ e.2)
    (D : ℕ) (hD : ∀ v, ∀ e ∈ G.thinIn pos v, G.FatOut e → G.indeg e.1 ≤ D)
    (Z : V → Finset V) :
    ∑ v, ∑ x4 ∈ G.behindThin pos v, G.rcount pos v (Z v) x4
      ≤ 10 * w ^ 2 * G.E.card + 2 * w * D * G.E.card := by
  have h1 := G.theoremM pos hpos hdeg D hD Z
  have h2 := Nat.mul_le_mul_left w (G.lemmaD pos hpos hdeg hloop)
  calc ∑ v, ∑ x4 ∈ G.behindThin pos v, G.rcount pos v (Z v) x4
      ≤ w * ∑ v, (G.B2 pos v).card + 5 * w ^ 2 * G.E.card + 2 * w * D * G.E.card := h1
    _ ≤ w * (5 * w * G.E.card) + 5 * w ^ 2 * G.E.card + 2 * w * D * G.E.card := by omega
    _ = 10 * w ^ 2 * G.E.card + 2 * w * D * G.E.card := by ring

/-- Theorem M's mirror for thin forward starts, with `D` bounding the
out-degree of every thin forward start joined fat at its own end. -/
theorem theoremM_forward (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u)
    (D : ℕ) (hD : ∀ v, ∀ e ∈ G.thinOut pos v, G.FatIn e → G.outdeg e.2 ≤ D)
    (Z : V → Finset V) :
    ∑ v, ∑ y2 ∈ G.aheadThin pos v, G.rcountOut pos v (Z v) y2
      ≤ w * ∑ v, (G.F2 pos v).card + 5 * w ^ 2 * G.E.card + 2 * w * D * G.E.card := by
  have hdeg' : ∀ u v, pos u < pos v → G.reverse.deg v ≤ G.reverse.deg u := by
    intro u v h
    rw [G.reverse_deg, G.reverse_deg]
    exact hdeg u v h
  have hD' : ∀ v, ∀ e ∈ G.reverse.thinIn pos v, G.reverse.FatOut e →
      G.reverse.indeg e.1 ≤ D := by
    intro v e he hf
    rw [G.reverse_indeg]
    exact hD v e.swap (G.reverse_thinIn_iff.mp he) (G.reverse_fatOut.mp hf)
  have h := G.reverse.theoremM pos hpos hdeg' D hD' Z
  simp only [G.reverse_behindThin, G.reverse_rcount, G.reverse_B2, G.reverse_E_card] at h
  exact h

/-- The mirror with Lemma D: at most `10 w^2 N + 2 w D N`. -/
theorem theoremM_forward_bound [Finite ι] (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u) (hloop : ∀ e ∈ G.E, e.1 ≠ e.2)
    (D : ℕ) (hD : ∀ v, ∀ e ∈ G.thinOut pos v, G.FatIn e → G.outdeg e.2 ≤ D)
    (Z : V → Finset V) :
    ∑ v, ∑ y2 ∈ G.aheadThin pos v, G.rcountOut pos v (Z v) y2
      ≤ 10 * w ^ 2 * G.E.card + 2 * w * D * G.E.card := by
  have h1 := G.theoremM_forward pos hpos hdeg D hD Z
  have h2 := Nat.mul_le_mul_left w (G.lemmaD_forward pos hpos hdeg hloop)
  calc ∑ v, ∑ y2 ∈ G.aheadThin pos v, G.rcountOut pos v (Z v) y2
      ≤ w * ∑ v, (G.F2 pos v).card + 5 * w ^ 2 * G.E.card + 2 * w * D * G.E.card := h1
    _ ≤ w * (5 * w * G.E.card) + 5 * w ^ 2 * G.E.card + 2 * w * D * G.E.card := by omega
    _ = 10 * w ^ 2 * G.E.card + 2 * w * D * G.E.card := by ring

end ChainGraph

namespace ChainGraph

variable {V : Type*} [LinearOrder V] [Fintype V] {w : ℕ}
variable (G : ChainGraph V (ZMod 6) w)

/-- Corollary H with `D` ranging over thin starts joined fat at their own
end only (Theorem M): the fat-thin value has size at most
`2 N + 10 w N + 33 w^2 N + 4 w D N`. -/
theorem corollaryH_M (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u) (hloop : ∀ e ∈ G.E, e.1 ≠ e.2)
    (dom : V → ZMod 6) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (hrel : ∀ e ∈ G.E, ∀ e' ∈ G.E, dom e.1 = dom e'.1 → G.rel e = G.rel e')
    (D : ℕ) (hDin : ∀ v, ∀ e ∈ G.thinIn pos v, G.FatOut e → G.indeg e.1 ≤ D)
    (hDout : ∀ v, ∀ e ∈ G.thinOut pos v, G.FatIn e → G.outdeg e.2 ≤ D) :
    G.fatThinSize pos
      ≤ 2 * G.E.card + 10 * w * G.E.card + 33 * w ^ 2 * G.E.card + 4 * w * D * G.E.card := by
  have s1 : ∑ v, ((G.live pos v).filter (fun e => e.1 = v)).card ≤ G.E.card := by
    calc ∑ v, ((G.live pos v).filter (fun e => e.1 = v)).card ≤ ∑ v, G.outdeg v :=
          Finset.sum_le_sum (fun v _ =>
            Finset.card_le_card (Finset.filter_subset_filter _ (G.live_subset pos v)))
      _ = G.E.card := G.sum_outdeg
  have s2 : ∑ v, ((G.live pos v).filter (fun e => e.2 = v)).card ≤ G.E.card := by
    calc ∑ v, ((G.live pos v).filter (fun e => e.2 = v)).card ≤ ∑ v, G.indeg v :=
          Finset.sum_le_sum (fun v _ =>
            Finset.card_le_card (Finset.filter_subset_filter _ (G.live_subset pos v)))
      _ = G.E.card := G.sum_indeg
  have s3 := G.lemmaD_forward_paths pos hpos hdeg hloop
  have s4 := G.lemmaD_paths pos hpos hdeg hloop
  have s5 := G.lemmaE pos hpos hdeg dom hdom hrel
  have s6 := G.lemmaF pos hpos hdeg dom hdom hrel
  have s7 : ∑ v, ∑ x4 ∈ G.BF2 pos v, G.rcount pos v (G.meet pos v) x4
      ≤ 4 * w ^ 2 * G.E.card :=
    le_trans (Finset.sum_le_sum (fun v _ => Finset.sum_le_sum (fun x4 _ =>
      G.rcount_le pos v (G.meet pos v) x4))) s6
  have s8 := G.theoremM_bound pos hpos hdeg hloop D hDin (G.meet pos)
  have s9 := G.theoremM_forward_bound pos hpos hdeg hloop D hDout (G.meetBack pos)
  have s10 := G.thin_paths_card_le
  unfold fatThinSize
  linarith

/-- Theorem L, split at far ends: if every tuple of the pass thin at its
far end has its near value's degree on that side below `τ`, the pass is at
most `2 N + 10 w N + 23 w^2 N + 4 w τ N`. -/
theorem theoremL (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u) (hloop : ∀ e ∈ G.E, e.1 ≠ e.2)
    (dom : V → ZMod 6) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (hrel : ∀ e ∈ G.E, ∀ e' ∈ G.E, dom e.1 = dom e'.1 → G.rel e = G.rel e')
    (τ : ℕ) (hsplit : ∀ e ∈ G.pass,
      (¬ G.FatIn e → G.indeg e.1 < τ) ∧ (¬ G.FatOut e → G.outdeg e.2 < τ)) :
    G.fatThinSize pos
      ≤ 2 * G.E.card + 10 * w * G.E.card + 23 * w ^ 2 * G.E.card + 4 * w * τ * G.E.card :=
  G.corollaryH pos hpos hdeg hloop dom hdom hrel τ
    (fun _ e he => le_of_lt ((hsplit e (G.mem_live.mp (G.mem_thinIn.mp he).1).1).1
      (G.mem_thinIn.mp he).2.2))
    (fun _ e he => le_of_lt ((hsplit e (G.mem_live.mp (G.mem_thinOut.mp he).1).1).2
      (G.mem_thinOut.mp he).2.2))

/-- Theorem L, split only where also fat at the near end: if every tuple of
the pass thin at its far end and fat at its near end has its near value's
degree on that side below `τ`, the pass is at most
`2 N + 10 w N + 33 w^2 N + 4 w τ N`. -/
theorem theoremL_near (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u) (hloop : ∀ e ∈ G.E, e.1 ≠ e.2)
    (dom : V → ZMod 6) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (hrel : ∀ e ∈ G.E, ∀ e' ∈ G.E, dom e.1 = dom e'.1 → G.rel e = G.rel e')
    (τ : ℕ) (hsplit : ∀ e ∈ G.pass,
      (¬ G.FatIn e → G.FatOut e → G.indeg e.1 < τ) ∧
      (¬ G.FatOut e → G.FatIn e → G.outdeg e.2 < τ)) :
    G.fatThinSize pos
      ≤ 2 * G.E.card + 10 * w * G.E.card + 33 * w ^ 2 * G.E.card + 4 * w * τ * G.E.card :=
  G.corollaryH_M pos hpos hdeg hloop dom hdom hrel τ
    (fun _ e he hf => le_of_lt ((hsplit e (G.mem_live.mp (G.mem_thinIn.mp he).1).1).1
      (G.mem_thinIn.mp he).2.2 hf))
    (fun _ e he hf => le_of_lt ((hsplit e (G.mem_live.mp (G.mem_thinOut.mp he).1).1).2
      (G.mem_thinOut.mp he).2.2 hf))

end ChainGraph

end BaseMonoidLattice
