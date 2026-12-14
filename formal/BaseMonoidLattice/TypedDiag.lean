/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.TypedFibers
public import BaseMonoidLattice.DiagAloneMixed

/-!
# Diagonal values with a predicate on each window's arc set

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`. Over a four-cut plan, the diagonal value of center pairs kept by a predicate
`φ` on each window's arc sets, with the kept fibers substituted, stands for the cycles whose cut
values a predicate and a diagonal filter keep and whose arc set over every window `φ` keeps
(`exists_diagCut_valueF`), at most `2 (U + 1 + 6 B0 + 2 B2) + (2 k + 2) U` when the arc sets over
the windows number at most `U` and the two-step paths from positions `0` and `2` at most `B0` and
`B2`
(`exists_diagCut_bound_valueF`). Keeping the pairs below a rank's top gives the cycles whose top
among the four cuts is cut `0` (`exists_rankTopF_valueF`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

variable {V : Type*} [LinearOrder V] [Fintype V] {k : ℕ} [NeZero k]

/-- The diagonal value of the kept center pairs a predicate on center cycles keeps, with the kept
fibers substituted, values the cycles whose cut values that predicate and a diagonal filter keep
and whose arc sets `φ` keeps, at size at most twice the diagonal value's bound plus `2 k + 2` per
arc set over the windows. -/
theorem exists_diagCut_valueF {dom : V → ZMod k} (P : CutPlan k 4) {A : Finset (V × V)}
    (φ : ZMod 4 → Finset (V × V) → Prop) [∀ t, DecidablePred (φ t)]
    (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) (E' : Finset (V × V))
    (hE' : E' ⊆ centerF dom P A φ) (Q : (ZMod 4 → V) → Prop) [DecidablePred Q]
    (hQ : cycles (cdom dom P) E' = (cycles (cdom dom P) (centerF dom P A φ)).filter Q)
    (F : V × V → Prop) [DecidablePred F] :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom A).filter (fun x => (Q (fun s => x (P.c s)) ∧
        F (x (P.c 0), x (P.c 2))) ∧ ∀ t, φ t (arcOf dom P x t))).image tupleSet ∧
      t.size ≤ 2 * (E'.card + 1 + 4 * (diagPairs E' (cdom dom P)).card +
        2 * ((pathsFrom E' (cdom dom P) 0).card + (pathsFrom E' (cdom dom P) 2).card)) +
        (2 * k + 2) * ∑ s, (arcsOver dom P A s).card := by
  have hE : ∀ b ∈ E', cdom dom P b.2 = cdom dom P b.1 + 1 :=
    fun b hb => cdom_centerF hA (hE' hb)
  have hexp : (diagVal E' (cdom dom P) F).exp = ((cycles (cdom dom P) (centerF dom P A φ)).filter
      (fun c => Q c ∧ F (c 0, c 2))).image tupleSet := by
    rw [exp_diagVal, hQ, Finset.filter_filter]
  obtain ⟨t, hv, hex, hsz⟩ := exists_cut_value_filterF hA (valid_diagVal hE)
    (fun c => Q c ∧ F (c 0, c 2)) hexp
  refine ⟨t, hv, hex, hsz.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _)⟩
  have h1 := size_diagVal_le (F := F) hE
  have h2 := Finset.card_filter_le (diagPairs E' (cdom dom P)) F
  omega

/-- The diagonal cut value with the arc sets over the windows at most `U` and the two-step paths
from positions `0` and `2` at most `B0` and `B2` has size at most
`2 (U + 1 + 6 B0 + 2 B2) + (2 k + 2) U`. -/
theorem exists_diagCut_bound_valueF {dom : V → ZMod k} (P : CutPlan k 4) {A : Finset (V × V)}
    (φ : ZMod 4 → Finset (V × V) → Prop) [∀ t, DecidablePred (φ t)]
    (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) (E' : Finset (V × V))
    (hE' : E' ⊆ centerF dom P A φ) (Q : (ZMod 4 → V) → Prop) [DecidablePred Q]
    (hQ : cycles (cdom dom P) E' = (cycles (cdom dom P) (centerF dom P A φ)).filter Q)
    (F : V × V → Prop) [DecidablePred F] {U B0 B2 : ℕ}
    (hU : ∑ s, (arcsOver dom P A s).card ≤ U)
    (hp0 : (pathsFrom E' (cdom dom P) 0).card ≤ B0)
    (hp2 : (pathsFrom E' (cdom dom P) 2).card ≤ B2) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom A).filter (fun x => (Q (fun s => x (P.c s)) ∧
        F (x (P.c 0), x (P.c 2))) ∧ ∀ t, φ t (arcOf dom P x t))).image tupleSet ∧
      t.size ≤ 2 * (U + 1 + 6 * B0 + 2 * B2) + (2 * k + 2) * U := by
  obtain ⟨t, hv, hex, hsz⟩ := exists_diagCut_valueF P φ hA E' hE' Q hQ F
  refine ⟨t, hv, hex, hsz.trans ?_⟩
  have hcE : E'.card ≤ U := (Finset.card_le_card (hE'.trans centerF_subset)).trans
    ((card_centerE_le P hA).trans hU)
  have hD := card_diagPairs_le (E := E') (κ := cdom dom P)
  have h1 := Nat.mul_le_mul_left (2 * k + 2) hU
  omega

/-- The cycles whose values at cuts `1` and `3` rank below their value at cut `0`, whose values at
cuts `0` and `2` a filter keeps, and whose arc sets `φ` keeps, have a value of size at most
`2 (U + 1 + 6 B0 + 2 B2) + (2 k + 2) U`, `B0` and `B2` bounding the two-step paths of the kept
center pairs below the top from positions `0` and `2`. -/
theorem exists_rankTopF_valueF {dom : V → ZMod k} (P : CutPlan k 4) {A : Finset (V × V)}
    (φ : ZMod 4 → Finset (V × V) → Prop) [∀ t, DecidablePred (φ t)]
    (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) (τ : V → ℕ) (F : V × V → Prop) [DecidablePred F]
    {U B0 B2 : ℕ} (hU : ∑ s, (arcsOver dom P A s).card ≤ U)
    (hp0 : (pathsFrom (topE (centerF dom P A φ) (cdom dom P) τ) (cdom dom P) 0).card ≤ B0)
    (hp2 : (pathsFrom (topE (centerF dom P A φ) (cdom dom P) τ) (cdom dom P) 2).card ≤ B2) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom A).filter (fun x => (Below τ (x (P.c 1)) (x (P.c 0)) ∧
        Below τ (x (P.c 3)) (x (P.c 0)) ∧ F (x (P.c 0), x (P.c 2))) ∧
        ∀ t, φ t (arcOf dom P x t))).image tupleSet ∧
      t.size ≤ 2 * (U + 1 + 6 * B0 + 2 * B2) + (2 * k + 2) * U := by
  classical
  obtain ⟨t, hv, hex, hsz⟩ := exists_diagCut_bound_valueF P φ hA
    (topE (centerF dom P A φ) (cdom dom P) τ) (topE_subset.trans le_rfl) (topQ τ)
    (cycles_topE (fun b hb => cdom_centerF hA hb)) F hU hp0 hp2
  refine ⟨t, hv, ?_, hsz⟩
  rw [hex]
  congr 1
  apply Finset.filter_congr
  intro x _
  simp only [topQ, and_assoc]

end CutValue

end BaseMonoidLattice
