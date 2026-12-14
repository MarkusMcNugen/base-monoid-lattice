/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.NoExitClasses

/-!
# Event classes with one valley meet the exponent

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`. A class of `LinearValue.lean` fixes, at each position, whether the tuple
into it is an entry and whether the tuple out of it is an exit. When, read from some `q`, the
class marks no entry before an exit, its tuple set meets the hypothesis of
`exists_oneValley_value`, so its cycles have a value of size at most
`(2 k + 14) 2 (4 w)^((k-1)/2)` times its tuples, plus two (`exists_oneValley_class_value`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

variable {V : Type*} [LinearOrder V] [Fintype V] {k w : ℕ} [NeZero k]

/-- A class marking, read from `q`, no entry before an exit has a value of its cycles of size at
most `(2 k + 14) 2 (4 w)^((k-1)/2)` times its tuples, plus two. -/
theorem exists_oneValley_class_value (hk : 2 ≤ k) (G : ChainGraph V (ZMod k) w)
    (dom : V → ZMod k) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (ε : ZMod k → Bool × Bool)
    (q : ZMod k) (hq : ∀ a b : ℕ, a < b → b < k →
      ¬ ((ε (q + (a : ZMod k) + 1)).1 = true ∧ (ε (q + (b : ZMod k))).2 = true)) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (classSet G dom ε)).image tupleSet ∧
      t.size ≤ (2 * k + 14) * (2 * ((4 * w) ^ ((k - 1) / 2) * (classSet G dom ε).card)) + 2 := by
  classical
  have hAE : classSet G dom ε ⊆ G.E := classSet_subset ε
  have hmem : ∀ e ∈ classSet G dom ε, (Entry G e ↔ (ε (dom e.1 + 1)).1 = true) ∧
      (Exit G e ↔ (ε (dom e.1)).2 = true) := fun e he => (Finset.mem_filter.mp he).2
  refine exists_oneValley_value hk (fun e he => hdom e (hAE he)) hAE q ?_
  intro a b hab hbk e he e' he' hpos hpos' hE hX
  apply hq a b hab hbk
  refine ⟨?_, ?_⟩
  · have := (hmem e he).1.mp hE
    rwa [hpos] at this
  · have := (hmem e' he').2.mp hX
    rwa [hpos'] at this

/-- A class marking, inside each window of the cuts `q` and `q + d`, no entry before an exit has a
value of its cycles of size at most `(2 k + 14) 2 (4 w)^(max d (k - d) - 1)` times its tuples,
plus two. -/
theorem exists_twoValley_class_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (ε : ZMod k → Bool × Bool) (q : ZMod k) {d : ℕ}
    (hd0 : 0 < d) (hdk : d < k)
    (hq : ∀ a b : ℕ, a < b → b < k → (b < d ∨ d ≤ a) →
      ¬ ((ε (q + (a : ZMod k) + 1)).1 = true ∧ (ε (q + (b : ZMod k))).2 = true)) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (classSet G dom ε)).image tupleSet ∧
      t.size ≤ (2 * k + 14) * (2 * ((4 * w) ^ (max d (k - d) - 1) *
        (classSet G dom ε).card)) + 2 := by
  classical
  have hAE : classSet G dom ε ⊆ G.E := classSet_subset ε
  have hmem : ∀ e ∈ classSet G dom ε, (Entry G e ↔ (ε (dom e.1 + 1)).1 = true) ∧
      (Exit G e ↔ (ε (dom e.1)).2 = true) := fun e he => (Finset.mem_filter.mp he).2
  refine exists_twoCut_value (fun e he => hdom e (hAE he)) hAE q hd0 hdk ?_
  intro a b hab hbk hwin e he e' he' hpos hpos' hE hX
  apply hq a b hab hbk hwin
  refine ⟨?_, ?_⟩
  · have := (hmem e he).1.mp hE
    rwa [hpos] at this
  · have := (hmem e' he').2.mp hX
    rwa [hpos'] at this

/-- A class pattern with one valley at most: read from some `q`, no entry is marked before an
exit. -/
def OneValley (ε : ZMod k → Bool × Bool) : Prop :=
  ∃ q : ZMod k, ∀ a b : ℕ, a < b → b < k →
    ¬ ((ε (q + (a : ZMod k) + 1)).1 = true ∧ (ε (q + (b : ZMod k))).2 = true)

open Classical in
/-- The cycles of all one-valley classes together have a value of size at most `4^k + 1` plus
`(2 k + 14) 2 (4 w)^((k-1)/2) |E| + 2` per class. -/
theorem exists_oneValley_cycles_value (hk : 2 ≤ k) (G : ChainGraph V (ZMod k) w)
    (dom : V → ZMod k) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (Finset.univ.filter (fun ε : ZMod k → Bool × Bool => OneValley ε)).biUnion
        (fun ε => (cycles dom (classSet G dom ε)).image tupleSet) ∧
      t.size ≤ 4 ^ k + 1 +
        4 ^ k * ((2 * k + 14) * (2 * ((4 * w) ^ ((k - 1) / 2) * G.E.card)) + 2) := by
  classical
  have hval : ∀ ε, ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      (OneValley ε → t.exp = (cycles dom (classSet G dom ε)).image tupleSet) ∧
      t.size ≤ (2 * k + 14) * (2 * ((4 * w) ^ ((k - 1) / 2) * G.E.card)) + 2 := by
    intro ε
    by_cases h : OneValley ε
    · obtain ⟨q, hq⟩ := h
      obtain ⟨t, hv, he, hs⟩ := exists_oneValley_class_value hk G dom hdom ε q hq
      refine ⟨t, hv, fun _ => he, hs.trans ?_⟩
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (Finset.card_le_card (classSet_subset ε))))) _
    · exact ⟨FVal.zero, trivial, fun h' => absurd h' h, by rw [FVal.size_zero]; omega⟩
  choose f hfv hfe hfs using hval
  set S := Finset.univ.filter (fun ε : ZMod k → Bool × Bool => OneValley ε) with hS
  refine ⟨FVal.sumOver S f, ?_, ?_, (FVal.size_sumOver_le _ _).trans ?_⟩
  · refine FVal.valid_sumOver (fun ε _ => hfv ε) (fun ε hε ε' hε' h => ?_)
    rw [hfe ε (Finset.mem_filter.mp hε).2, hfe ε' (Finset.mem_filter.mp hε').2]
    exact disjoint_classes hdom h
  · ext X
    rw [FVal.mem_exp_sumOver, Finset.mem_biUnion]
    constructor
    · rintro ⟨ε, hε, hX⟩
      exact ⟨ε, hε, by rwa [hfe ε (Finset.mem_filter.mp hε).2] at hX⟩
    · rintro ⟨ε, hε, hX⟩
      exact ⟨ε, hε, by rwa [hfe ε (Finset.mem_filter.mp hε).2]⟩
  · have hcard : S.card ≤ 4 ^ k := by
      calc S.card ≤ (Finset.univ : Finset (ZMod k → Bool × Bool)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = 4 ^ k := by simp [ZMod.card]
    have hsum : ∑ ε ∈ S, (f ε).size ≤
        4 ^ k * ((2 * k + 14) * (2 * ((4 * w) ^ ((k - 1) / 2) * G.E.card)) + 2) := by
      calc ∑ ε ∈ S, (f ε).size
          ≤ ∑ _ε ∈ S, ((2 * k + 14) * (2 * ((4 * w) ^ ((k - 1) / 2) * G.E.card)) + 2) :=
            Finset.sum_le_sum (fun ε _ => hfs ε)
        _ = S.card * ((2 * k + 14) * (2 * ((4 * w) ^ ((k - 1) / 2) * G.E.card)) + 2) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 4 ^ k * ((2 * k + 14) * (2 * ((4 * w) ^ ((k - 1) / 2) * G.E.card)) + 2) :=
            Nat.mul_le_mul_right _ hcard
    omega

end CutValue

end BaseMonoidLattice
