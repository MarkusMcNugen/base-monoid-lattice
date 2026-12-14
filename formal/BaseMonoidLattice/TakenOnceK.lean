/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.TakenOnce

/-!
# Each cycle of any length is taken exactly once

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^⌈(k-2)/2⌉`. `TakenOnce.lean` states the fat-thin order's value property for hexagons; this
file states it for cycles of every length `k`, over `k` domains `ZMod k`.

A `k`-cycle is a value per domain, `x : ZMod k → V` with `x 0` in domain 0, each joined to the
next by a tuple of the pass. It uses a tuple fat at `x i` (`FatVertK`) when its tuple out of `x i`
is fat at `x i` or its tuple into `x i` is fat there. With an injective order:
- a cycle using some fat tuple is taken (`TakenK`: it uses a tuple fat at `x i`, and all `k` of its
  tuples are live at `x i`'s turn) at exactly one `i`, the first of its values in the order at
  which it uses a fat tuple (`takenK_once`), in exactly one of the two products
  (`takenK_iff_products`);
- a cycle using none is taken nowhere (`not_takenK_of_thin`), its tuples are thin at both ends
  (`thinK_iff`) and live at every turn (`liveK_of_thin`): it is the all-thin remainder's, priced
  for every `k` in `ThinCycles.lean`;
- so any set of `k`-cycles numbers the values taking them plus its all-thin cycles
  (`card_cyclesK_eq`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

variable {V : Type*} [LinearOrder V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w) {k : ℕ} [NeZero k]

/-- The `k`-cycle `x` uses a tuple fat at its value `x i`. -/
def FatVertK (x : ZMod k → V) (i : ZMod k) : Prop :=
  G.FatOut (x i, x (i + 1)) ∨ G.FatIn (x (i - 1), x i)

/-- The fat-thin order takes `x` at its value `x i`: `x` uses a tuple fat there, and all `k` of
its tuples are live at `x i`'s turn. -/
def TakenK (pos : V → ℕ) (x : ZMod k → V) (i : ZMod k) : Prop :=
  G.FatVertK x i ∧ ∀ j, (x j, x (j + 1)) ∈ G.liveAt pos (pos (x i))

/-- Joined by tuples of the pass, a cycle's values step through the domains one at a time, so
`x i` lies in domain `i`. -/
lemma dom_cycleK (dom : V → ZMod k) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (x : ZMod k → V) (hx : ∀ i, (x i, x (i + 1)) ∈ G.pass) (h0 : dom (x 0) = 0) (i : ZMod k) :
    dom (x i) = i := by
  have hn : ∀ n : ℕ, dom (x n) = n := by
    intro n
    induction n with
    | zero => simpa using h0
    | succ n ih =>
        have h := hdom _ (G.pass_subset (hx n))
        rw [Nat.cast_succ, h, ih]
  have := hn i.val
  rwa [ZMod.natCast_zmod_val] at this

/-- A cycle's `k` values are distinct. -/
lemma cycleK_injective (dom : V → ZMod k) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (x : ZMod k → V) (hx : ∀ i, (x i, x (i + 1)) ∈ G.pass) (h0 : dom (x 0) = 0) :
    Function.Injective x := by
  intro i j hij
  rw [← G.dom_cycleK dom hdom x hx h0 i, ← G.dom_cycleK dom hdom x hx h0 j, hij]

/-- A cycle using a fat tuple is taken at exactly one of its values: the first, in the order, at
which it uses a fat tuple. Before that turn none of its tuples has died, and that turn deletes the
fat one. -/
theorem takenK_once (pos : V → ℕ) (hpos : Function.Injective pos) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (x : ZMod k → V)
    (hx : ∀ i, (x i, x (i + 1)) ∈ G.pass) (h0 : dom (x 0) = 0) (hfat : ∃ i, G.FatVertK x i) :
    ∃! i, G.TakenK pos x i := by
  classical
  have hinj := G.cycleK_injective dom hdom x hx h0
  set S := (Finset.univ : Finset (ZMod k)).filter (fun i => G.FatVertK x i) with hS
  have hne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hfat
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨m, hmS, hmin⟩ := Finset.exists_min_image S (fun i => pos (x i)) hne
  have hm : G.FatVertK x m := (Finset.mem_filter.mp hmS).2
  have hlow : ∀ j, G.FatVertK x j → pos (x m) ≤ pos (x j) :=
    fun j hj => hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  refine ⟨m, ⟨hm, ?_⟩, ?_⟩
  · intro j
    refine G.mem_liveAt.mpr ⟨hx j, ?_, ?_⟩
    · rintro ⟨hlt, hf⟩
      exact absurd (hlow j (Or.inl hf)) (not_le.mpr hlt)
    · rintro ⟨hlt, hf⟩
      have hj : G.FatVertK x (j + 1) := Or.inr (by rwa [add_sub_cancel_right])
      exact absurd (hlow (j + 1) hj) (not_le.mpr hlt)
  · rintro i ⟨hi, hlive⟩
    by_contra him
    have hle := hlow i hi
    have hne' : pos (x m) ≠ pos (x i) := fun h => him (hinj (hpos h)).symm
    have hlt : pos (x m) < pos (x i) := lt_of_le_of_ne hle hne'
    rcases hm with hf | hf
    · exact (G.mem_liveAt.mp (hlive m)).2.1 ⟨hlt, hf⟩
    · have hl := G.mem_liveAt.mp (hlive (m - 1))
      rw [sub_add_cancel] at hl
      exact hl.2.2 ⟨hlt, hf⟩

omit [NeZero k] in
/-- At the value that takes it, a cycle lies in exactly one of the two products: fat forward (its
tuple out of `x i` fat at `x i`) with all backward, or thin forward with fat backward. -/
theorem takenK_iff_products (pos : V → ℕ) (x : ZMod k → V) (i : ZMod k) :
    G.TakenK pos x i ↔
      (G.FatOut (x i, x (i + 1)) ∧ ∀ j, (x j, x (j + 1)) ∈ G.liveAt pos (pos (x i))) ∨
      (¬ G.FatOut (x i, x (i + 1)) ∧ G.FatIn (x (i - 1), x i) ∧
        ∀ j, (x j, x (j + 1)) ∈ G.liveAt pos (pos (x i))) := by
  unfold TakenK FatVertK
  constructor
  · rintro ⟨hf | hf, hl⟩
    · exact Or.inl ⟨hf, hl⟩
    · by_cases ho : G.FatOut (x i, x (i + 1))
      · exact Or.inl ⟨ho, hl⟩
      · exact Or.inr ⟨ho, hf, hl⟩
  · rintro (⟨hf, hl⟩ | ⟨-, hf, hl⟩)
    · exact ⟨Or.inl hf, hl⟩
    · exact ⟨Or.inr hf, hl⟩

omit [NeZero k] in
/-- A cycle using no fat tuple is taken at none of its values. -/
theorem not_takenK_of_thin (pos : V → ℕ) (x : ZMod k → V) (hthin : ∀ i, ¬ G.FatVertK x i) :
    ∀ i, ¬ G.TakenK pos x i :=
  fun i h => hthin i h.1

omit [NeZero k] in
/-- A cycle uses no fat tuple exactly when each of its tuples is thin at both ends. -/
theorem thinK_iff (x : ZMod k → V) :
    (∀ i, ¬ G.FatVertK x i) ↔
      ∀ j, ¬ G.FatOut (x j, x (j + 1)) ∧ ¬ G.FatIn (x j, x (j + 1)) := by
  constructor
  · intro h j
    refine ⟨fun hf => h j (Or.inl hf), fun hf => h (j + 1) (Or.inr ?_)⟩
    rwa [add_sub_cancel_right]
  · rintro h i (hf | hf)
    · exact (h i).1 hf
    · have := (h (i - 1)).2
      rw [sub_add_cancel] at this
      exact this hf

omit [NeZero k] in
/-- The tuples of a cycle using no fat tuple are live at every turn: they are the all-thin
remainder's, which no turn deletes. -/
theorem liveK_of_thin (pos : V → ℕ) (x : ZMod k → V) (hx : ∀ i, (x i, x (i + 1)) ∈ G.pass)
    (hthin : ∀ i, ¬ G.FatVertK x i) (t : ℕ) : ∀ j, (x j, x (j + 1)) ∈ G.liveAt pos t := by
  intro j
  obtain ⟨ho, hi⟩ := (G.thinK_iff x).mp hthin j
  exact G.mem_liveAt.mpr ⟨hx j, fun h => ho h.2, fun h => hi h.2⟩

/-- The values at which the order takes the cycle `x`. -/
noncomputable def takenAtK (pos : V → ℕ) (x : ZMod k → V) : Finset (ZMod k) := by
  classical
  exact Finset.univ.filter (fun i => G.TakenK pos x i)

lemma mem_takenAtK {pos : V → ℕ} {x : ZMod k → V} {i : ZMod k} :
    i ∈ G.takenAtK pos x ↔ G.TakenK pos x i := by
  classical
  unfold takenAtK
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- The cycles of `C` using no fat tuple: the all-thin remainder's. -/
noncomputable def thinCyclesK (C : Finset (ZMod k → V)) : Finset (ZMod k → V) := by
  classical
  exact C.filter (fun x => ∀ i, ¬ G.FatVertK x i)

/-- Counted: any set of `k`-cycles numbers exactly the values that take them, summed over the
cycles, plus those of the all-thin remainder. -/
theorem card_cyclesK_eq (pos : V → ℕ) (hpos : Function.Injective pos) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (C : Finset (ZMod k → V))
    (hC : ∀ x ∈ C, (∀ i, (x i, x (i + 1)) ∈ G.pass) ∧ dom (x 0) = 0) :
    C.card = ∑ x ∈ C, (G.takenAtK pos x).card + (G.thinCyclesK C).card := by
  classical
  have hone : ∀ x ∈ C, (G.takenAtK pos x).card
      + (if ∀ i, ¬ G.FatVertK x i then 1 else 0) = 1 := by
    intro x hxC
    obtain ⟨hp, h0⟩ := hC x hxC
    by_cases ht : ∀ i, ¬ G.FatVertK x i
    · have hempty : G.takenAtK pos x = ∅ := by
        ext i
        simp only [G.mem_takenAtK, Finset.notMem_empty, iff_false]
        exact G.not_takenK_of_thin pos x ht i
      simp [hempty, ht]
    · have hfat : ∃ i, G.FatVertK x i := by
        by_contra hno
        exact ht (fun i hi => hno ⟨i, hi⟩)
      obtain ⟨i, hi, huniq⟩ := G.takenK_once pos hpos dom hdom x hp h0 hfat
      have hsingle : G.takenAtK pos x = {i} := by
        ext j
        rw [G.mem_takenAtK, Finset.mem_singleton]
        exact ⟨fun h => huniq j h, fun h => h ▸ hi⟩
      simp only [hsingle, ht, Finset.card_singleton, ↓reduceIte]
  calc C.card = ∑ _x ∈ C, 1 := Finset.card_eq_sum_ones C
    _ = ∑ x ∈ C, ((G.takenAtK pos x).card + (if ∀ i, ¬ G.FatVertK x i then 1 else 0)) :=
        Finset.sum_congr rfl (fun x hx => (hone x hx).symm)
    _ = ∑ x ∈ C, (G.takenAtK pos x).card
          + ∑ x ∈ C, (if ∀ i, ¬ G.FatVertK x i then 1 else 0) :=
        Finset.sum_add_distrib
    _ = ∑ x ∈ C, (G.takenAtK pos x).card + (G.thinCyclesK C).card := by
        unfold thinCyclesK
        rw [Finset.card_filter]

end ChainGraph

end BaseMonoidLattice
