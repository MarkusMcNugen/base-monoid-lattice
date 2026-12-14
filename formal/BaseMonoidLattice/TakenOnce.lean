/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.TheoremV

/-!
# Each hexagon is taken exactly once

`docs/MULTI_BASE_LATTICE.md`, appendix, the fat-thin order: processing `v` takes the live
hexagons through `v` that use a tuple fat at `v`, as fat forward with all backward and thin
forward with fat backward, then deletes `v`'s fat tuples; the hexagons whose tuples are all thin
at both ends form the all-thin remainder. Every value built on this order (fat-thin, joint,
start-keyed, opposite-rest, per-pair keyed) holds the hexagons because of the statement here.

A hexagon is a value per domain, `x : ZMod 6 → V` with `x 0` in domain 0, each joined to the
next by a tuple of the pass. It uses a tuple fat at `x i` (`FatVert`) when its tuple out of
`x i` is fat at `x i` or its tuple into `x i` is fat there. With an injective order:
- a hexagon using some fat tuple is taken (`Taken`: it uses a tuple fat at `x i`, and all six of
  its tuples are live at `x i`'s turn) at exactly one `i`, the first of its values in the order
  at which it uses a fat tuple (`taken_once`), in exactly one of the two products
  (`taken_iff_products`);
- a hexagon using none is taken nowhere (`not_taken_of_thin`), its tuples are thin at both ends
  (`thin_iff`) and live at every turn (`live_of_thin`): it is the all-thin remainder's;
- so any set of hexagons numbers the values taking them plus its all-thin hexagons
  (`card_hexagons_eq`), the identity the checkers test as `held == cycle_count`.

In the per-pair keyed value (Theorem V) a hexagon taken in the first product follows exactly
one route at the value taking it (`routes_partition`): the plain U entries, unless its backward
start is a rest start joined thin at `x4`, and then the start-wise R entry or, keyed
opposite-wise, `B(y2, x5)`. It lies in `B(y2, x5)` at a turn using it exactly when it is such a
hexagon (`mem_bPaths_of_taken`, `taken_of_mem_bPaths`), and the death-ordered lists hold
exactly `B(y2, x5)`'s live paths (`bPaths_eq`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

variable {V : Type*} [LinearOrder V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

/-- The hexagon `x` uses a tuple fat at its value `x i`. -/
def FatVert (x : ZMod 6 → V) (i : ZMod 6) : Prop :=
  G.FatOut (x i, x (i + 1)) ∨ G.FatIn (x (i - 1), x i)

/-- The fat-thin order takes `x` at its value `x i`: `x` uses a tuple fat there, and all six of
its tuples are live at `x i`'s turn. -/
def Taken (pos : V → ℕ) (x : ZMod 6 → V) (i : ZMod 6) : Prop :=
  G.FatVert x i ∧ ∀ j, (x j, x (j + 1)) ∈ G.liveAt pos (pos (x i))

/-- Joined by tuples of the pass, a hexagon's values step through the domains one at a time, so
`x i` lies in domain `i`. -/
lemma dom_hexagon (dom : V → ZMod 6) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (x : ZMod 6 → V) (hx : ∀ i, (x i, x (i + 1)) ∈ G.pass) (h0 : dom (x 0) = 0) (i : ZMod 6) :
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

/-- A hexagon's six values are distinct. -/
lemma hexagon_injective (dom : V → ZMod 6) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (x : ZMod 6 → V) (hx : ∀ i, (x i, x (i + 1)) ∈ G.pass) (h0 : dom (x 0) = 0) :
    Function.Injective x := by
  intro i j hij
  rw [← G.dom_hexagon dom hdom x hx h0 i, ← G.dom_hexagon dom hdom x hx h0 j, hij]

/-- A hexagon using a fat tuple is taken at exactly one of its values: the first, in the order,
at which it uses a fat tuple. Before that turn none of its tuples has died, and that turn deletes
the fat one. -/
theorem taken_once (pos : V → ℕ) (hpos : Function.Injective pos) (dom : V → ZMod 6)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (x : ZMod 6 → V)
    (hx : ∀ i, (x i, x (i + 1)) ∈ G.pass) (h0 : dom (x 0) = 0) (hfat : ∃ i, G.FatVert x i) :
    ∃! i, G.Taken pos x i := by
  classical
  have hinj := G.hexagon_injective dom hdom x hx h0
  set S := (Finset.univ : Finset (ZMod 6)).filter (fun i => G.FatVert x i) with hS
  have hne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hfat
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨k, hkS, hmin⟩ := Finset.exists_min_image S (fun i => pos (x i)) hne
  have hk : G.FatVert x k := (Finset.mem_filter.mp hkS).2
  have hlow : ∀ j, G.FatVert x j → pos (x k) ≤ pos (x j) :=
    fun j hj => hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  refine ⟨k, ⟨hk, ?_⟩, ?_⟩
  · intro j
    refine G.mem_liveAt.mpr ⟨hx j, ?_, ?_⟩
    · rintro ⟨hlt, hf⟩
      exact absurd (hlow j (Or.inl hf)) (not_le.mpr hlt)
    · rintro ⟨hlt, hf⟩
      have hj : G.FatVert x (j + 1) := Or.inr (by rwa [add_sub_cancel_right])
      exact absurd (hlow (j + 1) hj) (not_le.mpr hlt)
  · rintro i ⟨hi, hlive⟩
    by_contra hik
    have hle := hlow i hi
    have hne' : pos (x k) ≠ pos (x i) := fun h => hik (hinj (hpos h)).symm
    have hlt : pos (x k) < pos (x i) := lt_of_le_of_ne hle hne'
    rcases hk with hf | hf
    · exact (G.mem_liveAt.mp (hlive k)).2.1 ⟨hlt, hf⟩
    · have hl := G.mem_liveAt.mp (hlive (k - 1))
      rw [sub_add_cancel] at hl
      exact hl.2.2 ⟨hlt, hf⟩

/-- At the value that takes it, a hexagon lies in exactly one of the two products: fat forward
(its tuple out of `x i` fat at `x i`) with all backward, or thin forward with fat backward. -/
theorem taken_iff_products (pos : V → ℕ) (x : ZMod 6 → V) (i : ZMod 6) :
    G.Taken pos x i ↔
      (G.FatOut (x i, x (i + 1)) ∧ ∀ j, (x j, x (j + 1)) ∈ G.liveAt pos (pos (x i))) ∨
      (¬ G.FatOut (x i, x (i + 1)) ∧ G.FatIn (x (i - 1), x i) ∧
        ∀ j, (x j, x (j + 1)) ∈ G.liveAt pos (pos (x i))) := by
  unfold Taken FatVert
  constructor
  · rintro ⟨hf | hf, hl⟩
    · exact Or.inl ⟨hf, hl⟩
    · by_cases ho : G.FatOut (x i, x (i + 1))
      · exact Or.inl ⟨ho, hl⟩
      · exact Or.inr ⟨ho, hf, hl⟩
  · rintro (⟨hf, hl⟩ | ⟨-, hf, hl⟩)
    · exact ⟨Or.inl hf, hl⟩
    · exact ⟨Or.inr hf, hl⟩

/-- A hexagon using no fat tuple is taken at none of its values. -/
theorem not_taken_of_thin (pos : V → ℕ) (x : ZMod 6 → V) (hthin : ∀ i, ¬ G.FatVert x i) :
    ∀ i, ¬ G.Taken pos x i :=
  fun i h => hthin i h.1

/-- A hexagon uses no fat tuple exactly when each of its tuples is thin at both ends. -/
theorem thin_iff (x : ZMod 6 → V) :
    (∀ i, ¬ G.FatVert x i) ↔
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

/-- The tuples of a hexagon using no fat tuple are live at every turn: they are the all-thin
remainder's, which no turn deletes. -/
theorem live_of_thin (pos : V → ℕ) (x : ZMod 6 → V) (hx : ∀ i, (x i, x (i + 1)) ∈ G.pass)
    (hthin : ∀ i, ¬ G.FatVert x i) (t : ℕ) : ∀ j, (x j, x (j + 1)) ∈ G.liveAt pos t := by
  intro j
  obtain ⟨ho, hi⟩ := (G.thin_iff x).mp hthin j
  exact G.mem_liveAt.mpr ⟨hx j, fun h => ho h.2, fun h => hi h.2⟩

/-- The values at which the order takes the hexagon `x`. -/
noncomputable def takenAt (pos : V → ℕ) (x : ZMod 6 → V) : Finset (ZMod 6) := by
  classical
  exact Finset.univ.filter (fun i => G.Taken pos x i)

lemma mem_takenAt {pos : V → ℕ} {x : ZMod 6 → V} {i : ZMod 6} :
    i ∈ G.takenAt pos x ↔ G.Taken pos x i := by
  classical
  unfold takenAt
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- The hexagons of `H` using no fat tuple: the all-thin remainder's. -/
noncomputable def thinHexagons (H : Finset (ZMod 6 → V)) : Finset (ZMod 6 → V) := by
  classical
  exact H.filter (fun x => ∀ i, ¬ G.FatVert x i)

/-- Counted: any set of hexagons numbers exactly the values that take them, summed over the
hexagons, plus those of the all-thin remainder. This is the identity the checkers test as
`held == cycle_count`. -/
theorem card_hexagons_eq (pos : V → ℕ) (hpos : Function.Injective pos) (dom : V → ZMod 6)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (H : Finset (ZMod 6 → V))
    (hH : ∀ x ∈ H, (∀ i, (x i, x (i + 1)) ∈ G.pass) ∧ dom (x 0) = 0) :
    H.card = ∑ x ∈ H, (G.takenAt pos x).card + (G.thinHexagons H).card := by
  classical
  have hone : ∀ x ∈ H, (G.takenAt pos x).card
      + (if ∀ i, ¬ G.FatVert x i then 1 else 0) = 1 := by
    intro x hxH
    obtain ⟨hp, h0⟩ := hH x hxH
    by_cases ht : ∀ i, ¬ G.FatVert x i
    · have hempty : G.takenAt pos x = ∅ := by
        ext i
        simp only [G.mem_takenAt, Finset.notMem_empty, iff_false]
        exact G.not_taken_of_thin pos x ht i
      simp [hempty, ht]
    · have hfat : ∃ i, G.FatVert x i := by
        by_contra hno
        exact ht (fun i hi => hno ⟨i, hi⟩)
      obtain ⟨i, hi, huniq⟩ := G.taken_once pos hpos dom hdom x hp h0 hfat
      have hsingle : G.takenAt pos x = {i} := by
        ext j
        rw [G.mem_takenAt, Finset.mem_singleton]
        exact ⟨fun h => huniq j h, fun h => h ▸ hi⟩
      simp only [hsingle, ht, Finset.card_singleton, ↓reduceIte]
  calc H.card = ∑ _x ∈ H, 1 := Finset.card_eq_sum_ones H
    _ = ∑ x ∈ H, ((G.takenAt pos x).card + (if ∀ i, ¬ G.FatVert x i then 1 else 0)) :=
        Finset.sum_congr rfl (fun x hx => (hone x hx).symm)
    _ = ∑ x ∈ H, (G.takenAt pos x).card + ∑ x ∈ H, (if ∀ i, ¬ G.FatVert x i then 1 else 0) :=
        Finset.sum_add_distrib
    _ = ∑ x ∈ H, (G.takenAt pos x).card + (G.thinHexagons H).card := by
        unfold thinHexagons
        rw [Finset.card_filter]

section Routes

variable [Fintype V]

/-- The per-pair value's routes at the value that takes a hexagon in the first product, with
`x5 = x (i - 1)` its backward start, `x4 = x (i + 4)`, `z = x (i + 3)` its meeting value and
`y2 = x (i + 2)`: the rest route when `x5` is a rest start of `x i` joined thin at `x4`, keyed
opposite-wise or start-wise by `Opp`, and the plain route otherwise. Exactly one holds. -/
theorem routes_partition (pos : V → ℕ) (x : ZMod 6 → V) (i : ZMod 6) :
    let rest := x (i - 1) ∈ G.restStarts (G.liveAt pos (pos (x i))) (x i) ∧
      ¬ G.FatOut (x (i + 4), x (i - 1))
    (¬ rest ∧ ¬ (rest ∧ ¬ G.Opp (x (i + 3)) (x (i - 1))) ∧
        ¬ (rest ∧ G.Opp (x (i + 3)) (x (i - 1)))) ∨
      (¬ ¬ rest ∧ (rest ∧ ¬ G.Opp (x (i + 3)) (x (i - 1))) ∧
        ¬ (rest ∧ G.Opp (x (i + 3)) (x (i - 1)))) ∨
      (¬ ¬ rest ∧ ¬ (rest ∧ ¬ G.Opp (x (i + 3)) (x (i - 1))) ∧
        (rest ∧ G.Opp (x (i + 3)) (x (i - 1)))) := by
  intro rest
  by_cases hr : rest
  · by_cases ho : G.Opp (x (i + 3)) (x (i - 1))
    · exact Or.inr (Or.inr ⟨not_not.mpr hr, fun h => h.2 ho, ⟨hr, ho⟩⟩)
    · exact Or.inr (Or.inl ⟨not_not.mpr hr, ⟨hr, ho⟩, fun h => ho h.2⟩)
  · exact Or.inl ⟨hr, fun h => hr h.1, fun h => hr h.1⟩

/-- A hexagon taken at `x i` in the first product whose rest pair is keyed opposite-wise is a live
path of `B(y2, x5)` at a turn using it, so the death-ordered lists hold it (`bPaths_eq`). -/
theorem mem_bPaths_of_taken (pos : V → ℕ) (x : ZMod 6 → V) (i : ZMod 6)
    (hlive : ∀ j, (x j, x (j + 1)) ∈ G.liveAt pos (pos (x i))) (hfo : G.FatOut (x i, x (i + 1)))
    (hrest : x (i - 1) ∈ G.restStarts (G.liveAt pos (pos (x i))) (x i))
    (hthin : ¬ G.FatOut (x (i + 4), x (i - 1))) (hopp : G.Opp (x (i + 3)) (x (i - 1))) :
    x i ∈ G.uses pos (x (i + 2)) (x (i - 1)) ∧
      (x (i + 3), x (i + 4)) ∈ G.bPaths pos (pos (x i)) (x (i + 2)) (x (i - 1)) := by
  have e1 : i + 1 + 1 = i + 2 := by ring
  have e2 : i + 2 + 1 = i + 3 := by ring
  have e3 : i + 3 + 1 = i + 4 := by ring
  have e4 : i + 4 + 1 = i - 1 := by
    have h6 : (6 : ZMod 6) = 0 := rfl
    linear_combination h6
  have h1 := hlive (i + 1)
  have h2 := hlive (i + 2)
  have h3 := hlive (i + 3)
  have h4 := hlive (i + 4)
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  rw [e4] at h4
  refine ⟨G.mem_uses.mpr ⟨hrest, G.mem_fwdTwo (hlive i) hfo h1⟩, G.mem_bPaths.mpr ⟨h2, hopp, ?_⟩⟩
  exact G.mem_rIn.mpr ⟨h3, h4, hthin⟩

/-- Conversely, a live path `(z, x4)` of `B(y2, x5)` at a turn `v` using it closes a hexagon
`v, y1, y2, z, x4, x5` whose six tuples are live at `v`'s turn and whose first is fat at `v`:
one the turn takes in its first product. -/
theorem taken_of_mem_bPaths (pos : V → ℕ) {v y2 x5 z x4 : V} (hv : v ∈ G.uses pos y2 x5)
    (hp : (z, x4) ∈ G.bPaths pos (pos v) y2 x5) :
    ∃ y1, (v, y1) ∈ G.liveAt pos (pos v) ∧ G.FatOut (v, y1) ∧
      (y1, y2) ∈ G.liveAt pos (pos v) ∧ (y2, z) ∈ G.liveAt pos (pos v) ∧
      (z, x4) ∈ G.liveAt pos (pos v) ∧ (x4, x5) ∈ G.liveAt pos (pos v) ∧
      (x5, v) ∈ G.liveAt pos (pos v) ∧ G.Opp z x5 := by
  classical
  obtain ⟨hrs, hy2⟩ := G.mem_uses.mp hv
  obtain ⟨h5v, -, -⟩ := G.mem_restStarts.mp hrs
  obtain ⟨hyz, ho, hr⟩ := G.mem_bPaths.mp hp
  obtain ⟨hz4, h45, -⟩ := G.mem_rIn.mp hr
  unfold fwdTwo at hy2
  obtain ⟨y1, hy1, h12⟩ := mem_fwd1.mp hy2
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy1
  obtain ⟨heL, he1, hf⟩ := Finset.mem_filter.mp he
  have hev : e = (v, e.2) := Prod.ext he1 rfl
  rw [hev] at heL hf
  exact ⟨e.2, heL, hf, h12, hyz, hz4, h45, h5v, ho⟩

end Routes

end ChainGraph

end BaseMonoidLattice
