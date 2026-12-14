/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.TopPeel

/-!
# The diagonal value of a four-cycle center

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`. Over center pairs between four positions, a center four-cycle
`(v, x, u, x')` is a two-step path from `v` at position `0` to `u` at position `2` and one back.
The diagonal value keeps, for each pair `(v, u)` joined both ways that a filter `F` keeps, the
product of the two-step paths there and the two-step paths back (`diagPairs`, `mem_diagPairs`,
`diagVal`), and a set lies in its expansion exactly when it is the tuples of a center four-cycle
whose values at positions `0` and `2` the filter keeps (`mem_exp_diagVal`), so the value stands for
those four-cycles (`exp_diagVal`). It is valid for the tuples' positions (`valid_diagVal`): each
product joins tuples at positions `0` and `1` to tuples at `2` and `3`, and a four-cycle's values
at positions `0` and `2` name its diagonal pair, so distinct pairs expand to disjoint sets. Each
diagonal pair has a two-step path from position `0` (`card_diagPairs_le`), and the value's distinct
subterms number at most `|E| + 1`, plus four per kept diagonal pair, plus two per two-step path
from positions `0` and `2` (`size_diagVal_le`).

Keeping the center pairs below the top (`topE`) and the diagonal pairs a filter keeps, the value
stands for the four-cycles whose values at positions `1` and `3` rank below their value at `0` and
whose values at `0` and `2` the filter keeps (`exp_diagTopF`, `valid_diagTopF`), and with the fibers
substituted for those cycles of a four-cut plan (`exists_diagTopF_cut_value`); keeping the diagonal
pairs whose second value ranks below their first gives the four-cycles whose top among all four
positions is `0` (`topQ4`, `exp_diagTop`, `valid_diagTop`). Its two-step paths from
position `0`, grouped by their first pair `(v, x)` with `x` ranking below `v`, number at most
`T^(len 1 - 1)` times `x`'s degree per pair when the second window's later positions have at most
`T` tuples out of each value, and Lemma A over the first window bounds them by
`T^(len 1 - 1) (16 w)^(len 0)` times four per tuple (`card_pathsFrom_zero_le`); those from position
`2` are bounded by `card_pathsFrom_two_le` of `TopPeel.lean`. So those cycles have a value of size
`O(U + T1^(len 1 - 1) (16 w)^(len 0) |E| + T2^(len 2 - 1) (16 w)^(len 3) |E| + k U)`, `U` bounding
the arc sets over the windows (`exists_diagTopF_value`, and `exists_diagTop_value` for the top among
all four cuts).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

section Diag

variable {V : Type*} [DecidableEq V]

/-- The diagonal pairs: `(v, u)` with `v` at position `0`, joined from `v` to `u` and back by
two-step paths. -/
def diagPairs (E : Finset (V × V)) (κ : V → ZMod 4) : Finset (V × V) :=
  ((pathsFrom E κ 0).image (fun qr => (qr.1.1, qr.2.2))).filter
    (fun vu => (stepsVia E vu.2 vu.1).Nonempty)

/-- The diagonal value: over the diagonal pairs that `F` keeps, the two-step paths there times those
back. -/
noncomputable def diagVal (E : Finset (V × V)) (κ : V → ZMod 4) (F : V × V → Prop)
    [DecidablePred F] : FVal (V × V) :=
  FVal.sumOver ((diagPairs E κ).filter F)
    (fun vu => FVal.mul (twoPath E vu.1 vu.2) (twoPath E vu.2 vu.1))

variable {E : Finset (V × V)} {κ : V → ZMod 4} {F : V × V → Prop} [DecidablePred F]

lemma mem_diagPairs {vu : V × V} :
    vu ∈ diagPairs E κ ↔ κ vu.1 = 0 ∧ (stepsVia E vu.1 vu.2).Nonempty ∧
      (stepsVia E vu.2 vu.1).Nonempty := by
  unfold diagPairs
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨qr, hqr, rfl⟩, hback⟩
    obtain ⟨hmem, h12, h0⟩ := Finset.mem_filter.mp hqr
    obtain ⟨hq, hr⟩ := Finset.mem_product.mp hmem
    exact ⟨h0, ⟨qr.1, mem_stepsVia.mpr ⟨hq, rfl, by rw [h12]; exact hr⟩⟩, hback⟩
  · rintro ⟨h0, ⟨q, hq⟩, hback⟩
    obtain ⟨hqE, hq1, hqv⟩ := mem_stepsVia.mp hq
    refine ⟨⟨(q, (q.2, vu.2)), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hqE, hqv⟩, rfl,
      by rw [hq1]; exact h0⟩, ?_⟩, hback⟩
    rw [hq1]

/-- A set lies in the diagonal value's expansion exactly when it is the tuples of a center
four-cycle whose values at positions `0` and `2` the filter keeps: a two-step path from `v` at
position `0` to `u` and one back. -/
lemma mem_exp_diagVal {X : Finset (V × V)} :
    X ∈ (diagVal E κ F).exp ↔ ∃ v x u x' : V, κ v = 0 ∧ F (v, u) ∧ (v, x) ∈ E ∧ (x, u) ∈ E ∧
      (u, x') ∈ E ∧ (x', v) ∈ E ∧ X = {(v, x), (x, u)} ∪ {(u, x'), (x', v)} := by
  unfold diagVal
  rw [FVal.mem_exp_sumOver]
  constructor
  · rintro ⟨vu, hvu, hX⟩
    obtain ⟨hvuD, hF⟩ := Finset.mem_filter.mp hvu
    rw [FVal.exp_mul, Finset.mem_image₂] at hX
    obtain ⟨S, hS, T, hT, rfl⟩ := hX
    obtain ⟨x, hvx, hxu, rfl⟩ := mem_exp_twoPath.mp hS
    obtain ⟨x', hux', hx'v, rfl⟩ := mem_exp_twoPath.mp hT
    exact ⟨vu.1, x, vu.2, x', (mem_diagPairs.mp hvuD).1, hF, hvx, hxu, hux', hx'v, rfl⟩
  · rintro ⟨v, x, u, x', h0, hF, hvx, hxu, hux', hx'v, rfl⟩
    refine ⟨(v, u), Finset.mem_filter.mpr ⟨mem_diagPairs.mpr ⟨h0,
      ⟨(v, x), mem_stepsVia.mpr ⟨hvx, rfl, hxu⟩⟩, ⟨(u, x'), mem_stepsVia.mpr ⟨hux', rfl, hx'v⟩⟩⟩,
      hF⟩, ?_⟩
    rw [FVal.exp_mul, Finset.mem_image₂]
    exact ⟨_, mem_exp_twoPath.mpr ⟨x, hvx, hxu, rfl⟩, _,
      mem_exp_twoPath.mpr ⟨x', hux', hx'v, rfl⟩, rfl⟩

/-- The diagonal value stands for the four-cycles of `E` whose values at positions `0` and `2` the
filter keeps. -/
theorem exp_diagVal [Fintype V] (E : Finset (V × V)) (κ : V → ZMod 4) (F : V × V → Prop)
    [DecidablePred F] :
    (diagVal E κ F).exp = ((cycles κ E).filter (fun c => F (c 0, c 2))).image tupleSet := by
  ext X
  rw [mem_exp_diagVal, Finset.mem_image]
  constructor
  · rintro ⟨v, x, u, x', h0, hF, h1, h2, h3, h4, rfl⟩
    set c : ZMod 4 → V := ![v, x, u, x'] with hc
    refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0,
      fun i => ?_⟩, hF⟩, ?_⟩
    · fin_cases i
      · exact h1
      · exact h2
      · exact h3
      · exact h4
    · rw [tupleSet_four, Finset.insert_union, ← Finset.insert_eq]
      rfl
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨hcyc, hF⟩ := Finset.mem_filter.mp hc
    obtain ⟨-, h0, hcE⟩ := Finset.mem_filter.mp hcyc
    refine ⟨c 0, c 1, c 2, c 3, h0, hF, hcE 0, hcE 1, hcE 2, hcE 3, ?_⟩
    rw [tupleSet_four, Finset.insert_union, ← Finset.insert_eq]

/-- The diagonal value is valid for the positions of its tuples' first values: each product joins
tuples at positions `0` and `1` to tuples at `2` and `3`, and a four-cycle's values at `0` and `2`
name its diagonal pair. -/
theorem valid_diagVal (hE : ∀ b ∈ E, κ b.2 = κ b.1 + 1) :
    (diagVal E κ F).Valid (fun b : V × V => κ b.1) := by
  have pos : ∀ a b : V, (a, b) ∈ E → κ b = κ a + 1 := fun a b h => hE _ h
  unfold diagVal
  apply FVal.valid_sumOver
  · intro vu hvu
    have h0 := (mem_diagPairs.mp (Finset.mem_filter.mp hvu).1).1
    refine FVal.valid_mul.mpr ⟨valid_twoPath hE _ _, valid_twoPath hE _ _, ?_⟩
    intro a ha b hb
    obtain ⟨x, hvx, hxu, rfl⟩ := mem_exp_twoPath.mp ha
    obtain ⟨x', hux', hx'v, rfl⟩ := mem_exp_twoPath.mp hb
    have kx : κ x = 1 := by simp [pos _ _ hvx, h0]
    have ku : κ vu.2 = 2 := by
      rw [pos _ _ hxu, kx]
      decide
    have kx' : κ x' = 3 := by
      rw [pos _ _ hux', ku]
      decide
    simp only [Finset.image_insert, Finset.image_singleton]
    rw [h0, kx, ku, kx']
    decide
  · intro vu hvu vu' hvu' hne
    rw [Finset.disjoint_left]
    intro X hX hX'
    have h0 := (mem_diagPairs.mp (Finset.mem_filter.mp hvu).1).1
    have h0' := (mem_diagPairs.mp (Finset.mem_filter.mp hvu').1).1
    rw [FVal.exp_mul, Finset.mem_image₂] at hX hX'
    obtain ⟨S, hS, T, hT, rfl⟩ := hX
    obtain ⟨S', hS', T', hT', hST⟩ := hX'
    obtain ⟨x, hvx, hxu, rfl⟩ := mem_exp_twoPath.mp hS
    obtain ⟨x', hux', hx'v, rfl⟩ := mem_exp_twoPath.mp hT
    obtain ⟨y, hvy, hyu, rfl⟩ := mem_exp_twoPath.mp hS'
    obtain ⟨y', huy', hy'v, rfl⟩ := mem_exp_twoPath.mp hT'
    have kx : κ x = 1 := by simp [pos _ _ hvx, h0]
    have ku : κ vu.2 = 2 := by
      rw [pos _ _ hxu, kx]
      decide
    have k1 : κ y = 1 := by simp [pos _ _ hvy, h0']
    have k2 : κ vu'.2 = 2 := by
      rw [pos _ _ hyu, k1]
      decide
    have k3 : κ y' = 3 := by
      rw [pos _ _ huy', k2]
      decide
    have hm1 : (vu.1, x) ∈ ({(vu'.1, y), (y, vu'.2)} : Finset (V × V)) ∪
        {(vu'.2, y'), (y', vu'.1)} := by
      rw [hST]
      simp
    have hm2 : (vu.2, x') ∈ ({(vu'.1, y), (y, vu'.2)} : Finset (V × V)) ∪
        {(vu'.2, y'), (y', vu'.1)} := by
      rw [hST]
      simp
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      at hm1 hm2
    have e1 : vu.1 = vu'.1 := by
      rcases hm1 with (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)
      · exact h
      · exact absurd (h0.symm.trans ((congrArg κ h).trans k1)) (by decide)
      · exact absurd (h0.symm.trans ((congrArg κ h).trans k2)) (by decide)
      · exact absurd (h0.symm.trans ((congrArg κ h).trans k3)) (by decide)
    have e2 : vu.2 = vu'.2 := by
      rcases hm2 with (⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)
      · exact absurd (ku.symm.trans ((congrArg κ h).trans h0')) (by decide)
      · exact absurd (ku.symm.trans ((congrArg κ h).trans k1)) (by decide)
      · exact h
      · exact absurd (ku.symm.trans ((congrArg κ h).trans k3)) (by decide)
    exact hne (Prod.ext e1 e2)

/-- The diagonal pairs number at most the two-step paths from position `0`: each has one. -/
lemma card_diagPairs_le : (diagPairs E κ).card ≤ (pathsFrom E κ 0).card := by
  classical
  calc (diagPairs E κ).card = ∑ _vu ∈ diagPairs E κ, 1 := Finset.card_eq_sum_ones _
    _ ≤ ∑ vu ∈ diagPairs E κ, (stepsVia E vu.1 vu.2).card :=
        Finset.sum_le_sum (fun vu hvu => Finset.card_pos.mpr (mem_diagPairs.mp hvu).2.1)
    _ ≤ (pathsFrom E κ 0).card :=
        sum_card_stepsVia_le _ (fun vu hvu => (mem_diagPairs.mp hvu).1)

/-- The diagonal value's distinct subterms number at most `|E| + 1`, plus four per kept diagonal
pair, plus two per two-step path from positions `0` and `2`. -/
theorem size_diagVal_le (hE : ∀ b ∈ E, κ b.2 = κ b.1 + 1) :
    (diagVal E κ F).size ≤ E.card + 1 + 4 * ((diagPairs E κ).filter F).card +
      2 * ((pathsFrom E κ 0).card + (pathsFrom E κ 2).card) := by
  classical
  set D := (diagPairs E κ).filter F with hD
  have hDmem : ∀ vu ∈ D, vu ∈ diagPairs E κ := fun vu hvu => (Finset.mem_filter.mp hvu).1
  set f : V × V → FVal (V × V) :=
    fun vu => FVal.mul (twoPath E vu.1 vu.2) (twoPath E vu.2 vu.1) with hf
  have hsub : (diagVal E κ F).nodes ⊆ FVal.spineOver D f ∪ D.image f ∪ E.image FVal.leaf ∪
      D.biUnion (core E) ∪ (D.image Prod.swap).biUnion (core E) := by
    intro x hx
    unfold diagVal at hx
    rcases Finset.mem_union.mp (FVal.nodes_sumOver_subset _ _ hx) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ h)))
    · obtain ⟨vu, hvu, hxvu⟩ := Finset.mem_biUnion.mp h
      change x ∈ insert (f vu) ((twoPath E vu.1 vu.2).nodes ∪ (twoPath E vu.2 vu.1).nodes)
        at hxvu
      rcases Finset.mem_insert.mp hxvu with rfl | hxvu
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hvu))))
      · rcases Finset.mem_union.mp hxvu with h' | h'
        · rcases Finset.mem_union.mp (nodes_twoPath_subset vu.1 vu.2 h') with h'' | h''
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨vu, hvu, h''⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h''))
        · rcases Finset.mem_union.mp (nodes_twoPath_subset vu.2 vu.1 h') with h'' | h''
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨vu.swap, Finset.mem_image_of_mem _ hvu, h''⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h''))
  have hswap : ∀ uv ∈ D.image Prod.swap, κ uv.1 = 2 := by
    intro uv huv
    obtain ⟨vu, hvu, rfl⟩ := Finset.mem_image.mp huv
    obtain ⟨h0, ⟨q, hq⟩, -⟩ := mem_diagPairs.mp (hDmem vu hvu)
    obtain ⟨hqE, hq1, hqu⟩ := mem_stepsVia.mp hq
    have h1 : κ vu.2 = κ q.2 + 1 := hE _ hqu
    have h2 : κ q.2 = κ q.1 + 1 := hE _ hqE
    change κ vu.2 = 2
    rw [h1, h2, hq1, h0]
    decide
  have hcore0 : (D.biUnion (core E)).card ≤ 2 * (pathsFrom E κ 0).card + D.card := by
    have hsteps := sum_card_stepsVia_le (E := E) D
      (fun vu hvu => (mem_diagPairs.mp (hDmem vu hvu)).1)
    calc (D.biUnion (core E)).card ≤ ∑ vu ∈ D, (core E vu).card := Finset.card_biUnion_le
      _ ≤ ∑ vu ∈ D, (2 * (stepsVia E vu.1 vu.2).card + 1) :=
          Finset.sum_le_sum (fun vu _ => card_core_le vu)
      _ = 2 * ∑ vu ∈ D, (stepsVia E vu.1 vu.2).card + D.card := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ 2 * (pathsFrom E κ 0).card + D.card := by omega
  have hcore2 : ((D.image Prod.swap).biUnion (core E)).card ≤
      2 * (pathsFrom E κ 2).card + D.card := by
    have hsteps := sum_card_stepsVia_le (E := E) (D.image Prod.swap) hswap
    have himg : (D.image Prod.swap).card ≤ D.card := Finset.card_image_le
    calc ((D.image Prod.swap).biUnion (core E)).card
        ≤ ∑ uv ∈ D.image Prod.swap, (core E uv).card := Finset.card_biUnion_le
      _ ≤ ∑ uv ∈ D.image Prod.swap, (2 * (stepsVia E uv.1 uv.2).card + 1) :=
          Finset.sum_le_sum (fun uv _ => card_core_le uv)
      _ = 2 * ∑ uv ∈ D.image Prod.swap, (stepsVia E uv.1 uv.2).card +
            (D.image Prod.swap).card := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ 2 * (pathsFrom E κ 2).card + D.card := by omega
  have hspine := FVal.card_spineOver_le D f
  have himg : (D.image f).card ≤ D.card := Finset.card_image_le
  have hleaf : (E.image FVal.leaf).card ≤ E.card := Finset.card_image_le
  have hcard := Finset.card_le_card hsub
  have hu1 := Finset.card_union_le (FVal.spineOver D f ∪ D.image f ∪ E.image FVal.leaf ∪
    D.biUnion (core E)) ((D.image Prod.swap).biUnion (core E))
  have hu2 := Finset.card_union_le (FVal.spineOver D f ∪ D.image f ∪ E.image FVal.leaf)
    (D.biUnion (core E))
  have hu3 := Finset.card_union_le (FVal.spineOver D f ∪ D.image f) (E.image FVal.leaf)
  have hu4 := Finset.card_union_le (FVal.spineOver D f) (D.image f)
  change (diagVal E κ F).nodes.card ≤ _
  omega

end Diag

section Top

variable {V : Type*} [LinearOrder V]
variable {E : Finset (V × V)} {κ : V → ZMod 4} {deg : V → ℕ}

/-- A cycle cut four times has its top at cut `0` among all four cuts: its values at cuts `1`, `2`
and `3` rank below its value at cut `0`. -/
def topQ4 (deg : V → ℕ) (c : ZMod 4 → V) : Prop :=
  Below deg (c 1) (c 0) ∧ Below deg (c 2) (c 0) ∧ Below deg (c 3) (c 0)

instance (deg : V → ℕ) : DecidablePred (topQ4 deg) := fun c => by
  unfold topQ4
  infer_instance

/-- Keeping the center pairs below the top and the diagonal pairs that `F` keeps, the diagonal
value stands for the four-cycles whose values at positions `1` and `3` rank below their value at
`0` and whose values at `0` and `2` the filter keeps. -/
theorem exp_diagTopF [Fintype V] (F : V × V → Prop) [DecidablePred F]
    (hE : ∀ b ∈ E, κ b.2 = κ b.1 + 1) :
    (diagVal (topE E κ deg) κ F).exp =
      ((cycles κ E).filter (fun c => topQ deg c ∧ F (c 0, c 2))).image tupleSet := by
  rw [exp_diagVal, cycles_topE hE, Finset.filter_filter]

theorem valid_diagTopF (F : V × V → Prop) [DecidablePred F] (hE : ∀ b ∈ E, κ b.2 = κ b.1 + 1) :
    (diagVal (topE E κ deg) κ F).Valid (fun b : V × V => κ b.1) :=
  valid_diagVal (fun b hb => hE b (topE_subset hb))

/-- Keeping the center pairs below the top and the diagonal pairs whose second value ranks below
their first, the diagonal value stands for the four-cycles with their top at `0` among all four
positions. -/
theorem exp_diagTop [Fintype V] (hE : ∀ b ∈ E, κ b.2 = κ b.1 + 1) :
    (diagVal (topE E κ deg) κ (fun vu => Below deg vu.2 vu.1)).exp =
      ((cycles κ E).filter (topQ4 deg)).image tupleSet := by
  rw [exp_diagTopF _ hE]
  congr 1
  apply Finset.filter_congr
  intro c _
  dsimp only [topQ, topQ4]
  tauto

theorem valid_diagTop (hE : ∀ b ∈ E, κ b.2 = κ b.1 + 1) :
    (diagVal (topE E κ deg) κ (fun vu => Below deg vu.2 vu.1)).Valid (fun b : V × V => κ b.1) :=
  valid_diagTopF _ hE

/-- The cycles of `A` whose values at cuts `1` and `3` of a four-cut plan rank below their value at
cut `0`, and whose values at cuts `0` and `2` the filter keeps, have a value of size at most twice
the diagonal value's bound plus `2 k + 2` per arc set over the windows. -/
theorem exists_diagTopF_cut_value [Fintype V] {k : ℕ} [NeZero k] {dom : V → ZMod k}
    (P : CutPlan k 4) {A : Finset (V × V)} (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1)
    (deg : V → ℕ) (F : V × V → Prop) [DecidablePred F] :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom A).filter (fun x => topQ deg (fun s => x (P.c s)) ∧
        F (x (P.c 0), x (P.c 2)))).image tupleSet ∧
      t.size ≤ 2 * ((topE (centerE dom P A) (cdom dom P) deg).card + 1 +
        4 * ((diagPairs (topE (centerE dom P A) (cdom dom P) deg) (cdom dom P)).filter F).card +
        2 * ((pathsFrom (topE (centerE dom P A) (cdom dom P) deg) (cdom dom P) 0).card +
          (pathsFrom (topE (centerE dom P A) (cdom dom P) deg) (cdom dom P) 2).card)) +
        (2 * k + 2) * ∑ s, (arcsOver dom P A s).card := by
  have hE : ∀ b ∈ centerE dom P A, cdom dom P b.2 = cdom dom P b.1 + 1 :=
    fun b hb => cdom_centerE hA hb
  obtain ⟨t, hv, hex, hsz⟩ := exists_cut_value_filter P hA (valid_diagTopF F hE)
    (fun c => topQ deg c ∧ F (c 0, c 2)) (exp_diagTopF F hE)
  exact ⟨t, hv, hex, hsz.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (size_diagVal_le (fun b hb => hE b (topE_subset hb)))) _)⟩

/-- The diagonal value's two-step paths from position `0` number at most
`T^(len 1 - 1) (16 w)^(len 0)` times four per tuple of the graph: grouped by their first pair
`(v, x)`, kept only when `x` ranks below `v`, each group is at most `T^(len 1 - 1)` times `x`'s
degree, the smaller of the pair's, and Lemma A over the first window bounds the smaller degrees. -/
theorem card_pathsFrom_zero_le [Fintype V] {k w : ℕ} [NeZero k] {G : ChainGraph V (ZMod k) w}
    {dom : V → ZMod k} (P : CutPlan k 4) {A : Finset (V × V)}
    (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) (hAE : A ⊆ G.E) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    {T : ℕ} (hlen1 : P.len 1 ≤ k)
    (hT : ∀ j : ℕ, 1 ≤ j → j < P.len 1 → ∀ v,
      (A.filter (fun e => dom e.1 = P.c 1 + (j : ZMod k) ∧ e.1 = v)).card ≤ T)
    {s : ℕ} (hs : s < P.len 0)
    (hin : ∀ e ∈ A, ∀ r : ℕ, r < s → dom e.1 = P.c 0 + (r : ZMod k) →
      ¬ (G.FatIn e ∧ ¬ G.FatOut e))
    (hout : ∀ e ∈ A, ∀ r : ℕ, s < r → r < P.len 0 → dom e.1 = P.c 0 + (r : ZMod k) →
      ¬ (G.FatOut e ∧ ¬ G.FatIn e)) :
    (pathsFrom (topE (centerE dom P A) (cdom dom P) G.deg) (cdom dom P) 0).card ≤
      T ^ (P.len 1 - 1) * ((16 * w) ^ P.len 0 * (4 * G.E.card)) := by
  classical
  set E := centerE dom P A with hEdef
  set C := (topE E (cdom dom P) G.deg).filter (fun p => cdom dom P p.1 = 0) with hCdef
  set X : V × V → Finset (V × V) :=
    fun p => E.filter (fun r => cdom dom P r.1 = 1 ∧ r.1 = p.2) with hXdef
  have hgroup : (pathsFrom (topE E (cdom dom P) G.deg) (cdom dom P) 0).card ≤
      ∑ p ∈ C, (X p).card := by
    rw [← Finset.card_sigma]
    apply Finset.card_le_card_of_injOn (fun qr => (⟨qr.1, qr.2⟩ : Σ _ : V × V, V × V))
    · intro qr hqr
      obtain ⟨hmem, h12, h0⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hqr)
      obtain ⟨hq, hr⟩ := Finset.mem_product.mp hmem
      refine Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hq, h0⟩,
        Finset.mem_filter.mpr ⟨topE_subset hr, ?_, h12.symm⟩⟩)
      rw [← h12, cdom_centerE hA (topE_subset hq), h0]
      rfl
    · intro qr _ qr' _ h
      have h1 : qr.1 = qr'.1 := congrArg Sigma.fst h
      have h2 : qr.2 = qr'.2 := eq_of_heq (Sigma.mk.inj h).2
      exact Prod.ext h1 h2
  have hC : ∀ b ∈ C, (arcSets dom P A 0 b.1 b.2).Nonempty := by
    intro b hb
    obtain ⟨hbT, hb0⟩ := Finset.mem_filter.mp hb
    obtain ⟨t', Y, hY⟩ := mem_centerE.mp (topE_subset hbT)
    have ht : cdom dom P b.1 = t' := cdom_eq (dom_of_isArcFrom hA (mem_arcSets.mp hY)).1.symm
    exact ⟨Y, (ht.symm.trans hb0) ▸ hY⟩
  have hterm : ∀ p ∈ C, (X p).card ≤ T ^ (P.len 1 - 1) * min (G.deg p.1) (G.deg p.2) := by
    intro p hp
    obtain ⟨hpT, hp0⟩ := Finset.mem_filter.mp hp
    have hbelow := (Finset.mem_filter.mp hpT).2.1 hp0
    have hdeg : G.deg p.2 ≤ G.deg p.1 := by
      rcases hbelow with h | ⟨h, _⟩
      · exact h.le
      · exact h.le
    have hcnt := card_outOf_centerE_le P hA 1 p.2 hlen1 hT
    have hout1 : (A.filter (fun e => dom e.1 = P.c 1 ∧ e.1 = p.2)).card ≤ G.deg p.2 := by
      calc (A.filter (fun e => dom e.1 = P.c 1 ∧ e.1 = p.2)).card
          ≤ (G.E.filter (fun e => e.1 = p.2)).card :=
            Finset.card_le_card (fun e he => Finset.mem_filter.mpr
              ⟨hAE (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2.2⟩)
        _ ≤ G.deg p.2 := Nat.le_add_right _ _
    calc (X p).card ≤ T ^ (P.len 1 - 1) *
          (A.filter (fun e => dom e.1 = P.c 1 ∧ e.1 = p.2)).card := hcnt
      _ ≤ T ^ (P.len 1 - 1) * min (G.deg p.1) (G.deg p.2) :=
          Nat.mul_le_mul_left _ (le_min (hout1.trans hdeg) hout1)
  have hmin := sum_min_le_of_peak hrel hAE hs hin hout C hC G.deg G.deg
  have himg1 : ∑ x ∈ C.image Prod.fst, G.deg x ≤ 2 * G.E.card := by
    rw [← G.sum_deg]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have himg2 : ∑ y ∈ C.image Prod.snd, G.deg y ≤ 2 * G.E.card := by
    rw [← G.sum_deg]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  calc (pathsFrom (topE E (cdom dom P) G.deg) (cdom dom P) 0).card
      ≤ ∑ p ∈ C, (X p).card := hgroup
    _ ≤ ∑ p ∈ C, T ^ (P.len 1 - 1) * min (G.deg p.1) (G.deg p.2) := Finset.sum_le_sum hterm
    _ = T ^ (P.len 1 - 1) * ∑ p ∈ C, min (G.deg p.1) (G.deg p.2) := by rw [Finset.mul_sum]
    _ ≤ T ^ (P.len 1 - 1) * ((16 * w) ^ P.len 0 * (4 * G.E.card)) :=
        Nat.mul_le_mul_left _ (hmin.trans (Nat.mul_le_mul_left _ (by omega)))

/-- The cycles of `A` whose values at cuts `1` and `3` of a four-cut plan rank below their value at
cut `0`, and whose values at cuts `0` and `2` the filter keeps, have a value of size at most
`2 (U + 1 + 6 T1^(len 1 - 1) (16 w)^(len 0) 4 |E| + 2 T2^(len 2 - 1) (16 w)^(len 3) 4 |E|)` plus
`(2 k + 2) U`, `U` bounding the arc sets over the windows, `T1` the tuples out of each value at the
second window's positions after its first, and `T2` the tuples into each value at the third
window's positions before its last, when Lemma A splits the first and the last window. -/
theorem exists_diagTopF_value [Fintype V] {k w : ℕ} [NeZero k] {G : ChainGraph V (ZMod k) w}
    {dom : V → ZMod k} (P : CutPlan k 4) (F : V × V → Prop) [DecidablePred F]
    {A : Finset (V × V)}
    (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) (hAE : A ⊆ G.E) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    {U : ℕ} (hU : ∑ s, (arcsOver dom P A s).card ≤ U)
    {s0 : ℕ} (hs0 : s0 < P.len 0)
    (hin0 : ∀ e ∈ A, ∀ r : ℕ, r < s0 → dom e.1 = P.c 0 + (r : ZMod k) →
      ¬ (G.FatIn e ∧ ¬ G.FatOut e))
    (hout0 : ∀ e ∈ A, ∀ r : ℕ, s0 < r → r < P.len 0 → dom e.1 = P.c 0 + (r : ZMod k) →
      ¬ (G.FatOut e ∧ ¬ G.FatIn e))
    {T1 : ℕ} (hlen1 : P.len 1 ≤ k)
    (hT1 : ∀ j : ℕ, 1 ≤ j → j < P.len 1 → ∀ v,
      (A.filter (fun e => dom e.1 = P.c 1 + (j : ZMod k) ∧ e.1 = v)).card ≤ T1)
    {T2 : ℕ} (hlen2 : P.len 2 ≤ k)
    (hT2 : ∀ j : ℕ, j + 1 < P.len 2 → ∀ v,
      (A.filter (fun e => dom e.1 = P.c 2 + (j : ZMod k) ∧ e.2 = v)).card ≤ T2)
    {s3 : ℕ} (hs3 : s3 < P.len 3)
    (hin3 : ∀ e ∈ A, ∀ r : ℕ, r < s3 → dom e.1 = P.c 3 + (r : ZMod k) →
      ¬ (G.FatIn e ∧ ¬ G.FatOut e))
    (hout3 : ∀ e ∈ A, ∀ r : ℕ, s3 < r → r < P.len 3 → dom e.1 = P.c 3 + (r : ZMod k) →
      ¬ (G.FatOut e ∧ ¬ G.FatIn e)) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom A).filter (fun x => topQ G.deg (fun s => x (P.c s)) ∧
        F (x (P.c 0), x (P.c 2)))).image tupleSet ∧
      t.size ≤ 2 * (U + 1 + 6 * (T1 ^ (P.len 1 - 1) * ((16 * w) ^ P.len 0 * (4 * G.E.card))) +
        2 * (T2 ^ (P.len 2 - 1) * ((16 * w) ^ P.len 3 * (4 * G.E.card)))) +
        (2 * k + 2) * U := by
  obtain ⟨t, hv, hex, hsz⟩ := exists_diagTopF_cut_value P hA G.deg F
  refine ⟨t, hv, hex, hsz.trans ?_⟩
  have hcE : (centerE dom P A).card ≤ U := (card_centerE_le P hA).trans hU
  have htopE : (topE (centerE dom P A) (cdom dom P) G.deg).card ≤ U :=
    (Finset.card_le_card topE_subset).trans hcE
  have hD := (Finset.card_filter_le
    (diagPairs (topE (centerE dom P A) (cdom dom P) G.deg) (cdom dom P)) F).trans
    (card_diagPairs_le (E := topE (centerE dom P A) (cdom dom P) G.deg) (κ := cdom dom P))
  have hp0 := card_pathsFrom_zero_le P hA hAE hrel hlen1 hT1 hs0 hin0 hout0
  have hp2 := card_pathsFrom_two_le P hA hAE hrel hlen2 hT2 hs3 hin3 hout3
  have hsum := Nat.add_le_add_right (Nat.mul_le_mul_left 2 (show
    (topE (centerE dom P A) (cdom dom P) G.deg).card + 1 +
      4 * ((diagPairs (topE (centerE dom P A) (cdom dom P) G.deg) (cdom dom P)).filter F).card +
      2 * ((pathsFrom (topE (centerE dom P A) (cdom dom P) G.deg) (cdom dom P) 0).card +
        (pathsFrom (topE (centerE dom P A) (cdom dom P) G.deg) (cdom dom P) 2).card) ≤
      U + 1 + 6 * (T1 ^ (P.len 1 - 1) * ((16 * w) ^ P.len 0 * (4 * G.E.card))) +
        2 * (T2 ^ (P.len 2 - 1) * ((16 * w) ^ P.len 3 * (4 * G.E.card))) by omega))
    ((2 * k + 2) * ∑ s, (arcsOver dom P A s).card)
  exact hsum.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hU) _)

/-- The cycles of `A` with their top at cut `0` among the four cuts of a plan have a value of size
at most `2 (U + 1 + 6 T1^(len 1 - 1) (16 w)^(len 0) 4 |E| + 2 T2^(len 2 - 1) (16 w)^(len 3) 4 |E|)`
plus `(2 k + 2) U`, under the conditions of `exists_diagTopF_value`. -/
theorem exists_diagTop_value [Fintype V] {k w : ℕ} [NeZero k] {G : ChainGraph V (ZMod k) w}
    {dom : V → ZMod k} (P : CutPlan k 4) {A : Finset (V × V)}
    (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) (hAE : A ⊆ G.E) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    {U : ℕ} (hU : ∑ s, (arcsOver dom P A s).card ≤ U)
    {s0 : ℕ} (hs0 : s0 < P.len 0)
    (hin0 : ∀ e ∈ A, ∀ r : ℕ, r < s0 → dom e.1 = P.c 0 + (r : ZMod k) →
      ¬ (G.FatIn e ∧ ¬ G.FatOut e))
    (hout0 : ∀ e ∈ A, ∀ r : ℕ, s0 < r → r < P.len 0 → dom e.1 = P.c 0 + (r : ZMod k) →
      ¬ (G.FatOut e ∧ ¬ G.FatIn e))
    {T1 : ℕ} (hlen1 : P.len 1 ≤ k)
    (hT1 : ∀ j : ℕ, 1 ≤ j → j < P.len 1 → ∀ v,
      (A.filter (fun e => dom e.1 = P.c 1 + (j : ZMod k) ∧ e.1 = v)).card ≤ T1)
    {T2 : ℕ} (hlen2 : P.len 2 ≤ k)
    (hT2 : ∀ j : ℕ, j + 1 < P.len 2 → ∀ v,
      (A.filter (fun e => dom e.1 = P.c 2 + (j : ZMod k) ∧ e.2 = v)).card ≤ T2)
    {s3 : ℕ} (hs3 : s3 < P.len 3)
    (hin3 : ∀ e ∈ A, ∀ r : ℕ, r < s3 → dom e.1 = P.c 3 + (r : ZMod k) →
      ¬ (G.FatIn e ∧ ¬ G.FatOut e))
    (hout3 : ∀ e ∈ A, ∀ r : ℕ, s3 < r → r < P.len 3 → dom e.1 = P.c 3 + (r : ZMod k) →
      ¬ (G.FatOut e ∧ ¬ G.FatIn e)) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom A).filter (fun x => topQ4 G.deg (fun s => x (P.c s)))).image tupleSet ∧
      t.size ≤ 2 * (U + 1 + 6 * (T1 ^ (P.len 1 - 1) * ((16 * w) ^ P.len 0 * (4 * G.E.card))) +
        2 * (T2 ^ (P.len 2 - 1) * ((16 * w) ^ P.len 3 * (4 * G.E.card)))) +
        (2 * k + 2) * U := by
  obtain ⟨t, hv, hex, hsz⟩ := exists_diagTopF_value P (fun vu => Below G.deg vu.2 vu.1) hA hAE
    hrel hU hs0 hin0 hout0 hlen1 hT1 hlen2 hT2 hs3 hin3 hout3
  refine ⟨t, hv, ?_, hsz⟩
  rw [hex]
  congr 1
  apply Finset.filter_congr
  intro x _
  dsimp only [topQ, topQ4]
  tauto

end Top

end CutValue

end BaseMonoidLattice
