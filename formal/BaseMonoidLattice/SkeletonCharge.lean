/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.LemmaP
public import BaseMonoidLattice.O4Reach
public import BaseMonoidLattice.PeelValue
public import BaseMonoidLattice.PeakChains
public import BaseMonoidLattice.TwoValleyPeel
public import BaseMonoidLattice.TopPeel

/-!
# Charges through composite chains

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`. Over a relation covered by `K` chains, the pairs whose second value weighs at
most their first, each paying at most its second value's weight, pay at most `K` times the sums of
the weights over the relation's first and second values (`sum_le_of_below`), by Lemma A weighted
(`sum_min_le`). Composing two relations covered by `K` and `L` chains, the composites of a chain
from each cover the composite (`compose_subset_biUnion`), and they are chains when every middle
value has one tuple in the second chain (`compose_chains_isChain`, Lemma P) or in the first
(`compose_chains_isChain_mirror`), so the composite is covered by `K * L` chains.

A two-step center path from position `j` is a pair from `j` followed by a pair out of its second
value (`card_pathsFrom_le_sum`). When every pair from `j` has its second value weighing at most its
first and every value's pairs out number at most its weight, the paths are charged at the lighter
end over the chains covering the pairs from `j` (`card_pathsFrom_le_of_below`): the skeleton charge
of a diagonal half, with each value weighted by its degree in the center relation. Mirrored, a
path from `j` is a pair from `j + 1` preceded by a pair into its first value
(`card_pathsFrom_le_sum_prev`), charged at the lighter first end (`sum_le_of_above`,
`card_pathsFrom_le_of_above`): the half whose top sits at its far cut. A center pair over a window
of two positions is two tuples chained through one value, the first at the window's cut
(`mem_of_centerE_len_two`), so the center pairs of such a window lie in the composite of its two
positions' tuples, whose chain cover the composite lemmas give: when the first position's tuples
are thin at their second value, the window's center pairs are covered by `w * w` chains
(`exists_centerE_cover_of_thin`); when the second position's tuples are not fat at their first
value alone, by `w * (w * 16)` chains, the second position split by chain and run label
(`exists_centerE_cover_of_notOut`). Conversely, two tuples chained through one value from the cut
of a window of two positions are an arc set over it, so their ends are a center pair
(`mem_centerE_of_len_two`); in a plan of windows all `L` long the cut of window `n` lies `L n`
past the first (`CutPlan.c_natCast`). Weighting each value by its pairs out and in of a relation
`S`, the weights over distinct values sum to at most twice the pairs of `S`
(`sum_card_outOf_add_inTo_le`), so when `S` holds the center pairs, the two-step paths from
position `0` of the pairs kept below the top, and those from position `2` of the pairs kept at
position `3`, number at most `K` times four times the pairs of `S` (`card_pathsFrom_topE_zero_le`,
`card_pathsFrom_topE_two_le`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

variable {α β γ : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder γ]

/-- Lemma A charged at the lighter end: over a relation covered by `K` chains, the pairs whose
second value weighs at most their first, each paying at most its second value's weight, pay at
most `K` times the sums of the weights over the relation's first and second values. -/
theorem sum_le_of_below {K : ℕ} (R : Finset (α × β)) (chains : Fin K → Finset (α × β))
    (hcover : R ⊆ Finset.univ.biUnion chains) (hchains : ∀ i, IsChain' (chains i))
    (ta : α → ℕ) (tb : β → ℕ) (cost : β → ℕ) (hcost : ∀ y, cost y ≤ tb y) :
    ∑ t ∈ R.filter (fun t => tb t.2 ≤ ta t.1), cost t.2 ≤
      K * (∑ x ∈ R.image Prod.fst, ta x + ∑ y ∈ R.image Prod.snd, tb y) := by
  calc ∑ t ∈ R.filter (fun t => tb t.2 ≤ ta t.1), cost t.2
      ≤ ∑ t ∈ R.filter (fun t => tb t.2 ≤ ta t.1), min (ta t.1) (tb t.2) := by
        refine Finset.sum_le_sum fun t ht => ?_
        rw [min_eq_right (Finset.mem_filter.mp ht).2]
        exact hcost t.2
    _ ≤ ∑ t ∈ R, min (ta t.1) (tb t.2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Nat.zero_le _)
    _ ≤ K * (∑ x ∈ R.image Prod.fst, ta x + ∑ y ∈ R.image Prod.snd, tb y) :=
        sum_min_le R chains hcover hchains ta tb

/-- Lemma A charged at the lighter first end: over a relation covered by `K` chains, the pairs
whose first value weighs at most their second, each paying at most its first value's weight, pay at
most `K` times the sums of the weights over the relation's first and second values. -/
theorem sum_le_of_above {K : ℕ} (R : Finset (α × β)) (chains : Fin K → Finset (α × β))
    (hcover : R ⊆ Finset.univ.biUnion chains) (hchains : ∀ i, IsChain' (chains i))
    (ta : α → ℕ) (tb : β → ℕ) (cost : α → ℕ) (hcost : ∀ x, cost x ≤ ta x) :
    ∑ t ∈ R.filter (fun t => ta t.1 ≤ tb t.2), cost t.1 ≤
      K * (∑ x ∈ R.image Prod.fst, ta x + ∑ y ∈ R.image Prod.snd, tb y) := by
  calc ∑ t ∈ R.filter (fun t => ta t.1 ≤ tb t.2), cost t.1
      ≤ ∑ t ∈ R.filter (fun t => ta t.1 ≤ tb t.2), min (ta t.1) (tb t.2) := by
        refine Finset.sum_le_sum fun t ht => ?_
        rw [min_eq_left (Finset.mem_filter.mp ht).2]
        exact hcost t.1
    _ ≤ ∑ t ∈ R, min (ta t.1) (tb t.2) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Nat.zero_le _)
    _ ≤ K * (∑ x ∈ R.image Prod.fst, ta x + ∑ y ∈ R.image Prod.snd, tb y) :=
        sum_min_le R chains hcover hchains ta tb

/-- The composites of a chain from each of two covers, indexed by `Fin (K * L)`, cover the
composite of the covered relations. -/
lemma compose_subset_biUnion {K L : ℕ} (R : Finset (α × β)) (S : Finset (β × γ))
    (c : Fin K → Finset (α × β)) (e : Fin L → Finset (β × γ))
    (hR : R ⊆ Finset.univ.biUnion c) (hS : S ⊆ Finset.univ.biUnion e) :
    compose R S ⊆ Finset.univ.biUnion (fun k : Fin (K * L) =>
      compose (c (finProdFinEquiv.symm k).1) (e (finProdFinEquiv.symm k).2)) := by
  intro t ht
  obtain ⟨y, h1, h2⟩ := mem_compose.mp ht
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp (hR h1)
  obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp (hS h2)
  refine Finset.mem_biUnion.mpr ⟨finProdFinEquiv (i, j), Finset.mem_univ _, ?_⟩
  rw [Equiv.symm_apply_apply]
  exact mem_compose.mpr ⟨y, hi, hj⟩

/-- The composites of a chain from each cover are chains when every value has at most one tuple
in each chain of the second cover (Lemma P). -/
lemma compose_chains_isChain {K L : ℕ} (c : Fin K → Finset (α × β))
    (e : Fin L → Finset (β × γ)) (hc : ∀ i, IsChain' (c i)) (he : ∀ j, IsChain' (e j))
    (hthin : ∀ j y z z', (y, z) ∈ e j → (y, z') ∈ e j → z = z') (k : Fin (K * L)) :
    IsChain' (compose (c (finProdFinEquiv.symm k).1) (e (finProdFinEquiv.symm k).2)) :=
  lemmaP _ _ (hc _) (he _) (hthin _)

/-- Composing with `e`, every value having at most `T` tuples of `c` into it, gives at most `T`
pairs per tuple of `e`. -/
lemma card_compose_le_in {T : ℕ} (c : Finset (α × β)) (e : Finset (β × γ))
    (hT : ∀ y, (c.filter (fun a => a.2 = y)).card ≤ T) : (compose c e).card ≤ T * e.card := by
  classical
  unfold compose
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : (α × β) × (β × γ) => p.2) (t := e)
    (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)]
  calc ∑ b ∈ e, (((c ×ˢ e).filter (fun p => p.1.2 = p.2.1)).filter (fun p => p.2 = b)).card
      ≤ ∑ b ∈ e, (c.filter (fun a => a.2 = b.1)).card := by
        refine Finset.sum_le_sum fun b _ => ?_
        refine Finset.card_le_card_of_injOn (fun p => p.1) ?_ ?_
        · intro p hp
          obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
          obtain ⟨hprod, hy⟩ := Finset.mem_filter.mp hp1
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hprod).1, ?_⟩)
          rw [hy, hp2]
        · intro p hp p' hp' h
          obtain ⟨-, hp2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
          obtain ⟨-, hp'2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp')
          exact Prod.ext h (hp2.trans hp'2.symm)
    _ ≤ ∑ _b ∈ e, T := Finset.sum_le_sum fun b _ => hT b.1
    _ = T * e.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Composing `c` with `e`, every value having at most `T` tuples of `e` out of it, gives at most
`T` pairs per tuple of `c`. -/
lemma card_compose_le_out {T : ℕ} (c : Finset (α × β)) (e : Finset (β × γ))
    (hT : ∀ y, (e.filter (fun b => b.1 = y)).card ≤ T) : (compose c e).card ≤ T * c.card := by
  classical
  unfold compose
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : (α × β) × (β × γ) => p.1) (t := c)
    (fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)]
  calc ∑ a ∈ c, (((c ×ˢ e).filter (fun p => p.1.2 = p.2.1)).filter (fun p => p.1 = a)).card
      ≤ ∑ a ∈ c, (e.filter (fun b => b.1 = a.2)).card := by
        refine Finset.sum_le_sum fun a _ => ?_
        refine Finset.card_le_card_of_injOn (fun p => p.2) ?_ ?_
        · intro p hp
          obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
          obtain ⟨hprod, hy⟩ := Finset.mem_filter.mp hp1
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hprod).2, ?_⟩)
          rw [← hy, hp2]
        · intro p hp p' hp' h
          obtain ⟨-, hp2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
          obtain ⟨-, hp'2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp')
          exact Prod.ext (hp2.trans hp'2.symm) h
    _ ≤ ∑ _a ∈ c, T := Finset.sum_le_sum fun a _ => hT a.2
    _ = T * c.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- The composites of a chain from each cover are chains when every value has at most one tuple
in each chain of the first cover as its second value (Lemma P mirrored). -/
lemma compose_chains_isChain_mirror {K L : ℕ} (c : Fin K → Finset (α × β))
    (e : Fin L → Finset (β × γ)) (hc : ∀ i, IsChain' (c i)) (he : ∀ j, IsChain' (e j))
    (hthin : ∀ i x x' y, (x, y) ∈ c i → (x', y) ∈ c i → x = x') (k : Fin (K * L)) :
    IsChain' (compose (c (finProdFinEquiv.symm k).1) (e (finProdFinEquiv.symm k).2)) :=
  lemmaP_mirror _ _ (hc _) (he _) (hthin _)

namespace CutValue

variable {V : Type*} [LinearOrder V]

/-- Each two-step path from position `j` is a pair from `j` followed by a pair out of its second
value, so the paths number at most those continuations summed over the pairs from `j`. -/
lemma card_pathsFrom_le_sum (E : Finset (V × V)) (κ : V → ZMod 4) (j : ZMod 4) :
    (pathsFrom E κ j).card ≤ ∑ p ∈ E.filter (fun p => κ p.1 = j), (outOf E p.2).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := E.filter (fun p => κ p.1 = j))
    (fun qr hqr => by
      obtain ⟨hmem, -, hj⟩ := Finset.mem_filter.mp hqr
      exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hmem).1, hj⟩)]
  refine Finset.sum_le_sum fun p _ => ?_
  refine Finset.card_le_card_of_injOn (fun qr => qr.2) ?_ ?_
  · intro qr hqr
    obtain ⟨hpath, hfst⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hqr)
    obtain ⟨hmem, h12, -⟩ := Finset.mem_filter.mp hpath
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hmem).2, ?_⟩)
    rw [← h12, hfst]
  · intro a ha b hb hab
    obtain ⟨-, ha1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
    obtain ⟨-, hb1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
    exact Prod.ext (ha1.trans hb1.symm) hab

/-- The two-step paths from position `j` charged at the lighter end: when every pair from `j` has
its second value weighing at most its first, and every value's pairs out number at most its
weight, the paths number at most `K` times the weights summed over the first and second values
of the pairs from `j`, the pairs from `j` covered by `K` chains. -/
theorem card_pathsFrom_le_of_below {K : ℕ} (E : Finset (V × V)) (κ : V → ZMod 4) (j : ZMod 4)
    (chains : Fin K → Finset (V × V))
    (hcover : E.filter (fun p => κ p.1 = j) ⊆ Finset.univ.biUnion chains)
    (hchains : ∀ i, IsChain' (chains i)) (t : V → ℕ)
    (hbelow : ∀ p ∈ E, κ p.1 = j → t p.2 ≤ t p.1) (hdeg : ∀ v, (outOf E v).card ≤ t v) :
    (pathsFrom E κ j).card ≤
      K * (∑ x ∈ (E.filter (fun p => κ p.1 = j)).image Prod.fst, t x +
        ∑ y ∈ (E.filter (fun p => κ p.1 = j)).image Prod.snd, t y) := by
  classical
  set R := E.filter (fun p => κ p.1 = j) with hR
  have hall : R.filter (fun p => t p.2 ≤ t p.1) = R := by
    refine Finset.filter_true_of_mem fun p hp => ?_
    obtain ⟨hpE, hpj⟩ := Finset.mem_filter.mp hp
    exact hbelow p hpE hpj
  calc (pathsFrom E κ j).card
      ≤ ∑ p ∈ R, (outOf E p.2).card := card_pathsFrom_le_sum E κ j
    _ ≤ ∑ p ∈ R, t p.2 := Finset.sum_le_sum fun p _ => hdeg p.2
    _ = ∑ p ∈ R.filter (fun p => t p.2 ≤ t p.1), t p.2 := by rw [hall]
    _ ≤ K * (∑ x ∈ R.image Prod.fst, t x + ∑ y ∈ R.image Prod.snd, t y) :=
        sum_le_of_below R chains hcover hchains t t t (fun _ => le_refl _)

/-- The two-step paths from position `j` charged at the lighter end with two weights: when every
pair from `j` has its second value's weight `tb` at most its first value's weight `ta`, and that
second value has at most `tb` pairs out, the paths number at most `K` times the weights summed over
the first and second values of the pairs from `j`, those covered by `K` chains. -/
theorem card_pathsFrom_le_of_below_wt {K : ℕ} (E : Finset (V × V)) (κ : V → ZMod 4) (j : ZMod 4)
    (chains : Fin K → Finset (V × V))
    (hcover : E.filter (fun p => κ p.1 = j) ⊆ Finset.univ.biUnion chains)
    (hchains : ∀ i, IsChain' (chains i)) (ta tb : V → ℕ)
    (hbelow : ∀ p ∈ E, κ p.1 = j → tb p.2 ≤ ta p.1)
    (hdeg : ∀ p ∈ E, κ p.1 = j → (outOf E p.2).card ≤ tb p.2) :
    (pathsFrom E κ j).card ≤
      K * (∑ x ∈ (E.filter (fun p => κ p.1 = j)).image Prod.fst, ta x +
        ∑ y ∈ (E.filter (fun p => κ p.1 = j)).image Prod.snd, tb y) := by
  classical
  set R := E.filter (fun p => κ p.1 = j) with hR
  have hall : R.filter (fun p => tb p.2 ≤ ta p.1) = R := by
    refine Finset.filter_true_of_mem fun p hp => ?_
    obtain ⟨hpE, hpj⟩ := Finset.mem_filter.mp hp
    exact hbelow p hpE hpj
  calc (pathsFrom E κ j).card
      ≤ ∑ p ∈ R, (outOf E p.2).card := card_pathsFrom_le_sum E κ j
    _ ≤ ∑ p ∈ R, tb p.2 := Finset.sum_le_sum fun p hp => by
        obtain ⟨hpE, hpj⟩ := Finset.mem_filter.mp hp
        exact hdeg p hpE hpj
    _ = ∑ p ∈ R.filter (fun p => tb p.2 ≤ ta p.1), tb p.2 := by rw [hall]
    _ ≤ K * (∑ x ∈ R.image Prod.fst, ta x + ∑ y ∈ R.image Prod.snd, tb y) :=
        sum_le_of_below R chains hcover hchains ta tb tb (fun _ => le_refl _)

/-- Each two-step path from position `j` is a pair from `j + 1` preceded by a pair into its first
value, so the paths number at most those predecessors summed over the pairs from `j + 1`. -/
lemma card_pathsFrom_le_sum_prev (E : Finset (V × V)) (κ : V → ZMod 4) (j : ZMod 4)
    (hE : ∀ b ∈ E, κ b.2 = κ b.1 + 1) :
    (pathsFrom E κ j).card ≤ ∑ p ∈ E.filter (fun p => κ p.1 = j + 1), (inTo E p.1).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := E.filter (fun p => κ p.1 = j + 1))
    (fun qr hqr => by
      obtain ⟨hmem, h12, hj⟩ := Finset.mem_filter.mp hqr
      obtain ⟨hq, hr⟩ := Finset.mem_product.mp hmem
      refine Finset.mem_filter.mpr ⟨hr, ?_⟩
      rw [← h12, hE _ hq, hj])]
  refine Finset.sum_le_sum fun p _ => ?_
  refine Finset.card_le_card_of_injOn (fun qr => qr.1) ?_ ?_
  · intro qr hqr
    obtain ⟨hpath, hsnd⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hqr)
    obtain ⟨hmem, h12, -⟩ := Finset.mem_filter.mp hpath
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hmem).1, ?_⟩)
    rw [h12, hsnd]
  · intro a ha b hb hab
    obtain ⟨-, ha2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
    obtain ⟨-, hb2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
    exact Prod.ext hab (ha2.trans hb2.symm)

/-- The two-step paths from position `j` charged at the lighter first end of the pairs from
`j + 1`: when every pair from `j + 1` has its first value weighing at most its second, and every
value's pairs in number at most its weight, the paths number at most `K` times the weights summed
over the first and second values of the pairs from `j + 1`, those covered by `K` chains. -/
theorem card_pathsFrom_le_of_above {K : ℕ} (E : Finset (V × V)) (κ : V → ZMod 4) (j : ZMod 4)
    (hE : ∀ b ∈ E, κ b.2 = κ b.1 + 1) (chains : Fin K → Finset (V × V))
    (hcover : E.filter (fun p => κ p.1 = j + 1) ⊆ Finset.univ.biUnion chains)
    (hchains : ∀ i, IsChain' (chains i)) (t : V → ℕ)
    (habove : ∀ p ∈ E, κ p.1 = j + 1 → t p.1 ≤ t p.2) (hdeg : ∀ v, (inTo E v).card ≤ t v) :
    (pathsFrom E κ j).card ≤
      K * (∑ x ∈ (E.filter (fun p => κ p.1 = j + 1)).image Prod.fst, t x +
        ∑ y ∈ (E.filter (fun p => κ p.1 = j + 1)).image Prod.snd, t y) := by
  classical
  set R := E.filter (fun p => κ p.1 = j + 1) with hR
  have hall : R.filter (fun p => t p.1 ≤ t p.2) = R := by
    refine Finset.filter_true_of_mem fun p hp => ?_
    obtain ⟨hpE, hpj⟩ := Finset.mem_filter.mp hp
    exact habove p hpE hpj
  calc (pathsFrom E κ j).card
      ≤ ∑ p ∈ R, (inTo E p.1).card := card_pathsFrom_le_sum_prev E κ j hE
    _ ≤ ∑ p ∈ R, t p.1 := Finset.sum_le_sum fun p _ => hdeg p.1
    _ = ∑ p ∈ R.filter (fun p => t p.1 ≤ t p.2), t p.1 := by rw [hall]
    _ ≤ K * (∑ x ∈ R.image Prod.fst, t x + ∑ y ∈ R.image Prod.snd, t y) :=
        sum_le_of_above R chains hcover hchains t t t (fun _ => le_refl _)

/-- Mirrored with two weights: when every pair from `j + 1` has its first value's weight `ta` at
most its second value's weight `tb`, and that first value has at most `ta` pairs in, the two-step
paths from `j` number at most `K` times the weights summed over the first and second values of the
pairs from `j + 1`, those covered by `K` chains. -/
theorem card_pathsFrom_le_of_above_wt {K : ℕ} (E : Finset (V × V)) (κ : V → ZMod 4) (j : ZMod 4)
    (hE : ∀ b ∈ E, κ b.2 = κ b.1 + 1) (chains : Fin K → Finset (V × V))
    (hcover : E.filter (fun p => κ p.1 = j + 1) ⊆ Finset.univ.biUnion chains)
    (hchains : ∀ i, IsChain' (chains i)) (ta tb : V → ℕ)
    (habove : ∀ p ∈ E, κ p.1 = j + 1 → ta p.1 ≤ tb p.2)
    (hdeg : ∀ p ∈ E, κ p.1 = j + 1 → (inTo E p.1).card ≤ ta p.1) :
    (pathsFrom E κ j).card ≤
      K * (∑ x ∈ (E.filter (fun p => κ p.1 = j + 1)).image Prod.fst, ta x +
        ∑ y ∈ (E.filter (fun p => κ p.1 = j + 1)).image Prod.snd, tb y) := by
  classical
  set R := E.filter (fun p => κ p.1 = j + 1) with hR
  have hall : R.filter (fun p => ta p.1 ≤ tb p.2) = R := by
    refine Finset.filter_true_of_mem fun p hp => ?_
    obtain ⟨hpE, hpj⟩ := Finset.mem_filter.mp hp
    exact habove p hpE hpj
  calc (pathsFrom E κ j).card
      ≤ ∑ p ∈ R, (inTo E p.1).card := card_pathsFrom_le_sum_prev E κ j hE
    _ ≤ ∑ p ∈ R, ta p.1 := Finset.sum_le_sum fun p hp => by
        obtain ⟨hpE, hpj⟩ := Finset.mem_filter.mp hp
        exact hdeg p hpE hpj
    _ = ∑ p ∈ R.filter (fun p => ta p.1 ≤ tb p.2), ta p.1 := by rw [hall]
    _ ≤ K * (∑ x ∈ R.image Prod.fst, ta x + ∑ y ∈ R.image Prod.snd, tb y) :=
        sum_le_of_above R chains hcover hchains ta tb ta (fun _ => le_refl _)

omit [LinearOrder V] in
/-- A center pair over a window of two positions is two tuples of `A` chained through one value,
the first at that window's cut. -/
lemma mem_of_centerE_len_two [Fintype V] {k m : ℕ} [NeZero k] [NeZero m] {dom : V → ZMod k}
    {P : CutPlan k m} {A : Finset (V × V)} (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) {t : ZMod m}
    (hlen : P.len t = 2) {q : V × V} (hq : q ∈ centerE dom P A) (hqt : cdom dom P q.1 = t) :
    ∃ y, (q.1, y) ∈ A ∧ (y, q.2) ∈ A ∧ dom q.1 = P.c t := by
  obtain ⟨t', X, hX⟩ := mem_centerE.mp hq
  have ht : cdom dom P q.1 = t' := cdom_eq (dom_of_isArcFrom hA (mem_arcSets.mp hX)).1.symm
  have hXa : IsArcFrom dom P A t q.1 q.2 X := (ht.symm.trans hqt) ▸ mem_arcSets.mp hX
  obtain ⟨⟨e, he, hed, he1⟩, ⟨e', he', he'd, he'2⟩⟩ := first_last_of_isArcFrom hXa
  rw [hlen] at he'd
  have hchain : e'.1 = e.2 := hXa.1.2.2.2 e he e' he' (by
    rw [he'd, hed]
    norm_num)
  refine ⟨e.2, ?_, ?_, ?_⟩
  · have heq : e = (q.1, e.2) := Prod.ext he1 rfl
    rw [← heq]
    exact hXa.1.1 he
  · have heq : e' = (e.2, q.2) := Prod.ext hchain he'2
    rw [← heq]
    exact hXa.1.1 he'
  · rw [← he1, hed, Nat.cast_zero, add_zero]

omit [LinearOrder V] in
/-- A center pair over a window of three positions is three tuples of `A` chained through two
values, the first at that window's cut. -/
lemma mem_of_centerE_len_three [Fintype V] {k m : ℕ} [NeZero k] [NeZero m] {dom : V → ZMod k}
    {P : CutPlan k m} {A : Finset (V × V)} (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) {t : ZMod m}
    (hlen : P.len t = 3) {q : V × V} (hq : q ∈ centerE dom P A) (hqt : cdom dom P q.1 = t) :
    ∃ y z, (q.1, y) ∈ A ∧ (y, z) ∈ A ∧ (z, q.2) ∈ A ∧ dom q.1 = P.c t := by
  obtain ⟨t', X, hX⟩ := mem_centerE.mp hq
  have ht : cdom dom P q.1 = t' := cdom_eq (dom_of_isArcFrom hA (mem_arcSets.mp hX)).1.symm
  have hXa : IsArcFrom dom P A t q.1 q.2 X := (ht.symm.trans hqt) ▸ mem_arcSets.mp hX
  obtain ⟨⟨e, he, hed, he1⟩, ⟨e', he', he'd, he'2⟩⟩ := first_last_of_isArcFrom hXa
  rw [hlen] at he'd
  obtain ⟨f, ⟨hf, hfd⟩, -⟩ := hXa.1.2.1 (P.c t + 1)
    (P.mem_window.mpr ⟨1, by omega, by rw [Nat.cast_one]⟩)
  have hchain1 : f.1 = e.2 := hXa.1.2.2.2 e he f hf (by
    rw [hfd, hed, Nat.cast_zero, add_zero])
  have hchain2 : e'.1 = f.2 := hXa.1.2.2.2 f hf e' he' (by
    rw [he'd, hfd, show (3 - 1 : ℕ) = 2 from rfl]
    push_cast
    ring)
  refine ⟨e.2, f.2, ?_, ?_, ?_, ?_⟩
  · have heq : e = (q.1, e.2) := Prod.ext he1 rfl
    rw [← heq]
    exact hXa.1.1 he
  · have heq : f = (e.2, f.2) := Prod.ext hchain1 rfl
    rw [← heq]
    exact hXa.1.1 hf
  · have heq : e' = (f.2, q.2) := Prod.ext hchain2 he'2
    rw [← heq]
    exact hXa.1.1 he'
  · rw [← he1, hed, Nat.cast_zero, add_zero]

/-- In a plan whose windows all run `L` positions, the cut of window `n` lies `L n` positions past
the cut of window `0`. -/
lemma CutPlan.c_natCast {k m : ℕ} (P : CutPlan k m) {L : ℕ} (hL : ∀ s, P.len s = L) (n : ℕ) :
    P.c (n : ZMod m) = P.c 0 + ((L * n : ℕ) : ZMod k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← P.next, ih, hL]
    push_cast
    ring

omit [LinearOrder V] in
/-- Two tuples of `A` chained through one value, the first at the cut of a window of two positions,
are an arc set over that window, so their two ends are a center pair. -/
lemma mem_centerE_of_len_two [Fintype V] {k m : ℕ} [NeZero k] [NeZero m] {dom : V → ZMod k}
    {P : CutPlan k m} {A : Finset (V × V)} (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) (hk : 2 < k)
    {t : ZMod m} (hlen : P.len t = 2) {u y v : V} (h1 : (u, y) ∈ A) (h2 : (y, v) ∈ A)
    (hu : dom u = P.c t) : (u, v) ∈ centerE dom P A := by
  classical
  have hne : ∀ a b : ℕ, a < k → b < k → a ≠ b →
      P.c t + (a : ZMod k) ≠ P.c t + (b : ZMod k) := by
    intro a b ha hb hab h
    have h' : (a : ZMod k) = (b : ZMod k) := add_left_cancel h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h'
    exact hab h'
  have h01 := hne 0 1 (by omega) (by omega) (by omega)
  have h02 := hne 0 2 (by omega) hk (by omega)
  have h12 := hne 1 2 (by omega) hk (by omega)
  have e1 : dom y = dom u + 1 := hA _ h1
  have hu0 : dom u = P.c t + ((0 : ℕ) : ZMod k) := by rw [hu, Nat.cast_zero, add_zero]
  have hy : dom y = P.c t + ((1 : ℕ) : ZMod k) := by rw [e1, hu, Nat.cast_one]
  have hmem : ∀ e, e ∈ ({(u, y), (y, v)} : Finset (V × V)) ↔ e = (u, y) ∨ e = (y, v) :=
    fun e => by rw [Finset.mem_insert, Finset.mem_singleton]
  refine mem_centerE.mpr ⟨t, {(u, y), (y, v)}, mem_arcSets.mpr ⟨⟨?_, ?_, ?_, ?_⟩,
    ⟨(u, y), (hmem _).mpr (Or.inl rfl), hu, rfl⟩,
    ⟨(y, v), (hmem _).mpr (Or.inr rfl), ?_, rfl⟩⟩⟩
  · intro e he
    rcases (hmem e).mp he with rfl | rfl
    · exact h1
    · exact h2
  · intro i hi
    obtain ⟨r, hr, rfl⟩ := P.mem_window.mp hi
    rw [hlen] at hr
    interval_cases r
    · refine ⟨(u, y), ⟨(hmem _).mpr (Or.inl rfl), hu0⟩, ?_⟩
      rintro e ⟨he, hed⟩
      rcases (hmem e).mp he with rfl | rfl
      · rfl
      · exact absurd (hy.symm.trans hed) (Ne.symm h01)
    · refine ⟨(y, v), ⟨(hmem _).mpr (Or.inr rfl), hy⟩, ?_⟩
      rintro e ⟨he, hed⟩
      rcases (hmem e).mp he with rfl | rfl
      · exact absurd (hu0.symm.trans hed) h01
      · rfl
  · intro e he
    rcases (hmem e).mp he with rfl | rfl
    · exact P.mem_window.mpr ⟨0, by omega, hu0.symm⟩
    · exact P.mem_window.mpr ⟨1, by omega, hy.symm⟩
  · intro e he e' he' hd
    rcases (hmem e).mp he with rfl | rfl <;> rcases (hmem e').mp he' with rfl | rfl
    · exfalso
      apply h01
      change dom u = dom u + 1 at hd
      calc P.c t + ((0 : ℕ) : ZMod k) = dom u := hu0.symm
        _ = dom u + 1 := hd
        _ = P.c t + ((1 : ℕ) : ZMod k) := by rw [hu]; push_cast; ring
    · rfl
    · exfalso
      apply h02
      change dom u = dom y + 1 at hd
      calc P.c t + ((0 : ℕ) : ZMod k) = dom u := hu0.symm
        _ = dom y + 1 := hd
        _ = P.c t + ((2 : ℕ) : ZMod k) := by rw [hy]; push_cast; ring
    · exfalso
      apply h12
      change dom y = dom y + 1 at hd
      calc P.c t + ((1 : ℕ) : ZMod k) = dom y := hy.symm
        _ = dom y + 1 := hd
        _ = P.c t + ((2 : ℕ) : ZMod k) := by rw [hy]; push_cast; ring
  · change dom y + 1 = P.c (t + 1)
    rw [← P.next t, hlen, hy]
    push_cast
    ring

/-- Weighting each value by its pairs out and in, the weights over distinct values sum to at most
twice the pairs. -/
lemma sum_card_outOf_add_inTo_le (C : Finset (V × V)) (X : Finset V) :
    ∑ x ∈ X, ((outOf C x).card + (inTo C x).card) ≤ 2 * C.card := by
  rw [Finset.sum_add_distrib, sum_card_outOf_eq, sum_card_inTo_eq]
  have h1 := Finset.card_filter_le C (fun q => q.1 ∈ X)
  have h2 := Finset.card_filter_le C (fun q => q.2 ∈ X)
  omega

/-- The center pairs over a window of two positions whose first tuples are thin at their second
value are covered by `w * w` chains: the composites of a chain of each position's tuples, the
middle value having one tuple into it in each chain of the first position. -/
theorem exists_centerE_cover_of_thin [Fintype V] {k m w : ℕ} [NeZero k] [NeZero m]
    {G : ChainGraph V (ZMod k) w} {dom : V → ZMod k} {P : CutPlan k m} {A : Finset (V × V)}
    (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) (hAE : A ⊆ G.E) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    {t : ZMod m} (hlen : P.len t = 2) (hthin : ∀ e ∈ A, dom e.1 = P.c t → ¬ G.FatIn e) :
    ∃ chains : Fin (w * w) → Finset (V × V),
      (centerE dom P A).filter (fun q => cdom dom P q.1 = t) ⊆ Finset.univ.biUnion chains ∧
        ∀ i, IsChain' (chains i) := by
  classical
  set A0 := A.filter (fun e => dom e.1 = P.c t) with hA0
  set A1 := A.filter (fun e => dom e.1 = P.c t + 1) with hA1
  set c : Fin w → Finset (V × V) := fun i => A0.filter (fun e => G.chainOf e = i) with hc
  set d : Fin w → Finset (V × V) := fun j => A1.filter (fun e => G.chainOf e = j) with hd
  have hsub : ∀ (B : Finset (V × V)) (r : ZMod k) (i : Fin w),
      (∀ f ∈ B, f ∈ G.E ∧ G.rel f = r ∧ G.chainOf f = i) → IsChain' B := by
    intro B r i hB a ha b hb
    exact G.isChain r i a (Finset.mem_filter.mpr (hB a ha)) b (Finset.mem_filter.mpr (hB b hb))
  have hc_chain : ∀ i, IsChain' (c i) := fun i => hsub _ (P.c t) i (fun f hf => by
    obtain ⟨hf0, hfi⟩ := Finset.mem_filter.mp hf
    obtain ⟨hfA, hfd⟩ := Finset.mem_filter.mp hf0
    exact ⟨hAE hfA, (hrel f (hAE hfA)).trans hfd, hfi⟩)
  have hd_chain : ∀ j, IsChain' (d j) := fun j => hsub _ (P.c t + 1) j (fun f hf => by
    obtain ⟨hf1, hfj⟩ := Finset.mem_filter.mp hf
    obtain ⟨hfA, hfd⟩ := Finset.mem_filter.mp hf1
    exact ⟨hAE hfA, (hrel f (hAE hfA)).trans hfd, hfj⟩)
  have hthin' : ∀ i x x' y, (x, y) ∈ c i → (x', y) ∈ c i → x = x' := by
    intro i x x' y hx hx'
    obtain ⟨hx0, hxi⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxA, hxd⟩ := Finset.mem_filter.mp hx0
    obtain ⟨hx'0, hx'i⟩ := Finset.mem_filter.mp hx'
    obtain ⟨hx'A, -⟩ := Finset.mem_filter.mp hx'0
    by_contra hne
    exact hthin (x, y) hxA hxd ⟨(x', y), hAE hx'A, rfl, Ne.symm hne, hx'i.trans hxi.symm⟩
  refine ⟨fun k => compose (c (finProdFinEquiv.symm k).1) (d (finProdFinEquiv.symm k).2), ?_,
    compose_chains_isChain_mirror c d hc_chain hd_chain hthin'⟩
  intro q hq
  obtain ⟨hqC, hqt⟩ := Finset.mem_filter.mp hq
  obtain ⟨y, hq1, hq2, hqd⟩ := mem_of_centerE_len_two hA hlen hqC hqt
  have hcomp : q ∈ compose A0 A1 := mem_compose.mpr ⟨y, Finset.mem_filter.mpr ⟨hq1, hqd⟩,
    Finset.mem_filter.mpr ⟨hq2, by rw [hA _ hq1, hqd]⟩⟩
  refine compose_subset_biUnion A0 A1 c d ?_ ?_ hcomp
  · intro f hf
    exact Finset.mem_biUnion.mpr ⟨G.chainOf f, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hf, rfl⟩⟩
  · intro f hf
    exact Finset.mem_biUnion.mpr ⟨G.chainOf f, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hf, rfl⟩⟩

/-- The center pairs over a window of two positions whose second tuples are not fat at their first
value alone are covered by `w * (w * 16)` chains: the composites of a chain of the first position's
tuples and a class of the second's by chain and run label, each value having at most one tuple out
of it in each class. -/
theorem exists_centerE_cover_of_notOut [Fintype V] {k m w : ℕ} [NeZero k] [NeZero m]
    {G : ChainGraph V (ZMod k) w} {dom : V → ZMod k} {P : CutPlan k m} {A : Finset (V × V)}
    (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) (hAE : A ⊆ G.E) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    {t : ZMod m} (hlen : P.len t = 2)
    (hnot : ∀ e ∈ A, dom e.1 = P.c t + 1 → ¬ (G.FatOut e ∧ ¬ G.FatIn e)) :
    ∃ chains : Fin (w * (w * Fintype.card (Bool × Bool × Bool × Bool))) → Finset (V × V),
      (centerE dom P A).filter (fun q => cdom dom P q.1 = t) ⊆ Finset.univ.biUnion chains ∧
        ∀ i, IsChain' (chains i) := by
  classical
  set eqv := Fintype.equivFin (Bool × Bool × Bool × Bool) with heqv
  set A0 := A.filter (fun e => dom e.1 = P.c t) with hA0
  set A1 := A.filter (fun e => dom e.1 = P.c t + 1) with hA1
  set c : Fin w → Finset (V × V) := fun i => A0.filter (fun e => G.chainOf e = i) with hc
  set d : Fin (w * Fintype.card (Bool × Bool × Bool × Bool)) → Finset (V × V) := fun j =>
    A1.filter (fun e => G.chainOf e = (finProdFinEquiv.symm j).1 ∧
      eqv (runLabel G e) = (finProdFinEquiv.symm j).2) with hd
  have hsub : ∀ (B : Finset (V × V)) (r : ZMod k) (i : Fin w),
      (∀ f ∈ B, f ∈ G.E ∧ G.rel f = r ∧ G.chainOf f = i) → IsChain' B := by
    intro B r i hB a ha b hb
    exact G.isChain r i a (Finset.mem_filter.mpr (hB a ha)) b (Finset.mem_filter.mpr (hB b hb))
  have hc_chain : ∀ i, IsChain' (c i) := fun i => hsub _ (P.c t) i (fun f hf => by
    obtain ⟨hf0, hfi⟩ := Finset.mem_filter.mp hf
    obtain ⟨hfA, hfd⟩ := Finset.mem_filter.mp hf0
    exact ⟨hAE hfA, (hrel f (hAE hfA)).trans hfd, hfi⟩)
  have hd_chain : ∀ j, IsChain' (d j) := fun j =>
    hsub _ (P.c t + 1) (finProdFinEquiv.symm j).1 (fun f hf => by
      obtain ⟨hf1, hfj, -⟩ := Finset.mem_filter.mp hf
      obtain ⟨hfA, hfd⟩ := Finset.mem_filter.mp hf1
      exact ⟨hAE hfA, (hrel f (hAE hfA)).trans hfd, hfj⟩)
  have hthin : ∀ j y z z', (y, z) ∈ d j → (y, z') ∈ d j → z = z' := by
    intro j y z z' hz hz'
    obtain ⟨hz1, hzc, hzl⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzA, hzd⟩ := Finset.mem_filter.mp hz1
    obtain ⟨hz'1, hz'c, hz'l⟩ := Finset.mem_filter.mp hz'
    obtain ⟨hz'A, -⟩ := Finset.mem_filter.mp hz'1
    have hl : runLabel G (y, z') = runLabel G (y, z) := eqv.injective (hz'l.trans hzl.symm)
    have heq := eq_of_runLabel_out (hAE hzA) (hnot (y, z) hzA hzd) (hAE hz'A) rfl
      (hz'c.trans hzc.symm) hl
    exact (congrArg Prod.snd heq).symm
  refine ⟨fun k => compose (c (finProdFinEquiv.symm k).1) (d (finProdFinEquiv.symm k).2), ?_,
    compose_chains_isChain c d hc_chain hd_chain hthin⟩
  intro q hq
  obtain ⟨hqC, hqt⟩ := Finset.mem_filter.mp hq
  obtain ⟨y, hq1, hq2, hqd⟩ := mem_of_centerE_len_two hA hlen hqC hqt
  have hcomp : q ∈ compose A0 A1 := mem_compose.mpr ⟨y, Finset.mem_filter.mpr ⟨hq1, hqd⟩,
    Finset.mem_filter.mpr ⟨hq2, by rw [hA _ hq1, hqd]⟩⟩
  refine compose_subset_biUnion A0 A1 c d ?_ ?_ hcomp
  · intro f hf
    exact Finset.mem_biUnion.mpr ⟨G.chainOf f, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hf, rfl⟩⟩
  · intro f hf
    refine Finset.mem_biUnion.mpr ⟨finProdFinEquiv (G.chainOf f, eqv (runLabel G f)),
      Finset.mem_univ _, Finset.mem_filter.mpr ⟨hf, ?_⟩⟩
    rw [Equiv.symm_apply_apply]
    exact ⟨rfl, rfl⟩

/-- The center pairs over a window of three positions whose first tuples are thin at their second
value and whose last tuples are not fat at their first value alone are covered by
`(w * w) * (w * 16)` chains: the composites of a chain of the first position's tuples, a chain of
the second's, and a class of the third's by chain and run label. -/
theorem exists_centerE_cover_of_len_three [Fintype V] {k m w : ℕ} [NeZero k] [NeZero m]
    {G : ChainGraph V (ZMod k) w} {dom : V → ZMod k} {P : CutPlan k m} {A : Finset (V × V)}
    (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) (hAE : A ⊆ G.E) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    {t : ZMod m} (hlen : P.len t = 3) (hthin : ∀ e ∈ A, dom e.1 = P.c t → ¬ G.FatIn e)
    (hnot : ∀ e ∈ A, dom e.1 = P.c t + 1 + 1 → ¬ (G.FatOut e ∧ ¬ G.FatIn e)) :
    ∃ chains : Fin ((w * w) * (w * Fintype.card (Bool × Bool × Bool × Bool))) → Finset (V × V),
      (centerE dom P A).filter (fun q => cdom dom P q.1 = t) ⊆ Finset.univ.biUnion chains ∧
        ∀ i, IsChain' (chains i) := by
  classical
  set eqv := Fintype.equivFin (Bool × Bool × Bool × Bool) with heqv
  set A0 := A.filter (fun e => dom e.1 = P.c t) with hA0
  set A1 := A.filter (fun e => dom e.1 = P.c t + 1) with hA1
  set A2 := A.filter (fun e => dom e.1 = P.c t + 1 + 1) with hA2
  set c : Fin w → Finset (V × V) := fun i => A0.filter (fun e => G.chainOf e = i) with hc
  set d : Fin w → Finset (V × V) := fun i => A1.filter (fun e => G.chainOf e = i) with hd
  set g : Fin (w * Fintype.card (Bool × Bool × Bool × Bool)) → Finset (V × V) := fun j =>
    A2.filter (fun e => G.chainOf e = (finProdFinEquiv.symm j).1 ∧
      eqv (runLabel G e) = (finProdFinEquiv.symm j).2) with hg
  set h : Fin (w * w) → Finset (V × V) := fun i =>
    compose (c (finProdFinEquiv.symm i).1) (d (finProdFinEquiv.symm i).2) with hh
  have hsub : ∀ (B : Finset (V × V)) (r : ZMod k) (i : Fin w),
      (∀ x ∈ B, x ∈ G.E ∧ G.rel x = r ∧ G.chainOf x = i) → IsChain' B := by
    intro B r i hB a ha b hb
    exact G.isChain r i a (Finset.mem_filter.mpr (hB a ha)) b (Finset.mem_filter.mpr (hB b hb))
  have hc_chain : ∀ i, IsChain' (c i) := fun i => hsub _ (P.c t) i (fun x hx => by
    obtain ⟨hx0, hxi⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxA, hxd⟩ := Finset.mem_filter.mp hx0
    exact ⟨hAE hxA, (hrel x (hAE hxA)).trans hxd, hxi⟩)
  have hd_chain : ∀ i, IsChain' (d i) := fun i => hsub _ (P.c t + 1) i (fun x hx => by
    obtain ⟨hx1, hxi⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxA, hxd⟩ := Finset.mem_filter.mp hx1
    exact ⟨hAE hxA, (hrel x (hAE hxA)).trans hxd, hxi⟩)
  have hg_chain : ∀ j, IsChain' (g j) := fun j =>
    hsub _ (P.c t + 1 + 1) (finProdFinEquiv.symm j).1 (fun x hx => by
      obtain ⟨hx2, hxj, -⟩ := Finset.mem_filter.mp hx
      obtain ⟨hxA, hxd⟩ := Finset.mem_filter.mp hx2
      exact ⟨hAE hxA, (hrel x (hAE hxA)).trans hxd, hxj⟩)
  have hcthin : ∀ i x x' y, (x, y) ∈ c i → (x', y) ∈ c i → x = x' := by
    intro i x x' y hx hx'
    obtain ⟨hx0, hxi⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxA, hxd⟩ := Finset.mem_filter.mp hx0
    obtain ⟨hx'0, hx'i⟩ := Finset.mem_filter.mp hx'
    obtain ⟨hx'A, -⟩ := Finset.mem_filter.mp hx'0
    by_contra hne
    exact hthin (x, y) hxA hxd ⟨(x', y), hAE hx'A, rfl, Ne.symm hne, hx'i.trans hxi.symm⟩
  have hgthin : ∀ j y z z', (y, z) ∈ g j → (y, z') ∈ g j → z = z' := by
    intro j y z z' hz hz'
    obtain ⟨hz1, hzc, hzl⟩ := Finset.mem_filter.mp hz
    obtain ⟨hzA, hzd⟩ := Finset.mem_filter.mp hz1
    obtain ⟨hz'1, hz'c, hz'l⟩ := Finset.mem_filter.mp hz'
    obtain ⟨hz'A, -⟩ := Finset.mem_filter.mp hz'1
    have hl : runLabel G (y, z') = runLabel G (y, z) := eqv.injective (hz'l.trans hzl.symm)
    have heq := eq_of_runLabel_out (hAE hzA) (hnot (y, z) hzA hzd) (hAE hz'A) rfl
      (hz'c.trans hzc.symm) hl
    exact (congrArg Prod.snd heq).symm
  have hh_chain : ∀ i, IsChain' (h i) := compose_chains_isChain_mirror c d hc_chain hd_chain hcthin
  refine ⟨fun i => compose (h (finProdFinEquiv.symm i).1) (g (finProdFinEquiv.symm i).2), ?_,
    compose_chains_isChain h g hh_chain hg_chain hgthin⟩
  intro q hq
  obtain ⟨hqC, hqt⟩ := Finset.mem_filter.mp hq
  obtain ⟨y, z, hq1, hq2, hq3, hqd⟩ := mem_of_centerE_len_three hA hlen hqC hqt
  have e1 : dom y = dom q.1 + 1 := hA _ hq1
  have e2 : dom z = dom y + 1 := hA _ hq2
  have h01 : (q.1, z) ∈ compose A0 A1 := mem_compose.mpr ⟨y, Finset.mem_filter.mpr ⟨hq1, hqd⟩,
    Finset.mem_filter.mpr ⟨hq2, by rw [e1, hqd]⟩⟩
  have hcomp : q ∈ compose (compose A0 A1) A2 := mem_compose.mpr ⟨z, h01,
    Finset.mem_filter.mpr ⟨hq3, by rw [e2, e1, hqd]⟩⟩
  refine compose_subset_biUnion (compose A0 A1) A2 h g ?_ ?_ hcomp
  · refine compose_subset_biUnion A0 A1 c d ?_ ?_
    · intro x hx
      exact Finset.mem_biUnion.mpr ⟨G.chainOf x, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
    · intro x hx
      exact Finset.mem_biUnion.mpr ⟨G.chainOf x, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  · intro x hx
    refine Finset.mem_biUnion.mpr ⟨finProdFinEquiv (G.chainOf x, eqv (runLabel G x)),
      Finset.mem_univ _, Finset.mem_filter.mpr ⟨hx, ?_⟩⟩
    rw [Equiv.symm_apply_apply]
    exact ⟨rfl, rfl⟩

/-- Weighting each value by its pairs out and in of a relation `S` holding the center pairs, the
two-step paths from position `0` of the center pairs kept below the top number at most `K` times
four times the pairs of `S`, the center pairs from `0` covered by `K` chains. -/
theorem card_pathsFrom_topE_zero_le {K : ℕ} (C S : Finset (V × V)) (hCS : C ⊆ S)
    (κ : V → ZMod 4) (chains : Fin K → Finset (V × V))
    (hcover : C.filter (fun p => κ p.1 = 0) ⊆ Finset.univ.biUnion chains)
    (hchains : ∀ i, IsChain' (chains i)) :
    (pathsFrom (topE C κ (fun v => (outOf S v).card + (inTo S v).card)) κ 0).card ≤
      K * (4 * S.card) := by
  classical
  set t : V → ℕ := fun v => (outOf S v).card + (inTo S v).card with ht
  have hsub : topE C κ t ⊆ C := topE_subset
  have hbelow : ∀ p ∈ topE C κ t, κ p.1 = 0 → t p.2 ≤ t p.1 := by
    intro p hp hp0
    rcases (Finset.mem_filter.mp hp).2.1 hp0 with h | ⟨h, -⟩
    · exact h.le
    · exact h.le
  have hdeg : ∀ v, (outOf (topE C κ t) v).card ≤ t v := fun v =>
    (Finset.card_le_card (Finset.filter_subset_filter _ (hsub.trans hCS))).trans
      (Nat.le_add_right _ _)
  have h := card_pathsFrom_le_of_below (topE C κ t) κ 0 chains
    ((Finset.filter_subset_filter _ hsub).trans hcover) hchains t hbelow hdeg
  have h1 : ∑ x ∈ (Finset.filter (fun p => κ p.1 = 0) (topE C κ t)).image Prod.fst, t x ≤
      2 * S.card := sum_card_outOf_add_inTo_le S _
  have h2 : ∑ y ∈ (Finset.filter (fun p => κ p.1 = 0) (topE C κ t)).image Prod.snd, t y ≤
      2 * S.card := sum_card_outOf_add_inTo_le S _
  calc (pathsFrom (topE C κ t) κ 0).card ≤ _ := h
    _ ≤ K * (4 * S.card) := Nat.mul_le_mul_left _ (by omega)

/-- Mirrored, the two-step paths from position `2` of the center pairs kept with their first value
below their second at position `3` number at most `K` times four times the pairs of `S`, the
center pairs from `3` covered by `K` chains. -/
theorem card_pathsFrom_topE_two_le {K : ℕ} (C S : Finset (V × V)) (hCS : C ⊆ S)
    (κ : V → ZMod 4) (hC : ∀ b ∈ C, κ b.2 = κ b.1 + 1) (chains : Fin K → Finset (V × V))
    (hcover : C.filter (fun p => κ p.1 = 3) ⊆ Finset.univ.biUnion chains)
    (hchains : ∀ i, IsChain' (chains i)) :
    (pathsFrom (topE C κ (fun v => (outOf S v).card + (inTo S v).card)) κ 2).card ≤
      K * (4 * S.card) := by
  classical
  set t : V → ℕ := fun v => (outOf S v).card + (inTo S v).card with ht
  have hsub : topE C κ t ⊆ C := topE_subset
  have h3 : (2 : ZMod 4) + 1 = 3 := by decide
  have habove : ∀ p ∈ topE C κ t, κ p.1 = 2 + 1 → t p.1 ≤ t p.2 := by
    intro p hp hp3
    rw [h3] at hp3
    rcases (Finset.mem_filter.mp hp).2.2 hp3 with h | ⟨h, -⟩
    · exact h.le
    · exact h.le
  have hdeg : ∀ v, (inTo (topE C κ t) v).card ≤ t v := fun v =>
    (Finset.card_le_card (Finset.filter_subset_filter _ (hsub.trans hCS))).trans
      (Nat.le_add_left _ _)
  have hcov : (topE C κ t).filter (fun p => κ p.1 = 2 + 1) ⊆ Finset.univ.biUnion chains := by
    rw [h3]
    exact (Finset.filter_subset_filter _ hsub).trans hcover
  have h := card_pathsFrom_le_of_above (topE C κ t) κ 2 (fun b hb => hC b (hsub hb)) chains
    hcov hchains t habove hdeg
  have h1 : ∑ x ∈ (Finset.filter (fun p => κ p.1 = 2 + 1) (topE C κ t)).image Prod.fst, t x ≤
      2 * S.card := sum_card_outOf_add_inTo_le S _
  have h2 : ∑ y ∈ (Finset.filter (fun p => κ p.1 = 2 + 1) (topE C κ t)).image Prod.snd, t y ≤
      2 * S.card := sum_card_outOf_add_inTo_le S _
  calc (pathsFrom (topE C κ t) κ 2).card ≤ _ := h
    _ ≤ K * (4 * S.card) := Nat.mul_le_mul_left _ (by omega)

end CutValue

end BaseMonoidLattice
