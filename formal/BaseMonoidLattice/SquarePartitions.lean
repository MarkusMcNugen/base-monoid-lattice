/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.BandCycles
public import BaseMonoidLattice.SixDomains

/-!
# Threshold partitions of the square are quadratic at width 2

`docs/MULTI_BASE_LATTICE.md`: "Partitions decided by thresholds are coarse versions of this
order, and each one in `tools/multi_base/` fails on a width-2 instance". The square's cycles
`(alpha, beta, gamma, delta)` (`cycles`) are kept by a grouping on `(alpha, gamma)` or on
`(beta, delta)`, priced as the tools price one, two plus both sides per key (`agSize`, `bdSize`,
`block_size` in `multi_base_factorized.py`). The partitions, transcribed from
`multi_base_hub_hierarchy.py` and `multi_base_hub_padding.py`:

- hubs of one variable: the cycles through a hub beta by `(beta, delta)`, the rest by
  `(alpha, gamma)` (`hubSplit`), the hubs heavy on the cycles (`betaHubs`, `betaOnly`) or by raw
  degree (`rawHubs`), a value being heavy when the product of its two degrees exceeds four times
  their sum;
- alpha hubs before beta hubs (`alphaHubs`, `twoLevel`);
- big blocks of one grouping before the other: the `(alpha, gamma)` blocks whose product is at
  least four times their sides' sum whole, then such `(beta, delta)` blocks of the rest whose
  cells are all left, then every cycle still left at four values (`bigAg`, `bigBd`,
  `bigBlocksFirst`).

Each fails on a family whose four relations are each two chains (`width_le_two`):

- the alpha-gamma hub instance (`AGHub`), where alpha `0` and gamma `m c` join every beta to `m`
  deltas while each beta has `c` private alphas and gammas: with `c ≥ 8` every beta is a hub both
  ways, so the `m^2` hub cycles land on `m^2` distinct `(beta, delta)` keys (`betaOnly_ge`,
  `rawHubs_ge`) against `N ≤ 4 (m + m c)`;
- the cross instance (`Cross`, `cross_instance` in `multi_base_pair_gap.py`), where beta `0` and
  delta `0` join every alpha to every gamma `g < L` while each alpha has `s` private betas and
  deltas: with `s ≥ 8` every alpha is a hub, so the `L^2` hub cycles land on `L^2` distinct
  `(alpha, gamma)` keys (`twoLevel_ge`) against `N ≤ 4 (L + L s)`;
- the overlap instance (`Overlap`), an `(alpha, gamma)` block of `L` betas by `L` deltas meeting
  `L` diagonal `(beta, delta)` blocks of `k` private alphas and gammas in one cell each: with
  `L ≥ 8` the first block is taken whole, each diagonal block then misses its shared cell and is
  not taken, and its `k^2` private cycles stay flat (`bigBlocksFirst_ge`) against
  `N ≤ 4 (L + L k)`.

So at `c = 8`, `s = 8` and `L = 8` each value is at least `N^2` over a constant and exceeds every
`C N` (`betaOnly_quadratic`, `rawHubs_quadratic`, `twoLevel_quadratic`, `bigBlocksFirst_quadratic`
and their `_not_linear` forms), while the degree-ordered elimination of `Square.lean` stays
within `16 N w` on every square of width `w`.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace SquarePartition

/-- A square cycle `(alpha, beta, gamma, delta)`. -/
abbrev Cyc := ℕ × ℕ × ℕ × ℕ

/-- The square's cycles: `(alpha, beta) ∈ R1`, `(beta, gamma) ∈ R2`, `(gamma, delta) ∈ R3` and
`(delta, alpha) ∈ R0`. -/
def cycles (R1 R2 R3 R0 : Finset (ℕ × ℕ)) : Finset Cyc :=
  ((R1 ×ˢ R3).filter (fun p => (p.1.2, p.2.1) ∈ R2 ∧ (p.2.2, p.1.1) ∈ R0)).image
    (fun p => (p.1.1, p.1.2, p.2.1, p.2.2))

lemma mem_cycles {R1 R2 R3 R0 : Finset (ℕ × ℕ)} {a b g d : ℕ} :
    (a, b, g, d) ∈ cycles R1 R2 R3 R0 ↔
      (a, b) ∈ R1 ∧ (b, g) ∈ R2 ∧ (g, d) ∈ R3 ∧ (d, a) ∈ R0 := by
  unfold cycles
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨a', b'⟩, ⟨g', d'⟩⟩, hp, he⟩
    rw [Finset.mem_filter, Finset.mem_product] at hp
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := he
    exact ⟨hp.1.1, hp.2.1, hp.1.2, hp.2.2⟩
  · rintro ⟨h1, h2, h3, h0⟩
    exact ⟨((a, b), (g, d)),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1, h3⟩, h2, h0⟩, rfl⟩

/-- The `(alpha, gamma)` keys of a set of cycles. -/
def agKeys (S : Finset Cyc) : Finset (ℕ × ℕ) := S.image (fun x => (x.1, x.2.2.1))

/-- The betas of `(alpha, gamma)` block `k`. -/
def agB (S : Finset Cyc) (k : ℕ × ℕ) : Finset ℕ :=
  (S.filter (fun x => (x.1, x.2.2.1) = k)).image (fun x => x.2.1)

/-- The deltas of `(alpha, gamma)` block `k`. -/
def agD (S : Finset Cyc) (k : ℕ × ℕ) : Finset ℕ :=
  (S.filter (fun x => (x.1, x.2.2.1) = k)).image (fun x => x.2.2.2)

/-- `block_size` of the `(alpha, gamma)` grouping: two plus both sides per key. -/
def agSize (S : Finset Cyc) : ℕ := ∑ k ∈ agKeys S, (2 + (agB S k).card + (agD S k).card)

/-- The `(beta, delta)` keys of a set of cycles. -/
def bdKeys (S : Finset Cyc) : Finset (ℕ × ℕ) := S.image (fun x => (x.2.1, x.2.2.2))

/-- The alphas of `(beta, delta)` block `k`. -/
def bdA (S : Finset Cyc) (k : ℕ × ℕ) : Finset ℕ :=
  (S.filter (fun x => (x.2.1, x.2.2.2) = k)).image (fun x => x.1)

/-- The gammas of `(beta, delta)` block `k`. -/
def bdG (S : Finset Cyc) (k : ℕ × ℕ) : Finset ℕ :=
  (S.filter (fun x => (x.2.1, x.2.2.2) = k)).image (fun x => x.2.2.1)

/-- `block_size` of the `(beta, delta)` grouping. -/
def bdSize (S : Finset Cyc) : ℕ := ∑ k ∈ bdKeys S, (2 + (bdA S k).card + (bdG S k).card)

/-- Each `(alpha, gamma)` key costs at least two. -/
lemma agSize_ge (S : Finset Cyc) : 2 * (agKeys S).card ≤ agSize S := by
  calc 2 * (agKeys S).card = ∑ _k ∈ agKeys S, 2 := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ agSize S := Finset.sum_le_sum (fun k _ => by omega)

/-- Each `(beta, delta)` key costs at least two. -/
lemma bdSize_ge (S : Finset Cyc) : 2 * (bdKeys S).card ≤ bdSize S := by
  calc 2 * (bdKeys S).card = ∑ _k ∈ bdKeys S, 2 := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ bdSize S := Finset.sum_le_sum (fun k _ => by omega)

/-- The alphas a beta meets on the cycles of `S`. -/
def bAlphas (S : Finset Cyc) (b : ℕ) : Finset ℕ :=
  (S.filter (fun x => x.2.1 = b)).image (fun x => x.1)

/-- The gammas a beta meets on the cycles of `S`. -/
def bGammas (S : Finset Cyc) (b : ℕ) : Finset ℕ :=
  (S.filter (fun x => x.2.1 = b)).image (fun x => x.2.2.1)

/-- `on_cycle_hubs(cycles, 1, 0, 2)`: the betas on a cycle whose numbers of alphas and gammas met
on the cycles are heavy. -/
def betaHubs (S : Finset Cyc) : Finset ℕ :=
  (S.image (fun x => x.2.1)).filter (fun b =>
    4 * ((bAlphas S b).card + (bGammas S b).card) < (bAlphas S b).card * (bGammas S b).card)

/-- The betas an alpha meets on the cycles of `S`. -/
def aBetas (S : Finset Cyc) (a : ℕ) : Finset ℕ :=
  (S.filter (fun x => x.1 = a)).image (fun x => x.2.1)

/-- The deltas an alpha meets on the cycles of `S`. -/
def aDeltas (S : Finset Cyc) (a : ℕ) : Finset ℕ :=
  (S.filter (fun x => x.1 = a)).image (fun x => x.2.2.2)

/-- `on_cycle_hubs(cycles, 0, 1, 3)`: the alphas on a cycle whose numbers of betas and deltas met
on the cycles are heavy. -/
def alphaHubs (S : Finset Cyc) : Finset ℕ :=
  (S.image (fun x => x.1)).filter (fun a =>
    4 * ((aBetas S a).card + (aDeltas S a).card) < (aBetas S a).card * (aDeltas S a).card)

/-- A one-variable hub partition (`partition_size`): the cycles through a beta of `H` kept by
`(beta, delta)`, the rest by `(alpha, gamma)`. -/
def hubSplit (S : Finset Cyc) (H : Finset ℕ) : ℕ :=
  agSize (S.filter (fun x => x.2.1 ∉ H)) + bdSize (S.filter (fun x => x.2.1 ∈ H))

/-- `beta_only`: the hubs are the betas heavy on the cycles. -/
def betaOnly (S : Finset Cyc) : ℕ := hubSplit S (betaHubs S)

/-- Hubs by raw degree (`multi_base_hub_padding.py`): the betas of `R1` whose in-degree in `R1`
and out-degree in `R2` are heavy. -/
def rawHubs (R1 R2 : Finset (ℕ × ℕ)) : Finset ℕ :=
  (R1.image Prod.snd).filter (fun b =>
    4 * ((R1.filter (fun t => t.2 = b)).card + (R2.filter (fun t => t.1 = b)).card) <
      (R1.filter (fun t => t.2 = b)).card * (R2.filter (fun t => t.1 = b)).card)

/-- The cycles through no alpha hub. -/
def notAlphaHub (S : Finset Cyc) : Finset Cyc := S.filter (fun x => x.1 ∉ alphaHubs S)

/-- `two_level`: the cycles through an alpha hub by `(alpha, gamma)`; among the rest, those
through a beta hub of the rest by `(beta, delta)`; the remainder by `(alpha, gamma)`. -/
def twoLevel (S : Finset Cyc) : ℕ :=
  agSize (S.filter (fun x => x.1 ∈ alphaHubs S)) +
    bdSize ((notAlphaHub S).filter (fun x => x.2.1 ∈ betaHubs (notAlphaHub S))) +
    agSize ((notAlphaHub S).filter (fun x => x.2.1 ∉ betaHubs (notAlphaHub S)))

/-- Big `(alpha, gamma)` blocks: the product of the sides at least four times their sum. -/
def bigAg (S : Finset Cyc) : Finset (ℕ × ℕ) :=
  (agKeys S).filter (fun k =>
    4 * ((agB S k).card + (agD S k).card) ≤ (agB S k).card * (agD S k).card)

/-- The cells of `(alpha, gamma)` block `k`. -/
def agCells (S : Finset Cyc) (k : ℕ × ℕ) : Finset Cyc :=
  (agB S k ×ˢ agD S k).image (fun p => (k.1, p.1, k.2, p.2))

/-- The cycles not taken by a big `(alpha, gamma)` block. -/
def restAg (S : Finset Cyc) : Finset Cyc := S \ (bigAg S).biUnion (agCells S)

/-- The cells of `(beta, delta)` block `k`. -/
def bdCells (T : Finset Cyc) (k : ℕ × ℕ) : Finset Cyc :=
  (bdA T k ×ˢ bdG T k).image (fun p => (p.1, k.1, p.2, k.2))

/-- Big `(beta, delta)` blocks of `T` whose cells all lie in `T`. Cells of distinct keys are
disjoint (`disjoint_bdCells`), so the tool's loop, which tests each block against what the
blocks before it leave, takes these same blocks. -/
def bigBd (T : Finset Cyc) : Finset (ℕ × ℕ) :=
  (bdKeys T).filter (fun k =>
    4 * ((bdA T k).card + (bdG T k).card) ≤ (bdA T k).card * (bdG T k).card ∧
      bdCells T k ⊆ T)

/-- `big_blocks_first`: the big `(alpha, gamma)` blocks whole, then the big `(beta, delta)` blocks
of the rest whose cells are all left, then every cycle still left flat, four values each. -/
def bigBlocksFirst (S : Finset Cyc) : ℕ :=
  (∑ k ∈ bigAg S, (2 + (agB S k).card + (agD S k).card)) +
    (∑ k ∈ bigBd (restAg S), (2 + (bdA (restAg S) k).card + (bdG (restAg S) k).card)) +
    4 * (restAg S \ (bigBd (restAg S)).biUnion (bdCells (restAg S))).card

lemma disjoint_bdCells (T : Finset Cyc) {k k' : ℕ × ℕ} (h : k ≠ k') :
    Disjoint (bdCells T k) (bdCells T k') := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨q, -, hq⟩ := Finset.mem_image.mp hx'
  have h1 : k'.1 = k.1 := congrArg (fun x : Cyc => x.2.1) hq
  have h2 : k'.2 = k.2 := congrArg (fun x : Cyc => x.2.2.2) hq
  exact h (Prod.ext h1.symm h2.symm)

/-- A cycle whose `(alpha, gamma)` block is not big is not taken by the first pass. -/
lemma mem_restAg {S : Finset Cyc} {x : Cyc} (hx : x ∈ S) (hk : (x.1, x.2.2.1) ∉ bigAg S) :
    x ∈ restAg S := by
  refine Finset.mem_sdiff.mpr ⟨hx, fun h => hk ?_⟩
  obtain ⟨k, hk', hc⟩ := Finset.mem_biUnion.mp h
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hc
  exact hk'

/-- A cycle left by the first pass whose `(beta, delta)` block is not taken is left flat. -/
lemma mem_restFlat {T : Finset Cyc} {x : Cyc} (hx : x ∈ T) (hk : (x.2.1, x.2.2.2) ∉ bigBd T) :
    x ∈ T \ (bigBd T).biUnion (bdCells T) := by
  refine Finset.mem_sdiff.mpr ⟨hx, fun h => hk ?_⟩
  obtain ⟨k, hk', hc⟩ := Finset.mem_biUnion.mp h
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hc
  exact hk'

/-- A block holding a cycle with at most one beta and one delta is not big. -/
lemma not_bigAg {S : Finset Cyc} {x : Cyc} (hx : x ∈ S)
    (hB : (agB S (x.1, x.2.2.1)).card ≤ 1) (hD : (agD S (x.1, x.2.2.1)).card ≤ 1) :
    (x.1, x.2.2.1) ∉ bigAg S := by
  intro h
  have hb : x.2.1 ∈ agB S (x.1, x.2.2.1) :=
    Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩, rfl⟩
  have h1 := Finset.card_pos.mpr ⟨_, hb⟩
  have h2 := (Finset.mem_filter.mp h).2
  have h3 : (agB S (x.1, x.2.2.1)).card * (agD S (x.1, x.2.2.1)).card ≤ 1 * 1 :=
    Nat.mul_le_mul hB hD
  omega

/-- A block with a cell outside `T` is not taken by the second pass. -/
lemma not_bigBd {T : Finset Cyc} {k : ℕ × ℕ} {y : Cyc} (hy : y ∈ bdCells T k) (hyT : y ∉ T) :
    k ∉ bigBd T :=
  fun h => hyT ((Finset.mem_filter.mp h).2.2 hy)

lemma mem_bdA {T : Finset Cyc} {x : Cyc} (hx : x ∈ T) : x.1 ∈ bdA T (x.2.1, x.2.2.2) :=
  Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩, rfl⟩

lemma mem_bdG {T : Finset Cyc} {x : Cyc} (hx : x ∈ T) : x.2.2.1 ∈ bdG T (x.2.1, x.2.2.2) :=
  Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩, rfl⟩

lemma card_le_one_of_sub {s : Finset ℕ} {i : ℕ} (h : s ⊆ {i}) : s.card ≤ 1 :=
  (Finset.card_le_card h).trans (Finset.card_singleton i).le

/-- The tools' `heavy` holds once both degrees reach `9`. -/
lemma heavy_of_ge {x y : ℕ} (hx : 9 ≤ x) (hy : 9 ≤ y) : 4 * (x + y) < x * y := by nlinarith

/-- The big-block test holds once both sides reach `8`. -/
lemma big_of_ge {x y : ℕ} (hx : 8 ≤ x) (hy : 8 ≤ y) : 4 * (x + y) ≤ x * y := by nlinarith

/-- A set holding `x0` and the `c` distinct values `f t`, none equal to `x0`, has at least `c + 1`
elements. -/
lemma le_card_of_insert {α : Type*} {T : Finset α} {x0 : α} {f : ℕ → α}
    {c : ℕ} (hf : Function.Injective f) (hx0 : ∀ t < c, f t ≠ x0) (h0 : x0 ∈ T)
    (hT : ∀ t < c, f t ∈ T) : c + 1 ≤ T.card := by
  classical
  have hsub : insert x0 ((range c).image f) ⊆ T := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact h0
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
      exact hT t (Finset.mem_range.mp ht)
  have hnot : x0 ∉ (range c).image f := by
    intro hx
    obtain ⟨t, ht, he⟩ := Finset.mem_image.mp hx
    exact hx0 t (Finset.mem_range.mp ht) he
  calc c + 1 = (insert x0 ((range c).image f)).card := by
        rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hf,
          Finset.card_range]
    _ ≤ T.card := Finset.card_le_card hsub

/-- In base `B`, a number at most another has its leading digit at most the other's. -/
lemma radix_le {B a a' b b' : ℕ} (hb' : b' < B) (h : a * B + b ≤ a' * B + b') : a ≤ a' := by
  by_contra hlt
  have := radix_lt (B := B) (a := a') (a' := a) (b := b') (b' := b) hb' (by omega)
  omega

/-- An image whose first coordinates order its second ones is a chain. -/
lemma isChain_of_fst {ι : Type*} (s : Finset ι) (F : ι → ℕ × ℕ)
    (h : ∀ p ∈ s, ∀ q ∈ s, (F p).1 ≤ (F q).1 → (F p).2 ≤ (F q).2) : IsChain' (s.image F) := by
  intro x hx y hy
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
  rcases le_total (F p).1 (F q).1 with hle | hle
  · exact Or.inl ⟨hle, h p hp q hq hle⟩
  · exact Or.inr ⟨hle, h q hq p hp hle⟩

/-- An image whose second coordinates order its first ones is a chain. -/
lemma isChain_of_snd {ι : Type*} (s : Finset ι) (F : ι → ℕ × ℕ)
    (h : ∀ p ∈ s, ∀ q ∈ s, (F p).2 ≤ (F q).2 → (F p).1 ≤ (F q).1) : IsChain' (s.image F) := by
  intro x hx y hy
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
  rcases le_total (F p).2 (F q).2 with hle | hle
  · exact Or.inl ⟨h p hp q hq hle, hle⟩
  · exact Or.inr ⟨h q hq p hp hle, hle⟩

/-- The union of two chains is covered by two chains. -/
lemma coveredBy_union {C1 C2 : Finset (ℕ × ℕ)} (h1 : IsChain' C1) (h2 : IsChain' C2) :
    FlatCycles.CoveredBy (C1 ∪ C2) 2 := by
  refine ⟨![C1, C2], fun x hx => ?_, fun i => ?_⟩
  · rcases Finset.mem_union.mp hx with h | h
    · exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, h⟩
    · exact Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, h⟩
  · fin_cases i
    · exact h1
    · exact h2

lemma mem_left {f : ℕ → ℕ × ℕ} {s : Finset (ℕ × ℕ)} {m i : ℕ} (hi : i < m) :
    f i ∈ (range m).image f ∪ s :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem f (Finset.mem_range.mpr hi))

lemma mem_right {F : ℕ × ℕ → ℕ × ℕ} {s : Finset (ℕ × ℕ)} {m c i t : ℕ} (hi : i < m)
    (ht : t < c) : F (i, t) ∈ s ∪ (range m ×ˢ range c).image F :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem F
    (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr ht⟩))

/-- A relation of `m` hub tuples and `m c` private ones has at most `m + m c` tuples. -/
lemma card_union_le' {f : ℕ → ℕ × ℕ} {F : ℕ × ℕ → ℕ × ℕ} {m c : ℕ} :
    ((range m).image f ∪ (range m ×ˢ range c).image F).card ≤ m + m * c := by
  calc _ ≤ ((range m).image f).card + ((range m ×ˢ range c).image F).card :=
        Finset.card_union_le _ _
    _ ≤ (range m).card + (range m ×ˢ range c).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = m + m * c := by rw [Finset.card_product, Finset.card_range, Finset.card_range]

namespace AGHub

/-- `alpha_gamma_hub_instance(m, c)`, `R1 ⊆ alpha × beta`: alpha `0` to every beta `i < m`, and
beta `i`'s private alphas `1 + i c + t`. -/
def R1 (m c : ℕ) : Finset (ℕ × ℕ) :=
  (range m).image (fun i => (0, i)) ∪
    (range m ×ˢ range c).image (fun p => (1 + p.1 * c + p.2, p.1))

/-- `R2 ⊆ beta × gamma`: every beta to the gamma hub `m c`, and to its private gammas
`i c + t`. -/
def R2 (m c : ℕ) : Finset (ℕ × ℕ) :=
  (range m).image (fun i => (i, m * c)) ∪
    (range m ×ˢ range c).image (fun p => (p.1, p.1 * c + p.2))

/-- `R3 ⊆ gamma × delta`: the gamma hub to the deltas `m + i`, a private gamma to its beta's
delta `i`. -/
def R3 (m c : ℕ) : Finset (ℕ × ℕ) :=
  (range m).image (fun i => (m * c, m + i)) ∪
    (range m ×ˢ range c).image (fun p => (p.1 * c + p.2, p.1))

/-- `R0 ⊆ delta × alpha`: the deltas `m + i` to alpha `0`, delta `i` to beta `i`'s private
alphas. -/
def R0 (m c : ℕ) : Finset (ℕ × ℕ) :=
  (range m).image (fun i => (m + i, 0)) ∪
    (range m ×ˢ range c).image (fun p => (p.1, 1 + p.1 * c + p.2))

/-- The instance's cycles. -/
abbrev S (m c : ℕ) : Finset Cyc := cycles (R1 m c) (R2 m c) (R3 m c) (R0 m c)

/-- The instance's tuples. -/
def N (m c : ℕ) : ℕ := (R1 m c).card + (R2 m c).card + (R3 m c).card + (R0 m c).card

lemma hub_cycle {m c i j : ℕ} (hi : i < m) (hj : j < m) : (0, i, m * c, m + j) ∈ S m c :=
  mem_cycles.mpr ⟨by unfold R1; exact mem_left hi, by unfold R2; exact mem_left hi,
    by unfold R3; exact mem_left hj, by unfold R0; exact mem_left hj⟩

lemma priv_cycle {m c i t t' : ℕ} (hi : i < m) (ht : t < c) (ht' : t' < c) :
    (1 + i * c + t, i, i * c + t', i) ∈ S m c :=
  mem_cycles.mpr ⟨by unfold R1; exact mem_right hi ht, by unfold R2; exact mem_right hi ht',
    by unfold R3; exact mem_right hi ht', by unfold R0; exact mem_right hi ht⟩

/-- With `c ≥ 8` every beta meets `c + 1` alphas and `c + 1` gammas on the cycles: a hub. -/
lemma beta_hub {m c i : ℕ} (hc : 8 ≤ c) (hi : i < m) : i ∈ betaHubs (S m c) := by
  have hA : c + 1 ≤ (bAlphas (S m c) i).card := by
    refine le_card_of_insert (x0 := 0) (f := fun t => 1 + i * c + t) (fun t t' h => ?_)
      (fun t _ h => ?_) ?_ (fun t ht => ?_)
    · have h' : 1 + i * c + t = 1 + i * c + t' := h
      omega
    · have h' : 1 + i * c + t = 0 := h
      omega
    · exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨hub_cycle hi hi, rfl⟩, rfl⟩
    · exact Finset.mem_image.mpr
        ⟨_, Finset.mem_filter.mpr ⟨priv_cycle hi ht (by omega : 0 < c), rfl⟩, rfl⟩
  have hG : c + 1 ≤ (bGammas (S m c) i).card := by
    refine le_card_of_insert (x0 := m * c) (f := fun t => i * c + t) (fun t t' h => ?_)
      (fun t ht h => ?_) ?_ (fun t ht => ?_)
    · have h' : i * c + t = i * c + t' := h
      omega
    · have h' : i * c + t = m * c := h
      have := radix_lt (B := c) (a := i) (a' := m) (b := t) (b' := 0) ht hi
      omega
    · exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨hub_cycle hi hi, rfl⟩, rfl⟩
    · exact Finset.mem_image.mpr
        ⟨_, Finset.mem_filter.mpr ⟨priv_cycle hi (by omega : 0 < c) ht, rfl⟩, rfl⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_, hub_cycle hi hi, rfl⟩,
    heavy_of_ge (by omega) (by omega)⟩

/-- With `c ≥ 8` every beta has `c + 1` in-tuples in `R1` and out-tuples in `R2`: a raw hub. -/
lemma raw_hub {m c i : ℕ} (hc : 8 ≤ c) (hi : i < m) : i ∈ rawHubs (R1 m c) (R2 m c) := by
  have hA : c + 1 ≤ ((R1 m c).filter (fun t => t.2 = i)).card := by
    refine le_card_of_insert (x0 := (0, i)) (f := fun t => (1 + i * c + t, i))
      (fun t t' h => ?_) (fun t _ h => ?_)
      (Finset.mem_filter.mpr ⟨by unfold R1; exact mem_left hi, rfl⟩)
      (fun t ht => Finset.mem_filter.mpr ⟨by unfold R1; exact mem_right hi ht, rfl⟩)
    · have h' : 1 + i * c + t = 1 + i * c + t' := congrArg Prod.fst h
      omega
    · have h' : 1 + i * c + t = 0 := congrArg Prod.fst h
      omega
  have hG : c + 1 ≤ ((R2 m c).filter (fun t => t.1 = i)).card := by
    refine le_card_of_insert (x0 := (i, m * c)) (f := fun t => (i, i * c + t))
      (fun t t' h => ?_) (fun t ht h => ?_)
      (Finset.mem_filter.mpr ⟨by unfold R2; exact mem_left hi, rfl⟩)
      (fun t ht => Finset.mem_filter.mpr ⟨by unfold R2; exact mem_right hi ht, rfl⟩)
    · have h' : i * c + t = i * c + t' := congrArg Prod.snd h
      omega
    · have h' : i * c + t = m * c := congrArg Prod.snd h
      have := radix_lt (B := c) (a := i) (a' := m) (b := t) (b' := 0) ht hi
      omega
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(0, i), by unfold R1; exact mem_left hi,
    rfl⟩, heavy_of_ge (by omega) (by omega)⟩

/-- A partition sending the cycles through every beta `i < m` to `(beta, delta)` pays for the
`m^2` blocks `(i, m + j)` of the hub cycles. -/
theorem hubSplit_ge {m c : ℕ} {H : Finset ℕ} (hH : ∀ i < m, i ∈ H) :
    2 * (m * m) ≤ hubSplit (S m c) H := by
  have hinj : Function.Injective (fun p : ℕ × ℕ => (p.1, m + p.2)) := by
    intro p q h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext h1 (by omega)
  have hsub : (range m ×ˢ range m).image (fun p : ℕ × ℕ => (p.1, m + p.2)) ⊆
      bdKeys ((S m c).filter (fun x => x.2.1 ∈ H)) := by
    intro k hk
    obtain ⟨⟨i, j⟩, hp, rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    exact Finset.mem_image.mpr ⟨(0, i, m * c, m + j),
      Finset.mem_filter.mpr ⟨hub_cycle hp.1 hp.2, hH i hp.1⟩, rfl⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_range] at hc
  have hb := bdSize_ge ((S m c).filter (fun x => x.2.1 ∈ H))
  unfold hubSplit
  omega

/-- `beta_only` on the instance with `c ≥ 8` is at least `2 m^2`. -/
theorem betaOnly_ge {m c : ℕ} (hc : 8 ≤ c) : 2 * (m * m) ≤ betaOnly (S m c) :=
  hubSplit_ge (fun _ hi => beta_hub hc hi)

/-- The raw-degree hub partition on the instance with `c ≥ 8` is at least `2 m^2`. -/
theorem rawHubs_ge {m c : ℕ} (hc : 8 ≤ c) :
    2 * (m * m) ≤ hubSplit (S m c) (rawHubs (R1 m c) (R2 m c)) :=
  hubSplit_ge (fun _ hi => raw_hub hc hi)

/-- Keying every cycle by `(beta, delta)` costs at least `2 m^2`: the `m^2` hub cycles take
`m^2` keys. -/
theorem betaDeltaKey_ge {m c : ℕ} : 2 * (m * m) ≤ bdSize (S m c) := by
  have hinj : Function.Injective (fun p : ℕ × ℕ => (p.1, m + p.2)) := by
    intro p q h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext h1 (by omega)
  have hsub : (range m ×ˢ range m).image (fun p : ℕ × ℕ => (p.1, m + p.2)) ⊆
      bdKeys (S m c) := by
    intro k hk
    obtain ⟨⟨i, j⟩, hp, rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    exact Finset.mem_image.mpr ⟨(0, i, m * c, m + j), hub_cycle hp.1 hp.2, rfl⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_range] at hc
  have hb := bdSize_ge (S m c)
  omega

theorem N_le (m c : ℕ) : N m c ≤ 4 * (m + m * c) := by
  have h1 : (R1 m c).card ≤ m + m * c := card_union_le'
  have h2 : (R2 m c).card ≤ m + m * c := card_union_le'
  have h3 : (R3 m c).card ≤ m + m * c := card_union_le'
  have h0 : (R0 m c).card ≤ m + m * c := card_union_le'
  unfold N
  omega

/-- Each relation of the instance is two chains. -/
theorem width_le_two (m c : ℕ) : FlatCycles.width (R1 m c) ≤ 2 ∧
    FlatCycles.width (R2 m c) ≤ 2 ∧ FlatCycles.width (R3 m c) ≤ 2 ∧
    FlatCycles.width (R0 m c) ≤ 2 := by
  refine ⟨FlatCycles.width_le ?_, FlatCycles.width_le ?_, FlatCycles.width_le ?_,
    FlatCycles.width_le ?_⟩
  · unfold R1
    refine coveredBy_union (isChain_of_snd _ _ (fun _ _ _ _ _ => le_rfl))
      (isChain_of_fst _ _ (fun p _ q hq h => ?_))
    have hq2 : q.2 < c := Finset.mem_range.mp (Finset.mem_product.mp hq).2
    have h' : 1 + p.1 * c + p.2 ≤ 1 + q.1 * c + q.2 := h
    exact radix_le (a := p.1) (a' := q.1) (b := p.2) hq2 (by omega)
  · unfold R2
    refine coveredBy_union (isChain_of_fst _ _ (fun _ _ _ _ _ => le_rfl))
      (isChain_of_snd _ _ (fun p _ q hq h => ?_))
    have hq2 : q.2 < c := Finset.mem_range.mp (Finset.mem_product.mp hq).2
    have h' : p.1 * c + p.2 ≤ q.1 * c + q.2 := h
    exact radix_le (a := p.1) (a' := q.1) (b := p.2) hq2 h'
  · unfold R3
    refine coveredBy_union (isChain_of_snd _ _ (fun _ _ _ _ _ => le_rfl))
      (isChain_of_fst _ _ (fun p _ q hq h => ?_))
    have hq2 : q.2 < c := Finset.mem_range.mp (Finset.mem_product.mp hq).2
    have h' : p.1 * c + p.2 ≤ q.1 * c + q.2 := h
    exact radix_le (a := p.1) (a' := q.1) (b := p.2) hq2 h'
  · unfold R0
    refine coveredBy_union (isChain_of_fst _ _ (fun _ _ _ _ _ => le_rfl))
      (isChain_of_snd _ _ (fun p _ q hq h => ?_))
    have hq2 : q.2 < c := Finset.mem_range.mp (Finset.mem_product.mp hq).2
    have h' : 1 + p.1 * c + p.2 ≤ 1 + q.1 * c + q.2 := h
    exact radix_le (a := p.1) (a' := q.1) (b := p.2) hq2 (by omega)

end AGHub

namespace Cross

/-- `cross_instance(L, s)`, `R1 ⊆ alpha × beta`: every alpha `a < L` to beta `0`, and to its
private betas `L + 1 + a s + t`. -/
def R1 (L s : ℕ) : Finset (ℕ × ℕ) :=
  (range L).image (fun a => (a, 0)) ∪
    (range L ×ˢ range s).image (fun p => (p.1, L + 1 + p.1 * s + p.2))

/-- `R2 ⊆ beta × gamma`: beta `0` to every gamma `g < L`, a private beta to its alpha's gamma
`L + 1 + a`. -/
def R2 (L s : ℕ) : Finset (ℕ × ℕ) :=
  (range L).image (fun g => (0, g)) ∪
    (range L ×ˢ range s).image (fun p => (L + 1 + p.1 * s + p.2, L + 1 + p.1))

/-- `R3 ⊆ gamma × delta`: every gamma `g < L` to delta `0`, gamma `L + 1 + a` to alpha `a`'s
private deltas. -/
def R3 (L s : ℕ) : Finset (ℕ × ℕ) :=
  (range L).image (fun g => (g, 0)) ∪
    (range L ×ˢ range s).image (fun p => (L + 1 + p.1, L + 1 + p.1 * s + p.2))

/-- `R0 ⊆ delta × alpha`: delta `0` to every alpha, a private delta to its alpha. -/
def R0 (L s : ℕ) : Finset (ℕ × ℕ) :=
  (range L).image (fun a => (0, a)) ∪
    (range L ×ˢ range s).image (fun p => (L + 1 + p.1 * s + p.2, p.1))

/-- The instance's cycles. -/
abbrev S (L s : ℕ) : Finset Cyc := cycles (R1 L s) (R2 L s) (R3 L s) (R0 L s)

/-- The instance's tuples. -/
def N (L s : ℕ) : ℕ := (R1 L s).card + (R2 L s).card + (R3 L s).card + (R0 L s).card

lemma hub_cycle {L s a g : ℕ} (ha : a < L) (hg : g < L) : (a, 0, g, 0) ∈ S L s :=
  mem_cycles.mpr ⟨by unfold R1; exact mem_left ha, by unfold R2; exact mem_left hg,
    by unfold R3; exact mem_left hg, by unfold R0; exact mem_left ha⟩

lemma priv_cycle {L s a t t' : ℕ} (ha : a < L) (ht : t < s) (ht' : t' < s) :
    (a, L + 1 + a * s + t, L + 1 + a, L + 1 + a * s + t') ∈ S L s :=
  mem_cycles.mpr ⟨by unfold R1; exact mem_right ha ht, by unfold R2; exact mem_right ha ht,
    by unfold R3; exact mem_right ha ht', by unfold R0; exact mem_right ha ht'⟩

/-- With `s ≥ 8` every alpha meets `s + 1` betas and `s + 1` deltas on the cycles: a hub. -/
lemma alpha_hub {L s a : ℕ} (hs : 8 ≤ s) (ha : a < L) : a ∈ alphaHubs (S L s) := by
  have hB : s + 1 ≤ (aBetas (S L s) a).card := by
    refine le_card_of_insert (x0 := 0) (f := fun t => L + 1 + a * s + t) (fun t t' h => ?_)
      (fun t _ h => ?_) ?_ (fun t ht => ?_)
    · have h' : L + 1 + a * s + t = L + 1 + a * s + t' := h
      omega
    · have h' : L + 1 + a * s + t = 0 := h
      omega
    · exact Finset.mem_image.mpr
        ⟨_, Finset.mem_filter.mpr ⟨hub_cycle (g := 0) ha (by omega), rfl⟩, rfl⟩
    · exact Finset.mem_image.mpr
        ⟨_, Finset.mem_filter.mpr ⟨priv_cycle ha ht (by omega : 0 < s), rfl⟩, rfl⟩
  have hD : s + 1 ≤ (aDeltas (S L s) a).card := by
    refine le_card_of_insert (x0 := 0) (f := fun t => L + 1 + a * s + t) (fun t t' h => ?_)
      (fun t _ h => ?_) ?_ (fun t ht => ?_)
    · have h' : L + 1 + a * s + t = L + 1 + a * s + t' := h
      omega
    · have h' : L + 1 + a * s + t = 0 := h
      omega
    · exact Finset.mem_image.mpr
        ⟨_, Finset.mem_filter.mpr ⟨hub_cycle (g := 0) ha (by omega), rfl⟩, rfl⟩
    · exact Finset.mem_image.mpr
        ⟨_, Finset.mem_filter.mpr ⟨priv_cycle ha (by omega : 0 < s) ht, rfl⟩, rfl⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_, hub_cycle (g := 0) ha (by omega), rfl⟩,
    heavy_of_ge (by omega) (by omega)⟩

/-- `two_level` on the instance with `s ≥ 8` is at least `2 L^2`: every alpha is a hub, so the
`L^2` hub cycles `(a, 0, g, 0)` go to `(alpha, gamma)` on `L^2` keys. -/
theorem twoLevel_ge {L s : ℕ} (hs : 8 ≤ s) : 2 * (L * L) ≤ twoLevel (S L s) := by
  have hsub : range L ×ˢ range L ⊆
      agKeys ((S L s).filter (fun x => x.1 ∈ alphaHubs (S L s))) := by
    intro k hk
    obtain ⟨ha, hg⟩ := Finset.mem_product.mp hk
    exact Finset.mem_image.mpr ⟨(k.1, 0, k.2, 0), Finset.mem_filter.mpr
      ⟨hub_cycle (Finset.mem_range.mp ha) (Finset.mem_range.mp hg),
        alpha_hub hs (Finset.mem_range.mp ha)⟩, rfl⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_product, Finset.card_range] at hc
  have ha := agSize_ge ((S L s).filter (fun x => x.1 ∈ alphaHubs (S L s)))
  unfold twoLevel
  omega

/-- Keying every cycle by `(alpha, gamma)` costs at least `2 L^2`: the `L^2` hub cycles take
`L^2` keys. -/
theorem alphaGammaKey_ge {L s : ℕ} : 2 * (L * L) ≤ agSize (S L s) := by
  have hsub : range L ×ˢ range L ⊆ agKeys (S L s) := by
    intro k hk
    obtain ⟨ha, hg⟩ := Finset.mem_product.mp hk
    exact Finset.mem_image.mpr ⟨(k.1, 0, k.2, 0),
      hub_cycle (Finset.mem_range.mp ha) (Finset.mem_range.mp hg), rfl⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_product, Finset.card_range] at hc
  have ha := agSize_ge (S L s)
  omega

theorem N_le (L s : ℕ) : N L s ≤ 4 * (L + L * s) := by
  have h1 : (R1 L s).card ≤ L + L * s := card_union_le'
  have h2 : (R2 L s).card ≤ L + L * s := card_union_le'
  have h3 : (R3 L s).card ≤ L + L * s := card_union_le'
  have h0 : (R0 L s).card ≤ L + L * s := card_union_le'
  unfold N
  omega

/-- Each relation of the instance is two chains. -/
theorem width_le_two (L s : ℕ) : FlatCycles.width (R1 L s) ≤ 2 ∧
    FlatCycles.width (R2 L s) ≤ 2 ∧ FlatCycles.width (R3 L s) ≤ 2 ∧
    FlatCycles.width (R0 L s) ≤ 2 := by
  refine ⟨FlatCycles.width_le ?_, FlatCycles.width_le ?_, FlatCycles.width_le ?_,
    FlatCycles.width_le ?_⟩
  · unfold R1
    refine coveredBy_union (isChain_of_fst _ _ (fun _ _ _ _ _ => le_rfl))
      (isChain_of_snd _ _ (fun p _ q hq h => ?_))
    have hq2 : q.2 < s := Finset.mem_range.mp (Finset.mem_product.mp hq).2
    have h' : L + 1 + p.1 * s + p.2 ≤ L + 1 + q.1 * s + q.2 := h
    exact radix_le (a := p.1) (a' := q.1) (b := p.2) hq2 (by omega)
  · unfold R2
    refine coveredBy_union (isChain_of_snd _ _ (fun _ _ _ _ _ => le_rfl))
      (isChain_of_fst _ _ (fun p _ q hq h => ?_))
    have hq2 : q.2 < s := Finset.mem_range.mp (Finset.mem_product.mp hq).2
    have h' : L + 1 + p.1 * s + p.2 ≤ L + 1 + q.1 * s + q.2 := h
    have := radix_le (a := p.1) (a' := q.1) (b := p.2) hq2 (by omega)
    change L + 1 + p.1 ≤ L + 1 + q.1
    omega
  · unfold R3
    refine coveredBy_union (isChain_of_fst _ _ (fun _ _ _ _ _ => le_rfl))
      (isChain_of_snd _ _ (fun p _ q hq h => ?_))
    have hq2 : q.2 < s := Finset.mem_range.mp (Finset.mem_product.mp hq).2
    have h' : L + 1 + p.1 * s + p.2 ≤ L + 1 + q.1 * s + q.2 := h
    have := radix_le (a := p.1) (a' := q.1) (b := p.2) hq2 (by omega)
    change L + 1 + p.1 ≤ L + 1 + q.1
    omega
  · unfold R0
    refine coveredBy_union (isChain_of_snd _ _ (fun _ _ _ _ _ => le_rfl))
      (isChain_of_fst _ _ (fun p _ q hq h => ?_))
    have hq2 : q.2 < s := Finset.mem_range.mp (Finset.mem_product.mp hq).2
    have h' : L + 1 + p.1 * s + p.2 ≤ L + 1 + q.1 * s + q.2 := h
    exact radix_le (a := p.1) (a' := q.1) (b := p.2) hq2 (by omega)

end Cross

namespace Overlap

/-- `R1 ⊆ alpha × beta` and `R3 ⊆ gamma × delta` of `overlap_instance(L, k)`: `(0, i)` for each
`i < L`, and `(1 + i k + t, i)` for the `k` private values of `i`. -/
def up (L k : ℕ) : Finset (ℕ × ℕ) :=
  (range L).image (fun i => (0, i)) ∪
    (range L ×ˢ range k).image (fun p => (1 + p.1 * k + p.2, p.1))

/-- `R2 ⊆ beta × gamma` and `R0 ⊆ delta × alpha`: `(i, 0)` and `(i, 1 + i k + t)`. -/
def down (L k : ℕ) : Finset (ℕ × ℕ) :=
  (range L).image (fun i => (i, 0)) ∪
    (range L ×ˢ range k).image (fun p => (p.1, 1 + p.1 * k + p.2))

/-- The instance's cycles: alpha `0` and gamma `0` meet every beta and delta `i < L`, and beta
`i` and delta `i` share the private alphas and gammas `1 + i k + t`. -/
abbrev S (L k : ℕ) : Finset Cyc := cycles (up L k) (down L k) (up L k) (down L k)

/-- The instance's tuples. -/
def N (L k : ℕ) : ℕ := (up L k).card + (down L k).card + (up L k).card + (down L k).card

/-- A private value of `i` leads in `up` only to `i`. -/
lemma up_priv {L k i t x : ℕ} (ht : t < k) (h : (1 + i * k + t, x) ∈ up L k) : x = i := by
  unfold up at h
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h
    have : (0 : ℕ) = 1 + i * k + t := congrArg Prod.fst hj
    omega
  · obtain ⟨⟨j, u⟩, hp, hj⟩ := Finset.mem_image.mp h
    have hu : u < k := Finset.mem_range.mp (Finset.mem_product.mp hp).2
    have e1 : 1 + j * k + u = 1 + i * k + t := congrArg Prod.fst hj
    have e2 : j = x := congrArg Prod.snd hj
    have := (radix_inj hu ht (by omega : j * k + u = i * k + t)).1
    omega

/-- A private value of `i` is reached in `down` only from `i`. -/
lemma down_priv {L k i t x : ℕ} (ht : t < k) (h : (x, 1 + i * k + t) ∈ down L k) : x = i := by
  unfold down at h
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h
    have : (0 : ℕ) = 1 + i * k + t := congrArg Prod.snd hj
    omega
  · obtain ⟨⟨j, u⟩, hp, hj⟩ := Finset.mem_image.mp h
    have hu : u < k := Finset.mem_range.mp (Finset.mem_product.mp hp).2
    have e1 : 1 + j * k + u = 1 + i * k + t := congrArg Prod.snd hj
    have e2 : j = x := congrArg Prod.fst hj
    have := (radix_inj hu ht (by omega : j * k + u = i * k + t)).1
    omega

lemma hub_cycle {L k i j : ℕ} (hi : i < L) (hj : j < L) : (0, i, 0, j) ∈ S L k :=
  mem_cycles.mpr ⟨by unfold up; exact mem_left hi, by unfold down; exact mem_left hi,
    by unfold up; exact mem_left hj, by unfold down; exact mem_left hj⟩

lemma pp_cycle {L k i t t' : ℕ} (hi : i < L) (ht : t < k) (ht' : t' < k) :
    (1 + i * k + t, i, 1 + i * k + t', i) ∈ S L k :=
  mem_cycles.mpr ⟨by unfold up; exact mem_right hi ht, by unfold down; exact mem_right hi ht',
    by unfold up; exact mem_right hi ht', by unfold down; exact mem_right hi ht⟩

lemma zp_cycle {L k i t : ℕ} (hi : i < L) (ht : t < k) : (0, i, 1 + i * k + t, i) ∈ S L k :=
  mem_cycles.mpr ⟨by unfold up; exact mem_left hi, by unfold down; exact mem_right hi ht,
    by unfold up; exact mem_right hi ht, by unfold down; exact mem_left hi⟩

lemma pz_cycle {L k i t : ℕ} (hi : i < L) (ht : t < k) : (1 + i * k + t, i, 0, i) ∈ S L k :=
  mem_cycles.mpr ⟨by unfold up; exact mem_right hi ht, by unfold down; exact mem_left hi,
    by unfold up; exact mem_left hi, by unfold down; exact mem_right hi ht⟩

/-- A block whose alpha is private to `i` has only beta `i`. -/
lemma agB_alpha {L k i t g : ℕ} (ht : t < k) : agB (S L k) (1 + i * k + t, g) ⊆ {i} := by
  intro b hb
  obtain ⟨⟨a', b', g', d'⟩, hy, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨hyS, hyk⟩ := Finset.mem_filter.mp hy
  have h1 : a' = 1 + i * k + t := congrArg Prod.fst hyk
  obtain ⟨hr, -, -, -⟩ := mem_cycles.mp hyS
  rw [h1] at hr
  exact Finset.mem_singleton.mpr (up_priv ht hr)

/-- A block whose alpha is private to `i` has only delta `i`. -/
lemma agD_alpha {L k i t g : ℕ} (ht : t < k) : agD (S L k) (1 + i * k + t, g) ⊆ {i} := by
  intro d hd
  obtain ⟨⟨a', b', g', d'⟩, hy, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨hyS, hyk⟩ := Finset.mem_filter.mp hy
  have h1 : a' = 1 + i * k + t := congrArg Prod.fst hyk
  obtain ⟨-, -, -, hr⟩ := mem_cycles.mp hyS
  rw [h1] at hr
  exact Finset.mem_singleton.mpr (down_priv ht hr)

/-- A block whose gamma is private to `i` has only beta `i`. -/
lemma agB_gamma {L k i t a : ℕ} (ht : t < k) : agB (S L k) (a, 1 + i * k + t) ⊆ {i} := by
  intro b hb
  obtain ⟨⟨a', b', g', d'⟩, hy, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨hyS, hyk⟩ := Finset.mem_filter.mp hy
  have h1 : g' = 1 + i * k + t := congrArg Prod.snd hyk
  obtain ⟨-, hr, -, -⟩ := mem_cycles.mp hyS
  rw [h1] at hr
  exact Finset.mem_singleton.mpr (down_priv ht hr)

/-- A block whose gamma is private to `i` has only delta `i`. -/
lemma agD_gamma {L k i t a : ℕ} (ht : t < k) : agD (S L k) (a, 1 + i * k + t) ⊆ {i} := by
  intro d hd
  obtain ⟨⟨a', b', g', d'⟩, hy, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨hyS, hyk⟩ := Finset.mem_filter.mp hy
  have h1 : g' = 1 + i * k + t := congrArg Prod.snd hyk
  obtain ⟨-, -, hr, -⟩ := mem_cycles.mp hyS
  rw [h1] at hr
  exact Finset.mem_singleton.mpr (up_priv ht hr)

/-- With `L ≥ 8` the block `(0, 0)`, of `L` betas by `L` deltas, is big. -/
lemma big00 {L k : ℕ} (hL : 8 ≤ L) : (0, 0) ∈ bigAg (S L k) := by
  have hB : L ≤ (agB (S L k) (0, 0)).card := by
    calc L = (range L).card := (Finset.card_range L).symm
      _ ≤ _ := Finset.card_le_card (fun i hi => Finset.mem_image.mpr ⟨(0, i, 0, 0),
          Finset.mem_filter.mpr ⟨hub_cycle (Finset.mem_range.mp hi) (by omega), rfl⟩, rfl⟩)
  have hD : L ≤ (agD (S L k) (0, 0)).card := by
    calc L = (range L).card := (Finset.card_range L).symm
      _ ≤ _ := Finset.card_le_card (fun i hi => Finset.mem_image.mpr ⟨(0, 0, 0, i),
          Finset.mem_filter.mpr ⟨hub_cycle (by omega) (Finset.mem_range.mp hi), rfl⟩, rfl⟩)
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(0, 0, 0, 0),
    hub_cycle (by omega) (by omega), rfl⟩, big_of_ge (by omega) (by omega)⟩

/-- The shared cell `(0, i, 0, i)` is taken by the block `(0, 0)`. -/
lemma taken_hub {L k i : ℕ} (hL : 8 ≤ L) (hi : i < L) : (0, i, 0, i) ∉ restAg (S L k) := by
  intro h
  apply (Finset.mem_sdiff.mp h).2
  have hx := hub_cycle (k := k) hi hi
  exact Finset.mem_biUnion.mpr ⟨(0, 0), big00 hL, Finset.mem_image.mpr ⟨(i, i),
    Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨hx, rfl⟩, rfl⟩,
      Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨hx, rfl⟩, rfl⟩⟩, rfl⟩⟩

/-- A private cycle of `i` is left flat: its `(alpha, gamma)` block holds one beta and one delta,
and its `(beta, delta)` block `(i, i)` reaches the cell `(0, i, 0, i)`, which the first pass
took. -/
lemma pp_flat {L k i t t' : ℕ} (hL : 8 ≤ L) (hi : i < L) (ht : t < k) (ht' : t' < k) :
    (1 + i * k + t, i, 1 + i * k + t', i) ∈
      restAg (S L k) \ (bigBd (restAg (S L k))).biUnion (bdCells (restAg (S L k))) := by
  have hk : 0 < k := by omega
  have hx := pp_cycle (L := L) hi ht ht'
  have hT := mem_restAg hx (not_bigAg hx (card_le_one_of_sub (agB_alpha ht))
    (card_le_one_of_sub (agD_alpha ht)))
  have hzp := zp_cycle (L := L) hi hk
  have hzpT := mem_restAg hzp (not_bigAg hzp (card_le_one_of_sub (agB_gamma (a := 0) hk))
    (card_le_one_of_sub (agD_gamma (a := 0) hk)))
  have hpz := pz_cycle (L := L) hi hk
  have hpzT := mem_restAg hpz (not_bigAg hpz (card_le_one_of_sub (agB_alpha (g := 0) hk))
    (card_le_one_of_sub (agD_alpha (g := 0) hk)))
  refine mem_restFlat hT (not_bigBd (y := (0, i, 0, i)) ?_ (taken_hub hL hi))
  exact Finset.mem_image.mpr ⟨(0, 0), Finset.mem_product.mpr ⟨mem_bdA hzpT, mem_bdG hpzT⟩, rfl⟩

/-- `big_blocks_first` on the instance with `L ≥ 8` is at least `4 L k^2`: the `L k^2` private
cycles stay flat. -/
theorem bigBlocksFirst_ge {L k : ℕ} (hL : 8 ≤ L) :
    4 * (L * (k * k)) ≤ bigBlocksFirst (S L k) := by
  have hinj : Function.Injective (fun p : ℕ × ℕ × ℕ =>
      ((1 + p.1 * k + p.2.1, p.1, 1 + p.1 * k + p.2.2, p.1) : Cyc)) := by
    intro p q h
    have h2 : p.1 = q.1 := congrArg (fun x : Cyc => x.2.1) h
    have h1 : 1 + p.1 * k + p.2.1 = 1 + q.1 * k + q.2.1 := congrArg (fun x : Cyc => x.1) h
    have h3 : 1 + p.1 * k + p.2.2 = 1 + q.1 * k + q.2.2 :=
      congrArg (fun x : Cyc => x.2.2.1) h
    rw [h2] at h1 h3
    exact Prod.ext h2 (Prod.ext (by omega) (by omega))
  have hsub : (range L ×ˢ range k ×ˢ range k).image (fun p : ℕ × ℕ × ℕ =>
      ((1 + p.1 * k + p.2.1, p.1, 1 + p.1 * k + p.2.2, p.1) : Cyc)) ⊆
      restAg (S L k) \ (bigBd (restAg (S L k))).biUnion (bdCells (restAg (S L k))) := by
    intro x hx
    obtain ⟨⟨i, t, t'⟩, hp, rfl⟩ := Finset.mem_image.mp hx
    simp only [Finset.mem_product, Finset.mem_range] at hp
    exact pp_flat hL hp.1 hp.2.1 hp.2.2
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_product,
    Finset.card_range, Finset.card_range] at hc
  unfold bigBlocksFirst
  omega

theorem N_le (L k : ℕ) : N L k ≤ 4 * (L + L * k) := by
  have h1 : (up L k).card ≤ L + L * k := card_union_le'
  have h2 : (down L k).card ≤ L + L * k := card_union_le'
  unfold N
  omega

/-- Each relation of the instance is two chains. -/
theorem width_le_two (L k : ℕ) :
    FlatCycles.width (up L k) ≤ 2 ∧ FlatCycles.width (down L k) ≤ 2 := by
  refine ⟨FlatCycles.width_le ?_, FlatCycles.width_le ?_⟩
  · unfold up
    refine coveredBy_union (isChain_of_snd _ _ (fun _ _ _ _ _ => le_rfl))
      (isChain_of_fst _ _ (fun p _ q hq h => ?_))
    have hq2 : q.2 < k := Finset.mem_range.mp (Finset.mem_product.mp hq).2
    have h' : 1 + p.1 * k + p.2 ≤ 1 + q.1 * k + q.2 := h
    exact radix_le (a := p.1) (a' := q.1) (b := p.2) hq2 (by omega)
  · unfold down
    refine coveredBy_union (isChain_of_fst _ _ (fun _ _ _ _ _ => le_rfl))
      (isChain_of_snd _ _ (fun p _ q hq h => ?_))
    have hq2 : q.2 < k := Finset.mem_range.mp (Finset.mem_product.mp hq).2
    have h' : 1 + p.1 * k + p.2 ≤ 1 + q.1 * k + q.2 := h
    exact radix_le (a := p.1) (a' := q.1) (b := p.2) hq2 (by omega)

end Overlap

/-- Hubs of one variable, on cycles: `N^2 ≤ 648 betaOnly` on the alpha-gamma hub instance with
`c = 8`. -/
theorem betaOnly_quadratic (m : ℕ) : AGHub.N m 8 ^ 2 ≤ 648 * betaOnly (AGHub.S m 8) := by
  have hN : AGHub.N m 8 ≤ 36 * m := by
    have := AGHub.N_le m 8
    omega
  have h := AGHub.betaOnly_ge (m := m) (c := 8) le_rfl
  calc AGHub.N m 8 ^ 2 = AGHub.N m 8 * AGHub.N m 8 := by ring
    _ ≤ (36 * m) * (36 * m) := Nat.mul_le_mul hN hN
    _ = 648 * (2 * (m * m)) := by ring
    _ ≤ 648 * betaOnly (AGHub.S m 8) := Nat.mul_le_mul_left 648 h

/-- Hubs of one variable, by raw degree: `N^2 ≤ 648` times the partition on the same instance. -/
theorem rawHubs_quadratic (m : ℕ) : AGHub.N m 8 ^ 2 ≤
    648 * hubSplit (AGHub.S m 8) (rawHubs (AGHub.R1 m 8) (AGHub.R2 m 8)) := by
  have hN : AGHub.N m 8 ≤ 36 * m := by
    have := AGHub.N_le m 8
    omega
  have h := AGHub.rawHubs_ge (m := m) (c := 8) le_rfl
  calc AGHub.N m 8 ^ 2 = AGHub.N m 8 * AGHub.N m 8 := by ring
    _ ≤ (36 * m) * (36 * m) := Nat.mul_le_mul hN hN
    _ = 648 * (2 * (m * m)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left 648 h

/-- Alpha hubs before beta hubs: `N^2 ≤ 648 twoLevel` on the cross instance with `s = 8`. -/
theorem twoLevel_quadratic (L : ℕ) : Cross.N L 8 ^ 2 ≤ 648 * twoLevel (Cross.S L 8) := by
  have hN : Cross.N L 8 ≤ 36 * L := by
    have := Cross.N_le L 8
    omega
  have h := Cross.twoLevel_ge (L := L) (s := 8) le_rfl
  calc Cross.N L 8 ^ 2 = Cross.N L 8 * Cross.N L 8 := by ring
    _ ≤ (36 * L) * (36 * L) := Nat.mul_le_mul hN hN
    _ = 648 * (2 * (L * L)) := by ring
    _ ≤ 648 * twoLevel (Cross.S L 8) := Nat.mul_le_mul_left 648 h

/-- Big blocks of one grouping first: `N^2 ≤ 128 bigBlocksFirst` on the overlap instance with
`L = 8`, once `k ≥ 1`. -/
theorem bigBlocksFirst_quadratic {k : ℕ} (hk : 1 ≤ k) :
    Overlap.N 8 k ^ 2 ≤ 128 * bigBlocksFirst (Overlap.S 8 k) := by
  have hN : Overlap.N 8 k ≤ 64 * k := by
    have := Overlap.N_le 8 k
    omega
  have h := Overlap.bigBlocksFirst_ge (L := 8) (k := k) le_rfl
  calc Overlap.N 8 k ^ 2 = Overlap.N 8 k * Overlap.N 8 k := by ring
    _ ≤ (64 * k) * (64 * k) := Nat.mul_le_mul hN hN
    _ = 128 * (4 * (8 * (k * k))) := by ring
    _ ≤ 128 * bigBlocksFirst (Overlap.S 8 k) := Nat.mul_le_mul_left 128 h

/-- No constant `C` bounds `beta_only` by `C N` at width 2. -/
theorem betaOnly_not_linear (C : ℕ) : ∃ m, C * AGHub.N m 8 < betaOnly (AGHub.S m 8) := by
  refine ⟨18 * C + 1, ?_⟩
  have hN : AGHub.N (18 * C + 1) 8 ≤ 36 * (18 * C + 1) := by
    have := AGHub.N_le (18 * C + 1) 8
    omega
  have h := AGHub.betaOnly_ge (m := 18 * C + 1) (c := 8) le_rfl
  calc C * AGHub.N (18 * C + 1) 8 ≤ C * (36 * (18 * C + 1)) := Nat.mul_le_mul_left C hN
    _ < 2 * ((18 * C + 1) * (18 * C + 1)) := by nlinarith
    _ ≤ _ := h

/-- No constant `C` bounds the raw-degree hub partition by `C N` at width 2. -/
theorem rawHubs_not_linear (C : ℕ) : ∃ m, C * AGHub.N m 8 <
    hubSplit (AGHub.S m 8) (rawHubs (AGHub.R1 m 8) (AGHub.R2 m 8)) := by
  refine ⟨18 * C + 1, ?_⟩
  have hN : AGHub.N (18 * C + 1) 8 ≤ 36 * (18 * C + 1) := by
    have := AGHub.N_le (18 * C + 1) 8
    omega
  have h := AGHub.rawHubs_ge (m := 18 * C + 1) (c := 8) le_rfl
  calc C * AGHub.N (18 * C + 1) 8 ≤ C * (36 * (18 * C + 1)) := Nat.mul_le_mul_left C hN
    _ < 2 * ((18 * C + 1) * (18 * C + 1)) := by nlinarith
    _ ≤ _ := h

/-- No constant `C` bounds `two_level` by `C N` at width 2. -/
theorem twoLevel_not_linear (C : ℕ) : ∃ L, C * Cross.N L 8 < twoLevel (Cross.S L 8) := by
  refine ⟨18 * C + 1, ?_⟩
  have hN : Cross.N (18 * C + 1) 8 ≤ 36 * (18 * C + 1) := by
    have := Cross.N_le (18 * C + 1) 8
    omega
  have h := Cross.twoLevel_ge (L := 18 * C + 1) (s := 8) le_rfl
  calc C * Cross.N (18 * C + 1) 8 ≤ C * (36 * (18 * C + 1)) := Nat.mul_le_mul_left C hN
    _ < 2 * ((18 * C + 1) * (18 * C + 1)) := by nlinarith
    _ ≤ _ := h

/-- No constant `C` bounds `big_blocks_first` by `C N` at width 2. -/
theorem bigBlocksFirst_not_linear (C : ℕ) :
    ∃ k, C * Overlap.N 8 k < bigBlocksFirst (Overlap.S 8 k) := by
  refine ⟨C + 1, ?_⟩
  have hN : Overlap.N 8 (C + 1) ≤ 32 * (C + 2) := by
    have := Overlap.N_le 8 (C + 1)
    omega
  have h := Overlap.bigBlocksFirst_ge (L := 8) (k := C + 1) le_rfl
  calc C * Overlap.N 8 (C + 1) ≤ C * (32 * (C + 2)) := Nat.mul_le_mul_left C hN
    _ < 4 * (8 * ((C + 1) * (C + 1))) := by nlinarith
    _ ≤ _ := h

/-- Keying every cycle by one fixed pair is quadratic at width 2: by `(beta, delta)` on the
alpha-gamma hub instance and by `(alpha, gamma)` on the cross instance, each at least `N^2 / 648`
at `c = s = 8`. -/
theorem fixedKey_quadratic (n : ℕ) : AGHub.N n 8 ^ 2 ≤ 648 * bdSize (AGHub.S n 8) ∧
    Cross.N n 8 ^ 2 ≤ 648 * agSize (Cross.S n 8) := by
  have hA : AGHub.N n 8 ≤ 36 * n := by
    have := AGHub.N_le n 8
    omega
  have hC : Cross.N n 8 ≤ 36 * n := by
    have := Cross.N_le n 8
    omega
  have h1 := AGHub.betaDeltaKey_ge (m := n) (c := 8)
  have h2 := Cross.alphaGammaKey_ge (L := n) (s := 8)
  refine ⟨?_, ?_⟩
  · calc AGHub.N n 8 ^ 2 = AGHub.N n 8 * AGHub.N n 8 := by ring
      _ ≤ (36 * n) * (36 * n) := Nat.mul_le_mul hA hA
      _ = 648 * (2 * (n * n)) := by ring
      _ ≤ 648 * bdSize (AGHub.S n 8) := Nat.mul_le_mul_left 648 h1
  · calc Cross.N n 8 ^ 2 = Cross.N n 8 * Cross.N n 8 := by ring
      _ ≤ (36 * n) * (36 * n) := Nat.mul_le_mul hC hC
      _ = 648 * (2 * (n * n)) := by ring
      _ ≤ 648 * agSize (Cross.S n 8) := Nat.mul_le_mul_left 648 h2

end SquarePartition

end BaseMonoidLattice
