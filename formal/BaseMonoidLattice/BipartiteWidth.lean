/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.BandCycles
public import BaseMonoidLattice.SquarePartitions

/-!
# A complete bipartite block has width the smaller side, in any order

`docs/MULTI_BASE_LATTICE.md` twice reads a relation's width off a complete bipartite block it
contains. A block `A ×ˢ B` has width exactly `min |A| |B|` (`width_product`): its rows, or its
columns, are chains (`coveredBy_rows`, `coveredBy_cols`), and the `i`-th smallest value of `A`
with the `i`-th largest of `B` form an antichain that every cover must split
(`le_of_antichain`). Placing the domains in any other order relabels the block by injections and
keeps its width (`width_product_relabel`), and a relation is at least as wide as any block in it
(`width_mono`).

- R18's both-kinds family: in its cluster half, `cluster_instance(2 k, 2^k)`, a value `y1` reaches
  the block of two-step values of its residue mod `4 k - 2` (`ClusterR1.R1`), so the
  `t = ⌈(2^k + 4 k - 3) / (4 k - 2)⌉` values `y1` of residue `0` and their block form a complete
  bipartite block, and the laps of `4 k - 2` values are chains: that `R1` has width exactly `t`
  (`ClusterR1.width_R1`, `ClusterR1.width_bothKinds`), `2, 2, 3, 3, 4` for `k = 2` to `6`
  (`ClusterR1.t_small`), past `2 k + 1` exactly from `k = 10` on (`ClusterR1.lt_t_iff`), and
  `(4 k - 2) t` lies within `8 k` of `2^k` (`ClusterR1.t_rate`). Every relation holding that half
  under any relabeling is at least that wide (`ClusterR1.le_width_union`).
- `w + 2` copies of R9's cluster family glued at the backward hubs and rest starts, each copy with
  its own meeting values (`GluedR9.R3`): every segment's `w (w + 2)` meeting values reach the same
  `w^3` backward hubs, a complete bipartite block, so `R3` is at least `w (w + 2)` wide in any order
  (`GluedR9.le_width_relabel`) and, read in its own order, exactly that wide (`GluedR9.width_R3`):
  `15` and `24` at `w = 3` and `4`.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace Bipartite

open FlatCycles

/-- A cover of a relation covers each part of it. -/
lemma coveredBy_mono {R R' : Finset (ℕ × ℕ)} (h : R ⊆ R') {n : ℕ} (hc : CoveredBy R' n) :
    CoveredBy R n := by
  obtain ⟨chains, hcov, hch⟩ := hc
  exact ⟨chains, h.trans hcov, hch⟩

/-- A relation is at least as wide as each part of it. -/
lemma width_mono {R R' : Finset (ℕ × ℕ)} (h : R ⊆ R') : width R ≤ width R' :=
  width_le (coveredBy_mono h (coveredBy_width R'))

/-- An antichain of `t` tuples needs `t` chains. -/
lemma le_of_antichain {R : Finset (ℕ × ℕ)} {n t : ℕ} (hc : CoveredBy R n) (f : Fin t → ℕ × ℕ)
    (hf : ∀ i, f i ∈ R) (hanti : ∀ i j, Comparable (f i) (f j) → i = j) : t ≤ n := by
  obtain ⟨chains, hcov, hch⟩ := hc
  have hex : ∀ i, ∃ c, f i ∈ chains c := fun i => by
    obtain ⟨c, -, hc⟩ := Finset.mem_biUnion.mp (hcov (hf i))
    exact ⟨c, hc⟩
  let g : Fin t → Fin n := fun i => (hex i).choose
  have hinj : Function.Injective g := by
    intro i j hij
    have hi := (hex i).choose_spec
    have hj := (hex j).choose_spec
    have hij' : (hex i).choose = (hex j).choose := hij
    rw [hij'] at hi
    exact hanti i j (hch _ _ hi _ hj)
  simpa using Fintype.card_le_of_injective g hinj

/-- The rows of `A ×ˢ B`, one per value of `A`, are chains covering it. -/
lemma coveredBy_rows (A B : Finset ℕ) : CoveredBy (A ×ˢ B) A.card := by
  refine ⟨fun i => {((A.equivFin.symm i : A) : ℕ)} ×ˢ B, fun x hx => ?_, fun i p hp q hq => ?_⟩
  · obtain ⟨ha, hb⟩ := Finset.mem_product.mp hx
    refine Finset.mem_biUnion.mpr ⟨A.equivFin ⟨x.1, ha⟩, Finset.mem_univ _, ?_⟩
    rw [Equiv.symm_apply_apply]
    exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr rfl, hb⟩
  · have hp1 := Finset.mem_singleton.mp (Finset.mem_product.mp hp).1
    have hq1 := Finset.mem_singleton.mp (Finset.mem_product.mp hq).1
    rcases le_total p.2 q.2 with h | h
    · exact Or.inl ⟨by rw [hp1, hq1], h⟩
    · exact Or.inr ⟨by rw [hp1, hq1], h⟩

/-- The columns of `A ×ˢ B`, one per value of `B`, are chains covering it. -/
lemma coveredBy_cols (A B : Finset ℕ) : CoveredBy (A ×ˢ B) B.card := by
  refine ⟨fun i => A ×ˢ {((B.equivFin.symm i : B) : ℕ)}, fun x hx => ?_, fun i p hp q hq => ?_⟩
  · obtain ⟨ha, hb⟩ := Finset.mem_product.mp hx
    refine Finset.mem_biUnion.mpr ⟨B.equivFin ⟨x.2, hb⟩, Finset.mem_univ _, ?_⟩
    rw [Equiv.symm_apply_apply]
    exact Finset.mem_product.mpr ⟨ha, Finset.mem_singleton.mpr rfl⟩
  · have hp2 := Finset.mem_singleton.mp (Finset.mem_product.mp hp).2
    have hq2 := Finset.mem_singleton.mp (Finset.mem_product.mp hq).2
    rcases le_total p.1 q.1 with h | h
    · exact Or.inl ⟨h, by rw [hp2, hq2]⟩
    · exact Or.inr ⟨h, by rw [hp2, hq2]⟩

/-- A complete bipartite block has width the smaller of its sides. -/
theorem width_product (A B : Finset ℕ) : width (A ×ˢ B) = min A.card B.card := by
  apply le_antisymm
  · rcases le_total A.card B.card with h | h
    · rw [min_eq_left h]
      exact width_le (coveredBy_rows A B)
    · rw [min_eq_right h]
      exact width_le (coveredBy_cols A B)
  · obtain ⟨t, ht⟩ : ∃ t, t = min A.card B.card := ⟨_, rfl⟩
    rw [← ht]
    have htA : t ≤ A.card := ht ▸ min_le_left _ _
    have htB : t ≤ B.card := ht ▸ min_le_right _ _
    refine le_of_antichain (coveredBy_width _)
      (fun i => (A.orderEmbOfFin rfl ⟨i, by omega⟩, B.orderEmbOfFin rfl ⟨t - 1 - i, by omega⟩))
      (fun i => Finset.mem_product.mpr ⟨Finset.orderEmbOfFin_mem _ _ _,
        Finset.orderEmbOfFin_mem _ _ _⟩) (fun i j h => ?_)
    have hi := i.isLt
    have hj := j.isLt
    unfold Comparable at h
    simp only [OrderEmbedding.le_iff_le, Fin.mk_le_mk] at h
    exact Fin.ext (by omega)

/-- Relabeling the two domains by injections, as placing them in any other order does, keeps
a block's width. -/
theorem width_product_relabel (A B : Finset ℕ) {σ τ : ℕ → ℕ} (hσ : Function.Injective σ)
    (hτ : Function.Injective τ) :
    width ((A ×ˢ B).image (Prod.map σ τ)) = min A.card B.card := by
  have e : (A ×ˢ B).image (Prod.map σ τ) = A.image σ ×ˢ B.image τ := by
    ext x
    rw [Finset.mem_image, Finset.mem_product, Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, b⟩, hab, rfl⟩
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      exact ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩
    · rintro ⟨⟨a, ha, hx1⟩, ⟨b, hb, hx2⟩⟩
      exact ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, Prod.ext hx1 hx2⟩
  rw [e, width_product, Finset.card_image_of_injective _ hσ,
    Finset.card_image_of_injective _ hτ]

end Bipartite

open FlatCycles Bipartite

namespace GluedR9

/-- `R3 ⊆ meeting value × backward hub` of `w + 2` copies of R9's cluster family glued at the
backward hubs and rest starts: in `cluster_instance(w)` meeting value `j w + s` reaches the
backward hubs `j w^3 + x5` for its `w^3` rest starts `x5`; copy `c` moves its meeting values to
`c w^2 + j w + s` and keeps the hubs. -/
def R3 (w : ℕ) : Finset (ℕ × ℕ) :=
  (((range (w + 2) ×ˢ range w) ×ˢ range w) ×ˢ range (w ^ 3)).image
    (fun p => (p.1.1.1 * w ^ 2 + p.1.1.2 * w + p.1.2, p.1.1.2 * w ^ 3 + p.2))

/-- The meeting values of segment `0` over all copies. -/
def Z0 (w : ℕ) : Finset ℕ := (range (w + 2) ×ˢ range w).image (fun q => q.1 * w ^ 2 + q.2)

/-- Segment `0`'s meeting values over all copies reach all its backward hubs. -/
lemma block_sub {w : ℕ} (hw : 1 ≤ w) : Z0 w ×ˢ range (w ^ 3) ⊆ R3 w := by
  intro x hx
  obtain ⟨hz, hx5⟩ := Finset.mem_product.mp hx
  obtain ⟨⟨c, s⟩, hcs, hzx⟩ := Finset.mem_image.mp hz
  obtain ⟨hc, hs⟩ := Finset.mem_product.mp hcs
  refine Finset.mem_image.mpr ⟨(((c, 0), s), x.2), Finset.mem_product.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨hc, Finset.mem_range.mpr (show 0 < w by omega)⟩, hs⟩, hx5⟩, ?_⟩
  refine Prod.ext ?_ ?_
  · change c * w ^ 2 + 0 * w + s = x.1
    rw [← hzx]
    ring
  · change 0 * w ^ 3 + x.2 = x.2
    ring

lemma card_Z0 {w : ℕ} (hw : 1 ≤ w) : (Z0 w).card = (w + 2) * w := by
  unfold Z0
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
  intro p hp q hq h
  have hp2 := Finset.mem_range.mp (Finset.mem_product.mp hp).2
  have hq2 := Finset.mem_range.mp (Finset.mem_product.mp hq).2
  have h' : p.1 * w ^ 2 + p.2 = q.1 * w ^ 2 + q.2 := h
  have hw2 : w ≤ w ^ 2 := by nlinarith
  obtain ⟨e1, e2⟩ := radix_inj (B := w ^ 2) (by omega) (by omega) h'
  exact Prod.ext e1 e2

lemma le_sq_mul {w : ℕ} (hw : 2 ≤ w) : (w + 2) * w ≤ w ^ 3 := by
  have h1 : 2 * w ≤ w * w := Nat.mul_le_mul_right w hw
  have h2 : 2 * (w * w) ≤ w * (w * w) := Nat.mul_le_mul_right (w * w) hw
  calc (w + 2) * w = w * w + 2 * w := by ring
    _ ≤ 2 * (w * w) := by omega
    _ ≤ w * (w * w) := h2
    _ = w ^ 3 := by ring

/-- Read in any order, the glued `R3` is at least `w (w + 2)` wide. -/
theorem le_width_relabel {w : ℕ} (hw : 2 ≤ w) {σ τ : ℕ → ℕ} (hσ : Function.Injective σ)
    (hτ : Function.Injective τ) : (w + 2) * w ≤ width ((R3 w).image (Prod.map σ τ)) := by
  have h := width_mono (Finset.image_subset_image (f := Prod.map σ τ)
    (block_sub (w := w) (by omega)))
  rw [width_product_relabel _ _ hσ hτ, card_Z0 (by omega), Finset.card_range,
    min_eq_left (le_sq_mul hw)] at h
  exact h

/-- Read in its own order, the glued `R3` is exactly `w (w + 2)` wide: the values of each copy
and offset `s` form one chain. -/
theorem width_R3 {w : ℕ} (hw : 2 ≤ w) : width (R3 w) = (w + 2) * w := by
  apply le_antisymm
  · apply width_le
    refine ⟨fun i => (range w ×ˢ range (w ^ 3)).image
      (fun q => (i.val / w * w ^ 2 + q.1 * w + i.val % w, q.1 * w ^ 3 + q.2)), fun x hx => ?_,
      fun i => ?_⟩
    · obtain ⟨⟨⟨⟨c, j⟩, s⟩, x5⟩, hp, rfl⟩ := Finset.mem_image.mp hx
      simp only [Finset.mem_product, Finset.mem_range] at hp
      obtain ⟨⟨⟨hc, hj⟩, hs⟩, hx5⟩ := hp
      have hi : c * w + s < (w + 2) * w := by nlinarith
      refine Finset.mem_biUnion.mpr ⟨⟨c * w + s, hi⟩, Finset.mem_univ _, ?_⟩
      have e1 : (c * w + s) / w = c := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hs, zero_add]
      have e2 : (c * w + s) % w = s := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]
      refine Finset.mem_image.mpr ⟨(j, x5), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hj, Finset.mem_range.mpr hx5⟩, ?_⟩
      change ((c * w + s) / w * w ^ 2 + j * w + (c * w + s) % w, j * w ^ 3 + x5) =
        (c * w ^ 2 + j * w + s, j * w ^ 3 + x5)
      rw [e1, e2]
    · refine SquarePartition.isChain_of_snd _ _ (fun p _ q hq h => ?_)
      have hq2 : q.2 < w ^ 3 := Finset.mem_range.mp (Finset.mem_product.mp hq).2
      have h' : p.1 * w ^ 3 + p.2 ≤ q.1 * w ^ 3 + q.2 := h
      have hpq := SquarePartition.radix_le (a := p.1) (a' := q.1) (b := p.2) hq2 h'
      change i.val / w * w ^ 2 + p.1 * w + i.val % w ≤ i.val / w * w ^ 2 + q.1 * w + i.val % w
      have := Nat.mul_le_mul_right w hpq
      omega
  · have h := width_mono (block_sub (w := w) (by omega))
    rw [width_product, card_Z0 (by omega), Finset.card_range, min_eq_left (le_sq_mul hw)] at h
    exact h

end GluedR9

namespace ClusterR1

/-- `cluster_instance`'s `R1 ⊆ y1 × two-step value`, for `y1c` values `y1`, `band` residues and
`kc` two-step values in blocks of `part`: value `y1` reaches the two-step values from
`(y1 mod band) part` to `part` more, below `kc`. -/
def R1 (y1c band part kc : ℕ) : Finset (ℕ × ℕ) :=
  (range y1c ×ˢ range kc).filter
    (fun p => p.1 % band * part ≤ p.2 ∧ p.2 < p.1 % band * part + part)

/-- The laps: `⌈y1c / band⌉`. -/
def laps (y1c band : ℕ) : ℕ := (y1c + band - 1) / band

/-- The values `y1` of residue `0` reach the whole first block: a complete bipartite block. -/
lemma block_sub {y1c band part kc : ℕ} (hb : 1 ≤ band) (hpk : part ≤ kc) :
    (range (laps y1c band)).image (fun i => i * band) ×ˢ range part ⊆ R1 y1c band part kc := by
  intro x hx
  obtain ⟨hy, hy2⟩ := Finset.mem_product.mp hx
  obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp hy
  have hi' := Finset.mem_range.mp hi
  have hy2' := Finset.mem_range.mp hy2
  have hlt : i * band < y1c := by
    unfold laps at hi'
    have := (Nat.lt_div_iff_mul_lt hb).mp hi'
    omega
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hix ▸ hlt),
    Finset.mem_range.mpr (by omega)⟩, ?_⟩
  rw [← hix, Nat.mul_mod_left]
  omega

/-- The laps of `band` consecutive values `y1` are chains covering `R1`. -/
lemma coveredBy_laps {y1c band part kc : ℕ} (hb : 1 ≤ band) :
    CoveredBy (R1 y1c band part kc) (laps y1c band) := by
  refine ⟨fun L => (R1 y1c band part kc).filter (fun p => p.1 / band = L.val),
    fun x hx => ?_, fun L p hp q hq => ?_⟩
  · have hx1 : x.1 < y1c :=
      Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1
    have hL : x.1 / band < laps y1c band := by
      unfold laps
      rw [Nat.lt_div_iff_mul_lt hb]
      have := Nat.div_mul_le_self x.1 band
      omega
    exact Finset.mem_biUnion.mpr ⟨⟨x.1 / band, hL⟩, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  · obtain ⟨hp, hpL⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq, hqL⟩ := Finset.mem_filter.mp hq
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    have ep := Nat.div_add_mod p.1 band
    have eq := Nat.div_add_mod q.1 band
    rw [hpL] at ep
    rw [hqL] at eq
    rcases lt_trichotomy (p.1 % band) (q.1 % band) with h | h | h
    · have hm : (p.1 % band + 1) * part ≤ q.1 % band * part := Nat.mul_le_mul_right part h
      rw [Nat.add_mul, one_mul] at hm
      exact Or.inl ⟨by omega, by omega⟩
    · have e : p.1 = q.1 := by omega
      rcases le_total p.2 q.2 with h2 | h2
      · exact Or.inl ⟨e.le, h2⟩
      · exact Or.inr ⟨e.ge, h2⟩
    · have hm : (q.1 % band + 1) * part ≤ p.1 % band * part := Nat.mul_le_mul_right part h
      rw [Nat.add_mul, one_mul] at hm
      exact Or.inr ⟨by omega, by omega⟩

lemma card_ys {y1c band : ℕ} (hb : 1 ≤ band) :
    ((range (laps y1c band)).image (fun i => i * band)).card = laps y1c band := by
  rw [Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_right hb h),
    Finset.card_range]

/-- With every block at least the number of laps, `R1` is exactly as wide as its laps. -/
theorem width_R1 {y1c band part kc : ℕ} (hb : 1 ≤ band) (hpart : laps y1c band ≤ part)
    (hpk : part ≤ kc) : width (R1 y1c band part kc) = laps y1c band := by
  apply le_antisymm (width_le (coveredBy_laps hb))
  have h := width_mono (block_sub (y1c := y1c) hb hpk)
  rw [width_product, card_ys hb, Finset.card_range, min_eq_left hpart] at h
  exact h

/-- Every relation holding `R1` under some relabeling of its two domains is at least as wide as
`R1`'s laps. -/
theorem le_width_union {y1c band part kc : ℕ} (hb : 1 ≤ band) (hpart : laps y1c band ≤ part)
    (hpk : part ≤ kc) (S : Finset (ℕ × ℕ)) {σ τ : ℕ → ℕ} (hσ : Function.Injective σ)
    (hτ : Function.Injective τ) :
    laps y1c band ≤ width (S ∪ (R1 y1c band part kc).image (Prod.map σ τ)) := by
  have hsub : ((range (laps y1c band)).image (fun i => i * band) ×ˢ range part).image
      (Prod.map σ τ) ⊆ S ∪ (R1 y1c band part kc).image (Prod.map σ τ) :=
    (Finset.image_subset_image (block_sub hb hpk)).trans Finset.subset_union_right
  have h := width_mono hsub
  rw [width_product_relabel _ _ hσ hτ, card_ys hb, Finset.card_range, min_eq_left hpart] at h
  exact h

/-- R18's both-kinds family's cluster half, `cluster_instance(2 k, 2^k)`: `2^k + 4 k - 3` values
`y1`, `4 k - 2` residues. -/
def y1c (k : ℕ) : ℕ := 2 ^ k + 4 * k - 3

def band (k : ℕ) : ℕ := 4 * k - 2

/-- Its `2 k (4^k - 2 k - 1)` two-step values: `2 k` per set of at least two of its `2 k` chains
(`card_sets`). -/
def kc (k : ℕ) : ℕ := 2 * k * (4 ^ k - 2 * k - 1)

/-- Its blocks: `⌈kc / band⌉`. -/
def part (k : ℕ) : ℕ := (kc k + band k - 1) / band k

/-- The number of `y1` of one residue: `⌈(2^k + 4 k - 3) / (4 k - 2)⌉`. -/
def t (k : ℕ) : ℕ := laps (y1c k) (band k)

/-- The sets of at least two of `w` chains number `2^w - w - 1`. -/
theorem card_sets (w : ℕ) :
    ((Finset.univ : Finset (Finset (Fin w))).filter (fun S => 2 ≤ S.card)).card =
      2 ^ w - w - 1 := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Finset (Fin w)))) (fun S => 2 ≤ S.card)
  have hsmall : ((Finset.univ : Finset (Finset (Fin w))).filter (fun S => ¬ 2 ≤ S.card)).card =
      w + 1 := by
    have e : (Finset.univ : Finset (Finset (Fin w))).filter (fun S => ¬ 2 ≤ S.card) =
        Finset.powersetCard 0 Finset.univ ∪ Finset.powersetCard 1 Finset.univ := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_powersetCard, Finset.subset_univ]
      omega
    rw [e, Finset.card_union_of_disjoint, Finset.card_powersetCard, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, Nat.choose_zero_right, Nat.choose_one_right]
    · ring
    · rw [Finset.disjoint_left]
      intro S h0 h1
      rw [Finset.mem_powersetCard] at h0 h1
      omega
  rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at hsplit
  omega

lemma band_pos {k : ℕ} (hk : 1 ≤ k) : 1 ≤ band k := by
  unfold band
  omega

lemma four_le_pow {k : ℕ} (hk : 2 ≤ k) : 4 ≤ 2 ^ k :=
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk

lemma three_k_le {k : ℕ} (hk : 2 ≤ k) : 3 * k ≤ 2 ^ k + 2 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have := four_le_pow hn
    rw [pow_succ]
    omega

/-- For `k ≥ 2` there are at least as many two-step values as values `y1`. -/
lemma y1c_le_kc {k : ℕ} (hk : 2 ≤ k) : y1c k ≤ kc k := by
  have hP := four_le_pow hk
  have h3 := three_k_le hk
  have e : 4 ^ k = 2 ^ k * 2 ^ k := by
    rw [← mul_pow]
    norm_num
  have hsq : 3 * 2 ^ k + 2 ≤ 2 ^ k * 2 ^ k := by nlinarith
  unfold y1c kc
  rw [e]
  have hin : 2 ^ k + 4 * k - 3 ≤ 2 ^ k * 2 ^ k - 2 * k - 1 := by omega
  have h1 : 2 ^ k * 2 ^ k - 2 * k - 1 ≤ 2 * k * (2 ^ k * 2 ^ k - 2 * k - 1) :=
    Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- For `k ≥ 2` the blocks hold at least the laps. -/
lemma t_le_part {k : ℕ} (hk : 2 ≤ k) : t k ≤ part k := by
  unfold t laps part
  exact Nat.div_le_div_right (by have := y1c_le_kc hk; omega)

/-- `⌈a / b⌉ ≤ a` for `a, b ≥ 1`. -/
lemma div_ceil_le {a b : ℕ} (hb : 1 ≤ b) (ha : 1 ≤ a) : (a + b - 1) / b ≤ a := by
  apply Nat.div_le_of_le_mul
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have e : a' + 1 + (b' + 1) - 1 = a' + b' + 1 := by omega
  rw [e]
  nlinarith

lemma part_le_kc {k : ℕ} (hk : 2 ≤ k) : part k ≤ kc k := by
  have h := y1c_le_kc hk
  have hy : 1 ≤ y1c k := by
    unfold y1c
    have := four_le_pow hk
    omega
  exact div_ceil_le (band_pos (by omega)) (by omega)

/-- The cluster half's `R1` is exactly `t k` wide for `k ≥ 2`. -/
theorem width_bothKinds {k : ℕ} (hk : 2 ≤ k) :
    width (R1 (y1c k) (band k) (part k) (kc k)) = t k :=
  width_R1 (band_pos (by omega)) (t_le_part hk) (part_le_kc hk)

/-- `t k` for `k = 2` to `6`: the widths measured for R1. -/
theorem t_small : t 2 = 2 ∧ t 3 = 2 ∧ t 4 = 3 ∧ t 5 = 3 ∧ t 6 = 4 := by
  unfold t laps y1c band
  norm_num

/-- `2^k` outgrows `8 k^2 - 4 k + 2` from `k = 10` on. -/
lemma pow_ge {k : ℕ} (hk : 10 ≤ k) : 8 * k ^ 2 + 2 ≤ 2 ^ k + 4 * k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith

/-- The block widens `R1` past `2 k + 1` exactly from `k = 10` on. -/
theorem lt_t_iff {k : ℕ} (hk : 2 ≤ k) : 2 * k + 1 < t k ↔ 10 ≤ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have e1 : band (j + 2) = 4 * j + 6 := by
    unfold band
    omega
  have e2 : y1c (j + 2) + band (j + 2) - 1 = 2 ^ (j + 2) + 8 * j + 10 := by
    unfold y1c band
    have := four_le_pow (k := j + 2) (by omega)
    omega
  unfold t laps
  rw [e2, e1, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le (by omega)]
  constructor
  · intro h
    by_contra hlt
    have hj : j < 8 := by omega
    interval_cases j <;> norm_num at h
  · intro h10
    have := pow_ge h10
    nlinarith

/-- `(4 k - 2) t` lies between `2^k` and `2^k + 8 k - 5`: `t` grows as `2^k / (4 k)`. -/
theorem t_rate {k : ℕ} (hk : 1 ≤ k) :
    2 ^ k ≤ (4 * k - 2) * t k ∧ (4 * k - 2) * t k < 2 ^ k + (8 * k - 5) := by
  unfold t laps y1c band
  have hb : 1 ≤ 4 * k - 2 := by omega
  have h1 := Nat.div_mul_le_self (2 ^ k + 4 * k - 3 + (4 * k - 2) - 1) (4 * k - 2)
  have h2 := Nat.lt_div_mul_add (a := 2 ^ k + 4 * k - 3 + (4 * k - 2) - 1) hb
  have h3 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  constructor
  · rw [mul_comm]
    omega
  · rw [mul_comm]
    omega

end ClusterR1

end BaseMonoidLattice
