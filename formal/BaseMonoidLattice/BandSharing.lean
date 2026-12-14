/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.TightSharing
public import BaseMonoidLattice.BandCycles

/-!
# Sharing on bands: `2 w - 1` values list one tuple

`docs/MULTI_BASE_LATTICE.md`, "Sharing": on bands the most values listing one tuple is `2 w - 1`.
The six relations are each the band of width `w` on `m` values (`rels`, `band m w` of
`BandCycles.lean`), read as one chain graph under a chain cover `cov` (`SixDomains.graph`).

A value listing a tuple `e` (`ChainGraph.Lists`) has a tuple into it, thin there, whose first value
is a partner of `e`'s second value `x4`. When every tuple `(x, a)` thin at `a` lies on the lowest
diagonal, `x = a + w - 1`, or in the corner `x + a ≤ w - 2` (`ThinShape`), the values listing `e`
lie in one domain with values from `x4 + 2 - 2 w` to `max x4 (w - 2)` (`lists_mem`), so in every
order at most `2 w - 1` values list `e` (`ncard_lists_le`).

`bandLab` labels `(i, j)` with `min (min i ((i + w - 1 - j) / 2)) (m - 1 - j)`: away from the edges
it pairs the diagonals from the top and leaves the lowest diagonal alone, and it is the cover the
checker's greedy `chain_partition` builds (`GreedyBand.lean`). Its classes are chains
(`bandLab_chain`) and its thin tuples have the shape above (`bandLab_thin`), so under it
(`bandGraph`) at most `2 w - 1` values list a tuple (`ncard_lists_band_le`). When only domain-`0`
values come before each of them, the values listing the tuple `(x4, x4)` of relation `3` are the
domain-`0` values `x4 + 2 - 2 w, …, x4` (`lists_diag`), `2 w - 1` of them once
`2 w - 2 ≤ x4 ≤ m - w` (`ncard_lists_diag`). An injective order non-increasing in degree that
takes values of one degree by domain (`IsCanon`; `canonPos`, degree then domain then value, is
one) does that at every `x4` from `3 w - 3` to `m - w` (`ncard_lists_canon`): an interior value has
the largest degree, `4 w - 2` (`deg_interior`, `deg_le`). So in such an order, once `m ≥ 4 w - 3`,
the most values listing one tuple is exactly `2 w - 1` (`max_lists_canon`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace BandSharing

/-- Six relations, each the band of width `w` on `m` values. -/
abbrev rels (m w : ℕ) : ℕ → Finset (ℕ × ℕ) := fun _ => FlatCycles.band m w

variable {m w : ℕ}

lemma memE {i b c x y : ℕ} (hi : i < 6) (h : (b, c) ∈ FlatCycles.band m w)
    (hx : x = 6 * b + i) (hy : y = 6 * c + (i + 1) % 6) : (x, y) ∈ SixDomains.E (rels m w) := by
  subst hx hy
  exact SixDomains.mem_E_of (R := rels m w) hi h

/-- Every tuple `(x, a)` thin at `a` lies on the lowest diagonal, `x = a + w - 1`, or in the
corner `x + a ≤ w - 2`. -/
def ThinShape (m w : ℕ) (cov : ℕ → ℕ × ℕ → Fin w) : Prop :=
  ∀ r < 6, ∀ x a : ℕ, (x, a) ∈ FlatCycles.band m w →
    (∀ x', (x', a) ∈ FlatCycles.band m w → x' ≠ x → cov r (x', a) ≠ cov r (x, a)) →
    x = a + w - 1 ∨ x + a ≤ w - 2

section Cover

variable {cov : ℕ → ℕ × ℕ → Fin w}
  (hcov : ∀ i < 6, ∀ t ∈ rels m w i, ∀ t' ∈ rels m w i, cov i t = cov i t' → Comparable t t')

/-- A value listing `e` lies three domains back from `e`'s first value, and its value runs from
`x4 + 2 - 2 w` to `max x4 (w - 2)`, `x4` the value of `e`'s second value. -/
lemma lists_mem (hthin : ThinShape m w cov) {pos : ℕ → ℕ} {v : ℕ} {e : ℕ × ℕ}
    (h : (SixDomains.graph cov hcov).Lists pos v e) :
    v % 6 = (e.1 % 6 + 3) % 6 ∧ e.2 / 6 + 2 - 2 * w ≤ v / 6 ∧
      v / 6 ≤ max (e.2 / 6) (w - 2) := by
  obtain ⟨⟨y1, y2, h1, -, h2, h3⟩, ⟨⟨t1, t2⟩, ht, ht2, htF, h4⟩, -⟩ := h
  have d1 := SixDomains.dom_step ((SixDomains.graph cov hcov).live_subset pos v h1)
  have d2 := SixDomains.dom_step ((SixDomains.graph cov hcov).live_subset pos v h2)
  have d3 := SixDomains.dom_step ((SixDomains.graph cov hcov).live_subset pos v h3)
  have hte := (SixDomains.graph cov hcov).live_subset pos v ht
  have ht2' : t2 = v := ht2
  subst ht2'
  have d4 := SixDomains.dom_step hte
  have r4 : (t1 / 6, t2 / 6) ∈ FlatCycles.band m w := SixDomains.raw_mem hte
  have r5 : (e.2 / 6, t1 / 6) ∈ FlatCycles.band m w :=
    SixDomains.raw_mem ((SixDomains.graph cov hcov).live_subset pos t2 h4)
  have hr : t1 % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have hshape := hthin (t1 % 6) hr (t1 / 6) (t2 / 6) r4 (fun x' hx' hne hc => htF
    ⟨(6 * x' + t1 % 6, t2), memE hr hx' rfl (by omega), rfl, fun h => hne (by
      have h' : 6 * x' + t1 % 6 = t1 := h
      omega), by
      rw [SixDomains.chainOf_eq, SixDomains.chainOf_eq]
      have e1 : (6 * x' + t1 % 6) % 6 = t1 % 6 := by omega
      have e2 : (6 * x' + t1 % 6) / 6 = x' := by omega
      simp only [e1, e2]
      exact hc⟩)
  have hb := FlatCycles.mem_band.mp r5
  refine ⟨by omega, by omega, by omega⟩

/-- In every order, at most `2 w - 1` values list one tuple. -/
theorem ncard_lists_le (hthin : ThinShape m w cov) (pos : ℕ → ℕ) (e : ℕ × ℕ) :
    {v | (SixDomains.graph cov hcov).Lists pos v e}.ncard ≤ 2 * w - 1 := by
  have hsub : {v | (SixDomains.graph cov hcov).Lists pos v e} ⊆
      ↑((Icc (e.2 / 6 + 2 - 2 * w) (max (e.2 / 6) (w - 2))).image
        (fun a => 6 * a + (e.1 % 6 + 3) % 6)) := by
    intro v hv
    obtain ⟨h1, h2, h3⟩ := lists_mem hcov hthin hv
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨v / 6, Finset.mem_Icc.mpr ⟨h2, h3⟩, by omega⟩
  calc {v | (SixDomains.graph cov hcov).Lists pos v e}.ncard
      ≤ (↑((Icc (e.2 / 6 + 2 - 2 * w) (max (e.2 / 6) (w - 2))).image
          (fun a => 6 * a + (e.1 % 6 + 3) % 6)) : Set ℕ).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = ((Icc (e.2 / 6 + 2 - 2 * w) (max (e.2 / 6) (w - 2))).image
          (fun a => 6 * a + (e.1 % 6 + 3) % 6)).card := Set.ncard_coe_finset _
    _ ≤ (Icc (e.2 / 6 + 2 - 2 * w) (max (e.2 / 6) (w - 2))).card := Finset.card_image_le
    _ = max (e.2 / 6) (w - 2) + 1 - (e.2 / 6 + 2 - 2 * w) := Nat.card_Icc _ _
    _ ≤ 2 * w - 1 := by omega

end Cover

/-- The chain of `(i, j)`: diagonals paired from the top, `(i + w - 1 - j) / 2`, capped by `i` at
the first rows and by `m - 1 - j` at the last columns. It is the cover the checker's greedy
`chain_partition` builds on the band (`GreedyBand.grun_band`). -/
def bandLab (m w : ℕ) (t : ℕ × ℕ) : ℕ := min (min t.1 ((t.1 + w - 1 - t.2) / 2)) (m - 1 - t.2)

lemma bandLab_lt {t : ℕ × ℕ} (ht : t ∈ FlatCycles.band m w) : bandLab m w t < w := by
  obtain ⟨i, j⟩ := t
  have h := FlatCycles.mem_band.mp ht
  unfold bandLab
  dsimp only
  omega

/-- The greedy cover's classes are chains. -/
lemma bandLab_chain {t t' : ℕ × ℕ} (ht : t ∈ FlatCycles.band m w)
    (ht' : t' ∈ FlatCycles.band m w) (h : bandLab m w t = bandLab m w t') : Comparable t t' := by
  obtain ⟨i, j⟩ := t
  obtain ⟨i', j'⟩ := t'
  have h1 := FlatCycles.mem_band.mp ht
  have h2 := FlatCycles.mem_band.mp ht'
  unfold bandLab at h
  unfold Comparable
  dsimp only at h ⊢
  omega

/-- A tuple thin at its second value under the greedy cover lies on the lowest diagonal or in the
corner: any other tuple `(x, a)` shares its chain with `(x + 1, a)` or `(x - 1, a)`. -/
lemma bandLab_thin {x a : ℕ} (hxa : (x, a) ∈ FlatCycles.band m w)
    (hthin : ∀ x', (x', a) ∈ FlatCycles.band m w → x' ≠ x →
      bandLab m w (x', a) ≠ bandLab m w (x, a)) :
    x = a + w - 1 ∨ x + a ≤ w - 2 := by
  have hb := FlatCycles.mem_band.mp hxa
  by_contra hne
  by_cases hpar : (x + w - 1 - a) % 2 = 0 ∧ x + 1 < m
  · refine hthin (x + 1) (FlatCycles.mem_band.mpr ⟨⟨by omega, by omega⟩, by omega, by omega⟩)
      (by omega) ?_
    unfold bandLab
    dsimp only
    omega
  · refine hthin (x - 1) (FlatCycles.mem_band.mpr ⟨⟨by omega, by omega⟩, by omega, by omega⟩)
      (by omega) ?_
    unfold bandLab
    dsimp only
    omega

/-- The greedy cover as a chain function on the six bands. -/
def bandCov (m w : ℕ) (hw : 0 < w) : ℕ → ℕ × ℕ → Fin w :=
  fun _ t => ⟨min (bandLab m w t) (w - 1), by omega⟩

lemma bandCov_val (hw : 0 < w) (r : ℕ) {t : ℕ × ℕ} (ht : t ∈ FlatCycles.band m w) :
    (bandCov m w hw r t).val = bandLab m w t := by
  have := bandLab_lt ht
  change min (bandLab m w t) (w - 1) = bandLab m w t
  omega

lemma bandCov_eq_iff (hw : 0 < w) (r r' : ℕ) {t t' : ℕ × ℕ} (ht : t ∈ FlatCycles.band m w)
    (ht' : t' ∈ FlatCycles.band m w) :
    bandCov m w hw r t = bandCov m w hw r' t' ↔ bandLab m w t = bandLab m w t' := by
  rw [Fin.ext_iff, bandCov_val hw r ht, bandCov_val hw r' ht']

lemma bandCov_cover (hw : 0 < w) : ∀ i < 6, ∀ t ∈ rels m w i, ∀ t' ∈ rels m w i,
    bandCov m w hw i t = bandCov m w hw i t' → Comparable t t' :=
  fun i _ _ ht _ ht' h => bandLab_chain ht ht' ((bandCov_eq_iff hw i i ht ht').mp h)

lemma bandCov_thinShape (hw : 0 < w) : ThinShape m w (bandCov m w hw) := by
  intro r _ x a hxa hthin
  exact bandLab_thin hxa (fun x' hx' hne h => hthin x' hx' hne
    ((bandCov_eq_iff hw r r hx' hxa).mpr h))

/-- The six bands under the greedy cover. -/
abbrev bandGraph (m w : ℕ) (hw : 0 < w) : ChainGraph ℕ ℕ w :=
  SixDomains.graph (bandCov m w hw) (bandCov_cover hw)

/-- Under the greedy cover, in every order, at most `2 w - 1` values list one tuple. -/
theorem ncard_lists_band_le (hw : 0 < w) (pos : ℕ → ℕ) (e : ℕ × ℕ) :
    {v | (bandGraph m w hw).Lists pos v e}.ncard ≤ 2 * w - 1 :=
  ncard_lists_le (bandCov_cover hw) (bandCov_thinShape hw) pos e

lemma chainOf_band (hw : 0 < w) (e : ℕ × ℕ) :
    (bandGraph m w hw).chainOf e = bandCov m w hw (e.1 % 6) (e.1 / 6, e.2 / 6) := rfl

/-- A tuple with no domain-`0` end but `6 a` is live at `6 a` when only domain-`0` values come
before `6 a`. -/
lemma live_dom0 (hw : 0 < w) {pos : ℕ → ℕ} {a : ℕ}
    (hpos : ∀ u, pos u < pos (6 * a) → u % 6 = 0) {x y : ℕ}
    (hxy : (x, y) ∈ SixDomains.E (rels m w)) (hx : x % 6 = 0 → x = 6 * a)
    (hy : y % 6 = 0 → y = 6 * a) : (x, y) ∈ (bandGraph m w hw).live pos (6 * a) := by
  apply (bandGraph m w hw).mem_live_of hxy
  intro u hu
  have h0 := hpos u hu
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' : u = x := h
    rw [← h'] at hx
    rw [hx h0] at hu
    exact lt_irrefl _ hu
  · have h' : u = y := h
    rw [← h'] at hy
    rw [hy h0] at hu
    exact lt_irrefl _ hu

/-- With only domain-`0` values before `6 a`, the value `6 a` lists the tuple `(x4, x4)` of
relation `3` when `x4 + 2 ≤ a + 2 w`, `a ≤ x4` and `x4 + w ≤ m`: three steps through
`a + w - 1` and `x4` reach it, the first fat at `6 a` beside `(a, a + w - 2)`, and the tuple
`(a + w - 1, a)` of the lowest diagonal is thin at `6 a`. -/
lemma lists_of_dom0 (hw : 2 ≤ w) {pos : ℕ → ℕ} {a x4 : ℕ}
    (hpos : ∀ u, pos u < pos (6 * a) → u % 6 = 0) (h1 : x4 + 2 ≤ a + 2 * w) (h2 : a ≤ x4)
    (h3 : x4 + w ≤ m) :
    (bandGraph m w (by omega)).Lists pos (6 * a) (6 * x4 + 3, 6 * x4 + 4) := by
  have hw0 : 0 < w := by omega
  have b1 : (a, a + w - 1) ∈ FlatCycles.band m w :=
    FlatCycles.mem_band.mpr ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  have b2 : (a, a + w - 2) ∈ FlatCycles.band m w :=
    FlatCycles.mem_band.mpr ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  have b3 : (a + w - 1, x4) ∈ FlatCycles.band m w :=
    FlatCycles.mem_band.mpr ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  have b4 : (x4, x4) ∈ FlatCycles.band m w :=
    FlatCycles.mem_band.mpr ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  have b5 : (a + w - 1, a) ∈ FlatCycles.band m w :=
    FlatCycles.mem_band.mpr ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  have b6 : (x4, a + w - 1) ∈ FlatCycles.band m w :=
    FlatCycles.mem_band.mpr ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  refine ⟨⟨6 * (a + w - 1) + 1, 6 * x4 + 2,
      live_dom0 hw0 hpos (x := 6 * a) (y := 6 * (a + w - 1) + 1)
        (memE (i := 0) (by norm_num) b1 (by omega) (by omega)) (fun _ => rfl) (fun _ => by omega),
      ⟨(6 * a, 6 * (a + w - 2) + 1), memE (i := 0) (by norm_num) b2 (by omega) (by omega), rfl,
        fun h => ?_, ?_⟩,
      live_dom0 hw0 hpos (x := 6 * (a + w - 1) + 1) (y := 6 * x4 + 2)
        (memE (i := 1) (by norm_num) b3 (by omega) (by omega)) (fun _ => by omega)
        (fun _ => by omega),
      live_dom0 hw0 hpos (x := 6 * x4 + 2) (y := 6 * x4 + 3)
        (memE (i := 2) (by norm_num) b4 (by omega) (by omega)) (fun _ => by omega)
        (fun _ => by omega)⟩,
    ⟨(6 * (a + w - 1) + 5, 6 * a),
      live_dom0 hw0 hpos (x := 6 * (a + w - 1) + 5) (y := 6 * a)
        (memE (i := 5) (by norm_num) b5 (by omega) (by omega)) (fun _ => by omega) (fun _ => rfl),
      rfl, ?_,
      live_dom0 hw0 hpos (x := 6 * x4 + 4) (y := 6 * (a + w - 1) + 5)
        (memE (i := 4) (by norm_num) b6 (by omega) (by omega)) (fun _ => by omega)
        (fun _ => by omega)⟩,
    live_dom0 hw0 hpos (x := 6 * x4 + 3) (y := 6 * x4 + 4)
      (memE (i := 3) (by norm_num) b4 (by omega) (by omega)) (fun _ => by omega)
      (fun _ => by omega)⟩
  · have h' : 6 * (a + w - 2) + 1 = 6 * (a + w - 1) + 1 := h
    omega
  · rw [chainOf_band, chainOf_band]
    have e1 : (6 * a) % 6 = 0 := by omega
    have e2 : (6 * a) / 6 = a := by omega
    have e3 : (6 * (a + w - 2) + 1) / 6 = a + w - 2 := by omega
    have e4 : (6 * (a + w - 1) + 1) / 6 = a + w - 1 := by omega
    simp only [e1, e2, e3, e4]
    refine (bandCov_eq_iff hw0 0 0 b2 b1).mpr ?_
    unfold bandLab
    dsimp only
    omega
  · rintro ⟨⟨x, y⟩, he', h2', h1', hc⟩
    have hy : y = 6 * a := h2'
    have hx : x ≠ 6 * (a + w - 1) + 5 := h1'
    subst hy
    have d := SixDomains.dom_step he'
    have e2 : (6 * a) / 6 = a := by omega
    have r : (x / 6, a) ∈ FlatCycles.band m w := by
      have := SixDomains.raw_mem he'
      rw [e2] at this
      exact this
    have hr := FlatCycles.mem_band.mp r
    rw [chainOf_band, chainOf_band] at hc
    have e1 : (6 * (a + w - 1) + 5) / 6 = a + w - 1 := by omega
    simp only [e1, e2] at hc
    have hl := (bandCov_eq_iff hw0 _ _ r b5).mp hc
    unfold bandLab at hl
    dsimp only at hl
    omega

/-- With only domain-`0` values before each of them, the values listing the tuple `(x4, x4)` of
relation `3` are the domain-`0` values from `x4 + 2 - 2 w` to `x4`. -/
theorem lists_diag (hw : 2 ≤ w) {x4 : ℕ} (h1 : w ≤ x4 + 2) (h2 : x4 + w ≤ m) {pos : ℕ → ℕ}
    (hpos : ∀ a, x4 + 2 ≤ a + 2 * w → a ≤ x4 → ∀ u, pos u < pos (6 * a) → u % 6 = 0) :
    {v | (bandGraph m w (by omega)).Lists pos v (6 * x4 + 3, 6 * x4 + 4)} =
      ↑((Icc (x4 + 2 - 2 * w) x4).image (fun a => 6 * a)) := by
  ext v
  rw [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image]
  constructor
  · intro h
    obtain ⟨h0, hlo, hhi⟩ := lists_mem (bandCov_cover (m := m) (by omega))
      (bandCov_thinShape (by omega)) h
    dsimp only at h0 hlo hhi
    exact ⟨v / 6, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp ha
    exact lists_of_dom0 hw (hpos a (by omega) ha2) (by omega) ha2 h2

/-- With only domain-`0` values before each of them, `2 w - 1` values list the tuple `(x4, x4)` of
relation `3` once `2 w - 2 ≤ x4 ≤ m - w`. -/
theorem ncard_lists_diag (hw : 2 ≤ w) {x4 : ℕ} (h1 : 2 * w ≤ x4 + 2) (h2 : x4 + w ≤ m)
    {pos : ℕ → ℕ}
    (hpos : ∀ a, x4 + 2 ≤ a + 2 * w → a ≤ x4 → ∀ u, pos u < pos (6 * a) → u % 6 = 0) :
    {v | (bandGraph m w (by omega)).Lists pos v (6 * x4 + 3, 6 * x4 + 4)}.ncard = 2 * w - 1 := by
  rw [lists_diag hw (by omega) h2 hpos, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left (by norm_num) h),
    Nat.card_Icc]
  omega

/-- A value has at most `2 w - 1` partners after it in the band. -/
lemma card_row_le (m w x : ℕ) :
    ((FlatCycles.band m w).filter (fun t => t.1 = x)).card ≤ 2 * w - 1 := by
  have hsub : (FlatCycles.band m w).filter (fun t => t.1 = x) ⊆
      (Ico (x + 1 - w) (x + w)).image (fun j => (x, j)) := by
    rintro ⟨i, j⟩ h
    rw [Finset.mem_filter] at h
    obtain ⟨hb, hx⟩ := h
    have hb' := FlatCycles.mem_band.mp hb
    have hx' : i = x := hx
    subst hx'
    exact Finset.mem_image.mpr ⟨j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩
  calc ((FlatCycles.band m w).filter (fun t => t.1 = x)).card
      ≤ ((Ico (x + 1 - w) (x + w)).image (fun j => (x, j))).card := Finset.card_le_card hsub
    _ ≤ (Ico (x + 1 - w) (x + w)).card := Finset.card_image_le
    _ = x + w - (x + 1 - w) := Nat.card_Ico _ _
    _ ≤ 2 * w - 1 := by omega

/-- A value has at most `2 w - 1` partners before it in the band. -/
lemma card_col_le (m w x : ℕ) :
    ((FlatCycles.band m w).filter (fun t => t.2 = x)).card ≤ 2 * w - 1 := by
  have hsub : (FlatCycles.band m w).filter (fun t => t.2 = x) ⊆
      (Ico (x + 1 - w) (x + w)).image (fun i => (i, x)) := by
    rintro ⟨i, j⟩ h
    rw [Finset.mem_filter] at h
    obtain ⟨hb, hx⟩ := h
    have hb' := FlatCycles.mem_band.mp hb
    have hx' : j = x := hx
    subst hx'
    exact Finset.mem_image.mpr ⟨i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩
  calc ((FlatCycles.band m w).filter (fun t => t.2 = x)).card
      ≤ ((Ico (x + 1 - w) (x + w)).image (fun i => (i, x))).card := Finset.card_le_card hsub
    _ ≤ (Ico (x + 1 - w) (x + w)).card := Finset.card_image_le
    _ = x + w - (x + 1 - w) := Nat.card_Ico _ _
    _ ≤ 2 * w - 1 := by omega

/-- An interior value has `2 w - 1` partners after it. -/
lemma card_row_eq {x : ℕ} (h1 : w ≤ x + 1) (h2 : x + w ≤ m) :
    ((FlatCycles.band m w).filter (fun t => t.1 = x)).card = 2 * w - 1 := by
  have heq : (FlatCycles.band m w).filter (fun t => t.1 = x) =
      (Ico (x + 1 - w) (x + w)).image (fun j => (x, j)) := by
    ext ⟨i, j⟩
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hb, hx⟩
      have hb' := FlatCycles.mem_band.mp hb
      have hx' : i = x := hx
      subst hx'
      exact ⟨j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩
    · rintro ⟨j', hj', hjj⟩
      rw [Finset.mem_Ico] at hj'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hjj
      exact ⟨FlatCycles.mem_band.mpr ⟨⟨by omega, by omega⟩, by omega, by omega⟩, rfl⟩
  rw [heq, Finset.card_image_of_injective _ (fun j j' h => (Prod.mk.inj h).2), Nat.card_Ico]
  omega

/-- An interior value has `2 w - 1` partners before it. -/
lemma card_col_eq {x : ℕ} (h1 : w ≤ x + 1) (h2 : x + w ≤ m) :
    ((FlatCycles.band m w).filter (fun t => t.2 = x)).card = 2 * w - 1 := by
  have heq : (FlatCycles.band m w).filter (fun t => t.2 = x) =
      (Ico (x + 1 - w) (x + w)).image (fun i => (i, x)) := by
    ext ⟨i, j⟩
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hb, hx⟩
      have hb' := FlatCycles.mem_band.mp hb
      have hx' : j = x := hx
      subst hx'
      exact ⟨i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩
    · rintro ⟨i', hi', hii⟩
      rw [Finset.mem_Ico] at hi'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hii
      exact ⟨FlatCycles.mem_band.mpr ⟨⟨by omega, by omega⟩, by omega, by omega⟩, rfl⟩
  rw [heq, Finset.card_image_of_injective _ (fun i i' h => (Prod.mk.inj h).1), Nat.card_Ico]
  omega

lemma deg_eq (hw : 0 < w) (v : ℕ) : (bandGraph m w hw).deg v =
    ((FlatCycles.band m w).filter (fun t => t.1 = v / 6)).card +
      ((FlatCycles.band m w).filter (fun t => t.2 = v / 6)).card := by
  unfold ChainGraph.deg
  rw [SixDomains.outdeg_eq, SixDomains.indeg_eq]

/-- No value has degree above `4 w - 2`. -/
lemma deg_le (hw : 0 < w) (v : ℕ) : (bandGraph m w hw).deg v ≤ 4 * w - 2 := by
  rw [deg_eq]
  have := card_row_le m w (v / 6)
  have := card_col_le m w (v / 6)
  omega

/-- An interior value of domain `0` has degree `4 w - 2`. -/
lemma deg_interior (hw : 0 < w) {a : ℕ} (h1 : w ≤ a + 1) (h2 : a + w ≤ m) :
    (bandGraph m w hw).deg (6 * a) = 4 * w - 2 := by
  rw [deg_eq, show 6 * a / 6 = a by omega, card_row_eq h1 h2, card_col_eq h1 h2]
  omega

/-- A value past the bands has no tuple. -/
lemma deg_far (hw : 0 < w) {v : ℕ} (hv : 6 * m ≤ v) : (bandGraph m w hw).deg v = 0 := by
  rw [deg_eq]
  have e1 : (FlatCycles.band m w).filter (fun t => t.1 = v / 6) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro ⟨i, j⟩ h hi
    have := FlatCycles.mem_band.mp h
    have hi' : i = v / 6 := hi
    omega
  have e2 : (FlatCycles.band m w).filter (fun t => t.2 = v / 6) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro ⟨i, j⟩ h hj
    have := FlatCycles.mem_band.mp h
    have hj' : j = v / 6 := hj
    omega
  rw [e1, e2, Finset.card_empty]

/-- Every value of the bands has a tuple. -/
lemma deg_pos (hw : 0 < w) {v : ℕ} (hv : v < 6 * m) : 0 < (bandGraph m w hw).deg v := by
  rw [deg_eq]
  have : 0 < ((FlatCycles.band m w).filter (fun t => t.1 = v / 6)).card :=
    Finset.card_pos.mpr ⟨(v / 6, v / 6), Finset.mem_filter.mpr
      ⟨FlatCycles.mem_band.mpr ⟨⟨by omega, by omega⟩, by omega, by omega⟩, rfl⟩⟩
  omega

/-- `pos` takes the values injectively, in non-increasing degree, and values of one positive degree
by domain, as the checker's canonical order does. -/
def IsCanon (m w : ℕ) (hw : 0 < w) (pos : ℕ → ℕ) : Prop :=
  Function.Injective pos ∧
    (∀ u v, pos u < pos v → (bandGraph m w hw).deg v ≤ (bandGraph m w hw).deg u) ∧
    ∀ u v, (bandGraph m w hw).deg u = (bandGraph m w hw).deg v →
      0 < (bandGraph m w hw).deg u → u % 6 < v % 6 → pos u < pos v

/-- In such an order only domain-`0` values come before an interior value of domain `0`: it has
the largest degree, and domain `0` comes first among values of one degree. -/
lemma canon_before (hw : 0 < w) {pos : ℕ → ℕ} (ho : IsCanon m w hw pos) {a : ℕ}
    (h1 : w ≤ a + 1) (h2 : a + w ≤ m) {u : ℕ} (hu : pos u < pos (6 * a)) : u % 6 = 0 := by
  by_contra hne
  have hd := ho.2.1 u (6 * a) hu
  have hmax := deg_le (m := m) hw u
  have hint := deg_interior hw h1 h2
  have := ho.2.2 (6 * a) u (by omega) (by omega) (by omega)
  omega

/-- The checker's order: degree first, then domain, then value. -/
def canonPos (m w : ℕ) (hw : 0 < w) (u : ℕ) : ℕ :=
  if u < 6 * m then ((4 * w - 2 - (bandGraph m w hw).deg u) * 6 + u % 6) * m + u / 6
  else 24 * w * m + u

lemma canonPos_lt (hw : 0 < w) {u : ℕ} (hu : u < 6 * m) :
    canonPos m w hw u = ((4 * w - 2 - (bandGraph m w hw).deg u) * 6 + u % 6) * m + u / 6 := by
  simp only [canonPos, hu, ↓reduceIte]

lemma canonPos_ge (hw : 0 < w) {u : ℕ} (hu : 6 * m ≤ u) : canonPos m w hw u = 24 * w * m + u := by
  have h : ¬ u < 6 * m := by omega
  simp only [canonPos, h, ↓reduceIte]

/-- The checker's order is such an order. -/
theorem canonPos_isCanon (hw : 0 < w) : IsCanon m w hw (canonPos m w hw) := by
  have top : ∀ u, u < 6 * m → canonPos m w hw u < 24 * w * m := by
    intro u hu
    rw [canonPos_lt hw hu]
    have hd := deg_le (m := m) hw u
    have := radix_lt (B := m) (b' := 0) (show u / 6 < m by omega)
      (show (4 * w - 2 - (bandGraph m w hw).deg u) * 6 + u % 6 < 24 * w by omega)
    exact lt_of_lt_of_eq this (Nat.add_zero _)
  refine ⟨fun u v h => ?_, fun u v h => ?_, fun u v hd hpos huv => ?_⟩
  · rcases Nat.lt_or_ge u (6 * m) with hu | hu <;> rcases Nat.lt_or_ge v (6 * m) with hv | hv
    · rw [canonPos_lt hw hu, canonPos_lt hw hv] at h
      obtain ⟨h1, h2⟩ := radix_inj (show u / 6 < m by omega) (show v / 6 < m by omega) h
      omega
    · have := top u hu
      rw [canonPos_ge hw hv] at h
      omega
    · have := top v hv
      rw [canonPos_ge hw hu] at h
      omega
    · rw [canonPos_ge hw hu, canonPos_ge hw hv] at h
      omega
  · rcases Nat.lt_or_ge u (6 * m) with hu | hu <;> rcases Nat.lt_or_ge v (6 * m) with hv | hv
    · rw [canonPos_lt hw hu, canonPos_lt hw hv] at h
      by_contra hlt
      have hd := deg_le (m := m) hw v
      have := radix_lt (B := m) (b' := u / 6) (show v / 6 < m by omega)
        (show (4 * w - 2 - (bandGraph m w hw).deg v) * 6 + v % 6 <
          (4 * w - 2 - (bandGraph m w hw).deg u) * 6 + u % 6 by omega)
      omega
    · rw [deg_far hw hv]
      exact Nat.zero_le _
    · have := top v hv
      rw [canonPos_ge hw hu] at h
      omega
    · rw [deg_far hw hv]
      exact Nat.zero_le _
  · have hu : u < 6 * m := by
      by_contra h
      rw [deg_far hw (v := u) (by omega)] at hpos
      omega
    have hv : v < 6 * m := by
      by_contra h
      rw [deg_far hw (v := v) (by omega)] at hd
      omega
    rw [canonPos_lt hw hu, canonPos_lt hw hv, hd]
    exact radix_lt (show u / 6 < m by omega) (by omega)

/-- In such an order the tuple `(x4, x4)` of relation `3` is listed by exactly `2 w - 1` values
whenever `3 w - 3 ≤ x4 ≤ m - w`. -/
theorem ncard_lists_canon (hw : 2 ≤ w) {pos : ℕ → ℕ} (ho : IsCanon m w (by omega) pos) {x4 : ℕ}
    (h1 : 3 * w ≤ x4 + 3) (h2 : x4 + w ≤ m) :
    {v | (bandGraph m w (by omega)).Lists pos v (6 * x4 + 3, 6 * x4 + 4)}.ncard = 2 * w - 1 :=
  ncard_lists_diag hw (by omega) h2 (fun a ha1 ha2 u hu =>
    canon_before (by omega) ho (by omega) (by omega) hu)

/-- In such an order, on bands with `m ≥ 4 w - 3`, the most values listing one tuple is exactly
`2 w - 1`. -/
theorem max_lists_canon (hw : 2 ≤ w) (hm : 4 * w ≤ m + 3) {pos : ℕ → ℕ}
    (ho : IsCanon m w (by omega) pos) :
    (∀ e, {v | (bandGraph m w (by omega)).Lists pos v e}.ncard ≤ 2 * w - 1) ∧
      ∃ e, {v | (bandGraph m w (by omega)).Lists pos v e}.ncard = 2 * w - 1 :=
  ⟨ncard_lists_band_le (by omega) pos,
    ⟨(6 * (3 * w - 3) + 3, 6 * (3 * w - 3) + 4), ncard_lists_canon hw ho (by omega) (by omega)⟩⟩

end BandSharing

end BaseMonoidLattice
