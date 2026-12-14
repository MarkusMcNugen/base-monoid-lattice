/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.ShiftFatThin

/-!
# The grouped fat pass on the shift lattice is not `O(w^2 N)`

`docs/MULTI_BASE_LATTICE.md`, O3: grouping a mixed value's in-chains that allow the same
out-chains into one product (`hybrid_value` with `group_pairs`, 'two-phase grouped') does not
rescue the fat pass on R16's shift lattice (`ShiftLattice.lean`). At every threshold in
`highAt_holds`'s range each holder's in-chains allow exactly the first-step chains, so each holder
has one group, and its fat piece pays the backward meeting edges: every meeting value of the
holder's `w^2 (w - 1)` bases enters its backward walk through all `w` of its values of the fourth
domain.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ShiftLattice

open SixDomains

variable {w n s : ℕ}

/-- The value `β + c'' w` of the fourth domain, for a base `β = i + b + c w + (c' + 1) w^2`,
steps to one of holder `i`'s rest starts, and the meeting value `u` of `β` steps to it. -/
lemma x4_steps {i b c c' u c'' : ℕ} (hi : i < n) (hb : b < w) (hc : c < w) (hc' : c' + 1 < w)
    (hu : u < s) (hc'' : c'' < w) :
    (6 * ((i + b + c * w + (c' + 1) * (w * w)) * s + u) + 3,
      6 * (i + b + c * w + (c' + 1) * (w * w) + c'' * w) + 4) ∈ (graph w n s).E ∧
    ∃ a < w, (6 * (i + b + c * w + (c' + 1) * (w * w) + c'' * w) + 4,
      6 * (i / w + w * w + a) + 5) ∈ (graph w n s).E := by
  have hw : 0 < w := by omega
  have hβb := beta_bound hb hc hc'
  generalize hβ : i + b + c * w + (c' + 1) * (w * w) = β
  have hww : w * w ≤ (c' + 1) * (w * w) := Nat.le_mul_of_pos_left (w * w) (by omega)
  have hβ1 : i + w * w ≤ β := by omega
  have hβ2 : β ≤ i + w * w * w := by omega
  have hβz : β < nz w n := by unfold nz nh nb; omega
  have hd1 : i / w + w ≤ β / w := by
    rw [← Nat.add_mul_div_right i w hw]
    exact Nat.div_le_div_right hβ1
  have hd2 : β / w ≤ i / w + w * w := by
    rw [← Nat.add_mul_div_right i (w * w) hw]
    exact Nat.div_le_div_right hβ2
  have hq : (β + c'' * w) / w = β / w + c'' := Nat.add_mul_div_right _ _ hw
  obtain ⟨a, e, ha, he, hae⟩ := exists_ae (I := i / w) (Q := (β + c'' * w) / w) hw
    (by omega) (by omega)
  have hcw'' : c'' * w < w * w := Nat.mul_lt_mul_of_pos_right hc'' hw
  have hq4 : β + c'' * w < nq w n := by unfold nq; omega
  have e4 := t4 (s := s) hq4 he
  rw [hae] at e4
  exact ⟨t3 hβz hu hc'', a, ha, e4⟩

/-- The out-chains a holder's in-chain `a` allows, at every alive set between its kept tuples and
every tuple, at a threshold in `highAt_holds`'s range: exactly the first-step chains. -/
lemma allowedOut_holder {T : ℕ} (hT1 : s + 3 ≤ T) (hT2 : 2 * w + 1 ≤ T) (hT3 : 4 ≤ T)
    (hT4 : T ≤ pad w s + 1) {i : ℕ} (hi : i < n) {A : Finset (ℕ × ℕ)}
    (hA1 : keepH w n s i ⊆ A) (hA2 : A ⊆ (graph w n s).E) {a : ℕ} (ha : a < w) :
    (graph w n s).allowedOut A ((graph w n s).highAt T) (6 * i) (ClosedWalker.fin (w + 1) a) =
      (range w).image (ClosedWalker.fin (w + 1)) := by
  obtain ⟨-, -, h3⟩ := highAt_holds (n := n) (s := s) hT1 hT2 hT3 hT4
  have hw : 0 < w := by omega
  have h0 : 6 * i % 6 = 0 := by omega
  have hi' : 6 * i / 6 = i := by omega
  ext b
  simp only [ChainGraph.allowedOut, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨⟨x, y⟩, ⟨heA, hx⟩, rfl⟩, hnot⟩
    simp only at hx
    subst hx
    have heE := hA2 heA
    have hd := decode (R := rel w n s) heE
    rw [h0, hi'] at hd
    rcases mem_rel0.mp hd.1 with ⟨j, b', e', ⟨⟨hj, hb'⟩, he'⟩, h⟩ | ⟨j, p, ⟨hj, hp⟩, h⟩
    · refine ⟨b', hb', ?_⟩
      rw [chainOf_eq]
      simp only [h0, hi']
      rw [← h, ch0 hj hb' he']
    · exfalso
      have hch : (graph w n s).chainOf (6 * i, y) = ClosedWalker.fin (w + 1) w := by
        rw [chainOf_eq]
        simp only [h0, hi']
        rw [← h, ch0_pad]
      apply hnot
      have hm := ChainGraph.mem_highAt (T := T) (t5 (s := s) hi ha) heE (by
        rw [k5, hch]
        exact le_trans hT4 (localDeg_pad hi ha))
      rw [k5] at hm
      exact hm
  · rintro ⟨b', hb', rfl⟩
    refine ⟨⟨_, ⟨hA1 (mem_keep hw (t0 (e := 0) hi hb' (by norm_num)) (Or.inl rfl)
      (Or.inr (by omega))), rfl⟩, k0 hi hb' (by norm_num)⟩, h3 i _ _ ?_⟩
    change b' % (w + 1) < w
    rw [Nat.mod_eq_of_lt (by omega)]
    exact hb'

/-- A holder's alive in-chains, at every alive set between its kept tuples and every tuple. -/
lemma inChains_holder {i : ℕ} (hi : i < n) {A : Finset (ℕ × ℕ)} (hA1 : keepH w n s i ⊆ A)
    (hA2 : A ⊆ (graph w n s).E) :
    (A.filter (fun e => e.2 = 6 * i)).image (graph w n s).chainOf =
      (range w).image (ClosedWalker.fin (w + 1)) := by
  ext a
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨⟨x, y⟩, ⟨heA, hy⟩, rfl⟩
    simp only at hy
    subst hy
    have heE := hA2 heA
    have hd := decode (R := rel w n s) heE
    have h5 : x % 6 = 5 := by omega
    have hi' : 6 * i / 6 = i := by omega
    rw [h5, hi'] at hd
    obtain ⟨j, a', ⟨-, ha'⟩, h⟩ := mem_rel5.mp hd.1
    refine ⟨a', ha', ?_⟩
    rw [chainOf_eq]
    simp only [h5, hi']
    rw [← h, ch5]
  · rintro ⟨a', ha', rfl⟩
    have hw : 0 < w := by omega
    exact ⟨_, ⟨hA1 (mem_keep hw (t5 hi ha') (Or.inr (by omega)) (Or.inl rfl)), rfl⟩, k5⟩

/-- The meeting value `u` of base `i + b + c w + (c' + 1) w^2` and its value `β + c'' w` of the
fourth domain form a backward meeting edge of holder `i`'s one group, over its kept tuples. -/
lemma mem_gedge {high : Finset (ℕ × Fin (w + 1) × Fin (w + 1))}
    (h2 : ∀ q ∈ high, q.1 % 6 = 0) {i b c c' u c'' : ℕ} (hi : i < n) (hb : b < w) (hc : c < w)
    (hc' : c' + 1 < w) (hu : u < s) (hc'' : c'' < w) :
    (6 * ((i + b + c * w + (c' + 1) * (w * w)) * s + u) + 3,
      6 * (i + b + c * w + (c' + 1) * (w * w) + c'' * w) + 4) ∈
    (keepH w n s i).filter (fun e =>
      e.1 ∈ ChainGraph.pieceMeet (keepH w n s i) (high.image Prod.fst)
        (((range w).image (ClosedWalker.fin (w + 1))).biUnion
          ((graph w n s).fatStarts (keepH w n s i) (6 * i)))
        (((range w).image (ClosedWalker.fin (w + 1))).biUnion
          ((graph w n s).inStarts (keepH w n s i) (6 * i))) ∧
      e.2 ∈ ChainGraph.lstepB (keepH w n s i) (high.image Prod.fst)
        (((range w).image (ClosedWalker.fin (w + 1))).biUnion
          ((graph w n s).inStarts (keepH w n s i) (6 * i))) ∧
      e.2 ∉ high.image Prod.fst) := by
  have hw : 0 < w := by omega
  obtain ⟨e3, a, ha, e4⟩ := x4_steps (s := s) hi hb hc hc' hu hc''
  have hmemw : ∀ {x : ℕ}, x < w → ClosedWalker.fin (w + 1) x ∈
      (range w).image (ClosedWalker.fin (w + 1)) :=
    fun hx => Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr hx, rfl⟩
  have hz := mem_piece (high := high) h2 hi hw hb hc hc' hu
  have hz' := ChainGraph.pieceMeet_mono (Finset.Subset.refl (keepH w n s i))
    (Finset.subset_biUnion_of_mem ((graph w n s).fatStarts (keepH w n s i) (6 * i)) (hmemw hb))
    (Finset.subset_biUnion_of_mem ((graph w n s).inStarts (keepH w n s i) (6 * i)) (hmemw hw))
    hz
  have x5 : 6 * (i / w + w * w + a) + 5 ∈
      ((range w).image (ClosedWalker.fin (w + 1))).biUnion
        ((graph w n s).inStarts (keepH w n s i) (6 * i)) :=
    Finset.mem_biUnion.mpr ⟨_, hmemw ha, Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr
      ⟨mem_keep hw (t5 hi ha) (Or.inr (by omega)) (Or.inl rfl), rfl, k5⟩, rfl⟩⟩
  have x4 : 6 * (i + b + c * w + (c' + 1) * (w * w) + c'' * w) + 4 ∈
      ChainGraph.lstepB (keepH w n s i) (high.image Prod.fst)
        (((range w).image (ClosedWalker.fin (w + 1))).biUnion
          ((graph w n s).inStarts (keepH w n s i) (6 * i))) :=
    Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨mem_keep hw e4 (Or.inr (by omega))
      (Or.inr (by omega)), x5, not_mixed h2 (by omega)⟩, rfl⟩
  exact Finset.mem_filter.mpr ⟨mem_keep hw e3 (Or.inr (by omega)) (Or.inr (by omega)), hz', x4,
    not_mixed h2 (by omega)⟩

/-- Holder `i`'s one group pays at least `w^3 (w - 1) s` backward meeting edges over its kept
tuples. -/
lemma gedges_ge {high : Finset (ℕ × Fin (w + 1) × Fin (w + 1))}
    (h2 : ∀ q ∈ high, q.1 % 6 = 0) {i : ℕ} (hi : i < n) :
    w * w * (w - 1) * s * w ≤ ChainGraph.pieceEdges (keepH w n s i) (high.image Prod.fst)
      (((range w).image (ClosedWalker.fin (w + 1))).biUnion
        ((graph w n s).fatStarts (keepH w n s i) (6 * i)))
      (((range w).image (ClosedWalker.fin (w + 1))).biUnion
        ((graph w n s).inStarts (keepH w n s i) (6 * i))) := by
  rcases Nat.eq_zero_or_pos w with hw | hw
  · subst hw
    simp only [Nat.mul_zero, Nat.zero_mul, Nat.zero_le]
  have hsub : ((((range w ×ˢ range w) ×ˢ range (w - 1)) ×ˢ range s) ×ˢ range w).image
      (fun x => (6 * ((i + x.1.1.1.1 + x.1.1.1.2 * w + (x.1.1.2 + 1) * (w * w)) * s + x.1.2) + 3,
        6 * (i + x.1.1.1.1 + x.1.1.1.2 * w + (x.1.1.2 + 1) * (w * w) + x.2 * w) + 4)) ⊆
      (keepH w n s i).filter (fun e =>
        e.1 ∈ ChainGraph.pieceMeet (keepH w n s i) (high.image Prod.fst)
          (((range w).image (ClosedWalker.fin (w + 1))).biUnion
            ((graph w n s).fatStarts (keepH w n s i) (6 * i)))
          (((range w).image (ClosedWalker.fin (w + 1))).biUnion
            ((graph w n s).inStarts (keepH w n s i) (6 * i))) ∧
        e.2 ∈ ChainGraph.lstepB (keepH w n s i) (high.image Prod.fst)
          (((range w).image (ClosedWalker.fin (w + 1))).biUnion
            ((graph w n s).inStarts (keepH w n s i) (6 * i))) ∧
        e.2 ∉ high.image Prod.fst) := by
    intro p hp
    obtain ⟨⟨⟨⟨⟨b, c⟩, c'⟩, u⟩, c''⟩, hx, rfl⟩ := Finset.mem_image.mp hp
    simp only [Finset.mem_product, Finset.mem_range] at hx
    obtain ⟨⟨⟨⟨hb, hc⟩, hc'⟩, hu⟩, hc''⟩ := hx
    have hc1 : c' < w - 1 := hc'
    have hc3 : c' + 1 < w := by omega
    exact mem_gedge h2 hi hb hc hc3 hu hc''
  have hinj : Set.InjOn (fun x : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
      (6 * ((i + x.1.1.1.1 + x.1.1.1.2 * w + (x.1.1.2 + 1) * (w * w)) * s + x.1.2) + 3,
        6 * (i + x.1.1.1.1 + x.1.1.1.2 * w + (x.1.1.2 + 1) * (w * w) + x.2 * w) + 4))
      ↑((((range w ×ˢ range w) ×ˢ range (w - 1)) ×ˢ range s) ×ˢ range w) := by
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨hz, hq⟩ := hxy
    have h1 : (i + x.1.1.1.1 + x.1.1.1.2 * w + (x.1.1.2 + 1) * (w * w)) * s + x.1.2 =
        (i + y.1.1.1.1 + y.1.1.1.2 * w + (y.1.1.2 + 1) * (w * w)) * s + y.1.2 := by omega
    obtain ⟨h3, h4⟩ := radix_inj hx.1.2 hy.1.2 h1
    have e1 : ((x.1.1.2 + 1) * w + x.1.1.1.2) * w + x.1.1.1.1 =
        x.1.1.1.1 + x.1.1.1.2 * w + (x.1.1.2 + 1) * (w * w) := by ring
    have e2 : ((y.1.1.2 + 1) * w + y.1.1.1.2) * w + y.1.1.1.1 =
        y.1.1.1.1 + y.1.1.1.2 * w + (y.1.1.2 + 1) * (w * w) := by ring
    have h5 : ((x.1.1.2 + 1) * w + x.1.1.1.2) * w + x.1.1.1.1 =
        ((y.1.1.2 + 1) * w + y.1.1.1.2) * w + y.1.1.1.1 := by
      rw [e1, e2]
      omega
    obtain ⟨h6, h7⟩ := radix_inj hx.1.1.1.1 hy.1.1.1.1 h5
    obtain ⟨h8, h9⟩ := radix_inj hx.1.1.1.2 hy.1.1.1.2 h6
    have h10 : x.2 * w = y.2 * w := by omega
    have h11 := Nat.eq_of_mul_eq_mul_right hw h10
    exact Prod.ext (Prod.ext (Prod.ext (Prod.ext h7 h9) (by omega)) h4) h11
  have h := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_product,
    Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range,
    Finset.card_range] at h
  exact h

/-- A holder's grouped cost, at every alive set between its kept tuples and every tuple, at a
threshold in `highAt_holds`'s range, is at least `w^3 (w - 1) s`. -/
lemma groupedCost_ge {T : ℕ} (hT1 : s + 3 ≤ T) (hT2 : 2 * w + 1 ≤ T) (hT3 : 4 ≤ T)
    (hT4 : T ≤ pad w s + 1) {i : ℕ} (hi : i < n) {A : Finset (ℕ × ℕ)}
    (hA1 : keepH w n s i ⊆ A) (hA2 : A ⊆ (graph w n s).E) :
    w * w * (w - 1) * s * w ≤
      (graph w n s).groupedCost A ((graph w n s).highAt T) (6 * i) := by
  rcases Nat.eq_zero_or_pos w with hw0 | hw
  · subst hw0
    simp only [Nat.mul_zero, Nat.zero_mul, Nat.zero_le]
  obtain ⟨h1, h2, -⟩ := highAt_holds (n := n) (s := s) hT1 hT2 hT3 hT4
  have hmix : 6 * i ∈ ((graph w n s).highAt T).image Prod.fst := h1 i hi
  have hK : (range w).image (ClosedWalker.fin (w + 1)) ∈
      (graph w n s).groupKeys A ((graph w n s).highAt T) (6 * i) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨ClosedWalker.fin (w + 1) 0, ?_,
      allowedOut_holder hT1 hT2 hT3 hT4 hi hA1 hA2 hw⟩,
      ⟨ClosedWalker.fin (w + 1) 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hw, rfl⟩⟩⟩
    rw [inChains_holder hi hA1 hA2]
    exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hw, rfl⟩
  have hins : (range w).image (ClosedWalker.fin (w + 1)) ⊆
      (graph w n s).groupIns A ((graph w n s).highAt T) (6 * i)
        ((range w).image (ClosedWalker.fin (w + 1))) := by
    intro a ha
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
    refine Finset.mem_filter.mpr ⟨?_, allowedOut_holder hT1 hT2 hT3 hT4 hi hA1 hA2
      (Finset.mem_range.mp ha')⟩
    rw [inChains_holder hi hA1 hA2]
    exact ha
  unfold ChainGraph.groupedCost
  simp only [hmix, ↓reduceIte]
  have hsingle := Finset.single_le_sum (f := fun K =>
    ChainGraph.pieceEdges A (((graph w n s).highAt T).image Prod.fst)
      (K.biUnion ((graph w n s).fatStarts A (6 * i)))
      (((graph w n s).groupIns A ((graph w n s).highAt T) (6 * i) K).biUnion
        ((graph w n s).inStarts A (6 * i)))) (fun _ _ => Nat.zero_le _) hK
  refine le_trans ?_ hsingle
  refine le_trans (gedges_ge (high := (graph w n s).highAt T) h2 hi) ?_
  exact ChainGraph.pieceEdges_mono hA1
    (Finset.biUnion_mono (fun b _ => ChainGraph.fatStarts_mono hA1 _ b))
    ((Finset.biUnion_mono (fun a _ => ChainGraph.inStarts_mono hA1 _ a)).trans
      (Finset.biUnion_subset_biUnion_of_subset_left _ hins))

/-- The grouped fat pass on the shift lattice: at every threshold `T` in `highAt_holds`'s range,
in any order without repeats, non-increasing in degree and holding every holder, it pays at
least `n w^3 (w - 1) s` backward meeting edges. -/
theorem groupedFat_ge {T : ℕ} (hT1 : s + 3 ≤ T) (hT2 : 2 * w + 1 ≤ T) (hT3 : 4 ≤ T)
    (hT4 : T ≤ pad w s + 1) (order : List ℕ) (hnd : order.Nodup)
    (hsort : order.Pairwise (fun u v => (graph w n s).deg v ≤ (graph w n s).deg u))
    (hall : ∀ i < n, 6 * i ∈ order) :
    n * (w * w * (w - 1) * s * w) ≤
      (graph w n s).groupedFat ((graph w n s).highAt T) order := by
  have hS : ∀ v ∈ (range n).image (fun i => 6 * i),
      v ∈ order ∧ top w s < (graph w n s).deg v := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨hall i (Finset.mem_range.mp hi), deg_holder (Finset.mem_range.mp hi)⟩
  have hsum := (graph w n s).sum_le_foldFrom
    (fun A v => (graph w n s).groupedCost A ((graph w n s).highAt T) v) (top w s) order hnd hsort
    _ hS (fun _ => w * w * (w - 1) * s * w) (by
      intro v hv A' hA1 hA2
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      exact groupedCost_ge hT1 hT2 hT3 hT4 (Finset.mem_range.mp hi) hA1 hA2)
  have hinj : Set.InjOn (fun i => 6 * i) ↑(range n) := by
    intro x _ y _ h
    simp only at h
    omega
  rw [Finset.sum_image hinj, Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
  exact hsum

/-- The grouped fat pass is not `O(W^2 N)` for the cover's `W = w + 1` chains: at the checker's
threshold `4 W`, with `w` meeting values per base and chain, `n ≥ w^3` holders and
`w ≥ 16 C + 8`, it pays more than `C (w + 1)^2 N` backward meeting edges. -/
theorem groupedFat_not_quadratic_4W (C : ℕ) (hw : 16 * C + 8 ≤ w) (hn : w ^ 3 ≤ n)
    (order : List ℕ) (hnd : order.Nodup)
    (hsort : order.Pairwise (fun u v => (graph w n w).deg v ≤ (graph w n w).deg u))
    (hall : ∀ i < n, 6 * i ∈ order) :
    C * (w + 1) ^ 2 * (graph w n w).E.card <
      (graph w n w).groupedFat ((graph w n w).highAt (4 * (w + 1))) order := by
  have hT4 : 4 * (w + 1) ≤ pad w w + 1 := by
    unfold pad top
    nlinarith
  have h1 := quadratic_lt C hw hn
  have h2 := groupedFat_ge (s := w) (T := 4 * (w + 1)) (by omega) (by omega) (by omega) hT4
    order hnd hsort hall
  have e : n * (w * w * (w - 1) * w * w) = n * (w * w * (w * (w - 1) * w)) := by ring
  omega

end ShiftLattice

end BaseMonoidLattice
