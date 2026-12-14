/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.ShiftLattice
public import BaseMonoidLattice.CheckerSize

/-!
# The fat-thin order on the shift lattice is not `O(w^2 N)`

`docs/MULTI_BASE_LATTICE.md`, O3: on R16's shift lattice (`ShiftLattice.lean`) the fat-thin order
of `fat_thin_value` in `tools/multi_base/multi_base_hexagon_fat.py` (`checkerSize` of
`CheckerSize.lean`) is not `O(w^2 N)` either. In an order non-increasing in degree the holders
come first; each holder's fat piece pays one per backward meeting edge, and each meeting value of
a base `i + b + c w + (c' + 1) w^2` enters holder `i`'s backward walk through all `w` of its
values `β + c'' w` of the fourth domain. A holder's degree is at most `3 w` plus its padding
(`out0_le`, `in0_le`, `deg_holder_le`), so with `3 w - 3` meeting values per base and chain those
edges are at least a fifth of Theorem G's `w D d(v)` term, `D = w^2` (`wDd_attained`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

variable {V : Type*} [LinearOrder V]

/-- A product's charge counts its backward meeting edges. -/
lemma bwdMeet_le_productSize (L : Finset (V × V)) (F0 B0 : Finset V) :
    (L.filter (fun e => e.1 ∈ meetZ L F0 B0 ∧ e.2 ∈ bwd1 L B0)).card ≤ productSize L F0 B0 := by
  by_cases hm : meetZ L F0 B0 = ∅
  · have h0 : ∀ e ∈ L, ¬ (e.1 ∈ meetZ L F0 B0 ∧ e.2 ∈ bwd1 L B0) := by
      intro e _ h
      rw [hm] at h
      exact Finset.notMem_empty _ h.1
    rw [Finset.filter_false_of_mem h0, Finset.card_empty]
    exact Nat.zero_le _
  · rw [productSize_of_ne hm]
    omega

variable {ι : Type*} [DecidableEq ι] {w : ℕ} (G : ChainGraph V ι w)

lemma productSize_le_pieceSize (pos : V → ℕ) (v : V) :
    productSize (G.live pos v) (G.fatFwd pos v) (G.allBwd pos v) ≤ G.pieceSize pos v := by
  unfold pieceSize
  omega

/-- The fat-thin value pays at least the pieces of any values of its support. -/
lemma sum_pieceSize_le (pos pos' : V → ℕ) {S : Finset V} (hS : S ⊆ G.support) :
    ∑ v ∈ S, G.pieceSize pos v ≤ G.checkerSize pos pos' := by
  unfold checkerSize
  have h := Finset.sum_le_sum_of_subset_of_nonneg hS
    (f := fun v => G.pieceSize pos v) (fun _ _ _ => Nat.zero_le _)
  omega

end ChainGraph

namespace ShiftLattice

open SixDomains

variable {w n s : ℕ}

/-- A value `Q` of the fourth domain's runs from `I + w` to `I + w^2 + w - 1` reaches one of the
rest starts `I + w^2 + a`, `a < w`, as `Q + e w` with `e < w`. -/
lemma exists_ae {I Q : ℕ} (hw : 0 < w) (h1 : I + w ≤ Q) (h2 : Q ≤ I + w * w + (w - 1)) :
    ∃ a e, a < w ∧ e < w ∧ Q + e * w = I + w * w + a := by
  by_cases hQ : I + w * w ≤ Q
  · exact ⟨Q - (I + w * w), 0, by omega, hw, by omega⟩
  · have hle : (I + w * w - Q + w - 1) / w * w ≤ I + w * w - Q + w - 1 :=
      Nat.div_mul_le_self _ _
    have hlt : I + w * w - Q + w - 1 < (I + w * w - Q + w - 1) / w * w + w :=
      Nat.lt_div_mul_add hw
    have he : (I + w * w - Q + w - 1) / w < w := by
      by_contra hcon
      have : w * w ≤ (I + w * w - Q + w - 1) / w * w := Nat.mul_le_mul_right w (by omega)
      omega
    exact ⟨(I + w * w - Q + w - 1) / w * w - (I + w * w - Q), (I + w * w - Q + w - 1) / w,
      by omega, he, by omega⟩

/-- In an order non-increasing in degree, a holder's turn sees every tuple with no other value of
the holders' domain. -/
lemma mem_live_holder (hw : 0 < w) {pos : ℕ → ℕ}
    (hpos : ∀ u v, pos u < pos v → (graph w n s).deg v ≤ (graph w n s).deg u) {i : ℕ}
    (hi : i < n) {e : ℕ × ℕ} (he : e ∈ (graph w n s).E) (h1 : e.1 = 6 * i ∨ e.1 % 6 ≠ 0)
    (h2 : e.2 = 6 * i ∨ e.2 % 6 ≠ 0) : e ∈ (graph w n s).live pos (6 * i) := by
  rw [ChainGraph.mem_live]
  refine ⟨he, fun u hu hfat => ?_⟩
  have hdeg := hpos u (6 * i) hu
  have hu0 : u % 6 = 0 := by
    by_contra hne
    have h3 := deg_le (n := n) (s := s) hw hne
    have h4 := deg_holder (w := w) (s := s) hi
    omega
  rcases hfat with ⟨h, -⟩ | ⟨h, -⟩
  · rcases h1 with h' | h'
    · rw [h'] at h
      rw [← h] at hu
      exact lt_irrefl _ hu
    · rw [h] at h'
      exact h' hu0
  · rcases h2 with h' | h'
    · rw [h'] at h
      rw [← h] at hu
      exact lt_irrefl _ hu
    · rw [h] at h'
      exact h' hu0

section Edges

variable {pos : ℕ → ℕ}
  (hpos : ∀ u v, pos u < pos v → (graph w n s).deg v ≤ (graph w n s).deg u)

include hpos in
/-- The tuple from the meeting value `u` of base `β = i + b + c w + (c' + 1) w^2` to the value
`β + c'' w` of the fourth domain is a backward meeting edge of holder `i`'s fat piece. -/
lemma mem_edge {i b c c' u c'' : ℕ} (hi : i < n) (hb : b < w) (hc : c < w)
    (hc' : c' + 1 < w) (hu : u < s) (hc'' : c'' < w) :
    (6 * ((i + b + c * w + (c' + 1) * (w * w)) * s + u) + 3,
      6 * (i + b + c * w + (c' + 1) * (w * w) + c'' * w) + 4) ∈
    ((graph w n s).live pos (6 * i)).filter (fun e =>
      e.1 ∈ ChainGraph.meetZ ((graph w n s).live pos (6 * i)) ((graph w n s).fatFwd pos (6 * i))
        ((graph w n s).allBwd pos (6 * i)) ∧
      e.2 ∈ ChainGraph.bwd1 ((graph w n s).live pos (6 * i))
        ((graph w n s).allBwd pos (6 * i))) := by
  have hw : 0 < w := by omega
  have hβb := beta_bound hb hc hc'
  have hcw : c * w < w * w := Nat.mul_lt_mul_of_pos_right hc hw
  have y0 : 6 * (2 * (i + b) + 0) + 1 ∈ (graph w n s).fatFwd pos (6 * i) := by
    rw [(graph w n s).mem_fatFwd]
    refine ⟨mem_live_holder hw hpos hi (t0 hi hb (by norm_num)) (Or.inl rfl)
      (Or.inr (by omega)), (6 * i, 6 * (2 * (i + b) + 1) + 1), t0 hi hb (by norm_num), rfl,
      (by dsimp only; omega), ?_⟩
    exact (k0 (e := 1) hi hb (by norm_num)).trans (k0 (e := 0) hi hb (by norm_num)).symm
  have hub : 6 * (i + b + c * w) + 2 ∈ ChainGraph.fwd1 ((graph w n s).live pos (6 * i))
      ((graph w n s).fatFwd pos (6 * i)) :=
    ChainGraph.mem_fwd1.mpr ⟨_, y0, mem_live_holder hw hpos hi
      (t1 (k := i + b) (by unfold nb; omega) (by norm_num) hc) (Or.inr (by omega))
      (Or.inr (by omega))⟩
  have zF : 6 * ((i + b + c * w + (c' + 1) * (w * w)) * s + u) + 3 ∈
      ChainGraph.fwd1 ((graph w n s).live pos (6 * i))
        (ChainGraph.fwd1 ((graph w n s).live pos (6 * i)) ((graph w n s).fatFwd pos (6 * i))) :=
    ChainGraph.mem_fwd1.mpr ⟨_, hub, mem_live_holder hw hpos hi
      (t2 (m := i + b + c * w) (by unfold nh nb; omega) hc' hu) (Or.inr (by omega))
      (Or.inr (by omega))⟩
  generalize hβ : i + b + c * w + (c' + 1) * (w * w) = β at zF ⊢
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
  have x5 : 6 * (i / w + w * w + a) + 5 ∈ (graph w n s).allBwd pos (6 * i) :=
    (graph w n s).mem_allBwd.mpr
      (mem_live_holder hw hpos hi (t5 hi ha) (Or.inr (by omega)) (Or.inl rfl))
  have x4 : 6 * (β + c'' * w) + 4 ∈ ChainGraph.bwd1 ((graph w n s).live pos (6 * i))
      ((graph w n s).allBwd pos (6 * i)) :=
    ChainGraph.mem_bwd1.mpr ⟨_, x5, mem_live_holder hw hpos hi e4 (Or.inr (by omega))
      (Or.inr (by omega))⟩
  have edge : (6 * (β * s + u) + 3, 6 * (β + c'' * w) + 4) ∈ (graph w n s).live pos (6 * i) :=
    mem_live_holder hw hpos hi (t3 hβz hu hc'') (Or.inr (by omega)) (Or.inr (by omega))
  have zB : 6 * (β * s + u) + 3 ∈ ChainGraph.bwd1 ((graph w n s).live pos (6 * i))
      (ChainGraph.bwd1 ((graph w n s).live pos (6 * i)) ((graph w n s).allBwd pos (6 * i))) :=
    ChainGraph.mem_bwd1.mpr ⟨_, x4, edge⟩
  exact Finset.mem_filter.mpr ⟨edge, Finset.mem_inter.mpr ⟨zF, zB⟩, x4⟩

include hpos in
/-- Holder `i`'s fat piece has at least `w^3 (w - 1) s` backward meeting edges. -/
lemma edges_ge {i : ℕ} (hi : i < n) :
    w * w * (w - 1) * s * w ≤ (((graph w n s).live pos (6 * i)).filter (fun e =>
      e.1 ∈ ChainGraph.meetZ ((graph w n s).live pos (6 * i)) ((graph w n s).fatFwd pos (6 * i))
        ((graph w n s).allBwd pos (6 * i)) ∧
      e.2 ∈ ChainGraph.bwd1 ((graph w n s).live pos (6 * i))
        ((graph w n s).allBwd pos (6 * i)))).card := by
  have hsub : ((((range w ×ˢ range w) ×ˢ range (w - 1)) ×ˢ range s) ×ˢ range w).image
      (fun x => (6 * ((i + x.1.1.1.1 + x.1.1.1.2 * w + (x.1.1.2 + 1) * (w * w)) * s + x.1.2) + 3,
        6 * (i + x.1.1.1.1 + x.1.1.1.2 * w + (x.1.1.2 + 1) * (w * w) + x.2 * w) + 4)) ⊆
      ((graph w n s).live pos (6 * i)).filter (fun e =>
        e.1 ∈ ChainGraph.meetZ ((graph w n s).live pos (6 * i))
          ((graph w n s).fatFwd pos (6 * i)) ((graph w n s).allBwd pos (6 * i)) ∧
        e.2 ∈ ChainGraph.bwd1 ((graph w n s).live pos (6 * i))
          ((graph w n s).allBwd pos (6 * i))) := by
    intro p hp
    obtain ⟨⟨⟨⟨⟨b, c⟩, c'⟩, u⟩, c''⟩, hx, rfl⟩ := Finset.mem_image.mp hp
    simp only [Finset.mem_product, Finset.mem_range] at hx
    obtain ⟨⟨⟨⟨hb, hc⟩, hc'⟩, hu⟩, hc''⟩ := hx
    have hc1 : c' < w - 1 := hc'
    have hc3 : c' + 1 < w := by omega
    exact mem_edge hpos hi hb hc hc3 hu hc''
  have hw : 0 < w ∨ w = 0 := by omega
  rcases hw with hw | hw
  · have hinj : Set.InjOn (fun x : (((ℕ × ℕ) × ℕ) × ℕ) × ℕ =>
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
    rwa [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_product,
      Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range,
      Finset.card_range] at h
  · subst hw
    simp only [Nat.mul_zero, Nat.zero_le]

include hpos in
/-- A holder pays at least `w^3 (w - 1) s` in the fat-thin order. -/
lemma pieceSize_ge {i : ℕ} (hi : i < n) :
    w * w * (w - 1) * s * w ≤ (graph w n s).pieceSize pos (6 * i) :=
  le_trans (edges_ge hpos hi) (le_trans (ChainGraph.bwdMeet_le_productSize _ _ _)
    ((graph w n s).productSize_le_pieceSize pos (6 * i)))

end Edges

/-- The fat-thin order on the shift lattice: in any order non-increasing in degree, with any
order for the remainder, the fat-thin value is at least `n w^3 (w - 1) s`. -/
theorem checkerSize_ge {pos : ℕ → ℕ}
    (hpos : ∀ u v, pos u < pos v → (graph w n s).deg v ≤ (graph w n s).deg u) (pos' : ℕ → ℕ) :
    n * (w * w * (w - 1) * s * w) ≤ (graph w n s).checkerSize pos pos' := by
  have hS : (range n).image (fun i => 6 * i) ⊆ (graph w n s).support := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    have hi' := Finset.mem_range.mp hi
    rcases Nat.eq_zero_or_pos w with hw | hw
    · subst hw
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨_, t0p (w := 0) (s := s) (p := 0) hi' (by unfold pad; omega), rfl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨_, t0 (s := s) (e := 0) hi' hw (by norm_num), rfl⟩)
  have hsum := (graph w n s).sum_pieceSize_le pos pos' hS
  have hinj : Set.InjOn (fun i => 6 * i) ↑(range n) := by
    intro x _ y _ h
    simp only at h
    omega
  rw [Finset.sum_image hinj] at hsum
  calc n * (w * w * (w - 1) * s * w) = ∑ i ∈ range n, w * w * (w - 1) * s * w := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ ∑ i ∈ range n, (graph w n s).pieceSize pos (6 * i) := by
        apply Finset.sum_le_sum
        intro i hi
        exact pieceSize_ge hpos (Finset.mem_range.mp hi)
    _ ≤ _ := hsum

/-- The fat-thin value on the shift lattice is not `O(W^2 N)` for the cover's `W = w + 1`
chains: with `w` meeting values per base and chain, `n ≥ w^3` holders and `w ≥ 16 C + 8`, in any
order non-increasing in degree it exceeds `C (w + 1)^2 N`. -/
theorem checkerSize_not_quadratic (C : ℕ) (hw : 16 * C + 8 ≤ w) (hn : w ^ 3 ≤ n)
    {pos : ℕ → ℕ}
    (hpos : ∀ u v, pos u < pos v → (graph w n w).deg v ≤ (graph w n w).deg u) (pos' : ℕ → ℕ) :
    C * (w + 1) ^ 2 * (graph w n w).E.card < (graph w n w).checkerSize pos pos' := by
  have h1 := quadratic_lt C hw hn
  have h2 := checkerSize_ge (s := w) hpos pos'
  have e : n * (w * w * (w - 1) * w * w) = n * (w * w * (w * (w - 1) * w)) := by ring
  omega

/-- A holder's out-tuples are its `2 w` first steps and its padding. -/
lemma out0_le (i : ℕ) : ((rel w n s 0).filter (fun t => t.1 = i)).card ≤ 2 * w + pad w s := by
  have hsub : (rel w n s 0).filter (fun t => t.1 = i) ⊆
      (range w ×ˢ range 2).image (fun x => (i, 2 * (i + x.1) + x.2)) ∪
        (range (pad w s)).image (fun p => (i, 2 * nb w n + i * pad w s + p)) := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    rcases mem_rel0.mp ht with ⟨i', b, e, ⟨⟨-, hb⟩, he⟩, rfl⟩ | ⟨i', p, ⟨-, hp⟩, rfl⟩
    · dsimp only at h1
      subst h1
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(b, e), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hb, Finset.mem_range.mpr he⟩, rfl⟩)
    · dsimp only at h1
      subst h1
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, Finset.mem_range.mpr hp, rfl⟩)
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ (range w ×ˢ range 2).card + (range (pad w s)).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * w + pad w s := by
        rw [Finset.card_product, Finset.card_range, Finset.card_range, Finset.card_range]
        ring

/-- A holder's in-tuples come from its `w` rest starts. -/
lemma in0_le (i : ℕ) : ((rel w n s 5).filter (fun t => t.2 = i)).card ≤ w := by
  have hsub : (rel w n s 5).filter (fun t => t.2 = i) ⊆
      (range w).image (fun a => (i / w + w * w + a, i)) := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨i', a, ⟨-, ha⟩, rfl⟩ := mem_rel5.mp ht
    dsimp only at h1
    subst h1
    exact Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr ha, rfl⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range w).card := Finset.card_image_le
    _ = w := Finset.card_range w

/-- A holder's degree is at most `3 w` plus its padding. -/
lemma deg_holder_le (i : ℕ) : (graph w n s).deg (6 * i) ≤ 3 * w + pad w s := by
  unfold ChainGraph.deg
  rw [outdeg_eq, indeg_eq]
  have h8 : (6 * i % 6 + 5) % 6 = 5 := by omega
  have h6 : 6 * i % 6 = 0 := by omega
  have h7 : 6 * i / 6 = i := by omega
  rw [h8, h6, h7]
  have h1 := out0_le (w := w) (n := n) (s := s) i
  have h2 := in0_le (w := w) (n := n) (s := s) i
  omega

/-- Theorem G's `w D d(v)` term is attained on the shift lattice with `3 w - 3` meeting values
per base and chain, as the probe's family has: every value of the fifth domain, the rest starts
included, has in-degree at most `D = w^2` (`in5`), and from `w = 3` on holder `i`'s fat piece has
at least a fifth of `w D d(v)` backward meeting edges, each into a value of the fourth domain behind
its rest starts. -/
theorem wDd_attained (hw : 3 ≤ w) {pos : ℕ → ℕ}
    (hpos : ∀ u v, pos u < pos v →
      (graph w n (3 * w - 3)).deg v ≤ (graph w n (3 * w - 3)).deg u)
    {i : ℕ} (hi : i < n) :
    w * (w * w) * (graph w n (3 * w - 3)).deg (6 * i) ≤
      5 * (((graph w n (3 * w - 3)).live pos (6 * i)).filter (fun e =>
        e.1 ∈ ChainGraph.meetZ ((graph w n (3 * w - 3)).live pos (6 * i))
          ((graph w n (3 * w - 3)).fatFwd pos (6 * i))
          ((graph w n (3 * w - 3)).allBwd pos (6 * i)) ∧
        e.2 ∈ ChainGraph.bwd1 ((graph w n (3 * w - 3)).live pos (6 * i))
          ((graph w n (3 * w - 3)).allBwd pos (6 * i)))).card := by
  have he := edges_ge (s := 3 * w - 3) hpos hi
  have hd := deg_holder_le (w := w) (n := n) (s := 3 * w - 3) i
  unfold pad top at hd
  generalize (graph w n (3 * w - 3)).deg (6 * i) = d at hd ⊢
  generalize (((graph w n (3 * w - 3)).live pos (6 * i)).filter (fun e =>
        e.1 ∈ ChainGraph.meetZ ((graph w n (3 * w - 3)).live pos (6 * i))
          ((graph w n (3 * w - 3)).fatFwd pos (6 * i))
          ((graph w n (3 * w - 3)).allBwd pos (6 * i)) ∧
        e.2 ∈ ChainGraph.bwd1 ((graph w n (3 * w - 3)).live pos (6 * i))
          ((graph w n (3 * w - 3)).allBwd pos (6 * i)))).card = E at he ⊢
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 3 := ⟨w - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e2 : 3 * (k + 3) - 3 = 3 * k + 6 := by omega
  rw [e1, e2] at he
  rw [e2] at hd
  have hd' : d ≤ 5 * (k * k) + 32 * k + 52 := by nlinarith [hd]
  have hD : 5 * (k * k) + 32 * k + 52 ≤ 5 * ((k + 2) * (3 * k + 6)) := by nlinarith
  calc (k + 3) * ((k + 3) * (k + 3)) * d
      ≤ (k + 3) * ((k + 3) * (k + 3)) * (5 * (k * k) + 32 * k + 52) := Nat.mul_le_mul_left _ hd'
    _ ≤ (k + 3) * ((k + 3) * (k + 3)) * (5 * ((k + 2) * (3 * k + 6))) := Nat.mul_le_mul_left _ hD
    _ = 5 * ((k + 3) * (k + 3) * (k + 2) * (3 * k + 6) * (k + 3)) := by ring
    _ ≤ 5 * E := Nat.mul_le_mul_left 5 he

end ShiftLattice

end BaseMonoidLattice
