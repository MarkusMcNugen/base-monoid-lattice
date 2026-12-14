/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.BandMatching
public import BaseMonoidLattice.BipartiteWidth

/-!
# The clone family's case (c) triples

`docs/MULTI_BASE_LATTICE.md`, O4, case (c): the clone family of
`tools/multi_base/multi_base_hexagon_probe.py` (`clone_casec_instance`) read by the checker's
classification (`CaseCPairs.lean`). It puts `D` bases of `E` rest starts each, the clones, on the
band of `BandCaseC.lean` (`band`). Base `β` has one holder per class (`hold`), every clone of the
base holds all of them (`r5`), each class has one first step shared by every base, with a dead
end after it (`r0`, `r1`), and every meeting value joins the `X = ceil (m / W)` values `x4`,
each thin to `W` rest starts (`r3`, `r4`). The design's cover (`ch`) takes `R0` by base (`D`
chains), `R4` by place among an `x4`'s rest starts and `R5` by clone (`E` chains), so every
relation is covered by at most `W` chains (`maxWidth_le`), and `R5` is exactly `E` wide
(`width_r5`).

Every pair of a meeting value and a rest start is in case (c), its `K` users reaching it through
distinct two-step values (`caseC`). The case (c) triples number `m n K` (`card_joins`) and the
separated pairs `D n K` (`card_sepPairs`), against `N = 2 D C + L + n K + n X + m + m C`
(`card_N`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CloneCaseC

open CaseCPairs FlatCycles

/-- A clone family's shape. -/
structure Shape where
  /-- The width the design's cover keeps. -/
  W : ℕ
  /-- The two-step values joined to each meeting value. -/
  K : ℕ
  /-- The periods in a class's window. -/
  P : ℕ
  /-- The bases. -/
  D : ℕ
  /-- The clones of a base. -/
  E : ℕ
  /-- The meeting values. -/
  n : ℕ

namespace Shape

variable (S : Shape)

/-- The band the clones sit on. -/
def band : BandCaseC.Shape := ⟨S.W, S.K, S.P, 1, 2, 2, S.n⟩

/-- The rest starts. -/
def m : ℕ := S.D * S.E

/-- The values `x4`: `ceil (m / W)`. -/
def X : ℕ := (S.m + S.W - 1) / S.W

/-- The holder of base `β` for class `c`. -/
def hold (β c : ℕ) : ℕ := β * S.band.C + c

/-- `R0`: each holder to its class's first step `2 c` and the dead end `2 c + 1` after it. -/
def r0 : Finset (ℕ × ℕ) := ((range S.D ×ˢ range S.band.C) ×ˢ range 2).image
  (fun x => (S.hold x.1.1 x.1.2, 2 * x.1.2 + x.2))

/-- `R1`: each class's first step to the class's two-step values. -/
def r1 : Finset (ℕ × ℕ) := (range S.band.L).image (fun y => (2 * S.band.cls y, y))

/-- `R3`: every meeting value to every `x4`. -/
def r3 : Finset (ℕ × ℕ) := range S.n ×ˢ range S.X

/-- `R4`: `x4 = x5 / W` to rest start `x5`. -/
def r4 : Finset (ℕ × ℕ) := (range S.m).image (fun x => (x / S.W, x))

/-- `R5`: clone `c` of base `β`, rest start `β E + c`, to every holder of the base. -/
def r5 : Finset (ℕ × ℕ) := ((range S.D ×ˢ range S.E) ×ˢ range S.band.C).image
  (fun x => (x.1.1 * S.E + x.1.2, S.hold x.1.1 x.2))

/-- The six relations. -/
def rel : ℕ → Finset (ℕ × ℕ)
  | 0 => S.r0
  | 1 => S.r1
  | 2 => S.band.r2
  | 3 => S.r3
  | 4 => S.r4
  | 5 => S.r5
  | _ => ∅

/-- The design's cover: `R0` by base, `R4` by place among an `x4`'s rest starts, `R5` by
clone. -/
def ch : ℕ → ℕ × ℕ → ℕ
  | 0, t => t.1 / S.band.C
  | 4, t => t.2 % S.W
  | 5, t => t.1 % S.E
  | _, _ => 0

/-- The family's size. -/
def N : ℕ := ∑ j ∈ range 6, (S.rel j).card

/-- The design's constraints: the band more than `2 W` wide, at most `W` periods, bases and
clones. -/
structure Valid (S : Shape) : Prop where
  two_le_W : 2 ≤ S.W
  W_lt_K : 2 * S.W < S.K
  P_pos : 0 < S.P
  P_le : S.P ≤ S.W
  D_pos : 0 < S.D
  D_le : S.D ≤ S.W
  E_pos : 0 < S.E
  E_le : S.E ≤ S.W
  n_pos : 0 < S.n

variable {S}

lemma Valid.band (hS : S.Valid) : S.band.Valid where
  two_le_W := hS.two_le_W
  W_lt_K := hS.W_lt_K
  P_pos := hS.P_pos
  P_le := hS.P_le
  two_le_σ := le_refl 2
  σ_even := Nat.mod_self 2
  σ_dvd := dvd_refl 2
  B_le := by
    change 1 * (2 / 2) ≤ S.W
    have := hS.two_le_W
    omega
  b_pos := Nat.two_pos
  b_le := hS.two_le_W
  n_pos := hS.n_pos

lemma K_le_C (hS : S.Valid) : S.K ≤ S.band.C := BandCaseC.Shape.K_le_C hS.band

lemma two_le_C (hS : S.Valid) : 2 ≤ S.band.C := by
  have := K_le_C hS
  have := hS.W_lt_K
  have := hS.two_le_W
  omega

lemma hold_inj {β β' c c' : ℕ} (hc : c < S.band.C) (hc' : c' < S.band.C)
    (h : S.hold β c = S.hold β' c') : β = β' ∧ c = c' :=
  radix_inj hc hc' h

lemma hold_div {β c : ℕ} (hc : c < S.band.C) : S.hold β c / S.band.C = β := radix_div hc

lemma hold_lt {β β' c c' : ℕ} (hc : c < S.band.C) (h : β < β') : S.hold β c < S.hold β' c' :=
  radix_lt hc h

lemma mem_band_r2 {y j : ℕ} :
    (y, j) ∈ S.band.r2 ↔ j < S.n ∧ S.band.st j ≤ y ∧ y < S.band.st j + S.K :=
  S.band.mem_r2

lemma cls_inj (hS : S.Valid) {a y y' : ℕ} (hy : a ≤ y ∧ y < a + S.K)
    (hy' : a ≤ y' ∧ y' < a + S.K) (h : S.band.cls y = S.band.cls y') : y = y' :=
  S.band.cls_inj hS.band.K_pos hy hy' h

lemma cls_lt (hS : S.Valid) {j y : ℕ} (hj : j < S.n) (hy : y < S.band.st j + S.K) :
    S.band.cls y < S.band.C :=
  S.band.cls_lt hS.band.K_pos (S.band.lt_L hj hy)

/-! ### Membership -/

lemma mem_r0 {t : ℕ × ℕ} : t ∈ S.r0 ↔ ∃ β < S.D, ∃ c < S.band.C, ∃ e < 2,
    t = (S.hold β c, 2 * c + e) := by
  unfold Shape.r0
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨β, c⟩, e⟩, hx, rfl⟩
    simp only [Finset.mem_product, Finset.mem_range] at hx
    exact ⟨β, hx.1.1, c, hx.1.2, e, hx.2, rfl⟩
  · rintro ⟨β, hβ, c, hc, e, he, rfl⟩
    exact ⟨((β, c), e), Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hβ, Finset.mem_range.mpr hc⟩, Finset.mem_range.mpr he⟩, rfl⟩

lemma mem_r1 {t : ℕ × ℕ} : t ∈ S.r1 ↔ ∃ y < S.band.L, t = (2 * S.band.cls y, y) := by
  unfold Shape.r1
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, Finset.mem_range.mp hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, Finset.mem_range.mpr hy, rfl⟩

lemma mem_r3 {z x : ℕ} : (z, x) ∈ S.r3 ↔ z < S.n ∧ x < S.X := by
  unfold Shape.r3
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]

lemma mem_r4 {t : ℕ × ℕ} : t ∈ S.r4 ↔ ∃ x < S.m, t = (x / S.W, x) := by
  unfold Shape.r4
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, Finset.mem_range.mp hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, Finset.mem_range.mpr hx, rfl⟩

lemma mem_r5 {t : ℕ × ℕ} : t ∈ S.r5 ↔ ∃ β < S.D, ∃ c < S.E, ∃ ci < S.band.C,
    t = (β * S.E + c, S.hold β ci) := by
  unfold Shape.r5
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨β, c⟩, ci⟩, hx, rfl⟩
    simp only [Finset.mem_product, Finset.mem_range] at hx
    exact ⟨β, hx.1.1, c, hx.1.2, ci, hx.2, rfl⟩
  · rintro ⟨β, hβ, c, hc, ci, hci, rfl⟩
    exact ⟨((β, c), ci), Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hβ, Finset.mem_range.mpr hc⟩, Finset.mem_range.mpr hci⟩, rfl⟩

/-! ### Widths -/

lemma r0_mono {t t' : ℕ × ℕ} (ht : t ∈ S.r0) (ht' : t' ∈ S.r0)
    (hch : t.1 / S.band.C = t'.1 / S.band.C) (hlt : t.1 < t'.1) : t.2 ≤ t'.2 := by
  obtain ⟨β, -, c, hc, e, he, rfl⟩ := S.mem_r0.mp ht
  obtain ⟨β', -, c', hc', e', he', rfl⟩ := S.mem_r0.mp ht'
  dsimp only at hch hlt ⊢
  rw [hold_div hc, hold_div hc'] at hch
  subst hch
  unfold Shape.hold at hlt
  omega

lemma coveredBy_r0 : CoveredBy S.r0 S.D :=
  BandCaseC.Shape.coveredBy_fn (fun t => t.1 / S.band.C)
    (fun t ht => by
      obtain ⟨β, hβ, c, hc, e, he, rfl⟩ := S.mem_r0.mp ht
      dsimp only
      rw [hold_div hc]
      exact hβ)
    (fun _ ht _ ht' h => BandCaseC.Shape.comparable_of_mono (r0_mono ht ht' h)
      (r0_mono ht' ht h.symm))

lemma r1_mono (hS : S.Valid) {t t' : ℕ × ℕ} (ht : t ∈ S.r1) (ht' : t' ∈ S.r1)
    (hch : t.2 % (S.P * S.K) / S.K = t'.2 % (S.P * S.K) / S.K) (hlt : t.1 < t'.1) :
    t.2 ≤ t'.2 := by
  obtain ⟨y, -, rfl⟩ := S.mem_r1.mp ht
  obtain ⟨y', -, rfl⟩ := S.mem_r1.mp ht'
  dsimp only at hch hlt ⊢
  exact BandCaseC.Shape.le_of_cls_le (S := S.band) hS.P_pos hS.band.K_pos hch (by omega)

lemma coveredBy_r1 (hS : S.Valid) : CoveredBy S.r1 S.P :=
  BandCaseC.Shape.coveredBy_fn (fun t => t.2 % (S.P * S.K) / S.K)
    (fun _ _ => (Nat.div_lt_iff_lt_mul hS.band.K_pos).mpr
      (Nat.mod_lt _ (Nat.mul_pos hS.P_pos hS.band.K_pos)))
    (fun _ ht _ ht' h => BandCaseC.Shape.comparable_of_mono (r1_mono hS ht ht' h)
      (r1_mono hS ht' ht h.symm))

lemma X_le (hS : S.Valid) : S.X ≤ S.W := by
  unfold Shape.X
  have hW := hS.two_le_W
  have hm : S.m ≤ S.W * S.W := Nat.mul_le_mul hS.D_le hS.E_le
  have h1 : (S.m + S.W - 1) / S.W < S.W + 1 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have e : (S.W + 1) * S.W = S.W * S.W + S.W := by ring
    omega
  omega

lemma coveredBy_r3 : CoveredBy S.r3 S.X :=
  BandCaseC.Shape.coveredBy_fn Prod.snd
    (fun _ ht => Finset.mem_range.mp (Finset.mem_product.mp ht).2)
    (fun _ _ _ _ h => BandCaseC.Shape.comparable_of_mono (fun _ => h.le) (fun _ => h.ge))

lemma r4_mono {t t' : ℕ × ℕ} (ht : t ∈ S.r4) (ht' : t' ∈ S.r4) (h : t.1 < t'.1) :
    t.2 < t'.2 := by
  obtain ⟨x, -, rfl⟩ := S.mem_r4.mp ht
  obtain ⟨x', -, rfl⟩ := S.mem_r4.mp ht'
  dsimp only at h ⊢
  by_contra hcon
  have := Nat.div_le_div_right (c := S.W) (Nat.le_of_not_lt hcon)
  omega

lemma coveredBy_r4 : CoveredBy S.r4 1 :=
  BandCaseC.Shape.coveredBy_fn (fun _ => 0) (fun _ _ => Nat.one_pos) (fun _ ht _ ht' _ =>
    BandCaseC.Shape.comparable_of_mono (fun h => (r4_mono ht ht' h).le)
      (fun h => (r4_mono ht' ht h).le))

lemma r5_mono {t t' : ℕ × ℕ} (ht : t ∈ S.r5) (ht' : t' ∈ S.r5) (hch : t.1 % S.E = t'.1 % S.E)
    (hlt : t.1 < t'.1) : t.2 ≤ t'.2 := by
  obtain ⟨β, -, c, hc, ci, hci, rfl⟩ := S.mem_r5.mp ht
  obtain ⟨β', -, c', hc', ci', hci', rfl⟩ := S.mem_r5.mp ht'
  dsimp only at hch hlt ⊢
  rw [radix_mod hc, radix_mod hc'] at hch
  subst hch
  have hββ : β < β' := by
    by_contra h
    have := Nat.mul_le_mul_right S.E (Nat.le_of_not_lt h)
    omega
  exact (hold_lt hci hββ).le

lemma coveredBy_r5 (hS : S.Valid) : CoveredBy S.r5 S.E :=
  BandCaseC.Shape.coveredBy_fn (fun t => t.1 % S.E) (fun _ _ => Nat.mod_lt _ hS.E_pos)
    (fun _ ht _ ht' h => BandCaseC.Shape.comparable_of_mono (r5_mono ht ht' h)
      (r5_mono ht' ht h.symm))

/-- Under the design's constraints every relation is covered by at most `W` chains. -/
theorem maxWidth_le (hS : S.Valid) : maxWidth S.rel ≤ S.W := by
  refine Finset.sup_le (fun j hj => ?_)
  have hj6 := Finset.mem_range.mp hj
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (width_le coveredBy_r0).trans hS.D_le
  · exact (width_le (coveredBy_r1 hS)).trans hS.P_le
  · exact width_le (S.band.coveredBy_r2 hS.band)
  · exact (width_le coveredBy_r3).trans (X_le hS)
  · exact (width_le coveredBy_r4).trans (by have := hS.two_le_W; omega)
  · exact (width_le (coveredBy_r5 hS)).trans hS.E_le

/-- `R5` is exactly `E` wide: base `0`'s clone `c` with its holder for class `C - 1 - c` makes an
antichain of `E`. -/
theorem width_r5 (hS : S.Valid) : width S.r5 = S.E := by
  apply le_antisymm (width_le (coveredBy_r5 hS))
  have hC := K_le_C hS
  have hK := hS.W_lt_K
  have hE := hS.E_le
  refine Bipartite.le_of_antichain (coveredBy_width S.r5)
    (fun i : Fin S.E => (0 * S.E + i.val, S.hold 0 (S.band.C - 1 - i.val))) (fun i => ?_)
    (fun i j h => ?_)
  · exact S.mem_r5.mpr ⟨0, hS.D_pos, i.val, i.isLt, S.band.C - 1 - i.val, by omega, rfl⟩
  · have hi := i.isLt
    have hj := j.isLt
    rw [Fin.ext_iff]
    unfold Comparable Shape.hold at h
    dsimp only at h
    omega

/-! ### Case (c) under the design's cover -/

/-- Every holder of a rest start's base holds it: thin at the holder, fat at the rest start. -/
lemma mem_holders_hold (hS : S.Valid) {x5 ci : ℕ} (hx : x5 < S.m) (hci : ci < S.band.C) :
    S.hold (x5 / S.E) ci ∈ holders S.rel S.ch x5 := by
  have hE := hS.E_pos
  have hC := two_le_C hS
  have hβ : x5 / S.E < S.D := (Nat.div_lt_iff_lt_mul hE).mpr hx
  have hx5 : x5 = x5 / S.E * S.E + x5 % S.E := (Nat.div_add_mod' x5 S.E).symm
  have h5 : ∀ c' < S.band.C, (x5, S.hold (x5 / S.E) c') ∈ S.rel 5 := fun c' hc' =>
    S.mem_r5.mpr ⟨x5 / S.E, hβ, x5 % S.E, Nat.mod_lt _ hE, c', hc', by rw [← hx5]⟩
  rw [mem_holders]
  refine ⟨h5 ci hci, ?_, ?_⟩
  · unfold inRun
    rw [Finset.card_eq_one]
    refine ⟨(x5, S.hold (x5 / S.E) ci), Finset.ext (fun t => ?_)⟩
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨ht, h2, h3⟩
      obtain ⟨β', -, c', hc', ci', hci', rfl⟩ := S.mem_r5.mp ht
      simp only [Shape.ch] at h3
      dsimp only at h2 h3
      obtain ⟨hb, hc⟩ := hold_inj hci' hci h2
      rw [radix_mod hc'] at h3
      rw [hb, hc, h3, ← hx5]
    · rintro rfl
      exact ⟨h5 ci hci, rfl, rfl⟩
  · unfold outRun
    have hsub : ({(x5, S.hold (x5 / S.E) 0), (x5, S.hold (x5 / S.E) 1)} : Finset (ℕ × ℕ)) ⊆
        (S.rel 5).filter (fun t => t.1 = (x5, S.hold (x5 / S.E) ci).1 ∧
          S.ch 5 t = S.ch 5 (x5, S.hold (x5 / S.E) ci)) := by
      intro t ht
      rw [Finset.mem_insert, Finset.mem_singleton] at ht
      rw [Finset.mem_filter]
      rcases ht with rfl | rfl
      · exact ⟨h5 0 (by omega), rfl, rfl⟩
      · exact ⟨h5 1 (by omega), rfl, rfl⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair (fun h => by
      have := (hold_inj (by omega) (by omega) (Prod.mk.inj h).2).2
      omega)] at hcard
    exact hcard

/-- Holder `hold β ci` reaches meeting value `j` exactly through the two-step value of class
`ci` in `j`'s window. -/
lemma mem_witness_hold {β ci j y : ℕ} (hβ : β < S.D) (hci : ci < S.band.C) :
    y ∈ witness S.rel S.ch (S.hold β ci) j ↔ S.band.cls y = ci ∧ (y, j) ∈ S.band.r2 := by
  rw [mem_witness]
  constructor
  · rintro ⟨y1, h0, -, h1, h2⟩
    obtain ⟨β', -, c', hc', e, he, h0'⟩ := S.mem_r0.mp h0
    simp only [Prod.mk.injEq] at h0'
    obtain ⟨h01, rfl⟩ := h0'
    obtain ⟨-, rfl⟩ := hold_inj hci hc' h01
    obtain ⟨y', -, h1'⟩ := S.mem_r1.mp h1
    simp only [Prod.mk.injEq] at h1'
    obtain ⟨h11, rfl⟩ := h1'
    exact ⟨by omega, h2⟩
  · rintro ⟨hcls, h2⟩
    obtain ⟨hj, -, h22⟩ := S.mem_band_r2.mp h2
    refine ⟨2 * ci, S.mem_r0.mpr ⟨β, hβ, ci, hci, 0, by norm_num, rfl⟩, ?_,
      S.mem_r1.mpr ⟨y, S.band.lt_L hj h22, by rw [hcls]⟩, h2⟩
    unfold outRun
    have hsub : ({(S.hold β ci, 2 * ci + 0), (S.hold β ci, 2 * ci + 1)} : Finset (ℕ × ℕ)) ⊆
        (S.rel 0).filter (fun t => t.1 = (S.hold β ci, 2 * ci).1 ∧
          S.ch 0 t = S.ch 0 (S.hold β ci, 2 * ci)) := by
      intro t ht
      rw [Finset.mem_insert, Finset.mem_singleton] at ht
      rw [Finset.mem_filter]
      rcases ht with rfl | rfl
      · exact ⟨S.mem_r0.mpr ⟨β, hβ, ci, hci, 0, by norm_num, rfl⟩, rfl, rfl⟩
      · exact ⟨S.mem_r0.mpr ⟨β, hβ, ci, hci, 1, by norm_num, rfl⟩, rfl, rfl⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair (fun h => by have := (Prod.mk.inj h).2; omega)] at hcard
    exact hcard

lemma X_gt (hS : S.Valid) {x5 : ℕ} (hx : x5 < S.m) : x5 / S.W < S.X := by
  have hW : 0 < S.W := by
    have := hS.two_le_W
    omega
  unfold Shape.X
  have h1 := Nat.div_mul_le_self x5 S.W
  have h2 : (x5 / S.W + 1) * S.W ≤ S.m + S.W - 1 := by
    rw [Nat.add_one_mul]
    omega
  have h3 := (Nat.le_div_iff_mul_le hW).mpr h2
  omega

/-- Every meeting value reaches every rest start through its `x4`, alone in its chain. -/
lemma reach (hS : S.Valid) {j x5 : ℕ} (hj : j < S.n) (hx : x5 < S.m) :
    Reach S.rel S.ch j x5 := by
  have hk4 : (x5 / S.W, x5) ∈ S.rel 4 := S.mem_r4.mpr ⟨x5, hx, rfl⟩
  have hC := two_le_C hS
  refine ⟨⟨(x5 / S.W, x5), hk4, rfl, ?_, S.mem_r3.mpr ⟨hj, X_gt hS hx⟩⟩,
    ⟨_, mem_holders_hold hS hx (ci := 0) (by omega)⟩⟩
  unfold outRun
  rw [Finset.card_eq_one]
  refine ⟨(x5 / S.W, x5), Finset.ext (fun t => ?_)⟩
  rw [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨ht, h1, h2⟩
    obtain ⟨x, -, rfl⟩ := S.mem_r4.mp ht
    simp only [Shape.ch] at h2
    dsimp only at h1
    have e1 := Nat.div_add_mod' x S.W
    have e2 := Nat.div_add_mod' x5 S.W
    rw [h1, h2] at e1
    rw [show x = x5 by omega]
  · rintro rfl
    exact ⟨hk4, rfl, rfl⟩

/-- The users of `(j, x5)`: the holders of `x5`'s base for the classes of `j`'s window. -/
lemma mem_users_iff (hS : S.Valid) {j x5 v : ℕ} (hx : x5 < S.m) :
    v ∈ users S.rel S.ch j x5 ↔
      ∃ y, (y, j) ∈ S.band.r2 ∧ v = S.hold (x5 / S.E) (S.band.cls y) := by
  rw [mem_users]
  have hβ : x5 / S.E < S.D := (Nat.div_lt_iff_lt_mul hS.E_pos).mpr hx
  constructor
  · rintro ⟨hv, y, hy⟩
    obtain ⟨hv5, -, -⟩ := mem_holders.mp hv
    obtain ⟨β, -, c, hc, ci, hci, he⟩ := S.mem_r5.mp hv5
    simp only [Prod.mk.injEq] at he
    obtain ⟨hx5, rfl⟩ := he
    have hb : β = x5 / S.E := by rw [hx5, radix_div hc]
    subst hb
    obtain ⟨hcls, h2⟩ := (mem_witness_hold hβ hci).mp hy
    exact ⟨y, h2, by rw [hcls]⟩
  · rintro ⟨y, h2, rfl⟩
    obtain ⟨hj, -, h22⟩ := S.mem_band_r2.mp h2
    have hcl := cls_lt hS hj h22
    exact ⟨mem_holders_hold hS hx hcl, y, (mem_witness_hold hβ hcl).mpr ⟨rfl, h2⟩⟩

lemma users_eq (hS : S.Valid) {j x5 : ℕ} (hj : j < S.n) (hx : x5 < S.m) :
    users S.rel S.ch j x5 =
      (range S.K).image (fun o => S.hold (x5 / S.E) (S.band.cls (S.band.st j + o))) := by
  ext v
  rw [mem_users_iff hS hx, Finset.mem_image]
  constructor
  · rintro ⟨y, h2, rfl⟩
    obtain ⟨-, h21, h22⟩ := S.mem_band_r2.mp h2
    exact ⟨y - S.band.st j, Finset.mem_range.mpr (by omega), by rw [Nat.add_sub_cancel' h21]⟩
  · rintro ⟨o, ho, rfl⟩
    rw [Finset.mem_range] at ho
    exact ⟨S.band.st j + o, S.mem_band_r2.mpr ⟨hj, by omega, by omega⟩, rfl⟩

lemma card_users (hS : S.Valid) {j x5 : ℕ} (hj : j < S.n) (hx : x5 < S.m) :
    (users S.rel S.ch j x5).card = S.K := by
  rw [users_eq hS hj hx, Finset.card_image_of_injOn, Finset.card_range]
  intro o ho o' ho' h
  rw [Finset.mem_coe, Finset.mem_range] at ho ho'
  have hc := cls_lt hS hj (show S.band.st j + o < S.band.st j + S.K by omega)
  have hc' := cls_lt hS hj (show S.band.st j + o' < S.band.st j + S.K by omega)
  have h2 := (hold_inj hc hc' h).2
  have := cls_inj hS (a := S.band.st j) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h2
  omega

lemma witness_disjoint (hS : S.Valid) {j x5 v v' : ℕ} (hx : x5 < S.m)
    (hv : v ∈ users S.rel S.ch j x5) (hv' : v' ∈ users S.rel S.ch j x5) (hne : v ≠ v') :
    Disjoint (witness S.rel S.ch v j) (witness S.rel S.ch v' j) := by
  have hβ : x5 / S.E < S.D := (Nat.div_lt_iff_lt_mul hS.E_pos).mpr hx
  obtain ⟨y, h2, rfl⟩ := (mem_users_iff hS hx).mp hv
  obtain ⟨y', h2', rfl⟩ := (mem_users_iff hS hx).mp hv'
  obtain ⟨hj, -, h22⟩ := S.mem_band_r2.mp h2
  obtain ⟨-, -, h22'⟩ := S.mem_band_r2.mp h2'
  have hc := cls_lt hS hj h22
  have hc' := cls_lt hS hj h22'
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  have e1 := ((mem_witness_hold hβ hc).mp hx1).1
  have e2 := ((mem_witness_hold hβ hc').mp hx2).1
  exact hne (by rw [← e1, e2])

/-- Every pair of a meeting value and a rest start is in case (c). -/
theorem caseC (hS : S.Valid) {j x5 : ℕ} (hj : j < S.n) (hx : x5 < S.m) :
    CaseC S.rel S.ch j x5 := by
  refine ⟨reach hS hj hx, ?_, ?_⟩
  · rw [card_users hS hj hx]
    have := maxWidth_le hS
    have := hS.W_lt_K
    omega
  · exact (Finset.card_biUnion (fun v hv v' hv' hne => witness_disjoint hS hx hv hv' hne)).symm

lemma leastWitness_eq (hS : S.Valid) {x5 j y : ℕ} (hx : x5 < S.m) (h2 : (y, j) ∈ S.band.r2) :
    leastWitness S.rel S.ch (S.hold (x5 / S.E) (S.band.cls y)) j = y := by
  have hβ : x5 / S.E < S.D := (Nat.div_lt_iff_lt_mul hS.E_pos).mpr hx
  obtain ⟨hj, h21, h22⟩ := S.mem_band_r2.mp h2
  have hc := cls_lt hS hj h22
  have hw : witness S.rel S.ch (S.hold (x5 / S.E) (S.band.cls y)) j = {y} := by
    ext y'
    rw [mem_witness_hold hβ hc, Finset.mem_singleton]
    constructor
    · rintro ⟨hcls, h2'⟩
      obtain ⟨-, h21', h22'⟩ := S.mem_band_r2.mp h2'
      exact cls_inj hS (a := S.band.st j) ⟨h21', h22'⟩ ⟨h21, h22⟩ hcls
    · rintro rfl
      exact ⟨rfl, h2⟩
  simp [leastWitness, hw]

/-- The joins of the case (c) triples: rest start `x5`'s base's holder for the class of
`st j + o`, with meeting value `j`, joined to `(st j + o, x5)`. -/
theorem joins_eq (hS : S.Valid) : joins S.rel S.ch =
    ((range S.m ×ˢ range S.n) ×ˢ range S.K).image (fun x =>
      ((S.hold (x.1.1 / S.E) (S.band.cls (S.band.st x.1.2 + x.2)), x.1.2),
        (S.band.st x.1.2 + x.2, x.1.1))) := by
  ext ⟨⟨v, z⟩, ⟨y, x5⟩⟩
  rw [mem_joins, Finset.mem_image]
  constructor
  · rintro ⟨hc, hu, rfl⟩
    obtain ⟨⟨t, -, -, -, hz⟩, -⟩ := hc.1
    have hzn : z < S.n := (S.mem_r3.mp hz).1
    obtain ⟨hv5, -, -⟩ := mem_holders.mp (mem_users.mp hu).1
    obtain ⟨β, hβ, c, hc', ci, -, he⟩ := S.mem_r5.mp hv5
    simp only [Prod.mk.injEq] at he
    have hx : x5 < S.m := by
      rw [he.1]
      have : (β + 1) * S.E ≤ S.D * S.E := Nat.mul_le_mul_right _ hβ
      rw [Nat.add_one_mul] at this
      change β * S.E + c < S.D * S.E
      omega
    obtain ⟨y', h2, rfl⟩ := (mem_users_iff hS hx).mp hu
    obtain ⟨-, h21, h22⟩ := S.mem_band_r2.mp h2
    refine ⟨((x5, z), y' - S.band.st z), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨⟨hx, hzn⟩, by omega⟩
    · rw [leastWitness_eq hS hx h2]
      simp only [Nat.add_sub_cancel' h21]
  · rintro ⟨⟨⟨x5, j⟩, o⟩, hx, he⟩
    simp only [Finset.mem_product, Finset.mem_range] at hx
    simp only [Prod.mk.injEq] at he
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := he
    have h2 : (S.band.st j + o, j) ∈ S.band.r2 :=
      S.mem_band_r2.mpr ⟨hx.1.2, by omega, by omega⟩
    exact ⟨caseC hS hx.1.2 hx.1.1, (mem_users_iff hS hx.1.1).mpr ⟨_, h2, rfl⟩,
      (leastWitness_eq hS hx.1.1 h2).symm⟩

/-- The case (c) triples number `m n K`. -/
theorem card_joins (hS : S.Valid) : (joins S.rel S.ch).card = S.m * S.n * S.K := by
  rw [joins_eq hS, Finset.card_image_of_injOn, Finset.card_product, Finset.card_product,
    Finset.card_range, Finset.card_range, Finset.card_range]
  rintro ⟨⟨x5, j⟩, o⟩ hx ⟨⟨x5', j'⟩, o'⟩ hx' h
  simp only [Prod.mk.injEq] at h
  obtain ⟨⟨-, rfl⟩, h3, rfl⟩ := h
  have ho : o = o' := by omega
  rw [ho]

/-- The separated pairs: each base's holder for each class of each window, with its meeting
value. -/
theorem sepPairs_eq (hS : S.Valid) : sepPairs S.rel S.ch =
    ((range S.D ×ˢ range S.n) ×ˢ range S.K).image
      (fun x => (S.hold x.1.1 (S.band.cls (S.band.st x.1.2 + x.2)), x.1.2)) := by
  ext ⟨v, z⟩
  rw [mem_sepPairs, Finset.mem_image]
  constructor
  · rintro ⟨x5, hc, hu⟩
    obtain ⟨⟨t, -, -, -, hz⟩, -⟩ := hc.1
    have hzn : z < S.n := (S.mem_r3.mp hz).1
    obtain ⟨hv5, -, -⟩ := mem_holders.mp (mem_users.mp hu).1
    obtain ⟨β, hβ, c, hc', ci, -, he⟩ := S.mem_r5.mp hv5
    simp only [Prod.mk.injEq] at he
    have hx : x5 < S.m := by
      rw [he.1]
      have : (β + 1) * S.E ≤ S.D * S.E := Nat.mul_le_mul_right _ hβ
      rw [Nat.add_one_mul] at this
      change β * S.E + c < S.D * S.E
      omega
    have hβ' : x5 / S.E < S.D := (Nat.div_lt_iff_lt_mul hS.E_pos).mpr hx
    obtain ⟨y', h2, rfl⟩ := (mem_users_iff hS hx).mp hu
    obtain ⟨-, h21, h22⟩ := S.mem_band_r2.mp h2
    refine ⟨((x5 / S.E, z), y' - S.band.st z), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨⟨hβ', hzn⟩, by omega⟩
    · dsimp only
      rw [Nat.add_sub_cancel' h21]
  · rintro ⟨⟨⟨β, j⟩, o⟩, hx, he⟩
    simp only [Finset.mem_product, Finset.mem_range] at hx
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hE := hS.E_pos
    have hx5 : β * S.E < S.m := by
      have : (β + 1) * S.E ≤ S.D * S.E := Nat.mul_le_mul_right _ hx.1.1
      rw [Nat.add_one_mul] at this
      change β * S.E < S.D * S.E
      omega
    have hdiv : β * S.E / S.E = β := Nat.mul_div_cancel _ hE
    refine ⟨β * S.E, caseC hS hx.1.2 hx5, (mem_users_iff hS hx5).mpr
      ⟨S.band.st j + o, S.mem_band_r2.mpr ⟨hx.1.2, by omega, by omega⟩, by rw [hdiv]⟩⟩

/-- The separated pairs number `D n K`. -/
theorem card_sepPairs (hS : S.Valid) : (sepPairs S.rel S.ch).card = S.D * S.n * S.K := by
  rw [sepPairs_eq hS, Finset.card_image_of_injOn, Finset.card_product, Finset.card_product,
    Finset.card_range, Finset.card_range, Finset.card_range]
  rintro ⟨⟨β, j⟩, o⟩ hx ⟨⟨β', j'⟩, o'⟩ hx' h
  rw [Finset.mem_coe] at hx hx'
  simp only [Finset.mem_product, Finset.mem_range] at hx hx'
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  have hc := cls_lt hS hx.1.2 (show S.band.st j + o < S.band.st j + S.K by omega)
  have hc' := cls_lt hS hx.1.2 (show S.band.st j + o' < S.band.st j + S.K by omega)
  obtain ⟨rfl, h3⟩ := hold_inj hc hc' h1
  have := cls_inj hS (a := S.band.st j) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h3
  have ho : o = o' := by omega
  rw [ho]

/-! ### Size -/

lemma card_r0 : S.r0.card = S.D * S.band.C * 2 := by
  unfold Shape.r0
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_product, Finset.card_range,
    Finset.card_range, Finset.card_range]
  rintro ⟨⟨β, c⟩, e⟩ hx ⟨⟨β', c'⟩, e'⟩ hx' h
  rw [Finset.mem_coe] at hx hx'
  simp only [Finset.mem_product, Finset.mem_range] at hx hx'
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨rfl, rfl⟩ := hold_inj hx.1.2 hx'.1.2 h1
  have he : e = e' := by omega
  rw [he]

lemma card_r1 : S.r1.card = S.band.L := by
  unfold Shape.r1
  rw [Finset.card_image_of_injective _ (fun y y' h => (Prod.mk.inj h).2), Finset.card_range]

lemma card_r3 : S.r3.card = S.n * S.X := by
  unfold Shape.r3
  rw [Finset.card_product, Finset.card_range, Finset.card_range]

lemma card_r4 : S.r4.card = S.m := by
  unfold Shape.r4
  rw [Finset.card_image_of_injective _ (fun x x' h => (Prod.mk.inj h).2), Finset.card_range]

lemma card_r5 : S.r5.card = S.m * S.band.C := by
  unfold Shape.r5
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_product, Finset.card_range,
    Finset.card_range, Finset.card_range]
  · rfl
  rintro ⟨⟨β, c⟩, ci⟩ hx ⟨⟨β', c'⟩, ci'⟩ hx' h
  rw [Finset.mem_coe] at hx hx'
  simp only [Finset.mem_product, Finset.mem_range] at hx hx'
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨rfl, rfl⟩ := hold_inj hx.2 hx'.2 h2
  obtain ⟨-, rfl⟩ := radix_inj (B := S.E) hx.1.2 hx'.1.2 h1
  rfl

/-- The family's size: `N = 2 D C + L + n K + n X + m + m C`. -/
theorem card_N : S.N = S.D * S.band.C * 2 + S.band.L + S.n * S.K +
    S.n * S.X + S.m + S.m * S.band.C := by
  unfold Shape.N
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  change S.r0.card + S.r1.card + S.band.r2.card + S.r3.card + S.r4.card + S.r5.card = _
  rw [card_r0, card_r1, S.band.card_r2, card_r3, card_r4, card_r5]
  rfl

end Shape

end CloneCaseC

end BaseMonoidLattice
