/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.Tight

/-!
# Proposition J's funnel with `M` alphas and blocks of `L`

`docs/MULTI_BASE_LATTICE.md`, after Lemma S: Proposition J's funnel is made of bicliques, the
first `x1` of every alpha in chain `c` feeding the same `w` forward hubs (`M` by `w` in `R1`),
and each block of `L` meeting values feeding the same `w` backward hubs (`L` by `w` in `R3`).
This file builds `Tight.lean`'s family with `M` alphas, blocks of `L` and `P` private hexagons
per alpha (`Shape`): its six relations with `w + 1` chains each (`graph`), its
`N = 6 M P + (w + 1)^2 M + w^2 (w + 1) L + w^3` tuples (`card_N`), and its degree orders, which
take every alpha first once `P` lifts the alphas above every other value (`Valid`,
`alpha_before`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace Funnel

open SixDomains

/-- The funnel's shape: `w` chains, `M` alphas, blocks of `L` values, and `P` private hexagons
per alpha. -/
structure Shape where
  /-- The chains of each relation's cover, besides the private chain. -/
  w : ℕ
  /-- The alphas. -/
  M : ℕ
  /-- The values of one block. -/
  L : ℕ
  /-- The private hexagons of one alpha. -/
  P : ℕ

namespace Shape

variable (S : Shape)

/-- The forward hubs and the blocks, `w^2` of each. -/
def H : ℕ := S.w * S.w

/-- The offset of the private values, above every other value. -/
def off : ℕ := 2 * (S.w * S.M) + S.H * S.L + S.H * S.w + 1

/-- The value of domain 1 in chain `c` of alpha `v`, the `k`-th of its run of two. -/
def xid (c v k : ℕ) : ℕ := (c * S.M + v) * 2 + k

/-- Forward hub `(c, c2)`. -/
def hid (c c2 : ℕ) : ℕ := c * S.w + c2

/-- The `s`-th value of block `h`. -/
def zid (h s : ℕ) : ℕ := h * S.L + s

/-- Backward hub `c3` of block `h`. -/
def bid (h c3 : ℕ) : ℕ := h * S.w + c3

/-- The `s`-th private value of alpha `v`. -/
def yid (v s : ℕ) : ℕ := S.off + v * S.P + s

/-- The private tuples of relations 1 to 4: each private value to itself. -/
def diag : Finset (ℕ × ℕ) :=
  (range S.M ×ˢ range S.P).image (fun x => (S.yid x.1 x.2, S.yid x.1 x.2))

/-- Relation `i` of the funnel: `Tight.rel` with `M` alphas, blocks of `L` and `P` private
hexagons per alpha. -/
def rel : ℕ → Finset (ℕ × ℕ)
  | 0 => (range S.w ×ˢ range S.M ×ˢ range 2).image (fun x => (x.2.1, S.xid x.1 x.2.1 x.2.2)) ∪
      (range S.M ×ˢ range S.P).image (fun x => (x.1, S.yid x.1 x.2))
  | 1 => (range S.w ×ˢ range S.M ×ˢ range S.w).image
        (fun x => (S.xid x.1 x.2.1 0, S.hid x.1 x.2.2)) ∪ S.diag
  | 2 => (range S.H ×ˢ range S.L).image (fun x => (x.1, S.zid x.1 x.2)) ∪ S.diag
  | 3 => (range S.H ×ˢ range S.L ×ˢ range S.w).image
        (fun x => (S.zid x.1 x.2.1, S.bid x.1 x.2.2)) ∪ S.diag
  | 4 => (range S.H ×ˢ range S.w).image (fun x => (S.bid x.1 x.2, 0)) ∪ S.diag
  | 5 => (range S.M).image (fun v => (0, v)) ∪
      (range S.M ×ˢ range S.P).image (fun x => (S.yid x.1 x.2, x.1))
  | _ => ∅

/-- `P` lifts every alpha's degree `2 w + 2 P + 1` above every other value's: a forward hub has
at most `M + L + 2`, value `0` of domain 5 at most `M + w^3 + 2`. -/
structure Valid : Prop where
  /-- At least one chain. -/
  w_pos : 1 ≤ S.w
  /-- At least one alpha. -/
  M_pos : 1 ≤ S.M
  /-- The blocks are not empty. -/
  L_pos : 1 ≤ S.L
  /-- Two private hexagons per alpha, so its private tuples are fat. -/
  P_two : 2 ≤ S.P
  /-- The alphas pass the forward hubs. -/
  lift_hub : S.M + S.L + 2 ≤ 2 * S.P + 2 * S.w
  /-- The alphas pass value `0` of domain 5. -/
  lift_x5 : S.M + S.w * S.w * S.w + 2 ≤ 2 * S.P + 2 * S.w

/-- An alpha: a value of domain 0 below `M`. -/
def IsAlpha (v : ℕ) : Prop := v % 6 = 0 ∧ v / 6 < S.M

variable {S}

lemma mem_diag {t : ℕ × ℕ} :
    t ∈ S.diag ↔ ∃ v s, (v < S.M ∧ s < S.P) ∧ (S.yid v s, S.yid v s) = t := by
  simp only [diag, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel0 {t : ℕ × ℕ} :
    t ∈ S.rel 0 ↔ (∃ c v k, (c < S.w ∧ v < S.M ∧ k < 2) ∧ (v, S.xid c v k) = t) ∨
      ∃ v s, (v < S.M ∧ s < S.P) ∧ (v, S.yid v s) = t := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel1 {t : ℕ × ℕ} :
    t ∈ S.rel 1 ↔
      (∃ c v c2, (c < S.w ∧ v < S.M ∧ c2 < S.w) ∧ (S.xid c v 0, S.hid c c2) = t) ∨
        t ∈ S.diag := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel2 {t : ℕ × ℕ} :
    t ∈ S.rel 2 ↔ (∃ g s, (g < S.H ∧ s < S.L) ∧ (g, S.zid g s) = t) ∨ t ∈ S.diag := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel3 {t : ℕ × ℕ} :
    t ∈ S.rel 3 ↔
      (∃ g s c3, (g < S.H ∧ s < S.L ∧ c3 < S.w) ∧ (S.zid g s, S.bid g c3) = t) ∨
        t ∈ S.diag := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel4 {t : ℕ × ℕ} :
    t ∈ S.rel 4 ↔ (∃ g c3, (g < S.H ∧ c3 < S.w) ∧ (S.bid g c3, 0) = t) ∨ t ∈ S.diag := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel5 {t : ℕ × ℕ} :
    t ∈ S.rel 5 ↔ (∃ v < S.M, (0, v) = t) ∨
      ∃ v s, (v < S.M ∧ s < S.P) ∧ (S.yid v s, v) = t := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

/-! ### The values' ranges -/

lemma w_pos_of_lt_H {g : ℕ} (hg : g < S.H) : 0 < S.w := by
  rcases Nat.eq_zero_or_pos S.w with h | h
  · unfold H at hg
    rw [h] at hg
    omega
  · exact h

lemma lt_off_of_lt_H {g : ℕ} (hg : g < S.H) : g < S.off := by
  have h1 : S.H ≤ S.H * S.w := Nat.le_mul_of_pos_right _ (w_pos_of_lt_H hg)
  unfold off
  omega

lemma xid_lt_off {c v k : ℕ} (hc : c < S.w) (hv : v < S.M) (hk : k < 2) :
    S.xid c v k < S.off := by
  have h1 : c * S.M + v < S.w * S.M + 0 := radix_lt hv hc
  unfold xid off
  omega

lemma hid_lt_H {c c2 : ℕ} (hc : c < S.w) (hc2 : c2 < S.w) : S.hid c c2 < S.H := by
  have : c * S.w + c2 < S.w * S.w + 0 := radix_lt hc2 hc
  unfold hid H
  omega

lemma zid_lt_off {g s : ℕ} (hg : g < S.H) (hs : s < S.L) : S.zid g s < S.off := by
  have : g * S.L + s < S.H * S.L + 0 := radix_lt hs hg
  unfold zid off
  omega

lemma bid_lt_Hw {g c3 : ℕ} (hg : g < S.H) (hc3 : c3 < S.w) : S.bid g c3 < S.H * S.w := by
  have : g * S.w + c3 < S.H * S.w + 0 := radix_lt hc3 hg
  unfold bid
  omega

lemma bid_lt_off {g c3 : ℕ} (hg : g < S.H) (hc3 : c3 < S.w) : S.bid g c3 < S.off := by
  have := bid_lt_Hw hg hc3
  unfold off
  omega

lemma one_le_off : 1 ≤ S.off := by
  unfold off
  omega

lemma off_le_yid (v s : ℕ) : S.off ≤ S.yid v s := by
  unfold yid
  omega

lemma xid_half {c v k : ℕ} (hk : k < 2) : S.xid c v k / 2 = c * S.M + v := by
  unfold xid
  omega

lemma xid_c {c v k : ℕ} (hv : v < S.M) (hk : k < 2) : S.xid c v k / 2 / S.M = c := by
  rw [xid_half hk, radix_div hv]

lemma xid_inj {c v k c' v' k' : ℕ} (hv : v < S.M) (hk : k < 2) (hv' : v' < S.M)
    (hk' : k' < 2) (h : S.xid c v k = S.xid c' v' k') : c = c' ∧ v = v' ∧ k = k' := by
  unfold xid at h
  have h1 : c * S.M + v = c' * S.M + v' := by omega
  obtain ⟨hc, hv⟩ := radix_inj hv hv' h1
  exact ⟨hc, hv, by omega⟩

lemma xid_lt_c {c v k c' v' k' : ℕ} (hv : v < S.M) (hk : k < 2) (h : c < c') :
    S.xid c v k < S.xid c' v' k' := by
  have := radix_lt (b' := v') hv h
  unfold xid
  omega

lemma hid_mod {c c2 : ℕ} (hc2 : c2 < S.w) : S.hid c c2 % S.w = c2 := radix_mod hc2

lemma hid_inj {c c2 c' c2' : ℕ} (hc2 : c2 < S.w) (hc2' : c2' < S.w)
    (h : S.hid c c2 = S.hid c' c2') : c = c' ∧ c2 = c2' := radix_inj hc2 hc2' h

lemma hid_lt_c {c c2 c' c2' : ℕ} (hc2 : c2 < S.w) (h : c < c') : S.hid c c2 < S.hid c' c2' :=
  radix_lt hc2 h

lemma zid_inj {g s g' s' : ℕ} (hs : s < S.L) (hs' : s' < S.L)
    (he : S.zid g s = S.zid g' s') : g = g' ∧ s = s' := radix_inj hs hs' he

lemma zid_lt_g {g s g' s' : ℕ} (hs : s < S.L) (hg : g < g') : S.zid g s < S.zid g' s' :=
  radix_lt hs hg

lemma bid_mod {g c3 : ℕ} (hc3 : c3 < S.w) : S.bid g c3 % S.w = c3 := radix_mod hc3

lemma bid_inj {g c3 g' c3' : ℕ} (hc3 : c3 < S.w) (hc3' : c3' < S.w)
    (h : S.bid g c3 = S.bid g' c3') : g = g' ∧ c3 = c3' := radix_inj hc3 hc3' h

lemma bid_lt_g {g c3 g' c3' : ℕ} (hc3 : c3 < S.w) (hg : g < g') :
    S.bid g c3 < S.bid g' c3' := radix_lt hc3 hg

lemma yid_inj {v s v' s' : ℕ} (hs : s < S.P) (hs' : s' < S.P)
    (h : S.yid v s = S.yid v' s') : v = v' ∧ s = s' := by
  unfold yid at h
  exact radix_inj hs hs' (by omega)

lemma yid_lt_v {v s v' s' : ℕ} (hs : s < S.P) (h : v < v') : S.yid v s < S.yid v' s' := by
  have := radix_lt (b' := s') hs h
  unfold yid
  omega

/-! ### The chains -/

variable (S) in
/-- The chain of a raw tuple of relation `i`: the alpha's chain `c` in relation 0, the hub
column `c2` in relation 1, the backward column `c3` in relation 3, one chain in relations 2, 4
and 5, and chain `w` for the private tuples. -/
def craw : ℕ → ℕ × ℕ → ℕ
  | 0, t => if S.off ≤ t.2 then S.w else t.2 / 2 / S.M
  | 1, t => if S.off ≤ t.1 then S.w else t.2 % S.w
  | 2, t => if S.off ≤ t.1 then S.w else 0
  | 3, t => if S.off ≤ t.1 then S.w else t.2 % S.w
  | 4, t => if S.off ≤ t.1 then S.w else 0
  | 5, t => if S.off ≤ t.1 then S.w else 0
  | _, _ => 0

lemma craw0_core {c v k : ℕ} (hc : c < S.w) (hv : v < S.M) (hk : k < 2) :
    S.craw 0 (v, S.xid c v k) = c := by
  have h := not_le.mpr (xid_lt_off hc hv hk)
  simp only [craw, h, ↓reduceIte]
  exact xid_c hv hk

lemma craw0_priv {v s : ℕ} : S.craw 0 (v, S.yid v s) = S.w := by
  simp only [craw, off_le_yid, ↓reduceIte]

lemma craw1_core {c v c2 : ℕ} (hc : c < S.w) (hv : v < S.M) (hc2 : c2 < S.w) :
    S.craw 1 (S.xid c v 0, S.hid c c2) = c2 := by
  have h := not_le.mpr (xid_lt_off hc hv (by norm_num : 0 < 2))
  simp only [craw, h, ↓reduceIte]
  exact hid_mod hc2

lemma craw_diag {i v s : ℕ} (hi : 1 ≤ i ∧ i ≤ 4) : S.craw i (S.yid v s, S.yid v s) = S.w := by
  obtain ⟨h1, h4⟩ := hi
  interval_cases i <;> simp only [craw, off_le_yid, ↓reduceIte]

lemma craw2_core {g s : ℕ} (hg : g < S.H) : S.craw 2 (g, S.zid g s) = 0 := by
  have h' := not_le.mpr (lt_off_of_lt_H hg)
  simp only [craw, h', ↓reduceIte]

lemma craw3_core {g s c3 : ℕ} (hg : g < S.H) (hs : s < S.L) (hc3 : c3 < S.w) :
    S.craw 3 (S.zid g s, S.bid g c3) = c3 := by
  have h' := not_le.mpr (zid_lt_off hg hs)
  simp only [craw, h', ↓reduceIte]
  exact bid_mod hc3

lemma craw4_core {g c3 : ℕ} (hg : g < S.H) (hc3 : c3 < S.w) :
    S.craw 4 (S.bid g c3, 0) = 0 := by
  have h' := not_le.mpr (bid_lt_off hg hc3)
  simp only [craw, h', ↓reduceIte]

lemma craw5_core {v : ℕ} : S.craw 5 (0, v) = 0 := by
  have h' := not_le.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_off (S := S)))
  simp only [craw, h', ↓reduceIte]

lemma craw5_priv {v s : ℕ} : S.craw 5 (S.yid v s, v) = S.w := by
  simp only [craw, off_le_yid, ↓reduceIte]

/-- Each chain class of each relation is a chain. -/
lemma rel_chain (hw : 1 ≤ S.w) {i : ℕ} (hi : i < 6) {t t' : ℕ × ℕ} (ht : t ∈ S.rel i)
    (ht' : t' ∈ S.rel i) (h : S.craw i t = S.craw i t') : Comparable t t' := by
  unfold Comparable
  interval_cases i
  · rcases mem_rel0.mp ht with ⟨c, v, k, ⟨hc, hv, hk⟩, rfl⟩ | ⟨v, s, ⟨hv, hs⟩, rfl⟩ <;>
      rcases mem_rel0.mp ht' with ⟨c', v', k', ⟨hc', hv', hk'⟩, rfl⟩ | ⟨v', s', ⟨hv', hs'⟩, rfl⟩
    · rw [craw0_core hc hv hk, craw0_core hc' hv' hk'] at h
      subst h
      dsimp only
      unfold xid
      omega
    · rw [craw0_core hc hv hk, craw0_priv] at h
      omega
    · rw [craw0_priv, craw0_core hc' hv' hk'] at h
      omega
    · dsimp only
      rcases lt_trichotomy v v' with h1 | rfl | h1
      · exact Or.inl ⟨h1.le, (yid_lt_v hs h1).le⟩
      · unfold yid
        omega
      · exact Or.inr ⟨h1.le, (yid_lt_v hs' h1).le⟩
  · rcases mem_rel1.mp ht with ⟨c, v, c2, ⟨hc, hv, hc2⟩, rfl⟩ | hd <;>
      rcases mem_rel1.mp ht' with ⟨c', v', c2', ⟨hc', hv', hc2'⟩, rfl⟩ | hd'
    · rw [craw1_core hc hv hc2, craw1_core hc' hv' hc2'] at h
      subst h
      dsimp only
      rcases lt_trichotomy c c' with h1 | rfl | h1
      · exact Or.inl ⟨(xid_lt_c hv (by norm_num) h1).le, (hid_lt_c hc2 h1).le⟩
      · unfold xid
        omega
      · exact Or.inr ⟨(xid_lt_c hv' (by norm_num) h1).le, (hid_lt_c hc2 h1).le⟩
    · obtain ⟨v', s', -, rfl⟩ := mem_diag.mp hd'
      rw [craw1_core hc hv hc2, craw_diag (by norm_num)] at h
      omega
    · obtain ⟨v, s, -, rfl⟩ := mem_diag.mp hd
      rw [craw_diag (by norm_num), craw1_core hc' hv' hc2'] at h
      omega
    · obtain ⟨v, s, -, rfl⟩ := mem_diag.mp hd
      obtain ⟨v', s', -, rfl⟩ := mem_diag.mp hd'
      dsimp only
      omega
  · rcases mem_rel2.mp ht with ⟨g, s, ⟨hg, hs⟩, rfl⟩ | hd <;>
      rcases mem_rel2.mp ht' with ⟨g', s', ⟨hg', hs'⟩, rfl⟩ | hd'
    · dsimp only
      rcases lt_trichotomy g g' with h1 | rfl | h1
      · exact Or.inl ⟨h1.le, (zid_lt_g hs h1).le⟩
      · unfold zid
        omega
      · exact Or.inr ⟨h1.le, (zid_lt_g hs' h1).le⟩
    · obtain ⟨v', s'', -, rfl⟩ := mem_diag.mp hd'
      rw [craw2_core hg, craw_diag (by norm_num)] at h
      omega
    · obtain ⟨v, s'', -, rfl⟩ := mem_diag.mp hd
      rw [craw_diag (by norm_num), craw2_core hg'] at h
      omega
    · obtain ⟨v, s, -, rfl⟩ := mem_diag.mp hd
      obtain ⟨v', s', -, rfl⟩ := mem_diag.mp hd'
      dsimp only
      omega
  · rcases mem_rel3.mp ht with ⟨g, s, c3, ⟨hg, hs, hc3⟩, rfl⟩ | hd <;>
      rcases mem_rel3.mp ht' with ⟨g', s', c3', ⟨hg', hs', hc3'⟩, rfl⟩ | hd'
    · rw [craw3_core hg hs hc3, craw3_core hg' hs' hc3'] at h
      subst h
      dsimp only
      rcases lt_trichotomy g g' with h1 | rfl | h1
      · exact Or.inl ⟨(zid_lt_g hs h1).le, (bid_lt_g hc3 h1).le⟩
      · unfold zid
        omega
      · exact Or.inr ⟨(zid_lt_g hs' h1).le, (bid_lt_g hc3 h1).le⟩
    · obtain ⟨v', s'', -, rfl⟩ := mem_diag.mp hd'
      rw [craw3_core hg hs hc3, craw_diag (by norm_num)] at h
      omega
    · obtain ⟨v, s'', -, rfl⟩ := mem_diag.mp hd
      rw [craw_diag (by norm_num), craw3_core hg' hs' hc3'] at h
      omega
    · obtain ⟨v, s, -, rfl⟩ := mem_diag.mp hd
      obtain ⟨v', s', -, rfl⟩ := mem_diag.mp hd'
      dsimp only
      omega
  · rcases mem_rel4.mp ht with ⟨g, c3, ⟨hg, hc3⟩, rfl⟩ | hd <;>
      rcases mem_rel4.mp ht' with ⟨g', c3', ⟨hg', hc3'⟩, rfl⟩ | hd'
    · dsimp only
      omega
    · obtain ⟨v', s', -, rfl⟩ := mem_diag.mp hd'
      rw [craw4_core hg hc3, craw_diag (by norm_num)] at h
      omega
    · obtain ⟨v, s, -, rfl⟩ := mem_diag.mp hd
      rw [craw_diag (by norm_num), craw4_core hg' hc3'] at h
      omega
    · obtain ⟨v, s, -, rfl⟩ := mem_diag.mp hd
      obtain ⟨v', s', -, rfl⟩ := mem_diag.mp hd'
      dsimp only
      omega
  · rcases mem_rel5.mp ht with ⟨v, hv, rfl⟩ | ⟨v, s, ⟨hv, hs⟩, rfl⟩ <;>
      rcases mem_rel5.mp ht' with ⟨v', hv', rfl⟩ | ⟨v', s', ⟨hv', hs'⟩, rfl⟩
    · dsimp only
      omega
    · rw [craw5_core, craw5_priv] at h
      omega
    · rw [craw5_priv, craw5_core] at h
      omega
    · dsimp only
      rcases lt_trichotomy v v' with h1 | rfl | h1
      · exact Or.inl ⟨(yid_lt_v hs h1).le, h1.le⟩
      · unfold yid
        omega
      · exact Or.inr ⟨(yid_lt_v hs' h1).le, h1.le⟩

lemma craw_le {i : ℕ} (hi : i < 6) {t : ℕ × ℕ} (ht : t ∈ S.rel i) : S.craw i t ≤ S.w := by
  interval_cases i
  · rcases mem_rel0.mp ht with ⟨c, v, k, ⟨hc, hv, hk⟩, rfl⟩ | ⟨v, s, -, rfl⟩
    · rw [craw0_core hc hv hk]
      omega
    · exact craw0_priv.le
  · rcases mem_rel1.mp ht with ⟨c, v, c2, ⟨hc, hv, hc2⟩, rfl⟩ | hd
    · rw [craw1_core hc hv hc2]
      omega
    · obtain ⟨v, s, -, rfl⟩ := mem_diag.mp hd
      exact (craw_diag (by norm_num)).le
  · rcases mem_rel2.mp ht with ⟨g, s, ⟨hg, -⟩, rfl⟩ | hd
    · rw [craw2_core hg]
      omega
    · obtain ⟨v, s, -, rfl⟩ := mem_diag.mp hd
      exact (craw_diag (by norm_num)).le
  · rcases mem_rel3.mp ht with ⟨g, s, c3, ⟨hg, hs, hc3⟩, rfl⟩ | hd
    · rw [craw3_core hg hs hc3]
      omega
    · obtain ⟨v, s, -, rfl⟩ := mem_diag.mp hd
      exact (craw_diag (by norm_num)).le
  · rcases mem_rel4.mp ht with ⟨g, c3, ⟨hg, hc3⟩, rfl⟩ | hd
    · rw [craw4_core hg hc3]
      omega
    · obtain ⟨v, s, -, rfl⟩ := mem_diag.mp hd
      exact (craw_diag (by norm_num)).le
  · rcases mem_rel5.mp ht with ⟨v, hv, rfl⟩ | ⟨v, s, -, rfl⟩
    · rw [craw5_core]
      omega
    · exact craw5_priv.le

variable (S) in
/-- A raw tuple's chain among the `w + 1`. -/
def ch (i : ℕ) (t : ℕ × ℕ) : Fin (S.w + 1) := ⟨min (S.craw i t) S.w, by omega⟩

lemma ch_chain (hw : 1 ≤ S.w) :
    ∀ i < 6, ∀ t ∈ S.rel i, ∀ t' ∈ S.rel i, S.ch i t = S.ch i t' → Comparable t t' := by
  intro i hi t ht t' ht' h
  have h' : min (S.craw i t) S.w = min (S.craw i t') S.w := congrArg Fin.val h
  rw [min_eq_left (craw_le hi ht), min_eq_left (craw_le hi ht')] at h'
  exact rel_chain hw hi ht ht' h'

variable (S) in
/-- The funnel as a chain graph with `w + 1` chains per relation. -/
abbrev graph (hw : 1 ≤ S.w) : ChainGraph ℕ ℕ (S.w + 1) :=
  SixDomains.graph S.ch (ch_chain (S := S) hw)

/-! ### Sizes -/

lemma card_diag : S.diag.card = S.M * S.P := by
  unfold diag
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
  intro x hx y hy hxy
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
  simp only [Prod.mk.injEq] at hxy
  obtain ⟨h1, h2⟩ := yid_inj hx.2 hy.2 hxy.1
  exact Prod.ext h1 h2

/-- The sizes of the six relations. -/
lemma card_rel :
    (S.rel 0).card = S.w * (S.M * 2) + S.M * S.P ∧
    (S.rel 1).card = S.w * (S.M * S.w) + S.M * S.P ∧
    (S.rel 2).card = S.H * S.L + S.M * S.P ∧
    (S.rel 3).card = S.H * (S.L * S.w) + S.M * S.P ∧
    (S.rel 4).card = S.H * S.w + S.M * S.P ∧ (S.rel 5).card = S.M + S.M * S.P := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [rel]
    rw [Grid.card_union_disj, Finset.card_image_of_injOn, Finset.card_image_of_injOn]
    · simp only [Finset.card_product, Finset.card_range]
    · intro x hx y hy hxy
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨h1, h2⟩ := yid_inj hx.2 hy.2 hxy.2
      exact Prod.ext h1 h2
    · intro x hx y hy hxy
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨h1, h2, h3⟩ := xid_inj hx.2.1 hx.2.2 hy.2.1 hy.2.2 hxy.2
      exact Prod.ext h1 (Prod.ext h2 h3)
    · intro t ht t' ht' he
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp ht'
      simp only [Finset.mem_product, Finset.mem_range] at hx
      simp only [Prod.mk.injEq] at he
      have := xid_lt_off hx.1 hx.2.1 hx.2.2
      have := off_le_yid (S := S) y.1 y.2
      omega
  · simp only [rel]
    rw [Grid.card_union_disj, Finset.card_image_of_injOn, card_diag]
    · simp only [Finset.card_product, Finset.card_range]
    · intro x hx y hy hxy
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨h1, h2, -⟩ := xid_inj hx.2.1 (by norm_num) hy.2.1 (by norm_num) hxy.1
      obtain ⟨-, h4⟩ := hid_inj hx.2.2 hy.2.2 hxy.2
      exact Prod.ext h1 (Prod.ext h2 h4)
    · intro t ht t' ht' he
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨v, s, -, rfl⟩ := mem_diag.mp ht'
      simp only [Finset.mem_product, Finset.mem_range] at hx
      simp only [Prod.mk.injEq] at he
      have := xid_lt_off hx.1 hx.2.1 (by norm_num : 0 < 2)
      have := off_le_yid (S := S) v s
      omega
  · simp only [rel]
    rw [Grid.card_union_disj, Finset.card_image_of_injOn, card_diag]
    · simp only [Finset.card_product, Finset.card_range]
    · intro x hx y hy hxy
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨h1, h2⟩ := zid_inj hx.2 hy.2 hxy.2
      exact Prod.ext h1 h2
    · intro t ht t' ht' he
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨v, s, -, rfl⟩ := mem_diag.mp ht'
      simp only [Finset.mem_product, Finset.mem_range] at hx
      simp only [Prod.mk.injEq] at he
      have := lt_off_of_lt_H hx.1
      have := off_le_yid (S := S) v s
      omega
  · simp only [rel]
    rw [Grid.card_union_disj, Finset.card_image_of_injOn, card_diag]
    · simp only [Finset.card_product, Finset.card_range]
    · intro x hx y hy hxy
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨h1, h2⟩ := zid_inj hx.2.1 hy.2.1 hxy.1
      obtain ⟨-, h3⟩ := bid_inj hx.2.2 hy.2.2 hxy.2
      exact Prod.ext h1 (Prod.ext h2 h3)
    · intro t ht t' ht' he
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨v, s, -, rfl⟩ := mem_diag.mp ht'
      simp only [Finset.mem_product, Finset.mem_range] at hx
      simp only [Prod.mk.injEq] at he
      have := zid_lt_off hx.1 hx.2.1
      have := off_le_yid (S := S) v s
      omega
  · simp only [rel]
    rw [Grid.card_union_disj, Finset.card_image_of_injOn, card_diag]
    · simp only [Finset.card_product, Finset.card_range]
    · intro x hx y hy hxy
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨h1, h2⟩ := bid_inj hx.2 hy.2 hxy.1
      exact Prod.ext h1 h2
    · intro t ht t' ht' he
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨v, s, -, rfl⟩ := mem_diag.mp ht'
      simp only [Finset.mem_product, Finset.mem_range] at hx
      simp only [Prod.mk.injEq] at he
      have := bid_lt_off hx.1 hx.2
      have := off_le_yid (S := S) v s
      omega
  · simp only [rel]
    rw [Grid.card_union_disj, Finset.card_image_of_injective, Finset.card_image_of_injOn,
      Finset.card_range]
    · simp only [Finset.card_product, Finset.card_range]
    · intro x hx y hy hxy
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨h1, h2⟩ := yid_inj hx.2 hy.2 hxy.1
      exact Prod.ext h1 h2
    · intro v v' h
      simp only [Prod.mk.injEq] at h
      exact h.2
    · intro t ht t' ht' he
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp ht'
      simp only [Prod.mk.injEq] at he
      have := one_le_off (S := S)
      have := off_le_yid (S := S) y.1 y.2
      omega

/-- `N`, the funnel's tuples: `6 M P + (w + 1)^2 M + w^2 (w + 1) L + w^3`. -/
theorem card_N (hw : 1 ≤ S.w) : (S.graph hw).E.card =
    6 * (S.M * S.P) + (S.w + 1) ^ 2 * S.M + S.w ^ 2 * (S.w + 1) * S.L + S.w ^ 3 := by
  change (E S.rel).card = _
  rw [card_E]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := card_rel (S := S)
  rw [h0, h1, h2, h3, h4, h5]
  unfold H
  ring

/-! ### Degrees -/

lemma outdeg_eq' (hw : 1 ≤ S.w) (v : ℕ) :
    (S.graph hw).outdeg v = ((S.rel (v % 6)).filter (fun t => t.1 = v / 6)).card :=
  SixDomains.outdeg_eq v

lemma indeg_eq' (hw : 1 ≤ S.w) (v : ℕ) :
    (S.graph hw).indeg v = ((S.rel ((v % 6 + 5) % 6)).filter (fun t => t.2 = v / 6)).card :=
  SixDomains.indeg_eq v

lemma diag_fst_le (x : ℕ) : (S.diag.filter (fun t => t.1 = x)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro t ht t' ht'
  rw [Finset.mem_filter] at ht ht'
  obtain ⟨ht1, h1⟩ := ht
  obtain ⟨ht1', h1'⟩ := ht'
  obtain ⟨v, s, -, rfl⟩ := mem_diag.mp ht1
  obtain ⟨v', s', -, rfl⟩ := mem_diag.mp ht1'
  simp only at h1 h1'
  exact Prod.ext (h1.trans h1'.symm) (h1.trans h1'.symm)

lemma diag_snd_le (x : ℕ) : (S.diag.filter (fun t => t.2 = x)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro t ht t' ht'
  rw [Finset.mem_filter] at ht ht'
  obtain ⟨ht1, h1⟩ := ht
  obtain ⟨ht1', h1'⟩ := ht'
  obtain ⟨v, s, -, rfl⟩ := mem_diag.mp ht1
  obtain ⟨v', s', -, rfl⟩ := mem_diag.mp ht1'
  simp only at h1 h1'
  exact Prod.ext (h1.trans h1'.symm) (h1.trans h1'.symm)

lemma out0 {x : ℕ} (hx : S.M ≤ x) : ((S.rel 0).filter (fun t => t.1 = x)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t ht htx
  rcases mem_rel0.mp ht with ⟨c, v, k, ⟨-, hv, -⟩, rfl⟩ | ⟨v, s, ⟨hv, -⟩, rfl⟩ <;>
  · simp only at htx
    omega

lemma in5 {x : ℕ} (hx : S.M ≤ x) : ((S.rel 5).filter (fun t => t.2 = x)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t ht htx
  rcases mem_rel5.mp ht with ⟨v, hv, rfl⟩ | ⟨v, s, ⟨hv, -⟩, rfl⟩ <;>
  · simp only at htx
    omega

lemma out1 (x : ℕ) : ((S.rel 1).filter (fun t => t.1 = x)).card ≤ S.w + 1 := by
  simp only [rel]
  refine Grid.card_filter_union_le (a := S.w) (b := 1) _ ?_ (diag_fst_le x)
  apply card_le_of_injOn' (fun t => t.2 % S.w)
  · intro t ht
    rw [Finset.mem_filter, Finset.mem_image] at ht
    obtain ⟨⟨y, hy, rfl⟩, -⟩ := ht
    simp only [Finset.mem_product, Finset.mem_range] at hy
    exact Nat.mod_lt _ (by omega)
  · intro t ht t' ht' he
    rw [Finset.mem_filter, Finset.mem_image] at ht ht'
    obtain ⟨⟨y, hy, rfl⟩, h1⟩ := ht
    obtain ⟨⟨y', hy', rfl⟩, h1'⟩ := ht'
    simp only [Finset.mem_product, Finset.mem_range] at hy hy'
    simp only at h1 h1' he
    rw [hid_mod hy.2.2, hid_mod hy'.2.2] at he
    obtain ⟨e1, e2, -⟩ := xid_inj hy.2.1 (by norm_num) hy'.2.1 (by norm_num) (h1.trans h1'.symm)
    rw [e1, e2, he]

lemma out2 (x : ℕ) : ((S.rel 2).filter (fun t => t.1 = x)).card ≤ S.L + 1 := by
  simp only [rel]
  refine Grid.card_filter_union_le (a := S.L) (b := 1) _ ?_ (diag_fst_le x)
  apply card_le_of_injOn' (fun t => t.2 % S.L)
  · intro t ht
    rw [Finset.mem_filter, Finset.mem_image] at ht
    obtain ⟨⟨y, hy, rfl⟩, -⟩ := ht
    simp only [Finset.mem_product, Finset.mem_range] at hy
    exact Nat.mod_lt _ (by omega)
  · intro t ht t' ht' he
    rw [Finset.mem_filter, Finset.mem_image] at ht ht'
    obtain ⟨⟨y, hy, rfl⟩, h1⟩ := ht
    obtain ⟨⟨y', hy', rfl⟩, h1'⟩ := ht'
    simp only [Finset.mem_product, Finset.mem_range] at hy hy'
    simp only at h1 h1' he
    rw [show S.zid y.1 y.2 % S.L = y.2 from radix_mod hy.2,
      show S.zid y'.1 y'.2 % S.L = y'.2 from radix_mod hy'.2] at he
    have e1 : y.1 = y'.1 := h1.trans h1'.symm
    rw [e1, he]

lemma out3 (x : ℕ) : ((S.rel 3).filter (fun t => t.1 = x)).card ≤ S.w + 1 := by
  simp only [rel]
  refine Grid.card_filter_union_le (a := S.w) (b := 1) _ ?_ (diag_fst_le x)
  apply card_le_of_injOn' (fun t => t.2 % S.w)
  · intro t ht
    rw [Finset.mem_filter, Finset.mem_image] at ht
    obtain ⟨⟨y, hy, rfl⟩, -⟩ := ht
    simp only [Finset.mem_product, Finset.mem_range] at hy
    exact Nat.mod_lt _ (by omega)
  · intro t ht t' ht' he
    rw [Finset.mem_filter, Finset.mem_image] at ht ht'
    obtain ⟨⟨y, hy, rfl⟩, h1⟩ := ht
    obtain ⟨⟨y', hy', rfl⟩, h1'⟩ := ht'
    simp only [Finset.mem_product, Finset.mem_range] at hy hy'
    simp only at h1 h1' he
    rw [bid_mod hy.2.2, bid_mod hy'.2.2] at he
    obtain ⟨e1, e2⟩ := zid_inj hy.2.1 hy'.2.1 (h1.trans h1'.symm)
    rw [e1, e2, he]

lemma out4 (x : ℕ) : ((S.rel 4).filter (fun t => t.1 = x)).card ≤ 2 := by
  simp only [rel]
  refine Grid.card_filter_union_le (a := 1) (b := 1) _ ?_ (diag_fst_le x)
  rw [Finset.card_le_one]
  intro t ht t' ht'
  rw [Finset.mem_filter, Finset.mem_image] at ht ht'
  obtain ⟨⟨y, hy, rfl⟩, h1⟩ := ht
  obtain ⟨⟨y', hy', rfl⟩, h1'⟩ := ht'
  simp only [Finset.mem_product, Finset.mem_range] at hy hy'
  simp only at h1 h1'
  obtain ⟨e1, e2⟩ := bid_inj hy.2 hy'.2 (h1.trans h1'.symm)
  rw [e1, e2]

lemma out5 (x : ℕ) : ((S.rel 5).filter (fun t => t.1 = x)).card ≤ S.M + 1 := by
  simp only [rel]
  refine Grid.card_filter_union_le (a := S.M) (b := 1) _ ?_ ?_
  · apply card_le_of_injOn' (fun t => t.2)
    · intro t ht
      rw [Finset.mem_filter, Finset.mem_image] at ht
      obtain ⟨⟨v, hv, rfl⟩, -⟩ := ht
      exact Finset.mem_range.mp hv
    · intro t ht t' ht' he
      rw [Finset.mem_filter, Finset.mem_image] at ht ht'
      obtain ⟨⟨v, -, rfl⟩, -⟩ := ht
      obtain ⟨⟨v', -, rfl⟩, -⟩ := ht'
      simp only at he
      rw [he]
  · rw [Finset.card_le_one]
    intro t ht t' ht'
    rw [Finset.mem_filter, Finset.mem_image] at ht ht'
    obtain ⟨⟨y, hy, rfl⟩, h1⟩ := ht
    obtain ⟨⟨y', hy', rfl⟩, h1'⟩ := ht'
    simp only [Finset.mem_product, Finset.mem_range] at hy hy'
    simp only at h1 h1'
    obtain ⟨e1, e2⟩ := yid_inj hy.2 hy'.2 (h1.trans h1'.symm)
    rw [e1, e2]

lemma in0 (x : ℕ) : ((S.rel 0).filter (fun t => t.2 = x)).card ≤ 2 := by
  simp only [rel]
  refine Grid.card_filter_union_le (a := 1) (b := 1) _ ?_ ?_
  · rw [Finset.card_le_one]
    intro t ht t' ht'
    rw [Finset.mem_filter, Finset.mem_image] at ht ht'
    obtain ⟨⟨y, hy, rfl⟩, h1⟩ := ht
    obtain ⟨⟨y', hy', rfl⟩, h1'⟩ := ht'
    simp only [Finset.mem_product, Finset.mem_range] at hy hy'
    simp only at h1 h1'
    obtain ⟨e1, e2, e3⟩ := xid_inj hy.2.1 hy.2.2 hy'.2.1 hy'.2.2 (h1.trans h1'.symm)
    rw [e1, e2, e3]
  · rw [Finset.card_le_one]
    intro t ht t' ht'
    rw [Finset.mem_filter, Finset.mem_image] at ht ht'
    obtain ⟨⟨y, hy, rfl⟩, h1⟩ := ht
    obtain ⟨⟨y', hy', rfl⟩, h1'⟩ := ht'
    simp only [Finset.mem_product, Finset.mem_range] at hy hy'
    simp only at h1 h1'
    obtain ⟨e1, e2⟩ := yid_inj hy.2 hy'.2 (h1.trans h1'.symm)
    rw [e1, e2]

lemma in1 (x : ℕ) : ((S.rel 1).filter (fun t => t.2 = x)).card ≤ S.M + 1 := by
  simp only [rel]
  refine Grid.card_filter_union_le (a := S.M) (b := 1) _ ?_ (diag_snd_le x)
  apply card_le_of_injOn' (fun t => t.1 / 2 % S.M)
  · intro t ht
    rw [Finset.mem_filter, Finset.mem_image] at ht
    obtain ⟨⟨y, hy, rfl⟩, -⟩ := ht
    simp only [Finset.mem_product, Finset.mem_range] at hy
    exact Nat.mod_lt _ (by omega)
  · intro t ht t' ht' he
    rw [Finset.mem_filter, Finset.mem_image] at ht ht'
    obtain ⟨⟨y, hy, rfl⟩, h1⟩ := ht
    obtain ⟨⟨y', hy', rfl⟩, h1'⟩ := ht'
    simp only [Finset.mem_product, Finset.mem_range] at hy hy'
    simp only at h1 h1' he
    rw [xid_half (by norm_num), xid_half (by norm_num), radix_mod hy.2.1,
      radix_mod hy'.2.1] at he
    obtain ⟨e1, e3⟩ := hid_inj hy.2.2 hy'.2.2 (h1.trans h1'.symm)
    rw [e1, he, e3]

lemma in2 (x : ℕ) : ((S.rel 2).filter (fun t => t.2 = x)).card ≤ 2 := by
  simp only [rel]
  refine Grid.card_filter_union_le (a := 1) (b := 1) _ ?_ (diag_snd_le x)
  rw [Finset.card_le_one]
  intro t ht t' ht'
  rw [Finset.mem_filter, Finset.mem_image] at ht ht'
  obtain ⟨⟨y, hy, rfl⟩, h1⟩ := ht
  obtain ⟨⟨y', hy', rfl⟩, h1'⟩ := ht'
  simp only [Finset.mem_product, Finset.mem_range] at hy hy'
  simp only at h1 h1'
  obtain ⟨e1, e2⟩ := zid_inj hy.2 hy'.2 (h1.trans h1'.symm)
  rw [e1, e2]

lemma in3 (x : ℕ) : ((S.rel 3).filter (fun t => t.2 = x)).card ≤ S.L + 1 := by
  simp only [rel]
  refine Grid.card_filter_union_le (a := S.L) (b := 1) _ ?_ (diag_snd_le x)
  apply card_le_of_injOn' (fun t => t.1 % S.L)
  · intro t ht
    rw [Finset.mem_filter, Finset.mem_image] at ht
    obtain ⟨⟨y, hy, rfl⟩, -⟩ := ht
    simp only [Finset.mem_product, Finset.mem_range] at hy
    exact Nat.mod_lt _ (by omega)
  · intro t ht t' ht' he
    rw [Finset.mem_filter, Finset.mem_image] at ht ht'
    obtain ⟨⟨y, hy, rfl⟩, h1⟩ := ht
    obtain ⟨⟨y', hy', rfl⟩, h1'⟩ := ht'
    simp only [Finset.mem_product, Finset.mem_range] at hy hy'
    simp only at h1 h1' he
    rw [show S.zid y.1 y.2.1 % S.L = y.2.1 from radix_mod hy.2.1,
      show S.zid y'.1 y'.2.1 % S.L = y'.2.1 from radix_mod hy'.2.1] at he
    obtain ⟨e1, e3⟩ := bid_inj hy.2.2 hy'.2.2 (h1.trans h1'.symm)
    rw [e1, he, e3]

lemma in4 (x : ℕ) : ((S.rel 4).filter (fun t => t.2 = x)).card ≤ S.H * S.w + 1 := by
  simp only [rel]
  refine Grid.card_filter_union_le (a := S.H * S.w) (b := 1) _ ?_ (diag_snd_le x)
  apply card_le_of_injOn' (fun t => t.1)
  · intro t ht
    rw [Finset.mem_filter, Finset.mem_image] at ht
    obtain ⟨⟨y, hy, rfl⟩, -⟩ := ht
    simp only [Finset.mem_product, Finset.mem_range] at hy
    exact bid_lt_Hw hy.1 hy.2
  · intro t ht t' ht' he
    rw [Finset.mem_filter, Finset.mem_image] at ht ht'
    obtain ⟨⟨y, hy, rfl⟩, -⟩ := ht
    obtain ⟨⟨y', hy', rfl⟩, -⟩ := ht'
    simp only at he
    rw [he]

/-- Every other value has degree at most `2 P + 2 w`. -/
lemma deg_le (hS : S.Valid) {v : ℕ} (hv : ¬ S.IsAlpha v) :
    (S.graph hS.w_pos).deg v ≤ 2 * S.P + 2 * S.w := by
  unfold ChainGraph.deg
  rw [outdeg_eq', indeg_eq']
  have hM := hS.M_pos
  have hP := hS.P_two
  have h1 := hS.lift_hub
  have h2 : S.M + S.H * S.w + 2 ≤ 2 * S.P + 2 * S.w := hS.lift_x5
  obtain ⟨d, hd⟩ : ∃ d, v % 6 = d := ⟨_, rfl⟩
  have hd6 : d < 6 := hd ▸ Nat.mod_lt _ (by norm_num)
  rw [hd]
  interval_cases d
  · have hx : S.M ≤ v / 6 := by
      by_contra h
      exact hv ⟨hd, by omega⟩
    simp only [Nat.reduceAdd, Nat.reduceMod]
    rw [out0 hx, in5 hx]
    omega
  · simp only [Nat.reduceAdd, Nat.reduceMod]
    have := out1 (S := S) (v / 6)
    have := in0 (S := S) (v / 6)
    omega
  · simp only [Nat.reduceAdd, Nat.reduceMod]
    have := out2 (S := S) (v / 6)
    have := in1 (S := S) (v / 6)
    omega
  · simp only [Nat.reduceAdd, Nat.reduceMod]
    have := out3 (S := S) (v / 6)
    have := in2 (S := S) (v / 6)
    omega
  · simp only [Nat.reduceAdd, Nat.reduceMod]
    have := out4 (S := S) (v / 6)
    have := in3 (S := S) (v / 6)
    omega
  · simp only [Nat.reduceAdd, Nat.reduceMod]
    have := out5 (S := S) (v / 6)
    have := in4 (S := S) (v / 6)
    omega

lemma alpha_out {a : ℕ} (ha : a < S.M) :
    2 * S.w + S.P ≤ ((S.rel 0).filter (fun t => t.1 = a)).card := by
  have hsub : (range S.w ×ˢ range 2).image (fun x => (a, S.xid x.1 a x.2)) ∪
      (range S.P).image (fun s => (a, S.yid a s)) ⊆ (S.rel 0).filter (fun t => t.1 = a) := by
    intro t ht
    rw [Finset.mem_filter, mem_rel0]
    rcases Finset.mem_union.mp ht with h | h
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
      simp only [Finset.mem_product, Finset.mem_range] at hx
      exact ⟨Or.inl ⟨x.1, a, x.2, ⟨hx.1, ha, hx.2⟩, rfl⟩, rfl⟩
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h
      exact ⟨Or.inr ⟨a, s, ⟨ha, Finset.mem_range.mp hs⟩, rfl⟩, rfl⟩
  refine le_trans (le_of_eq ?_) (Finset.card_le_card hsub)
  rw [Grid.card_union_disj, Finset.card_image_of_injOn, Finset.card_image_of_injective,
    Finset.card_product, Finset.card_range, Finset.card_range, Finset.card_range]
  · ring
  · intro s s' h
    simp only [Prod.mk.injEq] at h
    unfold yid at h
    omega
  · intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨h1, -, h3⟩ := xid_inj ha hx.2 ha hy.2 hxy.2
    exact Prod.ext h1 h3
  · intro t ht t' ht' he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp ht'
    simp only [Finset.mem_product, Finset.mem_range] at hx
    simp only [Prod.mk.injEq] at he
    have := xid_lt_off hx.1 ha hx.2
    have := off_le_yid (S := S) a s
    omega

lemma alpha_in {a : ℕ} (ha : a < S.M) :
    1 + S.P ≤ ((S.rel 5).filter (fun t => t.2 = a)).card := by
  have hsub : {((0 : ℕ), a)} ∪ (range S.P).image (fun s => (S.yid a s, a)) ⊆
      (S.rel 5).filter (fun t => t.2 = a) := by
    intro t ht
    rw [Finset.mem_filter, mem_rel5]
    rcases Finset.mem_union.mp ht with h | h
    · rw [Finset.mem_singleton] at h
      subst h
      exact ⟨Or.inl ⟨a, ha, rfl⟩, rfl⟩
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h
      exact ⟨Or.inr ⟨a, s, ⟨ha, Finset.mem_range.mp hs⟩, rfl⟩, rfl⟩
  refine le_trans (le_of_eq ?_) (Finset.card_le_card hsub)
  rw [Grid.card_union_disj, Finset.card_singleton, Finset.card_image_of_injective,
    Finset.card_range]
  · intro s s' h
    simp only [Prod.mk.injEq] at h
    unfold yid at h
    omega
  · intro t ht t' ht' he
    rw [Finset.mem_singleton] at ht
    subst ht
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp ht'
    simp only [Prod.mk.injEq] at he
    have := one_le_off (S := S)
    have := off_le_yid (S := S) a s
    omega

/-- An alpha has degree at least `2 P + 2 w + 1`. -/
lemma alpha_deg (hw : 1 ≤ S.w) {a : ℕ} (ha : a < S.M) :
    2 * S.P + 2 * S.w + 1 ≤ (S.graph hw).deg (6 * a) := by
  unfold ChainGraph.deg
  rw [outdeg_eq', indeg_eq']
  have e3 : ((6 * a) % 6 + 5) % 6 = 5 := by omega
  have e1 : (6 * a) % 6 = 0 := by omega
  have e2 : (6 * a) / 6 = a := by omega
  rw [e3, e1, e2]
  have h1 := alpha_out (S := S) ha
  have h2 := alpha_in (S := S) ha
  omega

/-! ### The degree order takes the alphas first -/

variable (S) in
/-- `pos` is a fat-thin order of the funnel: injective and non-increasing in degree. -/
def IsOrder (hw : 1 ≤ S.w) (pos : ℕ → ℕ) : Prop :=
  Function.Injective pos ∧ ∀ u v, pos u < pos v → (S.graph hw).deg v ≤ (S.graph hw).deg u

lemma exists_order (hw : 1 ≤ S.w) : ∃ pos, S.IsOrder hw pos :=
  exists_degree_order (S.graph hw)

/-- Only alphas are processed before an alpha. -/
lemma before_alpha (hS : S.Valid) {pos : ℕ → ℕ} (ho : S.IsOrder hS.w_pos pos) {u v : ℕ}
    (hv : S.IsAlpha v) (huv : pos u < pos v) : S.IsAlpha u := by
  by_contra hu
  have h1 := ho.2 u v huv
  have h2 := deg_le hS hu
  have h3 := alpha_deg hS.w_pos hv.2
  have e : 6 * (v / 6) = v := by have := hv.1; omega
  rw [e] at h3
  omega

/-- Every alpha is processed before every other value. -/
lemma alpha_before (hS : S.Valid) {pos : ℕ → ℕ} (ho : S.IsOrder hS.w_pos pos) {u v : ℕ}
    (hu : S.IsAlpha u) (hv : ¬ S.IsAlpha v) : pos u < pos v := by
  rcases lt_trichotomy (pos u) (pos v) with h | h | h
  · exact h
  · exact absurd (ho.1 h ▸ hu) hv
  · exact absurd (before_alpha hS ho hu h) hv

/-- When an alpha is processed, a tuple with no other alpha as an end is live. -/
lemma live_at_alpha (hS : S.Valid) {pos : ℕ → ℕ} (ho : S.IsOrder hS.w_pos pos) {v : ℕ}
    (hv : S.IsAlpha v) {x y : ℕ} (hxy : (x, y) ∈ E S.rel) (hx : x % 6 = 0 → x = v)
    (hy : y % 6 = 0 → y = v) : (x, y) ∈ (S.graph hS.w_pos).live pos v := by
  apply (S.graph hS.w_pos).mem_live_of hxy
  intro u hu
  have hua := before_alpha hS ho hv hu
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only at h
    subst h
    have := hx hua.1
    subst this
    exact lt_irrefl _ hu
  · simp only at h
    subst h
    have := hy hua.1
    subst this
    exact lt_irrefl _ hu

/-- Every tuple out of domain 0 leaves an alpha and is fat there. -/
lemma fat_alpha (hS : S.Valid) {a b : ℕ} (hab : (a, b) ∈ E S.rel) (ha : a % 6 = 0) :
    a / 6 < S.M ∧ (S.graph hS.w_pos).FatOut (a, b) := by
  have hr := raw_mem hab
  have hd := dom_step hab
  rw [ha] at hr hd
  rcases mem_rel0.mp hr with ⟨c, v, k, ⟨hc, hv, hk⟩, h⟩ | ⟨v, s, ⟨hv, hs⟩, h⟩
  · simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hm : (6 * v, 6 * S.xid c v (1 - k) + 1) ∈ E S.rel :=
      mem_E_of (i := 0) (by norm_num)
        (mem_rel0.mpr (Or.inl ⟨c, v, 1 - k, ⟨hc, hv, by omega⟩, rfl⟩))
    refine ⟨by omega, (6 * v, 6 * S.xid c v (1 - k) + 1), hm, ?_, ?_, ?_⟩
    · change 6 * v = a
      omega
    · change 6 * S.xid c v (1 - k) + 1 ≠ b
      unfold xid at h2 ⊢
      omega
    · rw [SixDomains.chainOf_eq, SixDomains.chainOf_eq]
      have e1 : (6 * v, 6 * S.xid c v (1 - k) + 1).1 % 6 = 0 := by simp only; omega
      have e2 : (6 * v, 6 * S.xid c v (1 - k) + 1).1 / 6 = v := by simp only; omega
      have e3 : (6 * v, 6 * S.xid c v (1 - k) + 1).2 / 6 = S.xid c v (1 - k) := by
        simp only; omega
      have e4 : (a, b).1 % 6 = 0 := ha
      have e5 : (a, b).1 / 6 = v := h1.symm
      have e6 : (a, b).2 / 6 = S.xid c v k := h2.symm
      rw [e1, e2, e3, e4, e5, e6]
      apply Fin.ext
      simp only [ch, craw0_core hc hv hk, craw0_core hc hv (by omega : 1 - k < 2)]
  · simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨s', hs'P, hss⟩ : ∃ s', s' < S.P ∧ s' ≠ s := by
      have := hS.P_two
      exact ⟨if s = 0 then 1 else 0, by split_ifs <;> omega, by split_ifs <;> omega⟩
    have hm : (6 * v, 6 * S.yid v s' + 1) ∈ E S.rel :=
      mem_E_of (i := 0) (by norm_num) (mem_rel0.mpr (Or.inr ⟨v, s', ⟨hv, hs'P⟩, rfl⟩))
    refine ⟨by omega, (6 * v, 6 * S.yid v s' + 1), hm, ?_, ?_, ?_⟩
    · change 6 * v = a
      omega
    · change 6 * S.yid v s' + 1 ≠ b
      intro hb
      have : S.yid v s' = S.yid v s := by omega
      exact hss (yid_inj hs'P hs this).2
    · rw [SixDomains.chainOf_eq, SixDomains.chainOf_eq]
      have e1 : (6 * v, 6 * S.yid v s' + 1).1 % 6 = 0 := by simp only; omega
      have e2 : (6 * v, 6 * S.yid v s' + 1).1 / 6 = v := by simp only; omega
      have e3 : (6 * v, 6 * S.yid v s' + 1).2 / 6 = S.yid v s' := by simp only; omega
      have e4 : (a, b).1 % 6 = 0 := ha
      have e5 : (a, b).1 / 6 = v := h1.symm
      have e6 : (a, b).2 / 6 = S.yid v s := h2.symm
      rw [e1, e2, e3, e4, e5, e6]
      apply Fin.ext
      simp only [ch, craw0_priv]

end Shape

end Funnel

end BaseMonoidLattice
