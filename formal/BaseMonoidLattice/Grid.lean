/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.SixDomains

/-!
# R1's hub grid

`docs/MULTI_BASE_LATTICE.md`, R1: the meeting values are not `O(w N)`; the
hub grid holds `0.06` to `0.08 w^2 N`. The instance is
`grid_instance(w, 1)` of `tools/multi_base/multi_base_hexagon_grid.py`
(with `groups` groups the instance is that many disjoint copies, every
count multiplied alike): `M = w^2` alphas, each with a fat run of two
values in each of `w` chains, both forward and backward; every value of
chain `c` feeds the `w` hubs `(c, c2)`, and the hubs feed back every value
of chain `c`; each of the `M` hubs is joined both ways to its own block of
`D = 2 w^2` values; `P = 2 w^2 - 2 w + 2` private hexagons per alpha lift
its degree to `4 w^2 + 4`, above the hubs' `4 w^2`. This file builds the
six relations, their chains (`w + 1` per relation) and their sizes.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace Grid

open SixDomains

/-- The number of alphas and of hubs, `w^2`. -/
def M (w : ℕ) : ℕ := w * w

/-- The values of one hub's block, `2 w^2`. -/
def D (w : ℕ) : ℕ := 2 * M w

/-- The private hexagons of one alpha, `2 w^2 - 2 w + 2`. -/
def P (w : ℕ) : ℕ := 2 * M w + 2 - 2 * w

/-- The offset of the private values, above every other value. -/
def off (w : ℕ) : ℕ := M w * D w

/-- The value of domains 1 and 5 in chain `c` of alpha `v`, the `k`-th of
its run of two. -/
def xid (w c v k : ℕ) : ℕ := (c * M w + v) * 2 + k

/-- Hub `(c, c2)`. -/
def hid (w c c2 : ℕ) : ℕ := c * w + c2

/-- The `s`-th value of hub `h`'s block. -/
def zid (w h s : ℕ) : ℕ := h * D w + s

/-- The `s`-th private value of alpha `v`. -/
def yid (w v s : ℕ) : ℕ := off w + v * P w + s

/-- The private tuples of relations 1 to 4: each private value to itself. -/
def diag (w : ℕ) : Finset (ℕ × ℕ) :=
  (range (M w) ×ˢ range (P w)).image (fun x => (yid w x.1 x.2, yid w x.1 x.2))

/-- Relation `i` of the hub grid. -/
def rel (w : ℕ) : ℕ → Finset (ℕ × ℕ)
  | 0 => (range w ×ˢ range (M w) ×ˢ range 2).image (fun x => (x.2.1, xid w x.1 x.2.1 x.2.2)) ∪
      (range (M w) ×ˢ range (P w)).image (fun x => (x.1, yid w x.1 x.2))
  | 1 => (range w ×ˢ range (M w) ×ˢ range 2 ×ˢ range w).image
        (fun x => (xid w x.1 x.2.1 x.2.2.1, hid w x.1 x.2.2.2)) ∪ diag w
  | 2 => (range (M w) ×ˢ range (D w)).image (fun x => (x.1, zid w x.1 x.2)) ∪ diag w
  | 3 => (range (M w) ×ˢ range (D w)).image (fun x => (zid w x.1 x.2, x.1)) ∪ diag w
  | 4 => (range w ×ˢ range w ×ˢ range (M w) ×ˢ range 2).image
        (fun x => (hid w x.1 x.2.1, xid w x.1 x.2.2.1 x.2.2.2)) ∪ diag w
  | 5 => (range w ×ˢ range (M w) ×ˢ range 2).image (fun x => (xid w x.1 x.2.1 x.2.2, x.2.1)) ∪
      (range (M w) ×ˢ range (P w)).image (fun x => (yid w x.1 x.2, x.1))
  | _ => ∅

lemma mem_diag {w : ℕ} {t : ℕ × ℕ} :
    t ∈ diag w ↔ ∃ v s, (v < M w ∧ s < P w) ∧ (yid w v s, yid w v s) = t := by
  simp only [diag, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel0 {w : ℕ} {t : ℕ × ℕ} :
    t ∈ rel w 0 ↔ (∃ c v k, (c < w ∧ v < M w ∧ k < 2) ∧ (v, xid w c v k) = t) ∨
      ∃ v s, (v < M w ∧ s < P w) ∧ (v, yid w v s) = t := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel1 {w : ℕ} {t : ℕ × ℕ} :
    t ∈ rel w 1 ↔ (∃ c v k c2, (c < w ∧ v < M w ∧ k < 2 ∧ c2 < w) ∧
      (xid w c v k, hid w c c2) = t) ∨ t ∈ diag w := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel2 {w : ℕ} {t : ℕ × ℕ} :
    t ∈ rel w 2 ↔ (∃ h s, (h < M w ∧ s < D w) ∧ (h, zid w h s) = t) ∨ t ∈ diag w := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel3 {w : ℕ} {t : ℕ × ℕ} :
    t ∈ rel w 3 ↔ (∃ h s, (h < M w ∧ s < D w) ∧ (zid w h s, h) = t) ∨ t ∈ diag w := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel4 {w : ℕ} {t : ℕ × ℕ} :
    t ∈ rel w 4 ↔ (∃ c c2 v k, (c < w ∧ c2 < w ∧ v < M w ∧ k < 2) ∧
      (hid w c c2, xid w c v k) = t) ∨ t ∈ diag w := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel5 {w : ℕ} {t : ℕ × ℕ} :
    t ∈ rel w 5 ↔ (∃ c v k, (c < w ∧ v < M w ∧ k < 2) ∧ (xid w c v k, v) = t) ∨
      ∃ v s, (v < M w ∧ s < P w) ∧ (yid w v s, v) = t := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma M_ge (w : ℕ) : w ≤ M w := Nat.le_mul_self w

lemma P_add (w : ℕ) : P w + 2 * w = 2 * M w + 2 := by
  have := M_ge w
  unfold P
  omega

lemma off_eq (w : ℕ) : off w = 2 * (M w * M w) := by
  unfold off D
  ring

lemma M_le_off {w : ℕ} (hw : 1 ≤ w) : M w ≤ off w := by
  have h : 1 ≤ M w := le_trans hw (M_ge w)
  have : M w * 1 ≤ M w * M w := Nat.mul_le_mul_left _ h
  rw [off_eq]
  omega

lemma xid_lt_off {w c v k : ℕ} (hc : c < w) (hv : v < M w) (hk : k < 2) :
    xid w c v k < off w := by
  have h1 : c * M w + v < w * M w + 0 := radix_lt hv hc
  have h2 : w * M w ≤ M w * M w := Nat.mul_le_mul_right _ (M_ge w)
  rw [off_eq]
  unfold xid
  omega

lemma hid_lt_M {w c c2 : ℕ} (hc : c < w) (hc2 : c2 < w) : hid w c c2 < M w := by
  have : c * w + c2 < w * w + 0 := radix_lt hc2 hc
  unfold hid M
  omega

lemma zid_lt_off {w h s : ℕ} (hh : h < M w) (hs : s < D w) : zid w h s < off w := by
  have : h * D w + s < M w * D w + 0 := radix_lt hs hh
  unfold zid off
  omega

lemma off_le_yid (w v s : ℕ) : off w ≤ yid w v s := by
  unfold yid
  omega

lemma xid_half {w c v k : ℕ} (hk : k < 2) : xid w c v k / 2 = c * M w + v := by
  unfold xid
  omega

lemma xid_c {w c v k : ℕ} (hv : v < M w) (hk : k < 2) : xid w c v k / 2 / M w = c := by
  rw [xid_half hk, radix_div hv]

lemma xid_inj {w c v k c' v' k' : ℕ} (hv : v < M w) (hk : k < 2) (hv' : v' < M w)
    (hk' : k' < 2) (h : xid w c v k = xid w c' v' k') : c = c' ∧ v = v' ∧ k = k' := by
  unfold xid at h
  have h1 : c * M w + v = c' * M w + v' := by omega
  obtain ⟨hc, hv⟩ := radix_inj hv hv' h1
  exact ⟨hc, hv, by omega⟩

lemma xid_lt_c {w c v k c' v' k' : ℕ} (hv : v < M w) (hk : k < 2) (h : c < c') :
    xid w c v k < xid w c' v' k' := by
  have := radix_lt (b' := v') hv h
  unfold xid
  omega

lemma hid_mod {w c c2 : ℕ} (hc2 : c2 < w) : hid w c c2 % w = c2 := radix_mod hc2

lemma hid_inj {w c c2 c' c2' : ℕ} (hc2 : c2 < w) (hc2' : c2' < w)
    (h : hid w c c2 = hid w c' c2') : c = c' ∧ c2 = c2' := radix_inj hc2 hc2' h

lemma hid_lt_c {w c c2 c' c2' : ℕ} (hc2 : c2 < w) (h : c < c') : hid w c c2 < hid w c' c2' :=
  radix_lt hc2 h

lemma zid_inj {w h s h' s' : ℕ} (hs : s < D w) (hs' : s' < D w)
    (he : zid w h s = zid w h' s') : h = h' ∧ s = s' := radix_inj hs hs' he

lemma zid_lt_h {w h s h' s' : ℕ} (hs : s < D w) (hh : h < h') : zid w h s < zid w h' s' :=
  radix_lt hs hh

lemma yid_inj {w v s v' s' : ℕ} (hs : s < P w) (hs' : s' < P w)
    (h : yid w v s = yid w v' s') : v = v' ∧ s = s' := by
  unfold yid at h
  exact radix_inj hs hs' (by omega)

lemma yid_lt_v {w v s v' s' : ℕ} (hs : s < P w) (h : v < v') : yid w v s < yid w v' s' := by
  have := radix_lt (b' := s') hs h
  unfold yid
  omega

/-- The chain of a raw tuple of relation `i`: the alpha's chain `c` in
relations 0 and 5, the hub column `c2` in relations 1 and 4, one chain in
relations 2 and 3, and chain `w` for the private tuples. -/
def craw (w : ℕ) : ℕ → ℕ × ℕ → ℕ
  | 0, t => if off w ≤ t.2 then w else t.2 / 2 / M w
  | 1, t => if off w ≤ t.1 then w else t.2 % w
  | 2, t => if off w ≤ t.1 then w else 0
  | 3, t => if off w ≤ t.1 then w else 0
  | 4, t => if off w ≤ t.1 then w else t.1 % w
  | 5, t => if off w ≤ t.1 then w else t.1 / 2 / M w
  | _, _ => 0

lemma craw0_core {w c v k : ℕ} (hc : c < w) (hv : v < M w) (hk : k < 2) :
    craw w 0 (v, xid w c v k) = c := by
  have h := not_le.mpr (xid_lt_off hc hv hk)
  simp only [craw, h, ↓reduceIte]
  exact xid_c hv hk

lemma craw0_priv {w v s : ℕ} : craw w 0 (v, yid w v s) = w := by
  simp only [craw, off_le_yid, ↓reduceIte]

lemma craw1_core {w c v k c2 : ℕ} (hc : c < w) (hv : v < M w) (hk : k < 2) (hc2 : c2 < w) :
    craw w 1 (xid w c v k, hid w c c2) = c2 := by
  have h := not_le.mpr (xid_lt_off hc hv hk)
  simp only [craw, h, ↓reduceIte]
  exact hid_mod hc2

lemma craw_diag {w i v s : ℕ} (hi : 1 ≤ i ∧ i ≤ 4) : craw w i (yid w v s, yid w v s) = w := by
  obtain ⟨h1, h4⟩ := hi
  interval_cases i <;> simp only [craw, off_le_yid, ↓reduceIte]

lemma craw2_core {w h s : ℕ} (hw : 1 ≤ w) (hh : h < M w) : craw w 2 (h, zid w h s) = 0 := by
  have h' := not_le.mpr (lt_of_lt_of_le hh (M_le_off hw))
  simp only [craw, h', ↓reduceIte]

lemma craw3_core {w h s : ℕ} (hh : h < M w) (hs : s < D w) : craw w 3 (zid w h s, h) = 0 := by
  have h' := not_le.mpr (zid_lt_off hh hs)
  simp only [craw, h', ↓reduceIte]

lemma craw4_core {w c c2 v k : ℕ} (hw : 1 ≤ w) (hc : c < w) (hc2 : c2 < w) :
    craw w 4 (hid w c c2, xid w c v k) = c2 := by
  have h := not_le.mpr (lt_of_lt_of_le (hid_lt_M hc hc2) (M_le_off hw))
  simp only [craw, h, ↓reduceIte]
  exact hid_mod hc2

lemma craw5_core {w c v k : ℕ} (hc : c < w) (hv : v < M w) (hk : k < 2) :
    craw w 5 (xid w c v k, v) = c := by
  have h := not_le.mpr (xid_lt_off hc hv hk)
  simp only [craw, h, ↓reduceIte]
  exact xid_c hv hk

lemma craw5_priv {w v s : ℕ} : craw w 5 (yid w v s, v) = w := by
  simp only [craw, off_le_yid, ↓reduceIte]

/-- Each chain class of each relation is a chain. -/
lemma rel_chain {w : ℕ} (hw : 1 ≤ w) {i : ℕ} (hi : i < 6) {t t' : ℕ × ℕ} (ht : t ∈ rel w i)
    (ht' : t' ∈ rel w i) (h : craw w i t = craw w i t') : Comparable t t' := by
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
  · rcases mem_rel1.mp ht with ⟨c, v, k, c2, ⟨hc, hv, hk, hc2⟩, rfl⟩ | hd <;>
      rcases mem_rel1.mp ht' with ⟨c', v', k', c2', ⟨hc', hv', hk', hc2'⟩, rfl⟩ | hd'
    · rw [craw1_core hc hv hk hc2, craw1_core hc' hv' hk' hc2'] at h
      subst h
      dsimp only
      rcases lt_trichotomy c c' with h1 | rfl | h1
      · exact Or.inl ⟨(xid_lt_c hv hk h1).le, (hid_lt_c hc2 h1).le⟩
      · omega
      · exact Or.inr ⟨(xid_lt_c hv' hk' h1).le, (hid_lt_c hc2 h1).le⟩
    · obtain ⟨v', s', -, rfl⟩ := mem_diag.mp hd'
      rw [craw1_core hc hv hk hc2, craw_diag (by norm_num)] at h
      omega
    · obtain ⟨v, s, -, rfl⟩ := mem_diag.mp hd
      rw [craw_diag (by norm_num), craw1_core hc' hv' hk' hc2'] at h
      omega
    · obtain ⟨v, s, -, rfl⟩ := mem_diag.mp hd
      obtain ⟨v', s', -, rfl⟩ := mem_diag.mp hd'
      dsimp only
      omega
  · rcases mem_rel2.mp ht with ⟨g, s, ⟨hg, hs⟩, rfl⟩ | hd <;>
      rcases mem_rel2.mp ht' with ⟨g', s', ⟨hg', hs'⟩, rfl⟩ | hd'
    · dsimp only
      rcases lt_trichotomy g g' with h1 | rfl | h1
      · exact Or.inl ⟨h1.le, (zid_lt_h hs h1).le⟩
      · unfold zid
        omega
      · exact Or.inr ⟨h1.le, (zid_lt_h hs' h1).le⟩
    · obtain ⟨v', s'', -, rfl⟩ := mem_diag.mp hd'
      rw [craw2_core hw hg, craw_diag (by norm_num)] at h
      omega
    · obtain ⟨v, s'', -, rfl⟩ := mem_diag.mp hd
      rw [craw_diag (by norm_num), craw2_core hw hg'] at h
      omega
    · obtain ⟨v, s, -, rfl⟩ := mem_diag.mp hd
      obtain ⟨v', s', -, rfl⟩ := mem_diag.mp hd'
      dsimp only
      omega
  · rcases mem_rel3.mp ht with ⟨g, s, ⟨hg, hs⟩, rfl⟩ | hd <;>
      rcases mem_rel3.mp ht' with ⟨g', s', ⟨hg', hs'⟩, rfl⟩ | hd'
    · dsimp only
      rcases lt_trichotomy g g' with h1 | rfl | h1
      · exact Or.inl ⟨(zid_lt_h hs h1).le, h1.le⟩
      · unfold zid
        omega
      · exact Or.inr ⟨(zid_lt_h hs' h1).le, h1.le⟩
    · obtain ⟨v', s'', -, rfl⟩ := mem_diag.mp hd'
      rw [craw3_core hg hs, craw_diag (by norm_num)] at h
      omega
    · obtain ⟨v, s'', -, rfl⟩ := mem_diag.mp hd
      rw [craw_diag (by norm_num), craw3_core hg' hs'] at h
      omega
    · obtain ⟨v, s, -, rfl⟩ := mem_diag.mp hd
      obtain ⟨v', s', -, rfl⟩ := mem_diag.mp hd'
      dsimp only
      omega
  · rcases mem_rel4.mp ht with ⟨c, c2, v, k, ⟨hc, hc2, hv, hk⟩, rfl⟩ | hd <;>
      rcases mem_rel4.mp ht' with ⟨c', c2', v', k', ⟨hc', hc2', hv', hk'⟩, rfl⟩ | hd'
    · rw [craw4_core hw hc hc2, craw4_core hw hc' hc2'] at h
      subst h
      dsimp only
      rcases lt_trichotomy c c' with h1 | rfl | h1
      · exact Or.inl ⟨(hid_lt_c hc2 h1).le, (xid_lt_c hv hk h1).le⟩
      · omega
      · exact Or.inr ⟨(hid_lt_c hc2 h1).le, (xid_lt_c hv' hk' h1).le⟩
    · obtain ⟨v'', s', -, rfl⟩ := mem_diag.mp hd'
      rw [craw4_core hw hc hc2, craw_diag (by norm_num)] at h
      omega
    · obtain ⟨v'', s, -, rfl⟩ := mem_diag.mp hd
      rw [craw_diag (by norm_num), craw4_core hw hc' hc2'] at h
      omega
    · obtain ⟨v, s, -, rfl⟩ := mem_diag.mp hd
      obtain ⟨v', s', -, rfl⟩ := mem_diag.mp hd'
      dsimp only
      omega
  · rcases mem_rel5.mp ht with ⟨c, v, k, ⟨hc, hv, hk⟩, rfl⟩ | ⟨v, s, ⟨hv, hs⟩, rfl⟩ <;>
      rcases mem_rel5.mp ht' with ⟨c', v', k', ⟨hc', hv', hk'⟩, rfl⟩ | ⟨v', s', ⟨hv', hs'⟩, rfl⟩
    · rw [craw5_core hc hv hk, craw5_core hc' hv' hk'] at h
      subst h
      dsimp only
      unfold xid
      omega
    · rw [craw5_core hc hv hk, craw5_priv] at h
      omega
    · rw [craw5_priv, craw5_core hc' hv' hk'] at h
      omega
    · dsimp only
      rcases lt_trichotomy v v' with h1 | rfl | h1
      · exact Or.inl ⟨(yid_lt_v hs h1).le, h1.le⟩
      · unfold yid
        omega
      · exact Or.inr ⟨(yid_lt_v hs' h1).le, h1.le⟩

lemma card_union_disj {α : Type*} [DecidableEq α] {A B : Finset α}
    (h : ∀ t ∈ A, ∀ t' ∈ B, t ≠ t') :
    (A ∪ B).card = A.card + B.card :=
  Finset.card_union_of_disjoint (Finset.disjoint_left.mpr (fun {a} ha hb => h a ha a hb rfl))

lemma card_diag (w : ℕ) : (diag w).card = M w * P w := by
  unfold diag
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
  intro x hx y hy hxy
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
  simp only [Prod.mk.injEq] at hxy
  obtain ⟨h1, h2⟩ := yid_inj hx.2 hy.2 hxy.1
  exact Prod.ext h1 h2

/-- The sizes of the six relations. -/
lemma card_rel {w : ℕ} (hw : 1 ≤ w) :
    (rel w 0).card = w * (M w * 2) + M w * P w ∧
    (rel w 1).card = w * (M w * (2 * w)) + M w * P w ∧
    (rel w 2).card = M w * D w + M w * P w ∧ (rel w 3).card = M w * D w + M w * P w ∧
    (rel w 4).card = w * (w * (M w * 2)) + M w * P w ∧
    (rel w 5).card = w * (M w * 2) + M w * P w := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [rel]
    rw [card_union_disj, Finset.card_image_of_injOn, Finset.card_image_of_injOn]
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
      have := off_le_yid w y.1 y.2
      omega
  · simp only [rel]
    rw [card_union_disj, Finset.card_image_of_injOn, card_diag]
    · simp only [Finset.card_product, Finset.card_range]
    · intro x hx y hy hxy
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨h1, h2, h3⟩ := xid_inj hx.2.1 hx.2.2.1 hy.2.1 hy.2.2.1 hxy.1
      obtain ⟨-, h4⟩ := hid_inj hx.2.2.2 hy.2.2.2 hxy.2
      exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
    · intro t ht t' ht' he
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨v, s, -, rfl⟩ := mem_diag.mp ht'
      simp only [Finset.mem_product, Finset.mem_range] at hx
      simp only [Prod.mk.injEq] at he
      have := xid_lt_off hx.1 hx.2.1 hx.2.2.1
      have := off_le_yid w v s
      omega
  · simp only [rel]
    rw [card_union_disj, Finset.card_image_of_injOn, card_diag]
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
      have := M_le_off hw
      have := off_le_yid w v s
      omega
  · simp only [rel]
    rw [card_union_disj, Finset.card_image_of_injOn, card_diag]
    · simp only [Finset.card_product, Finset.card_range]
    · intro x hx y hy hxy
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨h1, h2⟩ := zid_inj hx.2 hy.2 hxy.1
      exact Prod.ext h1 h2
    · intro t ht t' ht' he
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨v, s, -, rfl⟩ := mem_diag.mp ht'
      simp only [Finset.mem_product, Finset.mem_range] at hx
      simp only [Prod.mk.injEq] at he
      have := zid_lt_off hx.1 hx.2
      have := off_le_yid w v s
      omega
  · simp only [rel]
    rw [card_union_disj, Finset.card_image_of_injOn, card_diag]
    · simp only [Finset.card_product, Finset.card_range]
    · intro x hx y hy hxy
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨h1, h2⟩ := hid_inj hx.2.1 hy.2.1 hxy.1
      obtain ⟨-, h3, h4⟩ := xid_inj hx.2.2.1 hx.2.2.2 hy.2.2.1 hy.2.2.2 hxy.2
      exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4))
    · intro t ht t' ht' he
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨v, s, -, rfl⟩ := mem_diag.mp ht'
      simp only [Finset.mem_product, Finset.mem_range] at hx
      simp only [Prod.mk.injEq] at he
      have := hid_lt_M hx.1 hx.2.1
      have := M_le_off hw
      have := off_le_yid w v s
      omega
  · simp only [rel]
    rw [card_union_disj, Finset.card_image_of_injOn, Finset.card_image_of_injOn]
    · simp only [Finset.card_product, Finset.card_range]
    · intro x hx y hy hxy
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨h1, h2⟩ := yid_inj hx.2 hy.2 hxy.1
      exact Prod.ext h1 h2
    · intro x hx y hy hxy
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨h1, h2, h3⟩ := xid_inj hx.2.1 hx.2.2 hy.2.1 hy.2.2 hxy.1
      exact Prod.ext h1 (Prod.ext h2 h3)
    · intro t ht t' ht' he
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp ht'
      simp only [Finset.mem_product, Finset.mem_range] at hx
      simp only [Prod.mk.injEq] at he
      have := xid_lt_off hx.1 hx.2.1 hx.2.2
      have := off_le_yid w y.1 y.2
      omega

lemma craw_le {w : ℕ} (hw : 1 ≤ w) {i : ℕ} (hi : i < 6) {t : ℕ × ℕ} (ht : t ∈ rel w i) :
    craw w i t ≤ w := by
  interval_cases i
  · rcases mem_rel0.mp ht with ⟨c, v, k, ⟨hc, hv, hk⟩, rfl⟩ | ⟨v, s, -, rfl⟩
    · rw [craw0_core hc hv hk]
      omega
    · exact craw0_priv.le
  · rcases mem_rel1.mp ht with ⟨c, v, k, c2, ⟨hc, hv, hk, hc2⟩, rfl⟩ | hd
    · rw [craw1_core hc hv hk hc2]
      omega
    · obtain ⟨v, s, -, rfl⟩ := mem_diag.mp hd
      exact (craw_diag (by norm_num)).le
  · rcases mem_rel2.mp ht with ⟨g, s, ⟨hg, -⟩, rfl⟩ | hd
    · rw [craw2_core hw hg]
      omega
    · obtain ⟨v, s, -, rfl⟩ := mem_diag.mp hd
      exact (craw_diag (by norm_num)).le
  · rcases mem_rel3.mp ht with ⟨g, s, ⟨hg, hs⟩, rfl⟩ | hd
    · rw [craw3_core hg hs]
      omega
    · obtain ⟨v, s, -, rfl⟩ := mem_diag.mp hd
      exact (craw_diag (by norm_num)).le
  · rcases mem_rel4.mp ht with ⟨c, c2, v, k, ⟨hc, hc2, -, -⟩, rfl⟩ | hd
    · rw [craw4_core hw hc hc2]
      omega
    · obtain ⟨v, s, -, rfl⟩ := mem_diag.mp hd
      exact (craw_diag (by norm_num)).le
  · rcases mem_rel5.mp ht with ⟨c, v, k, ⟨hc, hv, hk⟩, rfl⟩ | ⟨v, s, -, rfl⟩
    · rw [craw5_core hc hv hk]
      omega
    · exact craw5_priv.le

/-- A raw tuple's chain among the `w + 1`. -/
def ch (w i : ℕ) (t : ℕ × ℕ) : Fin (w + 1) := ⟨min (craw w i t) w, by omega⟩

lemma ch_chain {w : ℕ} (hw : 1 ≤ w) :
    ∀ i < 6, ∀ t ∈ rel w i, ∀ t' ∈ rel w i, ch w i t = ch w i t' → Comparable t t' := by
  intro i hi t ht t' ht' h
  have h' : min (craw w i t) w = min (craw w i t') w := congrArg Fin.val h
  rw [min_eq_left (craw_le hw hi ht), min_eq_left (craw_le hw hi ht')] at h'
  exact rel_chain hw hi ht ht' h'

/-- The hub grid as a chain graph with `w + 1` chains per relation. -/
abbrev graph (w : ℕ) (hw : 1 ≤ w) : ChainGraph ℕ ℕ (w + 1) :=
  SixDomains.graph (ch w) (ch_chain hw)

lemma outdeg_eq' {w : ℕ} (hw : 1 ≤ w) (v : ℕ) :
    (graph w hw).outdeg v = ((rel w (v % 6)).filter (fun t => t.1 = v / 6)).card :=
  SixDomains.outdeg_eq v

lemma indeg_eq' {w : ℕ} (hw : 1 ≤ w) (v : ℕ) :
    (graph w hw).indeg v = ((rel w ((v % 6 + 5) % 6)).filter (fun t => t.2 = v / 6)).card :=
  SixDomains.indeg_eq v

lemma xid_mod {w c v k : ℕ} (hv : v < M w) (hk : k < 2) :
    xid w c v k % (2 * M w) = 2 * v + k := by
  have e : xid w c v k = c * (2 * M w) + (2 * v + k) := by
    unfold xid
    ring
  rw [e, radix_mod (by omega)]

lemma zid_mod {w h s : ℕ} (hs : s < D w) : zid w h s % D w = s := radix_mod hs

lemma hub_split {w h : ℕ} (hh : h < M w) : ∃ c c2, c < w ∧ c2 < w ∧ hid w c c2 = h := by
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · simp [M] at hh
    · exact hw
  refine ⟨h / w, h % w, ?_, Nat.mod_lt _ hw, ?_⟩
  · unfold M at hh
    exact Nat.div_lt_of_lt_mul hh
  · unfold hid
    rw [Nat.mul_comm]
    exact Nat.div_add_mod h w

lemma card_filter_union_le {A B : Finset (ℕ × ℕ)} (p : ℕ × ℕ → Prop) [DecidablePred p]
    {a b : ℕ} (ha : (A.filter p).card ≤ a) (hb : (B.filter p).card ≤ b) :
    ((A ∪ B).filter p).card ≤ a + b := by
  rw [Finset.filter_union]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add ha hb)

lemma diag_fst_le (w x : ℕ) : ((diag w).filter (fun t => t.1 = x)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro t ht t' ht'
  rw [Finset.mem_filter] at ht ht'
  obtain ⟨ht1, h1⟩ := ht
  obtain ⟨ht1', h1'⟩ := ht'
  obtain ⟨v, s, -, rfl⟩ := mem_diag.mp ht1
  obtain ⟨v', s', -, rfl⟩ := mem_diag.mp ht1'
  simp only at h1 h1'
  exact Prod.ext (h1.trans h1'.symm) (h1.trans h1'.symm)

lemma diag_snd_le (w x : ℕ) : ((diag w).filter (fun t => t.2 = x)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro t ht t' ht'
  rw [Finset.mem_filter] at ht ht'
  obtain ⟨ht1, h1⟩ := ht
  obtain ⟨ht1', h1'⟩ := ht'
  obtain ⟨v, s, -, rfl⟩ := mem_diag.mp ht1
  obtain ⟨v', s', -, rfl⟩ := mem_diag.mp ht1'
  simp only at h1 h1'
  exact Prod.ext (h1.trans h1'.symm) (h1.trans h1'.symm)

/-- Outside the alphas a value has at most `2 M + 1` out-tuples. -/
lemma out_le {w : ℕ} (hw : 1 ≤ w) {i x : ℕ} (hi : i < 6) (hx : ¬ (i = 0 ∧ x < M w)) :
    ((rel w i).filter (fun t => t.1 = x)).card ≤ 2 * M w + 1 := by
  have hMw := M_ge w
  interval_cases i
  · have : (rel w 0).filter (fun t => t.1 = x) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro t ht htx
      rcases mem_rel0.mp ht with ⟨c, v, k, ⟨-, hv, -⟩, rfl⟩ | ⟨v, s, ⟨hv, -⟩, rfl⟩ <;>
      · simp only at htx
        exact hx ⟨rfl, by omega⟩
    rw [this, Finset.card_empty]
    omega
  · simp only [rel]
    refine (card_filter_union_le (a := w) (b := 1) _ ?_ (diag_fst_le w x)).trans (by omega)
    apply card_le_of_injOn' (fun t => t.2 % w)
    · intro t _
      exact Nat.mod_lt _ (by omega)
    · intro t ht t' ht' he
      rw [Finset.mem_filter, Finset.mem_image] at ht ht'
      obtain ⟨⟨y, hy, rfl⟩, h1⟩ := ht
      obtain ⟨⟨y', hy', rfl⟩, h1'⟩ := ht'
      simp only [Finset.mem_product, Finset.mem_range] at hy hy'
      simp only at h1 h1' he
      rw [hid_mod hy.2.2.2, hid_mod hy'.2.2.2] at he
      obtain ⟨e1, e2, e3⟩ := xid_inj hy.2.1 hy.2.2.1 hy'.2.1 hy'.2.2.1 (h1.trans h1'.symm)
      rw [e1, e2, e3, he]
  · simp only [rel]
    refine (card_filter_union_le (a := 2 * M w) (b := 1) _ ?_ (diag_fst_le w x)).trans le_rfl
    apply card_le_of_injOn' (fun t => t.2 % D w)
    · intro t _
      exact Nat.mod_lt _ (by unfold D; omega)
    · intro t ht t' ht' he
      rw [Finset.mem_filter, Finset.mem_image] at ht ht'
      obtain ⟨⟨y, hy, rfl⟩, h1⟩ := ht
      obtain ⟨⟨y', hy', rfl⟩, h1'⟩ := ht'
      simp only [Finset.mem_product, Finset.mem_range] at hy hy'
      simp only at h1 h1' he
      rw [zid_mod hy.2, zid_mod hy'.2] at he
      have e1 : y.1 = y'.1 := h1.trans h1'.symm
      rw [e1, he]
  · simp only [rel]
    refine (card_filter_union_le (a := 1) (b := 1) _ ?_ (diag_fst_le w x)).trans (by omega)
    rw [Finset.card_le_one]
    intro t ht t' ht'
    rw [Finset.mem_filter, Finset.mem_image] at ht ht'
    obtain ⟨⟨y, hy, rfl⟩, h1⟩ := ht
    obtain ⟨⟨y', hy', rfl⟩, h1'⟩ := ht'
    simp only [Finset.mem_product, Finset.mem_range] at hy hy'
    simp only at h1 h1'
    obtain ⟨e1, e2⟩ := zid_inj hy.2 hy'.2 (h1.trans h1'.symm)
    rw [e1, e2]
  · simp only [rel]
    refine (card_filter_union_le (a := 2 * M w) (b := 1) _ ?_ (diag_fst_le w x)).trans le_rfl
    apply card_le_of_injOn' (fun t => t.2 % (2 * M w))
    · intro t _
      exact Nat.mod_lt _ (by omega)
    · intro t ht t' ht' he
      rw [Finset.mem_filter, Finset.mem_image] at ht ht'
      obtain ⟨⟨y, hy, rfl⟩, h1⟩ := ht
      obtain ⟨⟨y', hy', rfl⟩, h1'⟩ := ht'
      simp only [Finset.mem_product, Finset.mem_range] at hy hy'
      simp only at h1 h1' he
      rw [xid_mod hy.2.2.1 hy.2.2.2, xid_mod hy'.2.2.1 hy'.2.2.2] at he
      obtain ⟨e1, e2⟩ := hid_inj hy.2.1 hy'.2.1 (h1.trans h1'.symm)
      have e3 : y.2.2.1 = y'.2.2.1 := by omega
      have e4 : y.2.2.2 = y'.2.2.2 := by omega
      rw [e1, e2, e3, e4]
  · simp only [rel]
    refine (card_filter_union_le (a := 1) (b := 1) _ ?_ ?_).trans (by omega)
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

/-- Outside the alphas a value has at most `2 M + 1` in-tuples. -/
lemma in_le {w : ℕ} (hw : 1 ≤ w) {i x : ℕ} (hi : i < 6) (hx : ¬ (i = 5 ∧ x < M w)) :
    ((rel w i).filter (fun t => t.2 = x)).card ≤ 2 * M w + 1 := by
  have hMw := M_ge w
  interval_cases i
  · simp only [rel]
    refine (card_filter_union_le (a := 1) (b := 1) _ ?_ ?_).trans (by omega)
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
  · simp only [rel]
    refine (card_filter_union_le (a := 2 * M w) (b := 1) _ ?_ (diag_snd_le w x)).trans le_rfl
    apply card_le_of_injOn' (fun t => t.1 % (2 * M w))
    · intro t _
      exact Nat.mod_lt _ (by omega)
    · intro t ht t' ht' he
      rw [Finset.mem_filter, Finset.mem_image] at ht ht'
      obtain ⟨⟨y, hy, rfl⟩, h1⟩ := ht
      obtain ⟨⟨y', hy', rfl⟩, h1'⟩ := ht'
      simp only [Finset.mem_product, Finset.mem_range] at hy hy'
      simp only at h1 h1' he
      rw [xid_mod hy.2.1 hy.2.2.1, xid_mod hy'.2.1 hy'.2.2.1] at he
      obtain ⟨e1, e4⟩ := hid_inj hy.2.2.2 hy'.2.2.2 (h1.trans h1'.symm)
      have e2 : y.2.1 = y'.2.1 := by omega
      have e3 : y.2.2.1 = y'.2.2.1 := by omega
      rw [e1, e2, e3, e4]
  · simp only [rel]
    refine (card_filter_union_le (a := 1) (b := 1) _ ?_ (diag_snd_le w x)).trans (by omega)
    rw [Finset.card_le_one]
    intro t ht t' ht'
    rw [Finset.mem_filter, Finset.mem_image] at ht ht'
    obtain ⟨⟨y, hy, rfl⟩, h1⟩ := ht
    obtain ⟨⟨y', hy', rfl⟩, h1'⟩ := ht'
    simp only [Finset.mem_product, Finset.mem_range] at hy hy'
    simp only at h1 h1'
    obtain ⟨e1, e2⟩ := zid_inj hy.2 hy'.2 (h1.trans h1'.symm)
    rw [e1, e2]
  · simp only [rel]
    refine (card_filter_union_le (a := 2 * M w) (b := 1) _ ?_ (diag_snd_le w x)).trans le_rfl
    apply card_le_of_injOn' (fun t => t.1 % D w)
    · intro t _
      exact Nat.mod_lt _ (by unfold D; omega)
    · intro t ht t' ht' he
      rw [Finset.mem_filter, Finset.mem_image] at ht ht'
      obtain ⟨⟨y, hy, rfl⟩, h1⟩ := ht
      obtain ⟨⟨y', hy', rfl⟩, h1'⟩ := ht'
      simp only [Finset.mem_product, Finset.mem_range] at hy hy'
      simp only at h1 h1' he
      rw [zid_mod hy.2, zid_mod hy'.2] at he
      have e1 : y.1 = y'.1 := h1.trans h1'.symm
      rw [e1, he]
  · simp only [rel]
    refine (card_filter_union_le (a := w) (b := 1) _ ?_ (diag_snd_le w x)).trans (by omega)
    apply card_le_of_injOn' (fun t => t.1 % w)
    · intro t _
      exact Nat.mod_lt _ (by omega)
    · intro t ht t' ht' he
      rw [Finset.mem_filter, Finset.mem_image] at ht ht'
      obtain ⟨⟨y, hy, rfl⟩, h1⟩ := ht
      obtain ⟨⟨y', hy', rfl⟩, h1'⟩ := ht'
      simp only [Finset.mem_product, Finset.mem_range] at hy hy'
      simp only at h1 h1' he
      rw [hid_mod hy.2.1, hid_mod hy'.2.1] at he
      obtain ⟨e1, e3, e4⟩ := xid_inj hy.2.2.1 hy.2.2.2 hy'.2.2.1 hy'.2.2.2 (h1.trans h1'.symm)
      rw [e1, he, e3, e4]
  · have : (rel w 5).filter (fun t => t.2 = x) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro t ht htx
      rcases mem_rel5.mp ht with ⟨c, v, k, ⟨-, hv, -⟩, rfl⟩ | ⟨v, s, ⟨hv, -⟩, rfl⟩ <;>
      · simp only at htx
        exact hx ⟨rfl, by omega⟩
    rw [this, Finset.card_empty]
    omega

lemma alpha_out {w a : ℕ} (ha : a < M w) :
    2 * w + P w ≤ ((rel w 0).filter (fun t => t.1 = a)).card := by
  have hsub : (range w ×ˢ range 2).image (fun x => (a, xid w x.1 a x.2)) ∪
      (range (P w)).image (fun s => (a, yid w a s)) ⊆ (rel w 0).filter (fun t => t.1 = a) := by
    intro t ht
    rw [Finset.mem_filter, mem_rel0]
    rcases Finset.mem_union.mp ht with h | h
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
      simp only [Finset.mem_product, Finset.mem_range] at hx
      exact ⟨Or.inl ⟨x.1, a, x.2, ⟨hx.1, ha, hx.2⟩, rfl⟩, rfl⟩
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h
      exact ⟨Or.inr ⟨a, s, ⟨ha, Finset.mem_range.mp hs⟩, rfl⟩, rfl⟩
  refine le_trans (le_of_eq ?_) (Finset.card_le_card hsub)
  rw [card_union_disj, Finset.card_image_of_injOn, Finset.card_image_of_injective,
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
    have := off_le_yid w a s
    omega

lemma alpha_in {w a : ℕ} (ha : a < M w) :
    2 * w + P w ≤ ((rel w 5).filter (fun t => t.2 = a)).card := by
  have hsub : (range w ×ˢ range 2).image (fun x => (xid w x.1 a x.2, a)) ∪
      (range (P w)).image (fun s => (yid w a s, a)) ⊆ (rel w 5).filter (fun t => t.2 = a) := by
    intro t ht
    rw [Finset.mem_filter, mem_rel5]
    rcases Finset.mem_union.mp ht with h | h
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
      simp only [Finset.mem_product, Finset.mem_range] at hx
      exact ⟨Or.inl ⟨x.1, a, x.2, ⟨hx.1, ha, hx.2⟩, rfl⟩, rfl⟩
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h
      exact ⟨Or.inr ⟨a, s, ⟨ha, Finset.mem_range.mp hs⟩, rfl⟩, rfl⟩
  refine le_trans (le_of_eq ?_) (Finset.card_le_card hsub)
  rw [card_union_disj, Finset.card_image_of_injOn, Finset.card_image_of_injective,
    Finset.card_product, Finset.card_range, Finset.card_range, Finset.card_range]
  · ring
  · intro s s' h
    simp only [Prod.mk.injEq] at h
    unfold yid at h
    omega
  · intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨h1, -, h3⟩ := xid_inj ha hx.2 ha hy.2 hxy.1
    exact Prod.ext h1 h3
  · intro t ht t' ht' he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp ht'
    simp only [Finset.mem_product, Finset.mem_range] at hx
    simp only [Prod.mk.injEq] at he
    have := xid_lt_off hx.1 ha hx.2
    have := off_le_yid w a s
    omega

/-- An alpha: a value of domain 0 below `M`. -/
def IsAlpha (w v : ℕ) : Prop := v % 6 = 0 ∧ v / 6 < M w

/-- An alpha has degree at least `4 M + 4`. -/
lemma alpha_deg {w : ℕ} (hw : 1 ≤ w) {a : ℕ} (ha : a < M w) :
    4 * M w + 4 ≤ (graph w hw).deg (6 * a) := by
  unfold ChainGraph.deg
  rw [outdeg_eq', indeg_eq']
  have e3 : ((6 * a) % 6 + 5) % 6 = 5 := by omega
  have e1 : (6 * a) % 6 = 0 := by omega
  have e2 : (6 * a) / 6 = a := by omega
  rw [e3, e1, e2]
  have h1 := alpha_out (w := w) ha
  have h2 := alpha_in (w := w) ha
  have h3 := P_add w
  omega

/-- Every other value has degree at most `4 M + 2`. -/
lemma deg_le {w : ℕ} (hw : 1 ≤ w) {v : ℕ} (hv : ¬ IsAlpha w v) :
    (graph w hw).deg v ≤ 4 * M w + 2 := by
  unfold ChainGraph.deg
  rw [outdeg_eq', indeg_eq']
  have h1 := out_le hw (i := v % 6) (x := v / 6) (Nat.mod_lt _ (by norm_num)) hv
  have h2 := in_le hw (i := (v % 6 + 5) % 6) (x := v / 6) (Nat.mod_lt _ (by norm_num))
    (fun h => hv ⟨by omega, h.2⟩)
  omega

/-- `pos` is a fat-thin order of the hub grid: injective and non-increasing
in degree. -/
def IsOrder (w : ℕ) (hw : 1 ≤ w) (pos : ℕ → ℕ) : Prop :=
  Function.Injective pos ∧ ∀ u v, pos u < pos v → (graph w hw).deg v ≤ (graph w hw).deg u

lemma exists_order (w : ℕ) (hw : 1 ≤ w) : ∃ pos, IsOrder w hw pos :=
  exists_degree_order (graph w hw)

/-- Only alphas are processed before an alpha. -/
lemma before_alpha {w : ℕ} (hw : 1 ≤ w) {pos : ℕ → ℕ} (ho : IsOrder w hw pos) {u v : ℕ}
    (hv : IsAlpha w v) (huv : pos u < pos v) : IsAlpha w u := by
  by_contra hu
  have h1 := ho.2 u v huv
  have h2 := deg_le hw hu
  have h3 := alpha_deg hw hv.2
  have e : 6 * (v / 6) = v := by have := hv.1; omega
  rw [e] at h3
  omega

/-- Every alpha is processed before every other value. -/
lemma alpha_before {w : ℕ} (hw : 1 ≤ w) {pos : ℕ → ℕ} (ho : IsOrder w hw pos) {u v : ℕ}
    (hu : IsAlpha w u) (hv : ¬ IsAlpha w v) : pos u < pos v := by
  rcases lt_trichotomy (pos u) (pos v) with h | h | h
  · exact h
  · exact absurd (ho.1 h ▸ hu) hv
  · exact absurd (before_alpha hw ho hu h) hv

/-- When an alpha is processed, a tuple with no other alpha as an end is
live. -/
lemma live_at_alpha {w : ℕ} (hw : 1 ≤ w) {pos : ℕ → ℕ} (ho : IsOrder w hw pos) {v : ℕ}
    (hv : IsAlpha w v) {x y : ℕ} (hxy : (x, y) ∈ E (rel w)) (hx : x % 6 = 0 → x = v)
    (hy : y % 6 = 0 → y = v) : (x, y) ∈ (graph w hw).live pos v := by
  apply (graph w hw).mem_live_of hxy
  intro u hu
  have hua := before_alpha hw ho hv hu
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
lemma fat_alpha {w : ℕ} (hw : 1 ≤ w) {a b : ℕ} (hab : (a, b) ∈ E (rel w)) (ha : a % 6 = 0) :
    a / 6 < M w ∧ (graph w hw).FatOut (a, b) := by
  have hr := raw_mem hab
  have hd := dom_step hab
  rw [ha] at hr hd
  rcases mem_rel0.mp hr with ⟨c, v, k, ⟨hc, hv, hk⟩, h⟩ | ⟨v, s, ⟨hv, hs⟩, h⟩
  · simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    have hm : (6 * v, 6 * xid w c v (1 - k) + 1) ∈ E (rel w) :=
      mem_E_of (i := 0) (by norm_num) (mem_rel0.mpr (Or.inl ⟨c, v, 1 - k, ⟨hc, hv, by omega⟩, rfl⟩))
    refine ⟨by omega, (6 * v, 6 * xid w c v (1 - k) + 1), hm, ?_, ?_, ?_⟩
    · change 6 * v = a
      omega
    · change 6 * xid w c v (1 - k) + 1 ≠ b
      unfold xid at h2 ⊢
      omega
    · rw [SixDomains.chainOf_eq, SixDomains.chainOf_eq]
      have e1 : (6 * v, 6 * xid w c v (1 - k) + 1).1 % 6 = 0 := by simp only; omega
      have e2 : (6 * v, 6 * xid w c v (1 - k) + 1).1 / 6 = v := by simp only; omega
      have e3 : (6 * v, 6 * xid w c v (1 - k) + 1).2 / 6 = xid w c v (1 - k) := by
        simp only; omega
      have e4 : (a, b).1 % 6 = 0 := ha
      have e5 : (a, b).1 / 6 = v := h1.symm
      have e6 : (a, b).2 / 6 = xid w c v k := h2.symm
      rw [e1, e2, e3, e4, e5, e6]
      apply Fin.ext
      simp only [ch, craw0_core hc hv hk, craw0_core hc hv (by omega : 1 - k < 2)]
  · simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨s', hs'P, hss⟩ : ∃ s', s' < P w ∧ s' ≠ s := by
      have := P_add w
      have := M_ge w
      exact ⟨if s = 0 then 1 else 0, by split_ifs <;> omega, by split_ifs <;> omega⟩
    have hm : (6 * v, 6 * yid w v s' + 1) ∈ E (rel w) :=
      mem_E_of (i := 0) (by norm_num) (mem_rel0.mpr (Or.inr ⟨v, s', ⟨hv, hs'P⟩, rfl⟩))
    refine ⟨by omega, (6 * v, 6 * yid w v s' + 1), hm, ?_, ?_, ?_⟩
    · change 6 * v = a
      omega
    · change 6 * yid w v s' + 1 ≠ b
      intro hb
      have : yid w v s' = yid w v s := by omega
      exact hss (yid_inj hs'P hs this).2
    · rw [SixDomains.chainOf_eq, SixDomains.chainOf_eq]
      have e1 : (6 * v, 6 * yid w v s' + 1).1 % 6 = 0 := by simp only; omega
      have e2 : (6 * v, 6 * yid w v s' + 1).1 / 6 = v := by simp only; omega
      have e3 : (6 * v, 6 * yid w v s' + 1).2 / 6 = yid w v s' := by simp only; omega
      have e4 : (a, b).1 % 6 = 0 := ha
      have e5 : (a, b).1 / 6 = v := h1.symm
      have e6 : (a, b).2 / 6 = yid w v s := h2.symm
      rw [e1, e2, e3, e4, e5, e6]
      apply Fin.ext
      simp only [ch, craw0_priv]

/-- Alpha `a`'s meeting values: every hub's block, and its own private
values. -/
def S (w a : ℕ) : Finset ℕ :=
  (range (M w) ×ˢ range (D w)).image (fun x => 6 * zid w x.1 x.2 + 3) ∪
    (range (P w)).image (fun s => 6 * yid w a s + 3)

lemma card_S (w a : ℕ) : (S w a).card = M w * D w + P w := by
  unfold S
  rw [card_union_disj, Finset.card_image_of_injOn, Finset.card_image_of_injective,
    Finset.card_product, Finset.card_range, Finset.card_range, Finset.card_range]
  · intro s s' h
    simp only at h
    unfold yid at h
    omega
  · intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only at hxy
    obtain ⟨h1, h2⟩ := zid_inj (h := x.1) (h' := y.1) hx.2 hy.2 (by omega)
    exact Prod.ext h1 h2
  · intro t ht t' ht' he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp ht'
    simp only [Finset.mem_product, Finset.mem_range] at hx
    have := zid_lt_off hx.1 hx.2
    have := off_le_yid w a s
    omega

/-- When alpha `a` is processed its meeting values are exactly `S w a`. -/
theorem meeting_alpha {w : ℕ} (hw : 1 ≤ w) {pos : ℕ → ℕ} (ho : IsOrder w hw pos) {a : ℕ}
    (ha : a < M w) : (graph w hw).meeting pos (6 * a) = S w a := by
  have hva : IsAlpha w (6 * a) := ⟨by omega, by omega⟩
  have L : ∀ {x y : ℕ}, (x, y) ∈ E (rel w) → (x % 6 = 0 → x = 6 * a) →
      (y % 6 = 0 → y = 6 * a) → (x, y) ∈ (graph w hw).live pos (6 * a) :=
    fun hxy hx hy => live_at_alpha hw ho hva hxy hx hy
  ext z
  constructor
  · intro hz
    obtain ⟨y2, h23, ⟨y1, h01, -, h12⟩, -⟩ := (graph w hw).mem_meeting.mp hz
    have e01 := (graph w hw).live_subset pos (6 * a) h01
    have e12 := (graph w hw).live_subset pos (6 * a) h12
    have e23 := (graph w hw).live_subset pos (6 * a) h23
    have d1 := dom_step e01
    have d2 := dom_step e12
    have d3 := dom_step e23
    have r01 := raw_mem e01
    have r12 := raw_mem e12
    have r23 := raw_mem e23
    have k0 : (6 * a) % 6 = 0 := by omega
    have k0' : (6 * a) / 6 = a := by omega
    rw [k0, k0'] at r01
    rw [k0] at d1
    have k1 : y1 % 6 = 1 := by omega
    rw [k1] at r12 d2
    have k2 : y2 % 6 = 2 := by omega
    rw [k2] at r23 d3
    have k3 : z % 6 = 3 := by omega
    rcases mem_rel0.mp r01 with ⟨c, v, k, ⟨hc, hv, hk⟩, h⟩ | ⟨v, s, ⟨hv, hs⟩, h⟩
    · simp only [Prod.mk.injEq] at h
      obtain ⟨hva', h1⟩ := h
      subst hva'
      rcases mem_rel1.mp r12 with ⟨c', v', k', c2, ⟨hc', hv', hk', hc2⟩, h'⟩ | hd
      · simp only [Prod.mk.injEq] at h'
        obtain ⟨-, h2'⟩ := h'
        rcases mem_rel2.mp r23 with ⟨g, s, ⟨hg, hs⟩, h''⟩ | hd''
        · simp only [Prod.mk.injEq] at h''
          obtain ⟨-, h2''⟩ := h''
          apply Finset.mem_union_left
          refine Finset.mem_image.mpr ⟨(g, s), Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr hg, Finset.mem_range.mpr hs⟩, ?_⟩
          change 6 * zid w g s + 3 = z
          omega
        · obtain ⟨v'', s'', -, h''⟩ := mem_diag.mp hd''
          simp only [Prod.mk.injEq] at h''
          have := off_le_yid w v'' s''
          have := hid_lt_M hc' hc2
          have := M_le_off hw
          omega
      · obtain ⟨v'', s'', -, h'⟩ := mem_diag.mp hd
        simp only [Prod.mk.injEq] at h'
        have := off_le_yid w v'' s''
        have := xid_lt_off hc hv hk
        omega
    · simp only [Prod.mk.injEq] at h
      obtain ⟨hva', h1⟩ := h
      subst hva'
      rcases mem_rel1.mp r12 with ⟨c', v', k', c2, ⟨hc', hv', hk', hc2⟩, h'⟩ | hd
      · simp only [Prod.mk.injEq] at h'
        have := off_le_yid w v s
        have := xid_lt_off hc' hv' hk'
        omega
      · obtain ⟨v'', s'', -, h'⟩ := mem_diag.mp hd
        simp only [Prod.mk.injEq] at h'
        rcases mem_rel2.mp r23 with ⟨g, s3, ⟨hg, hs3⟩, h''⟩ | hd''
        · simp only [Prod.mk.injEq] at h''
          have := off_le_yid w v'' s''
          have := M_le_off hw
          omega
        · obtain ⟨v3, s3, -, h''⟩ := mem_diag.mp hd''
          simp only [Prod.mk.injEq] at h''
          apply Finset.mem_union_right
          refine Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs, ?_⟩
          omega
  · intro hz
    rw [(graph w hw).mem_meeting]
    rcases Finset.mem_union.mp hz with h | h
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
      simp only [Finset.mem_product, Finset.mem_range] at hx
      obtain ⟨hh, hs⟩ := hx
      obtain ⟨c, c2, hc, hc2, hcc⟩ := hub_split hh
      have t01 : (6 * a, 6 * xid w c a 0 + 1) ∈ E (rel w) :=
        mem_E_of (i := 0) (by norm_num)
          (mem_rel0.mpr (Or.inl ⟨c, a, 0, ⟨hc, ha, by norm_num⟩, rfl⟩))
      have t12 : (6 * xid w c a 0 + 1, 6 * x.1 + 2) ∈ E (rel w) := by
        have := mem_E_of (R := rel w) (i := 1) (by norm_num)
          (mem_rel1.mpr (Or.inl ⟨c, a, 0, c2, ⟨hc, ha, by norm_num, hc2⟩, rfl⟩))
        rw [hcc] at this
        exact this
      have t23 : (6 * x.1 + 2, 6 * zid w x.1 x.2 + 3) ∈ E (rel w) :=
        mem_E_of (i := 2) (by norm_num) (mem_rel2.mpr (Or.inl ⟨x.1, x.2, ⟨hh, hs⟩, rfl⟩))
      have t34 : (6 * zid w x.1 x.2 + 3, 6 * x.1 + 4) ∈ E (rel w) :=
        mem_E_of (i := 3) (by norm_num) (mem_rel3.mpr (Or.inl ⟨x.1, x.2, ⟨hh, hs⟩, rfl⟩))
      have t45 : (6 * x.1 + 4, 6 * xid w c a 0 + 5) ∈ E (rel w) := by
        have := mem_E_of (R := rel w) (i := 4) (by norm_num)
          (mem_rel4.mpr (Or.inl ⟨c, c2, a, 0, ⟨hc, hc2, ha, by norm_num⟩, rfl⟩))
        rw [hcc] at this
        exact this
      have t50 : (6 * xid w c a 0 + 5, 6 * a) ∈ E (rel w) :=
        mem_E_of (i := 5) (by norm_num)
          (mem_rel5.mpr (Or.inl ⟨c, a, 0, ⟨hc, ha, by norm_num⟩, rfl⟩))
      exact ⟨6 * x.1 + 2, L t23 (by omega) (by omega),
        ⟨6 * xid w c a 0 + 1, L t01 (fun _ => rfl) (by omega), (fat_alpha hw t01 (by omega)).2,
          L t12 (by omega) (by omega)⟩,
        6 * x.1 + 4, 6 * xid w c a 0 + 5, L t34 (by omega) (by omega), L t45 (by omega) (by omega),
        L t50 (by omega) (fun _ => rfl)⟩
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h
      rw [Finset.mem_range] at hs
      have hd : (yid w a s, yid w a s) ∈ diag w := mem_diag.mpr ⟨a, s, ⟨ha, hs⟩, rfl⟩
      have t01 : (6 * a, 6 * yid w a s + 1) ∈ E (rel w) :=
        mem_E_of (i := 0) (by norm_num) (mem_rel0.mpr (Or.inr ⟨a, s, ⟨ha, hs⟩, rfl⟩))
      have t12 : (6 * yid w a s + 1, 6 * yid w a s + 2) ∈ E (rel w) :=
        mem_E_of (i := 1) (by norm_num) (mem_rel1.mpr (Or.inr hd))
      have t23 : (6 * yid w a s + 2, 6 * yid w a s + 3) ∈ E (rel w) :=
        mem_E_of (i := 2) (by norm_num) (mem_rel2.mpr (Or.inr hd))
      have t34 : (6 * yid w a s + 3, 6 * yid w a s + 4) ∈ E (rel w) :=
        mem_E_of (i := 3) (by norm_num) (mem_rel3.mpr (Or.inr hd))
      have t45 : (6 * yid w a s + 4, 6 * yid w a s + 5) ∈ E (rel w) :=
        mem_E_of (i := 4) (by norm_num) (mem_rel4.mpr (Or.inr hd))
      have t50 : (6 * yid w a s + 5, 6 * a) ∈ E (rel w) :=
        mem_E_of (i := 5) (by norm_num) (mem_rel5.mpr (Or.inr ⟨a, s, ⟨ha, hs⟩, rfl⟩))
      exact ⟨6 * yid w a s + 2, L t23 (by omega) (by omega),
        ⟨6 * yid w a s + 1, L t01 (fun _ => rfl) (by omega), (fat_alpha hw t01 (by omega)).2,
          L t12 (by omega) (by omega)⟩,
        6 * yid w a s + 4, 6 * yid w a s + 5, L t34 (by omega) (by omega),
        L t45 (by omega) (by omega), L t50 (by omega) (fun _ => rfl)⟩

/-- After the alphas no value has a meeting value. -/
lemma meeting_non_alpha {w : ℕ} (hw : 1 ≤ w) {pos : ℕ → ℕ} (ho : IsOrder w hw pos) {v : ℕ}
    (hv : ¬ IsAlpha w v) : (graph w hw).meeting pos v = ∅ := by
  apply SixDomains.meeting_empty_of
  intro a b hab ha
  obtain ⟨ha6, hfat⟩ := fat_alpha hw hab ha
  exact ⟨a, alpha_before hw ho ⟨ha, ha6⟩ hv, Or.inl ⟨rfl, hfat⟩⟩

/-- The meeting values summed over the fat-thin order: `M (M D + P)`. -/
theorem meeting_sum {w : ℕ} (hw : 1 ≤ w) {pos : ℕ → ℕ} (ho : IsOrder w hw pos) :
    ∑ v ∈ (graph w hw).support, ((graph w hw).meeting pos v).card =
      M w * (M w * D w + P w) := by
  have hsub : (range (M w)).image (fun a => 6 * a) ⊆ (graph w hw).support := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    have hm : (6 * a, 6 * xid w 0 a 0 + 1) ∈ E (rel w) :=
      mem_E_of (i := 0) (by norm_num)
        (mem_rel0.mpr (Or.inl ⟨0, a, 0, ⟨hw, Finset.mem_range.mp ha, by norm_num⟩, rfl⟩))
    unfold ChainGraph.support
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hm, rfl⟩)
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun a _ b _ h => by omega)]
    rw [Finset.sum_congr rfl (fun a ha => by
      rw [meeting_alpha hw ho (Finset.mem_range.mp ha), card_S])]
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  · intro v _ hv'
    have hna : ¬ IsAlpha w v := by
      rintro ⟨h1, h2⟩
      exact hv' (Finset.mem_image.mpr ⟨v / 6, Finset.mem_range.mpr h2, by omega⟩)
    rw [meeting_non_alpha hw ho hna, Finset.card_empty]

/-- `N`, the hub grid's tuples: `4 w M + 8 M^2 + 6 M P`. -/
theorem card_N {w : ℕ} (hw : 1 ≤ w) :
    (graph w hw).E.card = 4 * w * M w + 8 * (M w * M w) + 6 * (M w * P w) := by
  change (E (rel w)).card = _
  rw [card_E]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := card_rel hw
  rw [h0, h1, h2, h3, h4, h5]
  have hM : M w = w * w := rfl
  have e1 : w * (M w * (2 * w)) = 2 * (M w * M w) := by rw [hM]; ring
  have e2 : w * (w * (M w * 2)) = 2 * (M w * M w) := by rw [hM]; ring
  rw [e1, e2]
  unfold D
  ring

/-- Between `W^2 N / 18` and `W^2 N / 10` meeting values, `W = w + 1` the
chains per relation, for `w ≥ 2`; `W^2 N / 18` exactly at `w = 2`. -/
theorem grid_ratio {w : ℕ} (hw : 2 ≤ w) :
    (w + 1) ^ 2 * (4 * w * M w + 8 * (M w * M w) + 6 * (M w * P w)) ≤
        18 * (M w * (M w * D w + P w)) ∧
      10 * (M w * (M w * D w + P w)) <
        (w + 1) ^ 2 * (4 * w * M w + 8 * (M w * M w) + 6 * (M w * P w)) := by
  obtain ⟨u, rfl⟩ : ∃ u, w = u + 2 := ⟨w - 2, by omega⟩
  have hP : P (u + 2) = 2 * u * u + 6 * u + 6 := by
    unfold P M
    exact Nat.sub_eq_of_eq_add (by ring)
  have hM : M (u + 2) = (u + 2) * (u + 2) := rfl
  have hD : D (u + 2) = 2 * ((u + 2) * (u + 2)) := rfl
  rw [hP, hD, hM]
  constructor
  · calc (u + 2 + 1) ^ 2 * (4 * (u + 2) * ((u + 2) * (u + 2)) +
          8 * ((u + 2) * (u + 2) * ((u + 2) * (u + 2))) +
          6 * ((u + 2) * (u + 2) * (2 * u * u + 6 * u + 6)))
        ≤ (u + 2 + 1) ^ 2 * (4 * (u + 2) * ((u + 2) * (u + 2)) +
          8 * ((u + 2) * (u + 2) * ((u + 2) * (u + 2))) +
          6 * ((u + 2) * (u + 2) * (2 * u * u + 6 * u + 6))) +
          (u + 2) * (u + 2) * (16 * u ^ 4 + 96 * u ^ 3 + 212 * u ^ 2 + 156 * u) :=
          Nat.le_add_right _ _
      _ = 18 * ((u + 2) * (u + 2) * ((u + 2) * (u + 2) * (2 * ((u + 2) * (u + 2))) +
          (2 * u * u + 6 * u + 6))) := by ring
  · calc 10 * ((u + 2) * (u + 2) * ((u + 2) * (u + 2) * (2 * ((u + 2) * (u + 2))) +
          (2 * u * u + 6 * u + 6)))
        < 10 * ((u + 2) * (u + 2) * ((u + 2) * (u + 2) * (2 * ((u + 2) * (u + 2))) +
          (2 * u * u + 6 * u + 6))) +
          (u + 2) * (u + 2) * (32 * u ^ 3 + 188 * u ^ 2 + 404 * u + 304) :=
          Nat.lt_add_of_pos_right (by positivity)
      _ = (u + 2 + 1) ^ 2 * (4 * (u + 2) * ((u + 2) * (u + 2)) +
          8 * ((u + 2) * (u + 2) * ((u + 2) * (u + 2))) +
          6 * ((u + 2) * (u + 2) * (2 * u * u + 6 * u + 6))) := by ring

/-- R1 refuted: on the hub grid, in any of its fat-thin orders, no constant
`C` bounds the meeting values by `C W N`, `W = w + 1` the chains per
relation. -/
theorem grid_not_linear : ¬ ∃ C : ℕ, ∀ w (hw : 1 ≤ w), ∀ pos, IsOrder w hw pos →
    ∑ v ∈ (graph w hw).support, ((graph w hw).meeting pos v).card ≤
      C * (w + 1) * (graph w hw).E.card := by
  rintro ⟨C, hC⟩
  have hw : 1 ≤ 18 * C + 2 := by omega
  obtain ⟨pos, ho⟩ := exists_order (18 * C + 2) hw
  have h := hC (18 * C + 2) hw pos ho
  rw [meeting_sum hw ho, card_N hw] at h
  have hr := (grid_ratio (w := 18 * C + 2) (by omega)).1
  have hN : 0 < 4 * (18 * C + 2) * M (18 * C + 2) + 8 * (M (18 * C + 2) * M (18 * C + 2)) +
      6 * (M (18 * C + 2) * P (18 * C + 2)) := by
    have : 1 ≤ M (18 * C + 2) := le_trans hw (M_ge _)
    positivity
  set N := 4 * (18 * C + 2) * M (18 * C + 2) + 8 * (M (18 * C + 2) * M (18 * C + 2)) +
      6 * (M (18 * C + 2) * P (18 * C + 2)) with hNdef
  have h2 : (18 * C + 2 + 1) * ((18 * C + 2 + 1) * N) ≤ (18 * C) * ((18 * C + 2 + 1) * N) := by
    calc (18 * C + 2 + 1) * ((18 * C + 2 + 1) * N) = (18 * C + 2 + 1) ^ 2 * N := by ring
      _ ≤ 18 * (M (18 * C + 2) * (M (18 * C + 2) * D (18 * C + 2) + P (18 * C + 2))) := hr
      _ ≤ 18 * (C * (18 * C + 2 + 1) * N) := Nat.mul_le_mul_left 18 h
      _ = (18 * C) * ((18 * C + 2 + 1) * N) := by ring
  have h3 := Nat.le_of_mul_le_mul_right h2 (by positivity)
  omega

end Grid

end BaseMonoidLattice
