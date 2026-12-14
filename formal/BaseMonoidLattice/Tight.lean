/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.CheckerSize
public import BaseMonoidLattice.Grid

/-!
# Proposition J: the tight family

`docs/MULTI_BASE_LATTICE.md`, Proposition J and R3. The tight family at
width `w` is `tight_instance(w)` of
`tools/multi_base/multi_base_hexagon_tight.py`: `M = w^3` alphas, each with
a run of two values in each of `w` chains, the first of which feeds the
`w` forward hubs `(c, c2)` of its chain; each of the `w^2` forward hubs
feeds its block of `L = 2 w^3` values; every value of block `h` feeds the
`w` backward hubs `h w + c3`; every backward hub feeds value `0` of domain
5, which feeds every alpha; and each alpha has
`P = floor((3 w^3 - 2 w) / 2) + 2` private hexagons, lifting its degree
above every hub's. This file builds the six relations, their chains
(`w + 1` per relation) and their sizes.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace Tight

open SixDomains

/-- The number of alphas and of backward hubs, `w^3`. -/
def M (w : ℕ) : ℕ := w * w * w

/-- The number of forward hubs, `w^2`. -/
def H (w : ℕ) : ℕ := w * w

/-- The values of one block, `2 w^3`. -/
def L (w : ℕ) : ℕ := 2 * M w

/-- The private hexagons of one alpha, `floor((3 w^3 - 2 w) / 2) + 2`. -/
def P (w : ℕ) : ℕ := (3 * M w - 2 * w) / 2 + 2

/-- The offset of the private values, above every other value. -/
def off (w : ℕ) : ℕ := H w * L w

/-- The value of domain 1 in chain `c` of alpha `v`, the `k`-th of its run
of two. -/
def xid (w c v k : ℕ) : ℕ := (c * M w + v) * 2 + k

/-- Forward hub `(c, c2)`. -/
def hid (w c c2 : ℕ) : ℕ := c * w + c2

/-- The `s`-th value of block `h`. -/
def zid (w h s : ℕ) : ℕ := h * L w + s

/-- Backward hub `c3` of block `h`. -/
def bid (w h c3 : ℕ) : ℕ := h * w + c3

/-- The `s`-th private value of alpha `v`. -/
def yid (w v s : ℕ) : ℕ := off w + v * P w + s

/-- The private tuples of relations 1 to 4: each private value to itself. -/
def diag (w : ℕ) : Finset (ℕ × ℕ) :=
  (range (M w) ×ˢ range (P w)).image (fun x => (yid w x.1 x.2, yid w x.1 x.2))

/-- Relation `i` of the tight family. -/
def rel (w : ℕ) : ℕ → Finset (ℕ × ℕ)
  | 0 => (range w ×ˢ range (M w) ×ˢ range 2).image (fun x => (x.2.1, xid w x.1 x.2.1 x.2.2)) ∪
      (range (M w) ×ˢ range (P w)).image (fun x => (x.1, yid w x.1 x.2))
  | 1 => (range w ×ˢ range (M w) ×ˢ range w).image
        (fun x => (xid w x.1 x.2.1 0, hid w x.1 x.2.2)) ∪ diag w
  | 2 => (range (H w) ×ˢ range (L w)).image (fun x => (x.1, zid w x.1 x.2)) ∪ diag w
  | 3 => (range (H w) ×ˢ range (L w) ×ˢ range w).image
        (fun x => (zid w x.1 x.2.1, bid w x.1 x.2.2)) ∪ diag w
  | 4 => (range (H w) ×ˢ range w).image (fun x => (bid w x.1 x.2, 0)) ∪ diag w
  | 5 => (range (M w)).image (fun v => (0, v)) ∪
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
    t ∈ rel w 1 ↔ (∃ c v c2, (c < w ∧ v < M w ∧ c2 < w) ∧ (xid w c v 0, hid w c c2) = t) ∨
      t ∈ diag w := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel2 {w : ℕ} {t : ℕ × ℕ} :
    t ∈ rel w 2 ↔ (∃ g s, (g < H w ∧ s < L w) ∧ (g, zid w g s) = t) ∨ t ∈ diag w := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel3 {w : ℕ} {t : ℕ × ℕ} :
    t ∈ rel w 3 ↔ (∃ g s c3, (g < H w ∧ s < L w ∧ c3 < w) ∧ (zid w g s, bid w g c3) = t) ∨
      t ∈ diag w := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel4 {w : ℕ} {t : ℕ × ℕ} :
    t ∈ rel w 4 ↔ (∃ g c3, (g < H w ∧ c3 < w) ∧ (bid w g c3, 0) = t) ∨ t ∈ diag w := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel5 {w : ℕ} {t : ℕ × ℕ} :
    t ∈ rel w 5 ↔ (∃ v < M w, (0, v) = t) ∨
      ∃ v s, (v < M w ∧ s < P w) ∧ (yid w v s, v) = t := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma H_ge (w : ℕ) : w ≤ H w := Nat.le_mul_self w

lemma M_eq (w : ℕ) : M w = H w * w := rfl

lemma M_ge (w : ℕ) : w ≤ M w := by
  unfold M
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp
  · calc w ≤ w * w := Nat.le_mul_self w
      _ ≤ w * w * w := Nat.le_mul_of_pos_right _ hw

lemma H_le_M (w : ℕ) : H w ≤ M w := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp [H, M]
  · rw [M_eq]
    exact Nat.le_mul_of_pos_right _ hw

lemma P_bounds (w : ℕ) : 3 * M w + 3 ≤ 2 * P w + 2 * w ∧ 2 * P w + 2 * w ≤ 3 * M w + 4 ∧
    2 ≤ P w := by
  have h := M_ge w
  unfold P
  omega

lemma off_eq (w : ℕ) : off w = 2 * (H w * M w) := by
  unfold off L
  ring

lemma xid_lt_off {w c v k : ℕ} (hc : c < w) (hv : v < M w) (hk : k < 2) :
    xid w c v k < off w := by
  have h1 : c * M w + v < w * M w + 0 := radix_lt hv hc
  have h2 : w * M w ≤ H w * M w := Nat.mul_le_mul_right _ (H_ge w)
  rw [off_eq]
  unfold xid
  omega

lemma hid_lt_H {w c c2 : ℕ} (hc : c < w) (hc2 : c2 < w) : hid w c c2 < H w := by
  have : c * w + c2 < w * w + 0 := radix_lt hc2 hc
  unfold hid H
  omega

lemma bid_lt_M {w g c3 : ℕ} (hg : g < H w) (hc3 : c3 < w) : bid w g c3 < M w := by
  have : g * w + c3 < H w * w + 0 := radix_lt hc3 hg
  rw [M_eq]
  unfold bid
  omega

lemma M_le_off {w : ℕ} (hw : 1 ≤ w) : M w ≤ off w := by
  have h : 1 ≤ H w := le_trans hw (H_ge w)
  have : H w * w ≤ H w * M w := Nat.mul_le_mul_left _ (M_ge w)
  rw [off_eq, M_eq]
  rw [M_eq] at this
  omega

lemma H_le_off {w : ℕ} (hw : 1 ≤ w) : H w ≤ off w := le_trans (H_le_M w) (M_le_off hw)

lemma one_le_off {w : ℕ} (hw : 1 ≤ w) : 1 ≤ off w :=
  le_trans (le_trans hw (H_ge w)) (H_le_off hw)

lemma zid_lt_off {w g s : ℕ} (hg : g < H w) (hs : s < L w) : zid w g s < off w := by
  have : g * L w + s < H w * L w + 0 := radix_lt hs hg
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

lemma zid_inj {w g s g' s' : ℕ} (hs : s < L w) (hs' : s' < L w)
    (he : zid w g s = zid w g' s') : g = g' ∧ s = s' := radix_inj hs hs' he

lemma zid_lt_g {w g s g' s' : ℕ} (hs : s < L w) (hg : g < g') : zid w g s < zid w g' s' :=
  radix_lt hs hg

lemma bid_mod {w g c3 : ℕ} (hc3 : c3 < w) : bid w g c3 % w = c3 := radix_mod hc3

lemma bid_inj {w g c3 g' c3' : ℕ} (hc3 : c3 < w) (hc3' : c3' < w)
    (h : bid w g c3 = bid w g' c3') : g = g' ∧ c3 = c3' := radix_inj hc3 hc3' h

lemma bid_lt_g {w g c3 g' c3' : ℕ} (hc3 : c3 < w) (hg : g < g') :
    bid w g c3 < bid w g' c3' := radix_lt hc3 hg

lemma yid_inj {w v s v' s' : ℕ} (hs : s < P w) (hs' : s' < P w)
    (h : yid w v s = yid w v' s') : v = v' ∧ s = s' := by
  unfold yid at h
  exact radix_inj hs hs' (by omega)

lemma yid_lt_v {w v s v' s' : ℕ} (hs : s < P w) (h : v < v') : yid w v s < yid w v' s' := by
  have := radix_lt (b' := s') hs h
  unfold yid
  omega

/-- The chain of a raw tuple of relation `i`: the alpha's chain `c` in
relation 0, the hub column `c2` in relation 1, the backward column `c3` in
relation 3, one chain in relations 2, 4 and 5, and chain `w` for the private
tuples. -/
def craw (w : ℕ) : ℕ → ℕ × ℕ → ℕ
  | 0, t => if off w ≤ t.2 then w else t.2 / 2 / M w
  | 1, t => if off w ≤ t.1 then w else t.2 % w
  | 2, t => if off w ≤ t.1 then w else 0
  | 3, t => if off w ≤ t.1 then w else t.2 % w
  | 4, t => if off w ≤ t.1 then w else 0
  | 5, t => if off w ≤ t.1 then w else 0
  | _, _ => 0

lemma craw0_core {w c v k : ℕ} (hc : c < w) (hv : v < M w) (hk : k < 2) :
    craw w 0 (v, xid w c v k) = c := by
  have h := not_le.mpr (xid_lt_off hc hv hk)
  simp only [craw, h, ↓reduceIte]
  exact xid_c hv hk

lemma craw0_priv {w v s : ℕ} : craw w 0 (v, yid w v s) = w := by
  simp only [craw, off_le_yid, ↓reduceIte]

lemma craw1_core {w c v c2 : ℕ} (hc : c < w) (hv : v < M w) (hc2 : c2 < w) :
    craw w 1 (xid w c v 0, hid w c c2) = c2 := by
  have h := not_le.mpr (xid_lt_off hc hv (by norm_num : 0 < 2))
  simp only [craw, h, ↓reduceIte]
  exact hid_mod hc2

lemma craw_diag {w i v s : ℕ} (hi : 1 ≤ i ∧ i ≤ 4) : craw w i (yid w v s, yid w v s) = w := by
  obtain ⟨h1, h4⟩ := hi
  interval_cases i <;> simp only [craw, off_le_yid, ↓reduceIte]

lemma craw2_core {w g s : ℕ} (hw : 1 ≤ w) (hg : g < H w) : craw w 2 (g, zid w g s) = 0 := by
  have h' := not_le.mpr (lt_of_lt_of_le hg (H_le_off hw))
  simp only [craw, h', ↓reduceIte]

lemma craw3_core {w g s c3 : ℕ} (hg : g < H w) (hs : s < L w) (hc3 : c3 < w) :
    craw w 3 (zid w g s, bid w g c3) = c3 := by
  have h' := not_le.mpr (zid_lt_off hg hs)
  simp only [craw, h', ↓reduceIte]
  exact bid_mod hc3

lemma craw4_core {w g c3 : ℕ} (hw : 1 ≤ w) (hg : g < H w) (hc3 : c3 < w) :
    craw w 4 (bid w g c3, 0) = 0 := by
  have h' := not_le.mpr (lt_of_lt_of_le (bid_lt_M hg hc3) (M_le_off hw))
  simp only [craw, h', ↓reduceIte]

lemma craw5_core {w v : ℕ} (hw : 1 ≤ w) : craw w 5 (0, v) = 0 := by
  have h' := not_le.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_off hw))
  simp only [craw, h', ↓reduceIte]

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
      rw [craw2_core hw hg, craw_diag (by norm_num)] at h
      omega
    · obtain ⟨v, s'', -, rfl⟩ := mem_diag.mp hd
      rw [craw_diag (by norm_num), craw2_core hw hg'] at h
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
      rw [craw4_core hw hg hc3, craw_diag (by norm_num)] at h
      omega
    · obtain ⟨v, s, -, rfl⟩ := mem_diag.mp hd
      rw [craw_diag (by norm_num), craw4_core hw hg' hc3'] at h
      omega
    · obtain ⟨v, s, -, rfl⟩ := mem_diag.mp hd
      obtain ⟨v', s', -, rfl⟩ := mem_diag.mp hd'
      dsimp only
      omega
  · rcases mem_rel5.mp ht with ⟨v, hv, rfl⟩ | ⟨v, s, ⟨hv, hs⟩, rfl⟩ <;>
      rcases mem_rel5.mp ht' with ⟨v', hv', rfl⟩ | ⟨v', s', ⟨hv', hs'⟩, rfl⟩
    · dsimp only
      omega
    · rw [craw5_core hw, craw5_priv] at h
      omega
    · rw [craw5_priv, craw5_core hw] at h
      omega
    · dsimp only
      rcases lt_trichotomy v v' with h1 | rfl | h1
      · exact Or.inl ⟨(yid_lt_v hs h1).le, h1.le⟩
      · unfold yid
        omega
      · exact Or.inr ⟨(yid_lt_v hs' h1).le, h1.le⟩

lemma craw_le {w : ℕ} (hw : 1 ≤ w) {i : ℕ} (hi : i < 6) {t : ℕ × ℕ} (ht : t ∈ rel w i) :
    craw w i t ≤ w := by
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
    · rw [craw2_core hw hg]
      omega
    · obtain ⟨v, s, -, rfl⟩ := mem_diag.mp hd
      exact (craw_diag (by norm_num)).le
  · rcases mem_rel3.mp ht with ⟨g, s, c3, ⟨hg, hs, hc3⟩, rfl⟩ | hd
    · rw [craw3_core hg hs hc3]
      omega
    · obtain ⟨v, s, -, rfl⟩ := mem_diag.mp hd
      exact (craw_diag (by norm_num)).le
  · rcases mem_rel4.mp ht with ⟨g, c3, ⟨hg, hc3⟩, rfl⟩ | hd
    · rw [craw4_core hw hg hc3]
      omega
    · obtain ⟨v, s, -, rfl⟩ := mem_diag.mp hd
      exact (craw_diag (by norm_num)).le
  · rcases mem_rel5.mp ht with ⟨v, hv, rfl⟩ | ⟨v, s, -, rfl⟩
    · rw [craw5_core hw]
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

/-- The tight family as a chain graph with `w + 1` chains per relation. -/
abbrev graph (w : ℕ) (hw : 1 ≤ w) : ChainGraph ℕ ℕ (w + 1) :=
  SixDomains.graph (ch w) (ch_chain hw)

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
    (rel w 1).card = w * (M w * w) + M w * P w ∧
    (rel w 2).card = H w * L w + M w * P w ∧
    (rel w 3).card = H w * (L w * w) + M w * P w ∧
    (rel w 4).card = H w * w + M w * P w ∧ (rel w 5).card = M w + M w * P w := by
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
      have := off_le_yid w y.1 y.2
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
      have := off_le_yid w v s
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
      have := H_le_off hw
      have := off_le_yid w v s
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
      have := off_le_yid w v s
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
      have := bid_lt_M hx.1 hx.2
      have := M_le_off hw
      have := off_le_yid w v s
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
      have := one_le_off hw
      have := off_le_yid w y.1 y.2
      omega

/-- `N`, the tight family's tuples: `6 w^3 P + 2 w^6 + 3 w^5 + 2 w^4 + 2 w^3`. -/
theorem card_N {w : ℕ} (hw : 1 ≤ w) :
    (graph w hw).E.card = 6 * (M w * P w) + 2 * w ^ 6 + 3 * w ^ 5 + 2 * w ^ 4 + 2 * w ^ 3 := by
  change (E (rel w)).card = _
  rw [card_E]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := card_rel hw
  rw [h0, h1, h2, h3, h4, h5]
  unfold L H
  unfold M
  ring

/-- Every tuple of the tight family, by its relation and kind. -/
lemma E_cases {w a b : ℕ} (h : (a, b) ∈ E (rel w)) :
    (∃ c v k, c < w ∧ v < M w ∧ k < 2 ∧ a = 6 * v ∧ b = 6 * xid w c v k + 1) ∨
    (∃ v s, v < M w ∧ s < P w ∧ a = 6 * v ∧ b = 6 * yid w v s + 1) ∨
    (∃ c v c2, c < w ∧ v < M w ∧ c2 < w ∧ a = 6 * xid w c v 0 + 1 ∧ b = 6 * hid w c c2 + 2) ∨
    (∃ g s, g < H w ∧ s < L w ∧ a = 6 * g + 2 ∧ b = 6 * zid w g s + 3) ∨
    (∃ g s c3, g < H w ∧ s < L w ∧ c3 < w ∧ a = 6 * zid w g s + 3 ∧
      b = 6 * bid w g c3 + 4) ∨
    (∃ g c3, g < H w ∧ c3 < w ∧ a = 6 * bid w g c3 + 4 ∧ b = 5) ∨
    (∃ v, v < M w ∧ a = 5 ∧ b = 6 * v) ∨
    (∃ v s, v < M w ∧ s < P w ∧ a = 6 * yid w v s + 5 ∧ b = 6 * v) ∨
    (∃ i v s, 1 ≤ i ∧ i ≤ 4 ∧ v < M w ∧ s < P w ∧ a = 6 * yid w v s + i ∧
      b = 6 * yid w v s + (i + 1)) := by
  have hr := raw_mem h
  have hd := dom_step h
  obtain ⟨i, hi⟩ : ∃ i, a % 6 = i := ⟨_, rfl⟩
  have hi6 : i < 6 := hi ▸ Nat.mod_lt _ (by norm_num)
  rw [hi] at hr hd
  interval_cases i
  · rcases mem_rel0.mp hr with ⟨c, v, k, ⟨hc, hv, hk⟩, h'⟩ | ⟨v, s, ⟨hv, hs⟩, h'⟩ <;>
      simp only [Prod.mk.injEq] at h'
    · exact Or.inl ⟨c, v, k, hc, hv, hk, by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨v, s, hv, hs, by omega, by omega⟩)
  · rcases mem_rel1.mp hr with ⟨c, v, c2, ⟨hc, hv, hc2⟩, h'⟩ | hdg
    · simp only [Prod.mk.injEq] at h'
      exact Or.inr (Or.inr (Or.inl ⟨c, v, c2, hc, hv, hc2, by omega, by omega⟩))
    · obtain ⟨v, s, ⟨hv, hs⟩, h'⟩ := mem_diag.mp hdg
      simp only [Prod.mk.injEq] at h'
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨1, v, s, le_rfl, by norm_num, hv, hs, by omega, by omega⟩)))))))
  · rcases mem_rel2.mp hr with ⟨g, s, ⟨hg, hs⟩, h'⟩ | hdg
    · simp only [Prod.mk.injEq] at h'
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨g, s, hg, hs, by omega, by omega⟩)))
    · obtain ⟨v, s, ⟨hv, hs⟩, h'⟩ := mem_diag.mp hdg
      simp only [Prod.mk.injEq] at h'
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨2, v, s, by norm_num, by norm_num, hv, hs, by omega, by omega⟩)))))))
  · rcases mem_rel3.mp hr with ⟨g, s, c3, ⟨hg, hs, hc3⟩, h'⟩ | hdg
    · simp only [Prod.mk.injEq] at h'
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨g, s, c3, hg, hs, hc3, by omega, by omega⟩))))
    · obtain ⟨v, s, ⟨hv, hs⟩, h'⟩ := mem_diag.mp hdg
      simp only [Prod.mk.injEq] at h'
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨3, v, s, by norm_num, by norm_num, hv, hs, by omega, by omega⟩)))))))
  · rcases mem_rel4.mp hr with ⟨g, c3, ⟨hg, hc3⟩, h'⟩ | hdg
    · simp only [Prod.mk.injEq] at h'
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨g, c3, hg, hc3, by omega, by omega⟩)))))
    · obtain ⟨v, s, ⟨hv, hs⟩, h'⟩ := mem_diag.mp hdg
      simp only [Prod.mk.injEq] at h'
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨4, v, s, by norm_num, le_rfl, hv, hs, by omega, by omega⟩)))))))
  · rcases mem_rel5.mp hr with ⟨v, hv, h'⟩ | ⟨v, s, ⟨hv, hs⟩, h'⟩ <;>
      simp only [Prod.mk.injEq] at h'
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨v, hv, by omega, by omega⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨v, s, hv, hs, by omega, by omega⟩)))))))

lemma outdeg_eq' {w : ℕ} (hw : 1 ≤ w) (v : ℕ) :
    (graph w hw).outdeg v = ((rel w (v % 6)).filter (fun t => t.1 = v / 6)).card :=
  SixDomains.outdeg_eq v

lemma indeg_eq' {w : ℕ} (hw : 1 ≤ w) (v : ℕ) :
    (graph w hw).indeg v = ((rel w ((v % 6 + 5) % 6)).filter (fun t => t.2 = v / 6)).card :=
  SixDomains.indeg_eq v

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

lemma out0 {w x : ℕ} (hx : M w ≤ x) : ((rel w 0).filter (fun t => t.1 = x)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t ht htx
  rcases mem_rel0.mp ht with ⟨c, v, k, ⟨-, hv, -⟩, rfl⟩ | ⟨v, s, ⟨hv, -⟩, rfl⟩ <;>
  · simp only at htx
    omega

lemma in5 {w x : ℕ} (hx : M w ≤ x) : ((rel w 5).filter (fun t => t.2 = x)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t ht htx
  rcases mem_rel5.mp ht with ⟨v, hv, rfl⟩ | ⟨v, s, ⟨hv, -⟩, rfl⟩ <;>
  · simp only at htx
    omega

lemma out1 (w x : ℕ) : ((rel w 1).filter (fun t => t.1 = x)).card ≤ w + 1 := by
  simp only [rel]
  refine Grid.card_filter_union_le (a := w) (b := 1) _ ?_ (diag_fst_le w x)
  apply card_le_of_injOn' (fun t => t.2 % w)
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

lemma out2 (w x : ℕ) : ((rel w 2).filter (fun t => t.1 = x)).card ≤ L w + 1 := by
  simp only [rel]
  refine Grid.card_filter_union_le (a := L w) (b := 1) _ ?_ (diag_fst_le w x)
  apply card_le_of_injOn' (fun t => t.2 % L w)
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
    rw [show zid w y.1 y.2 % L w = y.2 from radix_mod hy.2,
      show zid w y'.1 y'.2 % L w = y'.2 from radix_mod hy'.2] at he
    have e1 : y.1 = y'.1 := h1.trans h1'.symm
    rw [e1, he]

lemma out3 (w x : ℕ) : ((rel w 3).filter (fun t => t.1 = x)).card ≤ w + 1 := by
  simp only [rel]
  refine Grid.card_filter_union_le (a := w) (b := 1) _ ?_ (diag_fst_le w x)
  apply card_le_of_injOn' (fun t => t.2 % w)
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

lemma out4 (w x : ℕ) : ((rel w 4).filter (fun t => t.1 = x)).card ≤ 2 := by
  simp only [rel]
  refine Grid.card_filter_union_le (a := 1) (b := 1) _ ?_ (diag_fst_le w x)
  rw [Finset.card_le_one]
  intro t ht t' ht'
  rw [Finset.mem_filter, Finset.mem_image] at ht ht'
  obtain ⟨⟨y, hy, rfl⟩, h1⟩ := ht
  obtain ⟨⟨y', hy', rfl⟩, h1'⟩ := ht'
  simp only [Finset.mem_product, Finset.mem_range] at hy hy'
  simp only at h1 h1'
  obtain ⟨e1, e2⟩ := bid_inj hy.2 hy'.2 (h1.trans h1'.symm)
  rw [e1, e2]

lemma out5 (w x : ℕ) : ((rel w 5).filter (fun t => t.1 = x)).card ≤ M w + 1 := by
  simp only [rel]
  refine Grid.card_filter_union_le (a := M w) (b := 1) _ ?_ ?_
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

lemma in0 (w x : ℕ) : ((rel w 0).filter (fun t => t.2 = x)).card ≤ 2 := by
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

lemma in1 (w x : ℕ) : ((rel w 1).filter (fun t => t.2 = x)).card ≤ M w + 1 := by
  simp only [rel]
  refine Grid.card_filter_union_le (a := M w) (b := 1) _ ?_ (diag_snd_le w x)
  apply card_le_of_injOn' (fun t => t.1 / 2 % M w)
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

lemma in2 (w x : ℕ) : ((rel w 2).filter (fun t => t.2 = x)).card ≤ 2 := by
  simp only [rel]
  refine Grid.card_filter_union_le (a := 1) (b := 1) _ ?_ (diag_snd_le w x)
  rw [Finset.card_le_one]
  intro t ht t' ht'
  rw [Finset.mem_filter, Finset.mem_image] at ht ht'
  obtain ⟨⟨y, hy, rfl⟩, h1⟩ := ht
  obtain ⟨⟨y', hy', rfl⟩, h1'⟩ := ht'
  simp only [Finset.mem_product, Finset.mem_range] at hy hy'
  simp only at h1 h1'
  obtain ⟨e1, e2⟩ := zid_inj hy.2 hy'.2 (h1.trans h1'.symm)
  rw [e1, e2]

lemma in3 (w x : ℕ) : ((rel w 3).filter (fun t => t.2 = x)).card ≤ L w + 1 := by
  simp only [rel]
  refine Grid.card_filter_union_le (a := L w) (b := 1) _ ?_ (diag_snd_le w x)
  apply card_le_of_injOn' (fun t => t.1 % L w)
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
    rw [show zid w y.1 y.2.1 % L w = y.2.1 from radix_mod hy.2.1,
      show zid w y'.1 y'.2.1 % L w = y'.2.1 from radix_mod hy'.2.1] at he
    obtain ⟨e1, e3⟩ := bid_inj hy.2.2 hy'.2.2 (h1.trans h1'.symm)
    rw [e1, he, e3]

lemma in4 (w x : ℕ) : ((rel w 4).filter (fun t => t.2 = x)).card ≤ M w + 1 := by
  simp only [rel]
  refine Grid.card_filter_union_le (a := M w) (b := 1) _ ?_ (diag_snd_le w x)
  apply card_le_of_injOn' (fun t => t.1)
  · intro t ht
    rw [Finset.mem_filter, Finset.mem_image] at ht
    obtain ⟨⟨y, hy, rfl⟩, -⟩ := ht
    simp only [Finset.mem_product, Finset.mem_range] at hy
    exact bid_lt_M hy.1 hy.2
  · intro t ht t' ht' he
    rw [Finset.mem_filter, Finset.mem_image] at ht ht'
    obtain ⟨⟨y, hy, rfl⟩, -⟩ := ht
    obtain ⟨⟨y', hy', rfl⟩, -⟩ := ht'
    simp only at he
    rw [he]

/-- An alpha: a value of domain 0 below `M`. -/
def IsAlpha (w v : ℕ) : Prop := v % 6 = 0 ∧ v / 6 < M w

/-- Every other value has degree at most `3 M + 2`. -/
lemma deg_le {w : ℕ} (hw : 1 ≤ w) {v : ℕ} (hv : ¬ IsAlpha w v) :
    (graph w hw).deg v ≤ 3 * M w + 2 := by
  unfold ChainGraph.deg
  rw [outdeg_eq', indeg_eq']
  have hM := M_ge w
  have hLM : L w = 2 * M w := rfl
  obtain ⟨d, hd⟩ : ∃ d, v % 6 = d := ⟨_, rfl⟩
  have hd6 : d < 6 := hd ▸ Nat.mod_lt _ (by norm_num)
  rw [hd]
  interval_cases d
  · have hx : M w ≤ v / 6 := by
      by_contra h
      exact hv ⟨hd, by omega⟩
    simp only [Nat.reduceAdd, Nat.reduceMod]
    rw [out0 hx, in5 hx]
    omega
  · simp only [Nat.reduceAdd, Nat.reduceMod]
    have := out1 w (v / 6)
    have := in0 w (v / 6)
    omega
  · simp only [Nat.reduceAdd, Nat.reduceMod]
    have := out2 w (v / 6)
    have := in1 w (v / 6)
    omega
  · simp only [Nat.reduceAdd, Nat.reduceMod]
    have := out3 w (v / 6)
    have := in2 w (v / 6)
    omega
  · simp only [Nat.reduceAdd, Nat.reduceMod]
    have := out4 w (v / 6)
    have := in3 w (v / 6)
    omega
  · simp only [Nat.reduceAdd, Nat.reduceMod]
    have := out5 w (v / 6)
    have := in4 w (v / 6)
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
    have := off_le_yid w a s
    omega

lemma alpha_in {w a : ℕ} (hw : 1 ≤ w) (ha : a < M w) :
    1 + P w ≤ ((rel w 5).filter (fun t => t.2 = a)).card := by
  have hsub : {((0 : ℕ), a)} ∪ (range (P w)).image (fun s => (yid w a s, a)) ⊆
      (rel w 5).filter (fun t => t.2 = a) := by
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
    have := one_le_off hw
    have := off_le_yid w a s
    omega

/-- An alpha has degree at least `3 M + 4`. -/
lemma alpha_deg {w : ℕ} (hw : 1 ≤ w) {a : ℕ} (ha : a < M w) :
    3 * M w + 4 ≤ (graph w hw).deg (6 * a) := by
  unfold ChainGraph.deg
  rw [outdeg_eq', indeg_eq']
  have e3 : ((6 * a) % 6 + 5) % 6 = 5 := by omega
  have e1 : (6 * a) % 6 = 0 := by omega
  have e2 : (6 * a) / 6 = a := by omega
  rw [e3, e1, e2]
  have h1 := alpha_out (w := w) ha
  have h2 := alpha_in hw ha
  have h3 := P_bounds w
  omega

/-- `pos` is a fat-thin order of the tight family: injective and
non-increasing in degree. -/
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
      have := P_bounds w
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

lemma hub_split {w g : ℕ} (hg : g < H w) : ∃ c c2, c < w ∧ c2 < w ∧ hid w c c2 = g := by
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · simp [H] at hg
    · exact hw
  refine ⟨g / w, g % w, ?_, Nat.mod_lt _ hw, ?_⟩
  · unfold H at hg
    exact Nat.div_lt_of_lt_mul hg
  · unfold hid
    rw [Nat.mul_comm]
    exact Nat.div_add_mod g w

/-- Alpha `a`'s out-neighbours: its runs and its private values. -/
lemma succ_alpha {w a b : ℕ} (h : (6 * a, b) ∈ E (rel w)) :
    (∃ c k, c < w ∧ k < 2 ∧ b = 6 * xid w c a k + 1) ∨ (∃ s < P w, b = 6 * yid w a s + 1) := by
  have hr := raw_mem h
  have hd := dom_step h
  have e1 : (6 * a) % 6 = 0 := by omega
  have e2 : (6 * a) / 6 = a := by omega
  rw [e1, e2] at hr
  rw [e1] at hd
  rcases mem_rel0.mp hr with ⟨c, v, k, ⟨hc, -, hk⟩, h'⟩ | ⟨v, s, ⟨-, hs⟩, h'⟩ <;>
    simp only [Prod.mk.injEq] at h' <;> obtain ⟨rfl, h2⟩ := h'
  · exact Or.inl ⟨c, k, hc, hk, by omega⟩
  · exact Or.inr ⟨s, hs, by omega⟩

/-- Alpha `a`'s in-neighbours: value `0` of domain 5 and its private values. -/
lemma pred_alpha {w a x : ℕ} (h : (x, 6 * a) ∈ E (rel w)) :
    x = 5 ∨ ∃ s < P w, x = 6 * yid w a s + 5 := by
  have hr := raw_mem h
  have hd := dom_step h
  have hx : x % 6 = 5 := by omega
  have e2 : (6 * a) / 6 = a := by omega
  rw [hx, e2] at hr
  rcases mem_rel5.mp hr with ⟨v, -, h'⟩ | ⟨v, s, ⟨-, hs⟩, h'⟩ <;>
    simp only [Prod.mk.injEq] at h'
  · exact Or.inl (by omega)
  · obtain ⟨h1, rfl⟩ := h'
    exact Or.inr ⟨s, hs, by omega⟩

/-- The first value of a run feeds the forward hubs of its chain; the
second feeds nothing. -/
lemma succ_x1 {w a b c k : ℕ} (hc : c < w) (ha : a < M w) (hk : k < 2)
    (h : (6 * xid w c a k + 1, b) ∈ E (rel w)) :
    k = 0 ∧ ∃ c2 < w, b = 6 * hid w c c2 + 2 := by
  have hr := raw_mem h
  have hd := dom_step h
  have e1 : (6 * xid w c a k + 1) % 6 = 1 := by omega
  have e2 : (6 * xid w c a k + 1) / 6 = xid w c a k := by omega
  rw [e1, e2] at hr
  rw [e1] at hd
  rcases mem_rel1.mp hr with ⟨c', v', c2, ⟨-, hv', hc2⟩, h'⟩ | hdg
  · simp only [Prod.mk.injEq] at h'
    obtain ⟨e3, e4⟩ := h'
    obtain ⟨rfl, -, hk0⟩ := xid_inj hv' (by norm_num) ha hk e3
    exact ⟨hk0.symm, c2, hc2, by omega⟩
  · obtain ⟨v, s, -, h'⟩ := mem_diag.mp hdg
    simp only [Prod.mk.injEq] at h'
    have := xid_lt_off hc ha hk
    have := off_le_yid w v s
    omega

/-- A forward hub feeds its block. -/
lemma succ_hub {w g b : ℕ} (hw : 1 ≤ w) (hg : g < H w) (h : (6 * g + 2, b) ∈ E (rel w)) :
    ∃ s < L w, b = 6 * zid w g s + 3 := by
  have hr := raw_mem h
  have hd := dom_step h
  have e1 : (6 * g + 2) % 6 = 2 := by omega
  have e2 : (6 * g + 2) / 6 = g := by omega
  rw [e1, e2] at hr
  rw [e1] at hd
  rcases mem_rel2.mp hr with ⟨g', s, ⟨-, hs⟩, h'⟩ | hdg
  · simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, h2⟩ := h'
    exact ⟨s, hs, by omega⟩
  · obtain ⟨v, s, -, h'⟩ := mem_diag.mp hdg
    simp only [Prod.mk.injEq] at h'
    have := H_le_off hw
    have := off_le_yid w v s
    omega

/-- A value of block `g` feeds the backward hubs of `g`. -/
lemma succ_zid {w g t b : ℕ} (hg : g < H w) (ht : t < L w)
    (h : (6 * zid w g t + 3, b) ∈ E (rel w)) : ∃ c3 < w, b = 6 * bid w g c3 + 4 := by
  have hr := raw_mem h
  have hd := dom_step h
  have e1 : (6 * zid w g t + 3) % 6 = 3 := by omega
  have e2 : (6 * zid w g t + 3) / 6 = zid w g t := by omega
  rw [e1, e2] at hr
  rw [e1] at hd
  rcases mem_rel3.mp hr with ⟨g', s, c3, ⟨-, hs, hc3⟩, h'⟩ | hdg
  · simp only [Prod.mk.injEq] at h'
    obtain ⟨e3, e4⟩ := h'
    obtain ⟨rfl, -⟩ := zid_inj hs ht e3
    exact ⟨c3, hc3, by omega⟩
  · obtain ⟨v, s, -, h'⟩ := mem_diag.mp hdg
    simp only [Prod.mk.injEq] at h'
    have := zid_lt_off hg ht
    have := off_le_yid w v s
    omega

/-- Value `0` of domain 5 is fed by every backward hub. -/
lemma pred_x5 {w x : ℕ} (hw : 1 ≤ w) (h : (x, 5) ∈ E (rel w)) :
    ∃ g c3, g < H w ∧ c3 < w ∧ x = 6 * bid w g c3 + 4 := by
  have hr := raw_mem h
  have hd := dom_step h
  have hx : x % 6 = 4 := by omega
  rw [hx] at hr
  rcases mem_rel4.mp hr with ⟨g, c3, ⟨hg, hc3⟩, h'⟩ | hdg
  · simp only [Prod.mk.injEq] at h'
    exact ⟨g, c3, hg, hc3, by omega⟩
  · obtain ⟨v, s, -, h'⟩ := mem_diag.mp hdg
    simp only [Prod.mk.injEq] at h'
    have := one_le_off hw
    have := off_le_yid w v s
    omega

/-- A backward hub of block `g` is fed by the block. -/
lemma pred_bid {w g c3 x : ℕ} (hw : 1 ≤ w) (hg : g < H w) (hc3 : c3 < w)
    (h : (x, 6 * bid w g c3 + 4) ∈ E (rel w)) : ∃ t < L w, x = 6 * zid w g t + 3 := by
  have hr := raw_mem h
  have hd := dom_step h
  have hx : x % 6 = 3 := by omega
  have e2 : (6 * bid w g c3 + 4) / 6 = bid w g c3 := by omega
  rw [hx, e2] at hr
  rcases mem_rel3.mp hr with ⟨g', t, c3', ⟨-, ht, hc3'⟩, h'⟩ | hdg
  · simp only [Prod.mk.injEq] at h'
    obtain ⟨e3, e4⟩ := h'
    obtain ⟨rfl, -⟩ := bid_inj hc3' hc3 e4
    exact ⟨t, ht, by omega⟩
  · obtain ⟨v, s, -, h'⟩ := mem_diag.mp hdg
    simp only [Prod.mk.injEq] at h'
    have := bid_lt_M hg hc3
    have := M_le_off hw
    have := off_le_yid w v s
    omega

/-- A private value of domains 1 to 4 feeds only itself, one domain on. -/
lemma succ_y {w a s b i : ℕ} (hw : 1 ≤ w) (hi1 : 1 ≤ i) (hi4 : i ≤ 4)
    (h : (6 * yid w a s + i, b) ∈ E (rel w)) : b = 6 * yid w a s + (i + 1) := by
  have hr := raw_mem h
  have hd := dom_step h
  have e1 : (6 * yid w a s + i) % 6 = i := by omega
  have e2 : (6 * yid w a s + i) / 6 = yid w a s := by omega
  rw [e1, e2] at hr
  rw [e1] at hd
  have hy := off_le_yid w a s
  interval_cases i
  · rcases mem_rel1.mp hr with ⟨c', v', c2, ⟨hc', hv', -⟩, h'⟩ | hdg
    · simp only [Prod.mk.injEq] at h'
      have := xid_lt_off hc' hv' (by norm_num : 0 < 2)
      omega
    · obtain ⟨v, s', -, h'⟩ := mem_diag.mp hdg
      simp only [Prod.mk.injEq] at h'
      omega
  · rcases mem_rel2.mp hr with ⟨g, t, ⟨hg, -⟩, h'⟩ | hdg
    · simp only [Prod.mk.injEq] at h'
      have := H_le_off hw
      omega
    · obtain ⟨v, s', -, h'⟩ := mem_diag.mp hdg
      simp only [Prod.mk.injEq] at h'
      omega
  · rcases mem_rel3.mp hr with ⟨g, t, c3, ⟨hg, ht, -⟩, h'⟩ | hdg
    · simp only [Prod.mk.injEq] at h'
      have := zid_lt_off hg ht
      omega
    · obtain ⟨v, s', -, h'⟩ := mem_diag.mp hdg
      simp only [Prod.mk.injEq] at h'
      omega
  · rcases mem_rel4.mp hr with ⟨g, c3, ⟨hg, hc3⟩, h'⟩ | hdg
    · simp only [Prod.mk.injEq] at h'
      have := bid_lt_M hg hc3
      have := M_le_off hw
      omega
    · obtain ⟨v, s', -, h'⟩ := mem_diag.mp hdg
      simp only [Prod.mk.injEq] at h'
      omega

/-- A private value of domains 2 to 5 is fed only by itself, one domain
back. -/
lemma pred_y {w a s x i : ℕ} (hw : 1 ≤ w) (hi1 : 1 ≤ i) (hi4 : i ≤ 4)
    (h : (x, 6 * yid w a s + (i + 1)) ∈ E (rel w)) : x = 6 * yid w a s + i := by
  have hr := raw_mem h
  have hd := dom_step h
  have hx : x % 6 = i := by omega
  have e2 : (6 * yid w a s + (i + 1)) / 6 = yid w a s := by omega
  rw [hx, e2] at hr
  have hy := off_le_yid w a s
  interval_cases i
  · rcases mem_rel1.mp hr with ⟨c', v', c2, ⟨hc', -, hc2⟩, h'⟩ | hdg
    · simp only [Prod.mk.injEq] at h'
      have := hid_lt_H hc' hc2
      have := H_le_off hw
      omega
    · obtain ⟨v, s', -, h'⟩ := mem_diag.mp hdg
      simp only [Prod.mk.injEq] at h'
      omega
  · rcases mem_rel2.mp hr with ⟨g, t, ⟨hg, ht⟩, h'⟩ | hdg
    · simp only [Prod.mk.injEq] at h'
      have := zid_lt_off hg ht
      omega
    · obtain ⟨v, s', -, h'⟩ := mem_diag.mp hdg
      simp only [Prod.mk.injEq] at h'
      omega
  · rcases mem_rel3.mp hr with ⟨g, t, c3, ⟨hg, -, hc3⟩, h'⟩ | hdg
    · simp only [Prod.mk.injEq] at h'
      have := bid_lt_M hg hc3
      have := M_le_off hw
      omega
    · obtain ⟨v, s', -, h'⟩ := mem_diag.mp hdg
      simp only [Prod.mk.injEq] at h'
      omega
  · rcases mem_rel4.mp hr with ⟨g, c3, -, h'⟩ | hdg
    · simp only [Prod.mk.injEq] at h'
      have := one_le_off hw
      omega
    · obtain ⟨v, s', -, h'⟩ := mem_diag.mp hdg
      simp only [Prod.mk.injEq] at h'
      omega

lemma mE0c {w a c k : ℕ} (hc : c < w) (ha : a < M w) (hk : k < 2) :
    (6 * a, 6 * xid w c a k + 1) ∈ E (rel w) :=
  mem_E_of (i := 0) (by norm_num) (mem_rel0.mpr (Or.inl ⟨c, a, k, ⟨hc, ha, hk⟩, rfl⟩))

lemma mE0p {w a s : ℕ} (ha : a < M w) (hs : s < P w) :
    (6 * a, 6 * yid w a s + 1) ∈ E (rel w) :=
  mem_E_of (i := 0) (by norm_num) (mem_rel0.mpr (Or.inr ⟨a, s, ⟨ha, hs⟩, rfl⟩))

lemma mE1c {w c v c2 : ℕ} (hc : c < w) (hv : v < M w) (hc2 : c2 < w) :
    (6 * xid w c v 0 + 1, 6 * hid w c c2 + 2) ∈ E (rel w) :=
  mem_E_of (i := 1) (by norm_num) (mem_rel1.mpr (Or.inl ⟨c, v, c2, ⟨hc, hv, hc2⟩, rfl⟩))

lemma mEd {w v s i : ℕ} (hv : v < M w) (hs : s < P w) (hi1 : 1 ≤ i) (hi4 : i ≤ 4) :
    (6 * yid w v s + i, 6 * yid w v s + (i + 1)) ∈ E (rel w) := by
  have hd : (yid w v s, yid w v s) ∈ diag w := mem_diag.mpr ⟨v, s, ⟨hv, hs⟩, rfl⟩
  have hmod : (i + 1) % 6 = i + 1 := Nat.mod_eq_of_lt (by omega)
  have hrel : (yid w v s, yid w v s) ∈ rel w i := by
    interval_cases i
    · exact mem_rel1.mpr (Or.inr hd)
    · exact mem_rel2.mpr (Or.inr hd)
    · exact mem_rel3.mpr (Or.inr hd)
    · exact mem_rel4.mpr (Or.inr hd)
  have := mem_E_of (R := rel w) (by omega : i < 6) hrel
  rw [hmod] at this
  exact this

lemma mE2c {w g t : ℕ} (hg : g < H w) (ht : t < L w) :
    (6 * g + 2, 6 * zid w g t + 3) ∈ E (rel w) :=
  mem_E_of (i := 2) (by norm_num) (mem_rel2.mpr (Or.inl ⟨g, t, ⟨hg, ht⟩, rfl⟩))

lemma mE3c {w g t c3 : ℕ} (hg : g < H w) (ht : t < L w) (hc3 : c3 < w) :
    (6 * zid w g t + 3, 6 * bid w g c3 + 4) ∈ E (rel w) :=
  mem_E_of (i := 3) (by norm_num) (mem_rel3.mpr (Or.inl ⟨g, t, c3, ⟨hg, ht, hc3⟩, rfl⟩))

lemma mE4c {w g c3 : ℕ} (hg : g < H w) (hc3 : c3 < w) : (6 * bid w g c3 + 4, 5) ∈ E (rel w) :=
  mem_E_of (i := 4) (by norm_num) (mem_rel4.mpr (Or.inl ⟨g, c3, ⟨hg, hc3⟩, rfl⟩))

lemma mE5c {w v : ℕ} (hv : v < M w) : (5, 6 * v) ∈ E (rel w) :=
  mem_E_of (i := 5) (a := 0) (by norm_num) (mem_rel5.mpr (Or.inl ⟨v, hv, rfl⟩))

lemma mE5p {w v s : ℕ} (hv : v < M w) (hs : s < P w) :
    (6 * yid w v s + 5, 6 * v) ∈ E (rel w) :=
  mem_E_of (i := 5) (by norm_num) (mem_rel5.mpr (Or.inr ⟨v, s, ⟨hv, hs⟩, rfl⟩))

/-- When alpha `a` is processed, a tuple with no other alpha as an end is
live. -/
lemma liveA {w : ℕ} (hw : 1 ≤ w) {pos : ℕ → ℕ} (ho : IsOrder w hw pos) {a : ℕ} (ha : a < M w)
    {x y : ℕ} (hxy : (x, y) ∈ E (rel w)) (hx : x % 6 = 0 → x = 6 * a)
    (hy : y % 6 = 0 → y = 6 * a) : (x, y) ∈ (graph w hw).live pos (6 * a) :=
  live_at_alpha hw ho ⟨by omega, by omega⟩ hxy hx hy

/-- Alpha `a`'s forward starts: its runs and its private values. -/
def F0 (w a : ℕ) : Finset ℕ :=
  (range w ×ˢ range 2).image (fun x => 6 * xid w x.1 a x.2 + 1) ∪
    (range (P w)).image (fun s => 6 * yid w a s + 1)

/-- Alpha `a`'s two-step values forward: every forward hub, and its private
values. -/
def F1 (w a : ℕ) : Finset ℕ :=
  (range (H w)).image (fun g => 6 * g + 2) ∪ (range (P w)).image (fun s => 6 * yid w a s + 2)

/-- Alpha `a`'s backward starts: value `0` of domain 5, and its private
values. -/
def B0 (w a : ℕ) : Finset ℕ := {5} ∪ (range (P w)).image (fun s => 6 * yid w a s + 5)

/-- Alpha `a`'s two-step values backward: every backward hub, and its private
values. -/
def B1 (w a : ℕ) : Finset ℕ :=
  (range (H w) ×ˢ range w).image (fun x => 6 * bid w x.1 x.2 + 4) ∪
    (range (P w)).image (fun s => 6 * yid w a s + 4)

/-- Alpha `a`'s meeting values: every block, and its private values. -/
def Z (w a : ℕ) : Finset ℕ :=
  (range (H w) ×ˢ range (L w)).image (fun x => 6 * zid w x.1 x.2 + 3) ∪
    (range (P w)).image (fun s => 6 * yid w a s + 3)

/-- The tuples out of `F0 w a`. -/
def EF0 (w a : ℕ) : Finset (ℕ × ℕ) :=
  (range w ×ˢ range w).image (fun x => (6 * xid w x.1 a 0 + 1, 6 * hid w x.1 x.2 + 2)) ∪
    (range (P w)).image (fun s => (6 * yid w a s + 1, 6 * yid w a s + 2))

/-- The tuples into `B0 w a`. -/
def EB0 (w a : ℕ) : Finset (ℕ × ℕ) :=
  (range (H w) ×ˢ range w).image (fun x => (6 * bid w x.1 x.2 + 4, 5)) ∪
    (range (P w)).image (fun s => (6 * yid w a s + 4, 6 * yid w a s + 5))

/-- The tuples from `F1 w a` to `Z w a`. -/
def EF1 (w a : ℕ) : Finset (ℕ × ℕ) :=
  (range (H w) ×ˢ range (L w)).image (fun x => (6 * x.1 + 2, 6 * zid w x.1 x.2 + 3)) ∪
    (range (P w)).image (fun s => (6 * yid w a s + 2, 6 * yid w a s + 3))

/-- The tuples from `Z w a` to `B1 w a`. -/
def EZ (w a : ℕ) : Finset (ℕ × ℕ) :=
  (range (H w) ×ˢ range (L w) ×ˢ range w).image
      (fun x => (6 * zid w x.1 x.2.1 + 3, 6 * bid w x.1 x.2.2 + 4)) ∪
    (range (P w)).image (fun s => (6 * yid w a s + 3, 6 * yid w a s + 4))

lemma mem_F0 {w a u : ℕ} : u ∈ F0 w a ↔
    (∃ c k, (c < w ∧ k < 2) ∧ 6 * xid w c a k + 1 = u) ∨ ∃ s < P w, 6 * yid w a s + 1 = u := by
  simp only [F0, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_F1 {w a u : ℕ} : u ∈ F1 w a ↔
    (∃ g < H w, 6 * g + 2 = u) ∨ ∃ s < P w, 6 * yid w a s + 2 = u := by
  simp only [F1, Finset.mem_union, Finset.mem_image, Finset.mem_range]

lemma mem_B0 {w a u : ℕ} : u ∈ B0 w a ↔ u = 5 ∨ ∃ s < P w, 6 * yid w a s + 5 = u := by
  simp only [B0, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_range]

lemma mem_B1 {w a u : ℕ} : u ∈ B1 w a ↔
    (∃ g c3, (g < H w ∧ c3 < w) ∧ 6 * bid w g c3 + 4 = u) ∨
      ∃ s < P w, 6 * yid w a s + 4 = u := by
  simp only [B1, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_Z {w a u : ℕ} : u ∈ Z w a ↔
    (∃ g t, (g < H w ∧ t < L w) ∧ 6 * zid w g t + 3 = u) ∨
      ∃ s < P w, 6 * yid w a s + 3 = u := by
  simp only [Z, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_EF0 {w a : ℕ} {e : ℕ × ℕ} : e ∈ EF0 w a ↔
    (∃ c c2, (c < w ∧ c2 < w) ∧ (6 * xid w c a 0 + 1, 6 * hid w c c2 + 2) = e) ∨
      ∃ s < P w, (6 * yid w a s + 1, 6 * yid w a s + 2) = e := by
  simp only [EF0, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_EB0 {w a : ℕ} {e : ℕ × ℕ} : e ∈ EB0 w a ↔
    (∃ g c3, (g < H w ∧ c3 < w) ∧ (6 * bid w g c3 + 4, 5) = e) ∨
      ∃ s < P w, (6 * yid w a s + 4, 6 * yid w a s + 5) = e := by
  simp only [EB0, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_EF1 {w a : ℕ} {e : ℕ × ℕ} : e ∈ EF1 w a ↔
    (∃ g t, (g < H w ∧ t < L w) ∧ (6 * g + 2, 6 * zid w g t + 3) = e) ∨
      ∃ s < P w, (6 * yid w a s + 2, 6 * yid w a s + 3) = e := by
  simp only [EF1, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_EZ {w a : ℕ} {e : ℕ × ℕ} : e ∈ EZ w a ↔
    (∃ g t c3, (g < H w ∧ t < L w ∧ c3 < w) ∧ (6 * zid w g t + 3, 6 * bid w g c3 + 4) = e) ∨
      ∃ s < P w, (6 * yid w a s + 3, 6 * yid w a s + 4) = e := by
  simp only [EZ, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma card_F0 {w a : ℕ} (ha : a < M w) : (F0 w a).card = w * 2 + P w := by
  unfold F0
  rw [Grid.card_union_disj, Finset.card_image_of_injOn, Finset.card_image_of_injective,
    Finset.card_product, Finset.card_range, Finset.card_range, Finset.card_range]
  · intro s s' h
    simp only at h
    unfold yid at h
    omega
  · intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only at hxy
    obtain ⟨h1, -, h3⟩ := xid_inj (c := x.1) (c' := y.1) ha hx.2 ha hy.2 (by omega)
    exact Prod.ext h1 h3
  · intro u hu u' hu' he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hu'
    simp only [Finset.mem_product, Finset.mem_range] at hx
    have := xid_lt_off hx.1 ha hx.2
    have := off_le_yid w a s
    omega

lemma card_F1 {w : ℕ} (hw : 1 ≤ w) (a : ℕ) : (F1 w a).card = H w + P w := by
  unfold F1
  rw [Grid.card_union_disj, Finset.card_image_of_injective, Finset.card_image_of_injective,
    Finset.card_range, Finset.card_range]
  · intro s s' h
    simp only at h
    unfold yid at h
    omega
  · intro g g' h
    simp only at h
    omega
  · intro u hu u' hu' he
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hu'
    rw [Finset.mem_range] at hg
    have := H_le_off hw
    have := off_le_yid w a s
    omega

lemma card_B0 {w : ℕ} (hw : 1 ≤ w) (a : ℕ) : (B0 w a).card = 1 + P w := by
  unfold B0
  rw [Grid.card_union_disj, Finset.card_singleton, Finset.card_image_of_injective,
    Finset.card_range]
  · intro s s' h
    simp only at h
    unfold yid at h
    omega
  · intro u hu u' hu' he
    rw [Finset.mem_singleton] at hu
    subst hu
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hu'
    have := one_le_off hw
    have := off_le_yid w a s
    omega

lemma card_B1 {w : ℕ} (hw : 1 ≤ w) (a : ℕ) : (B1 w a).card = H w * w + P w := by
  unfold B1
  rw [Grid.card_union_disj, Finset.card_image_of_injOn, Finset.card_image_of_injective,
    Finset.card_product, Finset.card_range, Finset.card_range, Finset.card_range]
  · intro s s' h
    simp only at h
    unfold yid at h
    omega
  · intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only at hxy
    obtain ⟨h1, h2⟩ := bid_inj (g := x.1) (g' := y.1) hx.2 hy.2 (by omega)
    exact Prod.ext h1 h2
  · intro u hu u' hu' he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hu'
    simp only [Finset.mem_product, Finset.mem_range] at hx
    have := bid_lt_M hx.1 hx.2
    have := M_le_off hw
    have := off_le_yid w a s
    omega

lemma card_Z (w a : ℕ) : (Z w a).card = H w * L w + P w := by
  unfold Z
  rw [Grid.card_union_disj, Finset.card_image_of_injOn, Finset.card_image_of_injective,
    Finset.card_product, Finset.card_range, Finset.card_range, Finset.card_range]
  · intro s s' h
    simp only at h
    unfold yid at h
    omega
  · intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only at hxy
    obtain ⟨h1, h2⟩ := zid_inj (g := x.1) (g' := y.1) hx.2 hy.2 (by omega)
    exact Prod.ext h1 h2
  · intro u hu u' hu' he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hu'
    simp only [Finset.mem_product, Finset.mem_range] at hx
    have := zid_lt_off hx.1 hx.2
    have := off_le_yid w a s
    omega

lemma card_EF0 {w a : ℕ} (ha : a < M w) : (EF0 w a).card = w * w + P w := by
  unfold EF0
  rw [Grid.card_union_disj, Finset.card_image_of_injOn, Finset.card_image_of_injective,
    Finset.card_product, Finset.card_range, Finset.card_range]
  · intro s s' h
    simp only [Prod.mk.injEq] at h
    unfold yid at h
    omega
  · intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨h1, -, -⟩ := xid_inj (c := x.1) (c' := y.1) ha (by norm_num : 0 < 2) ha
      (by norm_num : 0 < 2) (by omega)
    obtain ⟨-, h2⟩ := hid_inj (c := x.1) (c' := y.1) hx.2 hy.2 (by omega)
    exact Prod.ext h1 h2
  · intro u hu u' hu' he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hu'
    simp only [Finset.mem_product, Finset.mem_range] at hx
    simp only [Prod.mk.injEq] at he
    have := xid_lt_off hx.1 ha (by norm_num : 0 < 2)
    have := off_le_yid w a s
    omega

lemma card_EB0 {w : ℕ} (hw : 1 ≤ w) (a : ℕ) : (EB0 w a).card = H w * w + P w := by
  unfold EB0
  rw [Grid.card_union_disj, Finset.card_image_of_injOn, Finset.card_image_of_injective,
    Finset.card_product, Finset.card_range, Finset.card_range, Finset.card_range]
  · intro s s' h
    simp only [Prod.mk.injEq] at h
    unfold yid at h
    omega
  · intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := bid_inj (g := x.1) (g' := y.1) hx.2 hy.2 (by omega)
    exact Prod.ext h1 h2
  · intro u hu u' hu' he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hu'
    simp only [Finset.mem_product, Finset.mem_range] at hx
    simp only [Prod.mk.injEq] at he
    have := bid_lt_M hx.1 hx.2
    have := M_le_off hw
    have := off_le_yid w a s
    omega

lemma card_EF1 {w : ℕ} (hw : 1 ≤ w) (a : ℕ) : (EF1 w a).card = H w * L w + P w := by
  unfold EF1
  rw [Grid.card_union_disj, Finset.card_image_of_injOn, Finset.card_image_of_injective,
    Finset.card_product, Finset.card_range, Finset.card_range, Finset.card_range]
  · intro s s' h
    simp only [Prod.mk.injEq] at h
    unfold yid at h
    omega
  · intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨-, h2⟩ := zid_inj (g := x.1) (g' := y.1) hx.2 hy.2 (by omega)
    exact Prod.ext (by omega) h2
  · intro u hu u' hu' he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hu'
    simp only [Finset.mem_product, Finset.mem_range] at hx
    simp only [Prod.mk.injEq] at he
    have := H_le_off hw
    have := off_le_yid w a s
    omega

lemma card_EZ (w a : ℕ) : (EZ w a).card = H w * (L w * w) + P w := by
  unfold EZ
  rw [Grid.card_union_disj, Finset.card_image_of_injOn, Finset.card_image_of_injective,
    Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range,
    Finset.card_range, Finset.card_range]
  · intro s s' h
    simp only [Prod.mk.injEq] at h
    unfold yid at h
    omega
  · intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := zid_inj (g := x.1) (g' := y.1) hx.2.1 hy.2.1 (by omega)
    obtain ⟨-, h3⟩ := bid_inj (g := x.1) (g' := y.1) hx.2.2 hy.2.2 (by omega)
    exact Prod.ext h1 (Prod.ext h2 h3)
  · intro u hu u' hu' he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hu'
    simp only [Finset.mem_product, Finset.mem_range] at hx
    simp only [Prod.mk.injEq] at he
    have := zid_lt_off hx.1 hx.2.1
    have := off_le_yid w a s
    omega

section Alpha

variable {w : ℕ} (hw : 1 ≤ w) {pos : ℕ → ℕ} (ho : IsOrder w hw pos) {a : ℕ} (ha : a < M w)
include hw ho ha

lemma eq_fatFwd : (graph w hw).fatFwd pos (6 * a) = F0 w a := by
  ext y
  rw [(graph w hw).mem_fatFwd, mem_F0]
  constructor
  · rintro ⟨hl, -⟩
    rcases succ_alpha ((graph w hw).live_subset pos _ hl) with ⟨c, k, hc, hk, rfl⟩ |
        ⟨s, hs, rfl⟩
    · exact Or.inl ⟨c, k, ⟨hc, hk⟩, rfl⟩
    · exact Or.inr ⟨s, hs, rfl⟩
  · rintro (⟨c, k, ⟨hc, hk⟩, rfl⟩ | ⟨s, hs, rfl⟩)
    · have hm := mE0c hc ha hk
      exact ⟨liveA hw ho ha hm (fun _ => rfl) (by omega), (fat_alpha hw hm (by omega)).2⟩
    · have hm := mE0p (w := w) ha hs
      exact ⟨liveA hw ho ha hm (fun _ => rfl) (by omega), (fat_alpha hw hm (by omega)).2⟩

omit ho ha in
lemma eq_thinFwd : (graph w hw).thinFwd pos (6 * a) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro y hy
  obtain ⟨hl, hnf⟩ := (graph w hw).mem_thinFwd.mp hy
  exact hnf (fat_alpha hw ((graph w hw).live_subset pos _ hl) (by omega)).2

lemma eq_allBwd : (graph w hw).allBwd pos (6 * a) = B0 w a := by
  ext x
  rw [(graph w hw).mem_allBwd, mem_B0]
  constructor
  · intro hl
    rcases pred_alpha ((graph w hw).live_subset pos _ hl) with rfl | ⟨s, hs, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨s, hs, rfl⟩
  · rintro (rfl | ⟨s, hs, rfl⟩)
    · exact liveA hw ho ha (mE5c ha) (by omega) (fun _ => rfl)
    · exact liveA hw ho ha (mE5p ha hs) (by omega) (fun _ => rfl)

lemma eq_F1 : ChainGraph.fwd1 ((graph w hw).live pos (6 * a)) (F0 w a) = F1 w a := by
  ext y
  rw [ChainGraph.mem_fwd1, mem_F1]
  constructor
  · rintro ⟨x, hx, hl⟩
    have hE := (graph w hw).live_subset pos _ hl
    rcases mem_F0.mp hx with ⟨c, k, ⟨hc, hk⟩, rfl⟩ | ⟨s, hs, rfl⟩
    · obtain ⟨-, c2, hc2, rfl⟩ := succ_x1 hc ha hk hE
      exact Or.inl ⟨hid w c c2, hid_lt_H hc hc2, rfl⟩
    · have := succ_y hw (i := 1) le_rfl (by norm_num) hE
      exact Or.inr ⟨s, hs, this.symm⟩
  · rintro (⟨g, hg, rfl⟩ | ⟨s, hs, rfl⟩)
    · obtain ⟨c, c2, hc, hc2, rfl⟩ := hub_split hg
      exact ⟨6 * xid w c a 0 + 1, mem_F0.mpr (Or.inl ⟨c, 0, ⟨hc, by norm_num⟩, rfl⟩),
        liveA hw ho ha (mE1c hc ha hc2) (by omega) (by omega)⟩
    · exact ⟨6 * yid w a s + 1, mem_F0.mpr (Or.inr ⟨s, hs, rfl⟩),
        liveA hw ho ha (mEd (i := 1) ha hs le_rfl (by norm_num)) (by omega) (by omega)⟩

lemma eq_B1 : ChainGraph.bwd1 ((graph w hw).live pos (6 * a)) (B0 w a) = B1 w a := by
  ext x
  rw [ChainGraph.mem_bwd1, mem_B1]
  constructor
  · rintro ⟨y, hy, hl⟩
    have hE := (graph w hw).live_subset pos _ hl
    rcases mem_B0.mp hy with rfl | ⟨s, hs, rfl⟩
    · obtain ⟨g, c3, hg, hc3, rfl⟩ := pred_x5 hw hE
      exact Or.inl ⟨g, c3, ⟨hg, hc3⟩, rfl⟩
    · have := pred_y hw (i := 4) (by norm_num) le_rfl hE
      exact Or.inr ⟨s, hs, this.symm⟩
  · rintro (⟨g, c3, ⟨hg, hc3⟩, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact ⟨5, mem_B0.mpr (Or.inl rfl), liveA hw ho ha (mE4c hg hc3) (by omega) (by omega)⟩
    · exact ⟨6 * yid w a s + 5, mem_B0.mpr (Or.inr ⟨s, hs, rfl⟩),
        liveA hw ho ha (mEd (i := 4) ha hs (by norm_num) le_rfl) (by omega) (by omega)⟩

lemma eq_Zf : ChainGraph.fwd1 ((graph w hw).live pos (6 * a)) (F1 w a) = Z w a := by
  ext y
  rw [ChainGraph.mem_fwd1, mem_Z]
  constructor
  · rintro ⟨x, hx, hl⟩
    have hE := (graph w hw).live_subset pos _ hl
    rcases mem_F1.mp hx with ⟨g, hg, rfl⟩ | ⟨s, hs, rfl⟩
    · obtain ⟨t, ht, rfl⟩ := succ_hub hw hg hE
      exact Or.inl ⟨g, t, ⟨hg, ht⟩, rfl⟩
    · have := succ_y hw (i := 2) (by norm_num) (by norm_num) hE
      exact Or.inr ⟨s, hs, this.symm⟩
  · rintro (⟨g, t, ⟨hg, ht⟩, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact ⟨6 * g + 2, mem_F1.mpr (Or.inl ⟨g, hg, rfl⟩),
        liveA hw ho ha (mE2c hg ht) (by omega) (by omega)⟩
    · exact ⟨6 * yid w a s + 2, mem_F1.mpr (Or.inr ⟨s, hs, rfl⟩),
        liveA hw ho ha (mEd (i := 2) ha hs (by norm_num) (by norm_num)) (by omega) (by omega)⟩

lemma eq_Zb : ChainGraph.bwd1 ((graph w hw).live pos (6 * a)) (B1 w a) = Z w a := by
  ext x
  rw [ChainGraph.mem_bwd1, mem_Z]
  constructor
  · rintro ⟨y, hy, hl⟩
    have hE := (graph w hw).live_subset pos _ hl
    rcases mem_B1.mp hy with ⟨g, c3, ⟨hg, hc3⟩, rfl⟩ | ⟨s, hs, rfl⟩
    · obtain ⟨t, ht, rfl⟩ := pred_bid hw hg hc3 hE
      exact Or.inl ⟨g, t, ⟨hg, ht⟩, rfl⟩
    · have := pred_y hw (i := 3) (by norm_num) (by norm_num) hE
      exact Or.inr ⟨s, hs, this.symm⟩
  · rintro (⟨g, t, ⟨hg, ht⟩, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact ⟨6 * bid w g 0 + 4, mem_B1.mpr (Or.inl ⟨g, 0, ⟨hg, hw⟩, rfl⟩),
        liveA hw ho ha (mE3c hg ht hw) (by omega) (by omega)⟩
    · exact ⟨6 * yid w a s + 4, mem_B1.mpr (Or.inr ⟨s, hs, rfl⟩),
        liveA hw ho ha (mEd (i := 3) ha hs (by norm_num) (by norm_num)) (by omega) (by omega)⟩

lemma eq_EF0 : ((graph w hw).live pos (6 * a)).filter (fun e => e.1 ∈ F0 w a) = EF0 w a := by
  ext ⟨x, y⟩
  rw [Finset.mem_filter, mem_EF0]
  constructor
  · rintro ⟨hl, hx⟩
    have hE := (graph w hw).live_subset pos _ hl
    simp only at hx
    rcases mem_F0.mp hx with ⟨c, k, ⟨hc, hk⟩, rfl⟩ | ⟨s, hs, rfl⟩
    · obtain ⟨rfl, c2, hc2, rfl⟩ := succ_x1 hc ha hk hE
      exact Or.inl ⟨c, c2, ⟨hc, hc2⟩, rfl⟩
    · have := succ_y hw (i := 1) le_rfl (by norm_num) hE
      subst this
      exact Or.inr ⟨s, hs, rfl⟩
  · rintro (⟨c, c2, ⟨hc, hc2⟩, h⟩ | ⟨s, hs, h⟩) <;> simp only [Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h
    · exact ⟨liveA hw ho ha (mE1c hc ha hc2) (by omega) (by omega),
        mem_F0.mpr (Or.inl ⟨c, 0, ⟨hc, by norm_num⟩, rfl⟩)⟩
    · exact ⟨liveA hw ho ha (mEd (i := 1) ha hs le_rfl (by norm_num)) (by omega) (by omega),
        mem_F0.mpr (Or.inr ⟨s, hs, rfl⟩)⟩

lemma eq_EB0 : ((graph w hw).live pos (6 * a)).filter (fun e => e.2 ∈ B0 w a) = EB0 w a := by
  ext ⟨x, y⟩
  rw [Finset.mem_filter, mem_EB0]
  constructor
  · rintro ⟨hl, hy⟩
    have hE := (graph w hw).live_subset pos _ hl
    simp only at hy
    rcases mem_B0.mp hy with rfl | ⟨s, hs, rfl⟩
    · obtain ⟨g, c3, hg, hc3, rfl⟩ := pred_x5 hw hE
      exact Or.inl ⟨g, c3, ⟨hg, hc3⟩, rfl⟩
    · have := pred_y hw (i := 4) (by norm_num) le_rfl hE
      subst this
      exact Or.inr ⟨s, hs, rfl⟩
  · rintro (⟨g, c3, ⟨hg, hc3⟩, h⟩ | ⟨s, hs, h⟩) <;> simp only [Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h
    · exact ⟨liveA hw ho ha (mE4c hg hc3) (by omega) (by omega), mem_B0.mpr (Or.inl rfl)⟩
    · exact ⟨liveA hw ho ha (mEd (i := 4) ha hs (by norm_num) le_rfl) (by omega) (by omega),
        mem_B0.mpr (Or.inr ⟨s, hs, rfl⟩)⟩

lemma eq_EF1 : ((graph w hw).live pos (6 * a)).filter
    (fun e => e.1 ∈ F1 w a ∧ e.2 ∈ Z w a) = EF1 w a := by
  ext ⟨x, y⟩
  rw [Finset.mem_filter, mem_EF1]
  constructor
  · rintro ⟨hl, hx, -⟩
    have hE := (graph w hw).live_subset pos _ hl
    simp only at hx
    rcases mem_F1.mp hx with ⟨g, hg, rfl⟩ | ⟨s, hs, rfl⟩
    · obtain ⟨t, ht, rfl⟩ := succ_hub hw hg hE
      exact Or.inl ⟨g, t, ⟨hg, ht⟩, rfl⟩
    · have := succ_y hw (i := 2) (by norm_num) (by norm_num) hE
      subst this
      exact Or.inr ⟨s, hs, rfl⟩
  · rintro (⟨g, t, ⟨hg, ht⟩, h⟩ | ⟨s, hs, h⟩) <;> simp only [Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h
    · exact ⟨liveA hw ho ha (mE2c hg ht) (by omega) (by omega),
        mem_F1.mpr (Or.inl ⟨g, hg, rfl⟩), mem_Z.mpr (Or.inl ⟨g, t, ⟨hg, ht⟩, rfl⟩)⟩
    · exact ⟨liveA hw ho ha (mEd (i := 2) ha hs (by norm_num) (by norm_num)) (by omega)
        (by omega), mem_F1.mpr (Or.inr ⟨s, hs, rfl⟩), mem_Z.mpr (Or.inr ⟨s, hs, rfl⟩)⟩

lemma eq_EZ : ((graph w hw).live pos (6 * a)).filter
    (fun e => e.1 ∈ Z w a ∧ e.2 ∈ B1 w a) = EZ w a := by
  ext ⟨x, y⟩
  rw [Finset.mem_filter, mem_EZ]
  constructor
  · rintro ⟨hl, hx, -⟩
    have hE := (graph w hw).live_subset pos _ hl
    simp only at hx
    rcases mem_Z.mp hx with ⟨g, t, ⟨hg, ht⟩, rfl⟩ | ⟨s, hs, rfl⟩
    · obtain ⟨c3, hc3, rfl⟩ := succ_zid hg ht hE
      exact Or.inl ⟨g, t, c3, ⟨hg, ht, hc3⟩, rfl⟩
    · have := succ_y hw (i := 3) (by norm_num) (by norm_num) hE
      subst this
      exact Or.inr ⟨s, hs, rfl⟩
  · rintro (⟨g, t, c3, ⟨hg, ht, hc3⟩, h⟩ | ⟨s, hs, h⟩) <;> simp only [Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h
    · exact ⟨liveA hw ho ha (mE3c hg ht hc3) (by omega) (by omega),
        mem_Z.mpr (Or.inl ⟨g, t, ⟨hg, ht⟩, rfl⟩), mem_B1.mpr (Or.inl ⟨g, c3, ⟨hg, hc3⟩, rfl⟩)⟩
    · exact ⟨liveA hw ho ha (mEd (i := 3) ha hs (by norm_num) (by norm_num)) (by omega)
        (by omega), mem_Z.mpr (Or.inr ⟨s, hs, rfl⟩), mem_B1.mpr (Or.inr ⟨s, hs, rfl⟩)⟩

end Alpha

/-- The checker's charge for one alpha's product. -/
def alphaSize (w : ℕ) : ℕ :=
  2 * (w * 2 + P w) + (H w + P w) + (w * w + P w) + 2 * (1 + P w) + (H w * w + P w) +
    (H w * w + P w) + 6 * (H w * L w + P w) + (H w * L w + P w) + (H w * (L w * w) + P w) + 1

lemma alphaSize_eq (w : ℕ) :
    alphaSize w = w ^ 2 * L w * (w + 7) + 16 * P w + 2 * w ^ 3 + 2 * w ^ 2 + 4 * w + 3 := by
  unfold alphaSize H
  ring

/-- Every alpha takes all its hexagons in its fat-forward product, charged
`alphaSize w`. -/
theorem piece_alpha {w : ℕ} (hw : 1 ≤ w) {pos : ℕ → ℕ} (ho : IsOrder w hw pos) {a : ℕ}
    (ha : a < M w) : (graph w hw).pieceSize pos (6 * a) = alphaSize w := by
  have hmeet : ChainGraph.meetZ ((graph w hw).live pos (6 * a)) (F0 w a) (B0 w a) = Z w a := by
    unfold ChainGraph.meetZ
    rw [eq_F1 hw ho ha, eq_B1 hw ho ha, eq_Zf hw ho ha, eq_Zb hw ho ha, Finset.inter_self]
  have hne : Z w a ≠ ∅ := by
    have hP := (P_bounds w).2.2
    intro h
    have hm : 6 * yid w a 0 + 3 ∈ Z w a := mem_Z.mpr (Or.inr ⟨0, by omega, rfl⟩)
    rw [h] at hm
    exact Finset.notMem_empty _ hm
  have hthin : ChainGraph.productSize ((graph w hw).live pos (6 * a))
      ((graph w hw).thinFwd pos (6 * a)) ((graph w hw).fatBwd pos (6 * a)) = 0 := by
    rw [eq_thinFwd hw]
    apply ChainGraph.productSize_of_empty
    unfold ChainGraph.meetZ ChainGraph.fwd1
    simp
  unfold ChainGraph.pieceSize
  rw [hthin, add_zero, eq_fatFwd hw ho ha, eq_allBwd hw ho ha,
    ChainGraph.productSize_of_ne (by rw [hmeet]; exact hne), hmeet, eq_F1 hw ho ha,
    eq_B1 hw ho ha, eq_EF0 hw ho ha, eq_EB0 hw ho ha, eq_EF1 hw ho ha, eq_EZ hw ho ha,
    card_F0 ha, card_F1 hw, card_B0 hw, card_B1 hw, card_Z, card_EF0 ha, card_EB0 hw,
    card_EF1 hw, card_EZ]
  rfl

/-- After the alphas no value charges anything. -/
lemma piece_non_alpha {w : ℕ} (hw : 1 ≤ w) {pos : ℕ → ℕ} (ho : IsOrder w hw pos) {v : ℕ}
    (hv : ¬ IsAlpha w v) : (graph w hw).pieceSize pos v = 0 := by
  apply (graph w hw).pieceSize_eq_zero
  intro y1 y2 z x4 x5 h1 h2 h3 h4 h5 h6
  obtain ⟨e, he, he0⟩ := SixDomains.closed_walk_dom_zero ((graph w hw).live_subset pos v)
    h1 h2 h3 h4 h5 h6
  obtain ⟨ha6, hfat⟩ := fat_alpha hw ((graph w hw).live_subset pos v he) he0
  exact (graph w hw).not_fat_of_live he (alpha_before hw ho ⟨he0, ha6⟩ hv) (Or.inl ⟨rfl, hfat⟩)

/-- The remainder holds no hexagon, so it charges nothing in any order. -/
lemma rest_zero {w : ℕ} (hw : 1 ≤ w) (pos' : ℕ → ℕ) : (graph w hw).restSize pos' = 0 := by
  apply (graph w hw).restSize_eq_zero
  intro v y1 y2 z x4 x5 h1 h2 h3 h4 h5 h6
  have sub : (graph w hw).thinRest ⊆ E (rel w) := fun e he => ((graph w hw).mem_thinRest.mp he).1
  obtain ⟨e, he, he0⟩ := SixDomains.closed_walk_dom_zero sub h1 h2 h3 h4 h5 h6
  exact ((graph w hw).mem_thinRest.mp he).2.1 (fat_alpha hw (sub he) he0).2

/-- The checker's size: `M` alphas, each charged `alphaSize w`. -/
theorem checker_eq {w : ℕ} (hw : 1 ≤ w) {pos : ℕ → ℕ} (ho : IsOrder w hw pos) (pos' : ℕ → ℕ) :
    (graph w hw).checkerSize pos pos' = M w * alphaSize w := by
  unfold ChainGraph.checkerSize
  rw [rest_zero hw pos', add_zero]
  have hsub : (range (M w)).image (fun a => 6 * a) ⊆ (graph w hw).support := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    unfold ChainGraph.support
    exact Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨_, mE0c (k := 0) hw (Finset.mem_range.mp ha) (by norm_num), rfl⟩)
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun a _ b _ h => by omega)]
    rw [Finset.sum_congr rfl (fun a ha => piece_alpha hw ho (Finset.mem_range.mp ha))]
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  · intro v _ hv'
    have hna : ¬ IsAlpha w v := by
      rintro ⟨h1, h2⟩
      exact hv' (Finset.mem_image.mpr ⟨v / 6, Finset.mem_range.mpr h2, by omega⟩)
    exact piece_non_alpha hw ho hna

/-- Proposition J: in every fat-thin order, and any order of the remainder,
the fat-thin size of the tight family is exactly
`w^3 (w^2 L (w + 7) + 16 P + 2 w^3 + 2 w^2 + 4 w + 3)`, against
`N = 6 w^3 P + 2 w^6 + 3 w^5 + 2 w^4 + 2 w^3`. -/
theorem propositionJ {w : ℕ} (hw : 1 ≤ w) {pos : ℕ → ℕ} (ho : IsOrder w hw pos)
    (pos' : ℕ → ℕ) :
    (graph w hw).checkerSize pos pos' =
        w ^ 3 * (w ^ 2 * L w * (w + 7) + 16 * P w + 2 * w ^ 3 + 2 * w ^ 2 + 4 * w + 3) ∧
      (graph w hw).E.card = 6 * w ^ 3 * P w + 2 * w ^ 6 + 3 * w ^ 5 + 2 * w ^ 4 + 2 * w ^ 3 := by
  refine ⟨?_, ?_⟩
  · rw [checker_eq hw ho pos', alphaSize_eq]
    unfold M
    ring
  · rw [card_N hw]
    unfold M
    ring

/-- The size is at least `(2/11) w^3 N`. -/
theorem size_ge {w : ℕ} (hw : 1 ≤ w) {pos : ℕ → ℕ} (ho : IsOrder w hw pos) (pos' : ℕ → ℕ) :
    2 * w ^ 3 * (graph w hw).E.card ≤ 11 * (graph w hw).checkerSize pos pos' := by
  obtain ⟨h1, h2⟩ := propositionJ hw ho pos'
  rw [h1, h2]
  have hP := (P_bounds w).2.1
  have hL : L w = 2 * w ^ 3 := by
    unfold L M
    ring
  have hM : M w = w ^ 3 := by
    unfold M
    ring
  rw [hL]
  rw [hM] at hP
  have key : 2 * (6 * w ^ 3 * P w + 2 * w ^ 6 + 3 * w ^ 5 + 2 * w ^ 4 + 2 * w ^ 3) ≤
      11 * (w ^ 2 * (2 * w ^ 3) * (w + 7) + 16 * P w + 2 * w ^ 3 + 2 * w ^ 2 + 4 * w + 3) := by
    have h6 : 6 * w ^ 3 * (2 * P w + 2 * w) ≤ 6 * w ^ 3 * (3 * w ^ 3 + 4) :=
      Nat.mul_le_mul_left _ hP
    have h35 : w ^ 3 ≤ w ^ 5 := Nat.pow_le_pow_right hw (by norm_num)
    nlinarith [h6, h35, Nat.zero_le (w ^ 4), Nat.zero_le (w ^ 2), Nat.zero_le (P w),
      Nat.zero_le w]
  calc 2 * w ^ 3 * (6 * w ^ 3 * P w + 2 * w ^ 6 + 3 * w ^ 5 + 2 * w ^ 4 + 2 * w ^ 3)
      = w ^ 3 * (2 * (6 * w ^ 3 * P w + 2 * w ^ 6 + 3 * w ^ 5 + 2 * w ^ 4 + 2 * w ^ 3)) := by
        ring
    _ ≤ w ^ 3 * (11 * (w ^ 2 * (2 * w ^ 3) * (w + 7) + 16 * P w + 2 * w ^ 3 + 2 * w ^ 2 +
          4 * w + 3)) := Nat.mul_le_mul_left _ key
    _ = 11 * (w ^ 3 * (w ^ 2 * (2 * w ^ 3) * (w + 7) + 16 * P w + 2 * w ^ 3 + 2 * w ^ 2 +
          4 * w + 3)) := by ring

/-- R3 refuted: on the tight family, in any fat-thin order and any order of
the remainder, no constant `C` bounds the fat-thin size by `C W^2 N`,
`W = w + 1` the chains per relation. -/
theorem tight_not_quadratic : ¬ ∃ C : ℕ, ∀ w (hw : 1 ≤ w), ∀ pos pos', IsOrder w hw pos →
    (graph w hw).checkerSize pos pos' ≤ C * (w + 1) ^ 2 * (graph w hw).E.card := by
  rintro ⟨C, hC⟩
  have hw : 1 ≤ 22 * C + 1 := by omega
  obtain ⟨pos, ho⟩ := exists_order (22 * C + 1) hw
  have h1 := hC (22 * C + 1) hw pos pos ho
  have h2 := size_ge hw ho pos
  have hN : 0 < (graph (22 * C + 1) hw).E.card := by
    rw [card_N hw]
    have : 1 ≤ (22 * C + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    omega
  set N := (graph (22 * C + 1) hw).E.card with hNdef
  have h3 : 2 * (22 * C + 1) ^ 3 * N ≤ 11 * C * (22 * C + 1 + 1) ^ 2 * N := by
    calc 2 * (22 * C + 1) ^ 3 * N ≤ 11 * (graph (22 * C + 1) hw).checkerSize pos pos := h2
      _ ≤ 11 * (C * (22 * C + 1 + 1) ^ 2 * N) := Nat.mul_le_mul_left 11 h1
      _ = 11 * C * (22 * C + 1 + 1) ^ 2 * N := by ring
  have h4 : 2 * (22 * C + 1) ^ 3 ≤ 11 * C * (22 * C + 1 + 1) ^ 2 :=
    Nat.le_of_mul_le_mul_right h3 hN
  nlinarith [h4]

end Tight

end BaseMonoidLattice
