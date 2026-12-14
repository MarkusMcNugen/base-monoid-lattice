/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.Tight
public import BaseMonoidLattice.SplitValue

/-!
# R7: the near-end split on the tight family

`docs/MULTI_BASE_LATTICE.md`, R7: the near-end split is not `O(w^2 N)` in
either order. The tight family is built here with any number `p` of private
hexagons per alpha (`tight_instance(w, private=p)` of
`tools/multi_base/multi_base_hexagon_tight.py`), with `w + 1` chains per
relation and threshold `4 (w + 1)`. When every alpha splits before value
`0` of domain 5 and before every forward hub, its product with the
near-end rule takes all its runs forward and value `0` backward, so it
lists all `w^3 L = 2 w^6` backward meeting edges, and the split value is
at least `2 w^9`. With `p = 4 (w + 1)` that happens in increasing
in-degree, against `N = 2 w^6 + 3 w^5 + 26 w^4 + 26 w^3`; with the default
`p`, in decreasing in-degree, against Proposition J's `N`.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

/-- The order of a split decreasing in `f` on the values it orders. -/
def AntiOn {V : Type*} (S : Finset V) (f o : V → ℕ) : Prop :=
  Set.InjOn o S ∧ ∀ x ∈ S, ∀ y ∈ S, o x < o y → f y ≤ f x

end ChainGraph

/-- Over the naturals every set has an order decreasing in a given
function. -/
lemma exists_antiOn (S : Finset ℕ) (f : ℕ → ℕ) : ∃ o : ℕ → ℕ, ChainGraph.AntiOn S f o := by
  set B := S.sup id + 1 with hB
  set K := S.sup f with hK
  have hS : ∀ x ∈ S, x < B := by
    intro x hx
    have : x ≤ S.sup id := Finset.le_sup (f := id) hx
    omega
  have hf : ∀ x ∈ S, f x ≤ K := fun x hx => Finset.le_sup (f := f) hx
  refine ⟨fun x => x + (K - f x) * B, ?_, ?_⟩
  · intro x hx y hy hxy
    have hx' := hS x (Finset.mem_coe.mp hx)
    have hy' := hS y (Finset.mem_coe.mp hy)
    have h := congrArg (· % B) hxy
    simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy'] at h
    exact h
  · intro x hx y hy hxy
    simp only at hxy
    by_contra h
    have hlt : f x < f y := not_le.mp h
    have hy' := hS y hy
    have hfy := hf y hy
    have h1 : (K - f y + 1) * B ≤ (K - f x) * B := Nat.mul_le_mul_right B (by omega)
    rw [Nat.add_mul, one_mul] at h1
    omega

namespace TightP

open SixDomains
open Tight (M H L P off xid hid zid bid craw ch H_ge M_eq M_ge H_le_M P_bounds xid_lt_off
  hid_lt_H bid_lt_M M_le_off H_le_off one_le_off zid_lt_off xid_c xid_inj xid_lt_c hid_mod
  hid_inj hid_lt_c zid_inj zid_lt_g bid_mod bid_inj bid_lt_g craw0_core craw1_core craw2_core
  craw3_core craw4_core craw5_core hub_split)

/-- The `s`-th of the `p` private values of alpha `v`. -/
def yid (w p v s : ℕ) : ℕ := off w + v * p + s

/-- The private tuples of relations 1 to 4. -/
def diag (w p : ℕ) : Finset (ℕ × ℕ) :=
  (range (M w) ×ˢ range p).image (fun x => (yid w p x.1 x.2, yid w p x.1 x.2))

/-- Relation `i` of the tight family with `p` private hexagons per alpha. -/
def rel (w p : ℕ) : ℕ → Finset (ℕ × ℕ)
  | 0 => (range w ×ˢ range (M w) ×ˢ range 2).image (fun x => (x.2.1, xid w x.1 x.2.1 x.2.2)) ∪
      (range (M w) ×ˢ range p).image (fun x => (x.1, yid w p x.1 x.2))
  | 1 => (range w ×ˢ range (M w) ×ˢ range w).image
        (fun x => (xid w x.1 x.2.1 0, hid w x.1 x.2.2)) ∪ diag w p
  | 2 => (range (H w) ×ˢ range (L w)).image (fun x => (x.1, zid w x.1 x.2)) ∪ diag w p
  | 3 => (range (H w) ×ˢ range (L w) ×ˢ range w).image
        (fun x => (zid w x.1 x.2.1, bid w x.1 x.2.2)) ∪ diag w p
  | 4 => (range (H w) ×ˢ range w).image (fun x => (bid w x.1 x.2, 0)) ∪ diag w p
  | 5 => (range (M w)).image (fun v => (0, v)) ∪
      (range (M w) ×ˢ range p).image (fun x => (yid w p x.1 x.2, x.1))
  | _ => ∅

lemma mem_diag {w p : ℕ} {t : ℕ × ℕ} :
    t ∈ diag w p ↔ ∃ v s, (v < M w ∧ s < p) ∧ (yid w p v s, yid w p v s) = t := by
  simp only [diag, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel0 {w p : ℕ} {t : ℕ × ℕ} :
    t ∈ rel w p 0 ↔ (∃ c v k, (c < w ∧ v < M w ∧ k < 2) ∧ (v, xid w c v k) = t) ∨
      ∃ v s, (v < M w ∧ s < p) ∧ (v, yid w p v s) = t := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel1 {w p : ℕ} {t : ℕ × ℕ} :
    t ∈ rel w p 1 ↔ (∃ c v c2, (c < w ∧ v < M w ∧ c2 < w) ∧ (xid w c v 0, hid w c c2) = t) ∨
      t ∈ diag w p := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel2 {w p : ℕ} {t : ℕ × ℕ} :
    t ∈ rel w p 2 ↔ (∃ g s, (g < H w ∧ s < L w) ∧ (g, zid w g s) = t) ∨ t ∈ diag w p := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel3 {w p : ℕ} {t : ℕ × ℕ} :
    t ∈ rel w p 3 ↔ (∃ g s c3, (g < H w ∧ s < L w ∧ c3 < w) ∧ (zid w g s, bid w g c3) = t) ∨
      t ∈ diag w p := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel4 {w p : ℕ} {t : ℕ × ℕ} :
    t ∈ rel w p 4 ↔ (∃ g c3, (g < H w ∧ c3 < w) ∧ (bid w g c3, 0) = t) ∨ t ∈ diag w p := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel5 {w p : ℕ} {t : ℕ × ℕ} :
    t ∈ rel w p 5 ↔ (∃ v < M w, (0, v) = t) ∨
      ∃ v s, (v < M w ∧ s < p) ∧ (yid w p v s, v) = t := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma off_le_yid (w p v s : ℕ) : off w ≤ yid w p v s := by
  unfold yid
  omega

lemma yid_inj {w p v s v' s' : ℕ} (hs : s < p) (hs' : s' < p)
    (h : yid w p v s = yid w p v' s') : v = v' ∧ s = s' := by
  unfold yid at h
  exact radix_inj hs hs' (by omega)

lemma yid_lt_v {w p v s v' s' : ℕ} (hs : s < p) (h : v < v') :
    yid w p v s < yid w p v' s' := by
  have := radix_lt (b' := s') hs h
  unfold yid
  omega

lemma craw0_priv {w p v s : ℕ} : craw w 0 (v, yid w p v s) = w := by
  simp only [craw, off_le_yid, ↓reduceIte]

lemma craw_diag {w p i v s : ℕ} (hi : 1 ≤ i ∧ i ≤ 4) :
    craw w i (yid w p v s, yid w p v s) = w := by
  obtain ⟨h1, h4⟩ := hi
  interval_cases i <;> simp only [craw, off_le_yid, ↓reduceIte]

lemma craw5_priv {w p v s : ℕ} : craw w 5 (yid w p v s, v) = w := by
  simp only [craw, off_le_yid, ↓reduceIte]

lemma rel_zero {p i : ℕ} {t : ℕ × ℕ} (ht : t ∈ rel 0 p i) : False := by
  have hM : M 0 = 0 := rfl
  have hH : H 0 = 0 := rfl
  have hd : ∀ {t : ℕ × ℕ}, t ∈ diag 0 p → False := fun h => by
    obtain ⟨v, s, ⟨hv, -⟩, -⟩ := mem_diag.mp h
    omega
  rcases i with _ | _ | _ | _ | _ | _ | i
  · rcases mem_rel0.mp ht with ⟨c, -, -, ⟨hc, -⟩, -⟩ | ⟨v, s, ⟨hv, -⟩, -⟩ <;> omega
  · rcases mem_rel1.mp ht with ⟨c, -, -, ⟨hc, -⟩, -⟩ | h <;> first | omega | exact hd h
  · rcases mem_rel2.mp ht with ⟨g, -, ⟨hg, -⟩, -⟩ | h <;> first | omega | exact hd h
  · rcases mem_rel3.mp ht with ⟨g, -, -, ⟨hg, -⟩, -⟩ | h <;> first | omega | exact hd h
  · rcases mem_rel4.mp ht with ⟨g, -, ⟨hg, -⟩, -⟩ | h <;> first | omega | exact hd h
  · rcases mem_rel5.mp ht with ⟨v, hv, -⟩ | ⟨v, s, ⟨hv, -⟩, -⟩ <;> omega
  · simp [rel] at ht

/-- Each chain class of each relation is a chain. -/
lemma rel_chain {w p : ℕ} (hw : 1 ≤ w) {i : ℕ} (hi : i < 6) {t t' : ℕ × ℕ}
    (ht : t ∈ rel w p i) (ht' : t' ∈ rel w p i) (h : craw w i t = craw w i t') :
    Comparable t t' := by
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

lemma craw_le {w p : ℕ} (hw : 1 ≤ w) {i : ℕ} (hi : i < 6) {t : ℕ × ℕ} (ht : t ∈ rel w p i) :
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

lemma ch_chain (w p : ℕ) :
    ∀ i < 6, ∀ t ∈ rel w p i, ∀ t' ∈ rel w p i, ch w i t = ch w i t' → Comparable t t' := by
  intro i hi t ht t' ht' h
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · exact (rel_zero ht).elim
  have h' : min (craw w i t) w = min (craw w i t') w := congrArg Fin.val h
  rw [min_eq_left (craw_le hw hi ht), min_eq_left (craw_le hw hi ht')] at h'
  exact rel_chain hw hi ht ht' h'

/-- The tight family with `p` private hexagons per alpha, `w + 1` chains per
relation. -/
abbrev graph (w p : ℕ) : ChainGraph ℕ ℕ (w + 1) := SixDomains.graph (ch w) (ch_chain w p)

lemma card_diag (w p : ℕ) : (diag w p).card = M w * p := by
  unfold diag
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
  intro x hx y hy hxy
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
  simp only [Prod.mk.injEq] at hxy
  obtain ⟨h1, h2⟩ := yid_inj hx.2 hy.2 hxy.1
  exact Prod.ext h1 h2

/-- The sizes of the six relations. -/
lemma card_rel {w : ℕ} (hw : 1 ≤ w) (p : ℕ) :
    (rel w p 0).card = w * (M w * 2) + M w * p ∧
    (rel w p 1).card = w * (M w * w) + M w * p ∧
    (rel w p 2).card = H w * L w + M w * p ∧
    (rel w p 3).card = H w * (L w * w) + M w * p ∧
    (rel w p 4).card = H w * w + M w * p ∧ (rel w p 5).card = M w + M w * p := by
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
      have := off_le_yid w p y.1 y.2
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
      have := off_le_yid w p v s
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
      have := off_le_yid w p v s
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
      have := off_le_yid w p v s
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
      have := off_le_yid w p v s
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
      have := off_le_yid w p y.1 y.2
      omega

/-- `N`: `6 w^3 p + 2 w^6 + 3 w^5 + 2 w^4 + 2 w^3`. -/
theorem card_N {w : ℕ} (hw : 1 ≤ w) (p : ℕ) :
    (graph w p).E.card = 6 * (M w * p) + 2 * w ^ 6 + 3 * w ^ 5 + 2 * w ^ 4 + 2 * w ^ 3 := by
  change (E (rel w p)).card = _
  rw [card_E]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := card_rel hw p
  rw [h0, h1, h2, h3, h4, h5]
  unfold L H M
  ring

lemma indeg_eq' (w p v : ℕ) :
    (graph w p).indeg v = ((rel w p ((v % 6 + 5) % 6)).filter (fun t => t.2 = v / 6)).card :=
  SixDomains.indeg_eq v

/-- An alpha has in-degree `1 + p`. -/
lemma indeg_alpha {w p a : ℕ} (hw : 1 ≤ w) (ha : a < M w) : (graph w p).indeg (6 * a) = 1 + p := by
  rw [indeg_eq']
  have e1 : ((6 * a) % 6 + 5) % 6 = 5 := by omega
  have e2 : (6 * a) / 6 = a := by omega
  rw [e1, e2]
  have hset : (rel w p 5).filter (fun t => t.2 = a) =
      {(0, a)} ∪ (range p).image (fun s => (yid w p a s, a)) := by
    ext t
    rw [Finset.mem_filter, mem_rel5, Finset.mem_union, Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro ⟨⟨v, -, rfl⟩ | ⟨v, s, ⟨-, hs⟩, rfl⟩, h⟩ <;> simp only at h <;> subst h
      · exact Or.inl rfl
      · exact Or.inr ⟨s, Finset.mem_range.mpr hs, rfl⟩
    · rintro (rfl | ⟨s, hs, rfl⟩)
      · exact ⟨Or.inl ⟨a, ha, rfl⟩, rfl⟩
      · exact ⟨Or.inr ⟨a, s, ⟨ha, Finset.mem_range.mp hs⟩, rfl⟩, rfl⟩
  rw [hset, Grid.card_union_disj, Finset.card_singleton, Finset.card_image_of_injective,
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
    have := off_le_yid w p a s
    omega

/-- Value `0` of domain 5 has in-degree `w^3`: every backward hub. -/
lemma indeg_x5 {w p : ℕ} (hw : 1 ≤ w) : (graph w p).indeg 5 = M w := by
  rw [indeg_eq']
  have hset : (rel w p ((5 % 6 + 5) % 6)).filter (fun t => t.2 = 5 / 6) =
      (range (H w) ×ˢ range w).image (fun x => (bid w x.1 x.2, 0)) := by
    ext t
    simp only [Nat.reduceMod, Nat.reduceAdd, Nat.reduceDiv]
    rw [Finset.mem_filter, mem_rel4, Finset.mem_image]
    constructor
    · rintro ⟨⟨g, c3, ⟨hg, hc3⟩, rfl⟩ | hd, h⟩
      · exact ⟨(g, c3), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hg,
          Finset.mem_range.mpr hc3⟩, rfl⟩
      · obtain ⟨v, s, -, rfl⟩ := mem_diag.mp hd
        simp only at h
        have := one_le_off hw
        have := off_le_yid w p v s
        omega
    · rintro ⟨x, hx, rfl⟩
      simp only [Finset.mem_product, Finset.mem_range] at hx
      exact ⟨Or.inl ⟨x.1, x.2, ⟨hx.1, hx.2⟩, rfl⟩, rfl⟩
  rw [hset, Finset.card_image_of_injOn, Finset.card_product, Finset.card_range,
    Finset.card_range, M_eq]
  intro x hx y hy hxy
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
  simp only [Prod.mk.injEq] at hxy
  obtain ⟨h1, h2⟩ := bid_inj hx.2 hy.2 hxy.1
  exact Prod.ext h1 h2

/-- A forward hub has in-degree `w^3`: the first value of every alpha's run
in its chain. -/
lemma indeg_hub {w p g : ℕ} (hw : 1 ≤ w) (hg : g < H w) : (graph w p).indeg (6 * g + 2) = M w := by
  rw [indeg_eq']
  have e1 : ((6 * g + 2) % 6 + 5) % 6 = 1 := by omega
  have e2 : (6 * g + 2) / 6 = g := by omega
  rw [e1, e2]
  obtain ⟨c, c2, hc, hc2, rfl⟩ := hub_split hg
  have hset : (rel w p 1).filter (fun t => t.2 = hid w c c2) =
      (range (M w)).image (fun v => (xid w c v 0, hid w c c2)) := by
    ext t
    rw [Finset.mem_filter, mem_rel1, Finset.mem_image]
    constructor
    · rintro ⟨⟨c', v, c2', ⟨-, hv, hc2'⟩, rfl⟩ | hd, h⟩
      · simp only at h
        obtain ⟨rfl, rfl⟩ := hid_inj hc2' hc2 h
        exact ⟨v, Finset.mem_range.mpr hv, rfl⟩
      · obtain ⟨v, s, -, rfl⟩ := mem_diag.mp hd
        simp only at h
        have := hid_lt_H hc hc2
        have := H_le_off hw
        have := off_le_yid w p v s
        omega
    · rintro ⟨v, hv, rfl⟩
      exact ⟨Or.inl ⟨c, v, c2, ⟨hc, Finset.mem_range.mp hv, hc2⟩, rfl⟩, rfl⟩
  rw [hset, Finset.card_image_of_injOn, Finset.card_range]
  intro v hv v' hv' h
  simp only [Finset.coe_range, Set.mem_Iio] at hv hv'
  simp only [Prod.mk.injEq] at h
  exact (xid_inj hv (by norm_num) hv' (by norm_num) h.1).2.1

/-- The first value of a run has in-degree at most one. -/
lemma indeg_x1 {w p c a : ℕ} (hc : c < w) (ha : a < M w) :
    (graph w p).indeg (6 * xid w c a 0 + 1) ≤ 1 := by
  rw [indeg_eq']
  have e1 : ((6 * xid w c a 0 + 1) % 6 + 5) % 6 = 0 := by omega
  have e2 : (6 * xid w c a 0 + 1) / 6 = xid w c a 0 := by omega
  rw [e1, e2, Finset.card_le_one]
  intro t ht t' ht'
  rw [Finset.mem_filter] at ht ht'
  have hx := xid_lt_off hc ha (by norm_num : 0 < 2)
  rcases mem_rel0.mp ht.1 with ⟨c1, v1, k1, ⟨-, hv1, hk1⟩, rfl⟩ | ⟨v1, s1, -, rfl⟩ <;>
    rcases mem_rel0.mp ht'.1 with ⟨c2, v2, k2, ⟨-, hv2, hk2⟩, rfl⟩ | ⟨v2, s2, -, rfl⟩
  · have h1 := ht.2
    have h2 := ht'.2
    simp only at h1 h2
    obtain ⟨-, e3, -⟩ := xid_inj hv1 hk1 hv2 hk2 (h1.trans h2.symm)
    exact Prod.ext e3 (h1.trans h2.symm)
  · have h2 := ht'.2
    simp only at h2
    have := off_le_yid w p v2 s2
    omega
  · have h1 := ht.2
    simp only at h1
    have := off_le_yid w p v1 s1
    omega
  · have h1 := ht.2
    simp only at h1
    have := off_le_yid w p v1 s1
    omega

/-- A value of a block has in-degree at most one. -/
lemma indeg_z {w p g t : ℕ} (hg : g < H w) (ht : t < L w) :
    (graph w p).indeg (6 * zid w g t + 3) ≤ 1 := by
  rw [indeg_eq']
  have e1 : ((6 * zid w g t + 3) % 6 + 5) % 6 = 2 := by omega
  have e2 : (6 * zid w g t + 3) / 6 = zid w g t := by omega
  rw [e1, e2, Finset.card_le_one]
  intro x hx x' hx'
  rw [Finset.mem_filter] at hx hx'
  have hz := zid_lt_off hg ht
  rcases mem_rel2.mp hx.1 with ⟨g1, s1, ⟨-, hs1⟩, rfl⟩ | hd1 <;>
    rcases mem_rel2.mp hx'.1 with ⟨g2, s2, ⟨-, hs2⟩, rfl⟩ | hd2
  · have h1 := hx.2
    have h2 := hx'.2
    simp only at h1 h2
    obtain ⟨e3, e4⟩ := zid_inj hs1 hs2 (h1.trans h2.symm)
    rw [e3, e4]
  · obtain ⟨v, s, -, rfl⟩ := mem_diag.mp hd2
    have h2 := hx'.2
    simp only at h2
    have := off_le_yid w p v s
    omega
  · obtain ⟨v, s, -, rfl⟩ := mem_diag.mp hd1
    have h1 := hx.2
    simp only at h1
    have := off_le_yid w p v s
    omega
  · obtain ⟨v, s, -, rfl⟩ := mem_diag.mp hd1
    have h1 := hx.2
    simp only at h1
    have := off_le_yid w p v s
    omega

lemma alpha_high {w p a θ : ℕ} (hw : 1 ≤ w) (ha : a < M w) (hθ : θ ≤ 1 + p) :
    6 * a ∈ (graph w p).highIn θ := by
  unfold ChainGraph.highIn
  rw [Finset.mem_filter, indeg_alpha hw ha]
  refine ⟨?_, hθ⟩
  unfold ChainGraph.support
  have hm : (6 * a, 6 * xid w 0 a 0 + 1) ∈ E (rel w p) :=
    mem_E_of (i := 0) (by norm_num) (mem_rel0.mpr (Or.inl ⟨0, a, 0, ⟨hw, ha, by norm_num⟩, rfl⟩))
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hm, rfl⟩)

lemma x5_high {w p θ : ℕ} (hw : 1 ≤ w) (hθ : θ ≤ M w) : 5 ∈ (graph w p).highIn θ := by
  unfold ChainGraph.highIn
  rw [Finset.mem_filter, indeg_x5 hw]
  refine ⟨?_, hθ⟩
  unfold ChainGraph.support
  have hm : ((5 : ℕ), 6 * 0) ∈ E (rel w p) :=
    mem_E_of (i := 5) (a := 0) (b := 0) (by norm_num)
      (mem_rel5.mpr (Or.inl ⟨0, le_trans hw (M_ge w), rfl⟩))
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hm, rfl⟩)

lemma hub_high {w p g θ : ℕ} (hw : 1 ≤ w) (hg : g < H w) (hθ : θ ≤ M w) :
    6 * g + 2 ∈ (graph w p).highIn θ := by
  unfold ChainGraph.highIn
  rw [Finset.mem_filter, indeg_hub hw hg]
  refine ⟨?_, hθ⟩
  unfold ChainGraph.support
  have hm : (6 * g + 2, 6 * zid w g 0 + 3) ∈ E (rel w p) :=
    mem_E_of (i := 2) (by norm_num) (mem_rel2.mpr (Or.inl ⟨g, 0, ⟨hg, by
      unfold L
      have := le_trans hw (M_ge w)
      omega⟩, rfl⟩))
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hm, rfl⟩)

/-- The alphas split before value `0` of domain 5 and every forward hub: in
increasing in-degree when an alpha's in-degree is below theirs, in decreasing
when it is above. -/
lemma alpha_first {w p θ : ℕ} (hw : 1 ≤ w) (hθ1 : θ ≤ 1 + p) (hθM : θ ≤ M w) {o1 : ℕ → ℕ}
    (hord : (ChainGraph.MonoOn ((graph w p).highIn θ) (graph w p).indeg o1 ∧ 1 + p < M w) ∨
      (ChainGraph.AntiOn ((graph w p).highIn θ) (graph w p).indeg o1 ∧ M w < 1 + p))
    {a : ℕ} (ha : a < M w) {x : ℕ} (hx : x = 5 ∨ ∃ g < H w, x = 6 * g + 2) :
    o1 (6 * a) < o1 x := by
  have hxh : x ∈ (graph w p).highIn θ := by
    rcases hx with rfl | ⟨g, hg, rfl⟩
    · exact x5_high hw hθM
    · exact hub_high hw hg hθM
  have hxd : (graph w p).indeg x = M w := by
    rcases hx with rfl | ⟨g, hg, rfl⟩
    · exact indeg_x5 hw
    · exact indeg_hub hw hg
  have hah := alpha_high (p := p) hw ha hθ1
  have had := indeg_alpha (p := p) hw ha
  have hx6 : x % 6 ≠ 0 := by rcases hx with rfl | ⟨g, -, rfl⟩ <;> omega
  rcases lt_trichotomy (o1 (6 * a)) (o1 x) with h | h | h
  · exact h
  · exfalso
    have hinj : ∀ {o : ℕ → ℕ}, Set.InjOn o ((graph w p).highIn θ) → o (6 * a) = o x → 6 * a = x :=
      fun hi he => hi (Finset.mem_coe.mpr hah) (Finset.mem_coe.mpr hxh) he
    rcases hord with ⟨ho, -⟩ | ⟨ho, -⟩ <;> · have := hinj ho.1 h; omega
  · exfalso
    rcases hord with ⟨ho, hlt⟩ | ⟨ho, hgt⟩
    · have := ho.2 x hxh (6 * a) hah h
      omega
    · have := ho.2 x hxh (6 * a) hah h
      omega

/-- A tuple into value `0` of domain 5 is fat there. -/
lemma fatIn_x5 {w p g c3 : ℕ} (hw : 2 ≤ w) (hg : g < H w) (hc3 : c3 < w) :
    (graph w p).FatIn (6 * bid w g c3 + 4, 5) := by
  obtain ⟨c3', hc3', hne⟩ : ∃ c3', c3' < w ∧ c3' ≠ c3 :=
    ⟨if c3 = 0 then 1 else 0, by split_ifs <;> omega, by split_ifs <;> omega⟩
  have hm : (6 * bid w g c3' + 4, (5 : ℕ)) ∈ E (rel w p) :=
    mem_E_of (i := 4) (a := bid w g c3') (b := 0) (by norm_num)
      (mem_rel4.mpr (Or.inl ⟨g, c3', ⟨hg, hc3'⟩, rfl⟩))
  refine ⟨_, hm, rfl, ?_, ?_⟩
  · intro h
    simp only at h
    exact hne (bid_inj (g := g) (g' := g) hc3' hc3 (by omega)).2
  · rw [SixDomains.chainOf_eq, SixDomains.chainOf_eq]
    have e1 : (6 * bid w g c3' + 4) % 6 = 4 := by omega
    have e2 : (6 * bid w g c3' + 4) / 6 = bid w g c3' := by omega
    have e3 : (6 * bid w g c3 + 4) % 6 = 4 := by omega
    have e4 : (6 * bid w g c3 + 4) / 6 = bid w g c3 := by omega
    simp only [e1, e2, e3, e4]
    apply Fin.ext
    simp only [ch, craw4_core (by omega) hg hc3', craw4_core (by omega) hg hc3]

/-- The in-degree split's charge at `u`. -/
noncomputable def prod1 (w p θ : ℕ) (o1 : ℕ → ℕ) (u : ℕ) : ℕ :=
  ChainGraph.productSize ((graph w p).live1 θ true o1 u) ((graph w p).targets1 θ true o1 u)
    ((graph w p).backs1 θ true o1 u)

/-- When an alpha splits before value `0` of domain 5 and every forward hub,
its near-end product lists every backward meeting edge, `w^3 L` of them. -/
lemma product_ge {w p θ : ℕ} (hw : 2 ≤ w) (hθ : 2 ≤ θ) {o1 : ℕ → ℕ} {a : ℕ} (ha : a < M w)
    (hfirst : ∀ x, (x = 5 ∨ ∃ g < H w, x = 6 * g + 2) → o1 (6 * a) < o1 x) :
    H w * L w * w ≤ prod1 w p θ o1 (6 * a) := by
  have hw1 : 1 ≤ w := by omega
  have LV : ∀ {e : ℕ × ℕ}, e ∈ E (rel w p) →
      ¬ (θ ≤ (graph w p).indeg e.1 ∧ o1 e.1 < o1 (6 * a) ∧ (graph w p).InTarget true e) →
      e ∈ (graph w p).live1 θ true o1 (6 * a) := fun he h => (graph w p).mem_live1.mpr ⟨he, h⟩
  have hL : 1 ≤ L w := by
    unfold L
    have := le_trans hw1 (M_ge w)
    omega
  have t01 : ∀ {c}, c < w → (6 * a, 6 * xid w c a 0 + 1) ∈ E (rel w p) := fun hc =>
    mem_E_of (i := 0) (by norm_num) (mem_rel0.mpr (Or.inl ⟨_, a, 0, ⟨hc, ha, by norm_num⟩, rfl⟩))
  have t12 : ∀ {c c2}, c < w → c2 < w →
      (6 * xid w c a 0 + 1, 6 * hid w c c2 + 2) ∈ E (rel w p) := fun hc hc2 =>
    mem_E_of (i := 1) (by norm_num) (mem_rel1.mpr (Or.inl ⟨_, a, _, ⟨hc, ha, hc2⟩, rfl⟩))
  have t23 : ∀ {g t}, g < H w → t < L w → (6 * g + 2, 6 * zid w g t + 3) ∈ E (rel w p) :=
    fun hg ht => mem_E_of (i := 2) (by norm_num) (mem_rel2.mpr (Or.inl ⟨_, _, ⟨hg, ht⟩, rfl⟩))
  have t34 : ∀ {g t c3}, g < H w → t < L w → c3 < w →
      (6 * zid w g t + 3, 6 * bid w g c3 + 4) ∈ E (rel w p) := fun hg ht hc3 =>
    mem_E_of (i := 3) (by norm_num) (mem_rel3.mpr (Or.inl ⟨_, _, _, ⟨hg, ht, hc3⟩, rfl⟩))
  have t45 : ∀ {g c3}, g < H w → c3 < w → (6 * bid w g c3 + 4, (5 : ℕ)) ∈ E (rel w p) :=
    fun hg hc3 => mem_E_of (i := 4) (a := bid w _ _) (b := 0) (by norm_num)
      (mem_rel4.mpr (Or.inl ⟨_, _, ⟨hg, hc3⟩, rfl⟩))
  have t50 : ((5 : ℕ), 6 * a) ∈ E (rel w p) :=
    mem_E_of (i := 5) (a := 0) (b := a) (by norm_num) (mem_rel5.mpr (Or.inl ⟨a, ha, rfl⟩))
  have l01 : ∀ {c}, c < w → (6 * a, 6 * xid w c a 0 + 1) ∈ (graph w p).live1 θ true o1 (6 * a) :=
    fun hc => LV (t01 hc) (fun h => lt_irrefl _ h.2.1)
  have l12 : ∀ {c c2}, c < w → c2 < w →
      (6 * xid w c a 0 + 1, 6 * hid w c c2 + 2) ∈ (graph w p).live1 θ true o1 (6 * a) :=
    fun hc hc2 => LV (t12 hc hc2) (fun h => by
      have := indeg_x1 (p := p) hc ha
      have := h.1
      simp only at this
      omega)
  have l23 : ∀ {g t}, g < H w → t < L w →
      (6 * g + 2, 6 * zid w g t + 3) ∈ (graph w p).live1 θ true o1 (6 * a) :=
    fun {g _} hg ht => LV (t23 hg ht) (fun h => by
      have := hfirst (6 * g + 2) (Or.inr ⟨g, hg, rfl⟩)
      have := h.2.1
      simp only at this
      omega)
  have l34 : ∀ {g t c3}, g < H w → t < L w → c3 < w →
      (6 * zid w g t + 3, 6 * bid w g c3 + 4) ∈ (graph w p).live1 θ true o1 (6 * a) :=
    fun hg ht hc3 => LV (t34 hg ht hc3) (fun h => by
      have := indeg_z (p := p) hg ht
      have := h.1
      simp only at this
      omega)
  have l45 : ∀ {g c3}, g < H w → c3 < w →
      (6 * bid w g c3 + 4, (5 : ℕ)) ∈ (graph w p).live1 θ true o1 (6 * a) :=
    fun hg hc3 => LV (t45 hg hc3) (fun h => h.2.2.1 (fatIn_x5 hw hg hc3))
  have l50 : ((5 : ℕ), 6 * a) ∈ (graph w p).live1 θ true o1 (6 * a) :=
    LV t50 (fun h => by
      have := hfirst 5 (Or.inl rfl)
      have := h.2.1
      simp only at this
      omega)
  have htarget : ∀ {c}, c < w → 6 * xid w c a 0 + 1 ∈ (graph w p).targets1 θ true o1 (6 * a) := by
    intro c hc
    refine (graph w p).mem_targets1.mpr ⟨l01 hc, ?_, fun _ => ?_⟩
    · rintro ⟨e', he', h2, hne, -⟩
      have hr0 := raw_mem (a := e'.1) (b := e'.2) he'
      have hd0 := dom_step (a := e'.1) (b := e'.2) he'
      simp only at h2 hne
      rw [h2] at hr0 hd0
      have hx : e'.1 % 6 = 0 := by omega
      have e3 : (6 * xid w c a 0 + 1) / 6 = xid w c a 0 := by omega
      rw [hx, e3] at hr0
      rcases mem_rel0.mp hr0 with ⟨c', v', k', ⟨-, hv', hk'⟩, h'⟩ | ⟨v', s', -, h'⟩ <;>
        simp only [Prod.mk.injEq] at h'
      · obtain ⟨-, e4, -⟩ := xid_inj hv' hk' ha (by norm_num : 0 < 2) h'.2
        exact hne (by omega)
      · have := xid_lt_off hc ha (by norm_num : 0 < 2)
        have := off_le_yid w p v' s'
        omega
    · have hm : (6 * a, 6 * xid w c a 1 + 1) ∈ E (rel w p) :=
        mem_E_of (i := 0) (by norm_num)
          (mem_rel0.mpr (Or.inl ⟨c, a, 1, ⟨hc, ha, by norm_num⟩, rfl⟩))
      refine ⟨_, hm, rfl, ?_, ?_⟩
      · simp only
        unfold xid
        omega
      · rw [SixDomains.chainOf_eq, SixDomains.chainOf_eq]
        have e1 : (6 * a) % 6 = 0 := by omega
        have e2 : (6 * a) / 6 = a := by omega
        have e3 : (6 * xid w c a 1 + 1) / 6 = xid w c a 1 := by omega
        have e6 : (6 * xid w c a 0 + 1) / 6 = xid w c a 0 := by omega
        simp only [e1, e2, e3, e6]
        apply Fin.ext
        simp only [ch, craw0_core hc ha (by norm_num : 1 < 2),
          craw0_core hc ha (by norm_num : 0 < 2)]
  have hback : 5 ∈ (graph w p).backs1 θ true o1 (6 * a) := (graph w p).mem_backs1.mpr l50
  have hbid : ∀ {g c3}, g < H w → c3 < w → 6 * bid w g c3 + 4 ∈
      ChainGraph.bwd1 ((graph w p).live1 θ true o1 (6 * a))
        ((graph w p).backs1 θ true o1 (6 * a)) :=
    fun hg hc3 => ChainGraph.mem_bwd1.mpr ⟨5, hback, l45 hg hc3⟩
  have hz : ∀ {g t}, g < H w → t < L w → 6 * zid w g t + 3 ∈
      ChainGraph.meetZ ((graph w p).live1 θ true o1 (6 * a))
        ((graph w p).targets1 θ true o1 (6 * a))
        ((graph w p).backs1 θ true o1 (6 * a)) := by
    intro g t hg ht
    obtain ⟨c, c2, hc, hc2, rfl⟩ := hub_split hg
    unfold ChainGraph.meetZ
    rw [Finset.mem_inter, ChainGraph.mem_fwd1, ChainGraph.mem_bwd1]
    exact ⟨⟨6 * hid w c c2 + 2, ChainGraph.mem_fwd1.mpr ⟨_, htarget hc, l12 hc hc2⟩, l23 hg ht⟩,
      ⟨6 * bid w (hid w c c2) 0 + 4, hbid hg hw1, l34 hg ht hw1⟩⟩
  have hne := Finset.ne_empty_of_mem (hz (H_ge w |> lt_of_lt_of_le hw1) hL)
  have hEZ : H w * L w * w ≤ (((graph w p).live1 θ true o1 (6 * a)).filter (fun e =>
      e.1 ∈ ChainGraph.meetZ ((graph w p).live1 θ true o1 (6 * a))
        ((graph w p).targets1 θ true o1 (6 * a)) ((graph w p).backs1 θ true o1 (6 * a)) ∧
      e.2 ∈ ChainGraph.bwd1 ((graph w p).live1 θ true o1 (6 * a))
        ((graph w p).backs1 θ true o1 (6 * a)))).card := by
    have hsub : (range (H w) ×ˢ range (L w) ×ˢ range w).image
        (fun x => (6 * zid w x.1 x.2.1 + 3, 6 * bid w x.1 x.2.2 + 4)) ⊆
        ((graph w p).live1 θ true o1 (6 * a)).filter (fun e =>
          e.1 ∈ ChainGraph.meetZ ((graph w p).live1 θ true o1 (6 * a))
            ((graph w p).targets1 θ true o1 (6 * a)) ((graph w p).backs1 θ true o1 (6 * a)) ∧
          e.2 ∈ ChainGraph.bwd1 ((graph w p).live1 θ true o1 (6 * a))
            ((graph w p).backs1 θ true o1 (6 * a))) := by
      intro e he
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
      simp only [Finset.mem_product, Finset.mem_range] at hx
      exact Finset.mem_filter.mpr ⟨l34 hx.1 hx.2.1 hx.2.2, hz hx.1 hx.2.1, hbid hx.1 hx.2.2⟩
    have hcard : ((range (H w) ×ˢ range (L w) ×ˢ range w).image
        (fun x => (6 * zid w x.1 x.2.1 + 3, 6 * bid w x.1 x.2.2 + 4))).card = H w * L w * w := by
      rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_product, Finset.card_range,
        Finset.card_range, Finset.card_range, Nat.mul_assoc]
      intro x hx y hy hxy
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨h1, h2⟩ := zid_inj (g := x.1) (g' := y.1) hx.2.1 hy.2.1 (by omega)
      obtain ⟨-, h3⟩ := bid_inj (g := x.1) (g' := y.1) hx.2.2 hy.2.2 (by omega)
      exact Prod.ext h1 (Prod.ext h2 h3)
    rw [← hcard]
    exact Finset.card_le_card hsub
  unfold prod1
  rw [ChainGraph.productSize_of_ne hne]
  omega

/-- When every alpha splits before value `0` of domain 5 and every forward
hub, the in-degree split alone is charged at least `2 w^9`. -/
theorem phase1_ge {w p θ : ℕ} (hw : 2 ≤ w) (hθ : 2 ≤ θ) (hθ1 : θ ≤ 1 + p) {o1 : ℕ → ℕ}
    (hfirst : ∀ a < M w, ∀ x, (x = 5 ∨ ∃ g < H w, x = 6 * g + 2) → o1 (6 * a) < o1 x) :
    2 * w ^ 9 ≤ (graph w p).phase1 θ true o1 := by
  have hw1 : 1 ≤ w := by omega
  have hsub : (range (M w)).image (fun a => 6 * a) ⊆ (graph w p).highIn θ := by
    intro u hu
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    exact alpha_high hw1 (Finset.mem_range.mp ha) hθ1
  have himg : ∑ u ∈ (range (M w)).image (fun a => 6 * a), prod1 w p θ o1 u =
      ∑ a ∈ range (M w), prod1 w p θ o1 (6 * a) :=
    Finset.sum_image (fun a _ b _ h => by omega)
  have hsum : ∑ u ∈ (range (M w)).image (fun a => 6 * a), prod1 w p θ o1 u ≤
      ∑ u ∈ (graph w p).highIn θ, prod1 w p θ o1 u :=
    Finset.sum_le_sum_of_subset hsub
  have hlow : ∑ _a ∈ range (M w), H w * L w * w ≤ ∑ a ∈ range (M w), prod1 w p θ o1 (6 * a) :=
    Finset.sum_le_sum (fun a ha => product_ge hw hθ (Finset.mem_range.mp ha)
      (hfirst a (Finset.mem_range.mp ha)))
  have hconst : ∑ _a ∈ range (M w), H w * L w * w = 2 * w ^ 9 := by
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    unfold H L M
    ring
  have hph : (graph w p).phase1 θ true o1 = ∑ u ∈ (graph w p).highIn θ, prod1 w p θ o1 u := rfl
  rw [hph]
  omega

lemma cube_ge {w : ℕ} (hw : 3 ≤ w) : 9 * w ≤ M w := by
  unfold M
  have h : 9 ≤ w * w := by nlinarith
  calc 9 * w ≤ w * w * w := by nlinarith
    _ = w * w * w := rfl

/-- R7 with `4 (w + 1)` private hexagons per alpha: in increasing in-degree the
near-end split value is at least `2 w^9`, against
`N = 2 w^6 + 3 w^5 + 26 w^4 + 26 w^3`. -/
theorem split_rising {w : ℕ} (hw : 3 ≤ w) {o1 : ℕ → ℕ}
    (ho1 : ChainGraph.MonoOn ((graph w (4 * (w + 1))).highIn (4 * (w + 1)))
      (graph w (4 * (w + 1))).indeg o1) (o2 pos pos' : ℕ → ℕ) :
    2 * w ^ 9 ≤ (graph w (4 * (w + 1))).splitValue (4 * (w + 1)) true o1 o2 pos pos' ∧
      (graph w (4 * (w + 1))).E.card = 2 * w ^ 6 + 3 * w ^ 5 + 26 * w ^ 4 + 26 * w ^ 3 := by
  have hM := cube_ge hw
  refine ⟨le_trans (phase1_ge (by omega) (by omega) (by omega) (fun a ha x hx =>
      alpha_first (by omega) (by omega) (by omega) (Or.inl ⟨ho1, by omega⟩) ha hx))
    ((graph w _).phase1_le_splitValue _ true o1 o2 pos pos'), ?_⟩
  rw [card_N (by omega)]
  unfold M
  ring

/-- R7 with the default private hexagons: in decreasing in-degree the
near-end split value is at least `2 w^9`. -/
theorem split_falling {w : ℕ} (hw : 3 ≤ w) {o1 : ℕ → ℕ}
    (ho1 : ChainGraph.AntiOn ((graph w (P w)).highIn (4 * (w + 1))) (graph w (P w)).indeg o1)
    (o2 pos pos' : ℕ → ℕ) :
    2 * w ^ 9 ≤ (graph w (P w)).splitValue (4 * (w + 1)) true o1 o2 pos pos' := by
  have hM := cube_ge hw
  have hP := P_bounds w
  exact le_trans (phase1_ge (by omega) (by omega) (by omega) (fun a ha x hx =>
      alpha_first (by omega) (by omega) (by omega) (Or.inr ⟨ho1, by omega⟩) ha hx))
    ((graph w _).phase1_le_splitValue _ true o1 o2 pos pos')

lemma refute_core {C w N : ℕ} (hw : 1 ≤ w) (hN : N ≤ 57 * w ^ 6)
    (h : 2 * w ^ 9 ≤ C * (w + 1) ^ 2 * N) (hC : 4 * 57 * C < 2 * w) : False := by
  have hW : (w + 1) ^ 2 ≤ 4 * w ^ 2 := by nlinarith
  have h1 : C * (w + 1) ^ 2 * N ≤ C * (4 * w ^ 2) * (57 * w ^ 6) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left C hW) hN
  have h2 : w ^ 8 * (2 * w) ≤ w ^ 8 * (4 * 57 * C) := by
    calc w ^ 8 * (2 * w) = 2 * w ^ 9 := by ring
      _ ≤ C * (4 * w ^ 2) * (57 * w ^ 6) := le_trans h h1
      _ = w ^ 8 * (4 * 57 * C) := by ring
  have h3 := Nat.le_of_mul_le_mul_left h2 (by positivity)
  omega

/-- R7 refuted in increasing in-degree: no constant `C` bounds the near-end
split value by `C W^2 N`, `W = w + 1`. -/
theorem rising_not_quadratic : ¬ ∃ C : ℕ, ∀ w, 3 ≤ w → ∀ o1,
    ChainGraph.MonoOn ((graph w (4 * (w + 1))).highIn (4 * (w + 1)))
      (graph w (4 * (w + 1))).indeg o1 → ∀ o2 pos pos',
    (graph w (4 * (w + 1))).splitValue (4 * (w + 1)) true o1 o2 pos pos' ≤
      C * (w + 1) ^ 2 * (graph w (4 * (w + 1))).E.card := by
  rintro ⟨C, hC⟩
  have hw : 3 ≤ 114 * C + 3 := by omega
  obtain ⟨o1, ho1⟩ := exists_monoOn ((graph (114 * C + 3) (4 * (114 * C + 3 + 1))).highIn
    (4 * (114 * C + 3 + 1))) (graph (114 * C + 3) (4 * (114 * C + 3 + 1))).indeg
  have h1 := hC _ hw o1 ho1 o1 o1 o1
  obtain ⟨h2, h3⟩ := split_rising hw ho1 o1 o1 o1
  rw [h3] at h1
  have w1 : (114 * C + 3) ^ 3 ≤ (114 * C + 3) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  have w2 : (114 * C + 3) ^ 4 ≤ (114 * C + 3) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  have w3 : (114 * C + 3) ^ 5 ≤ (114 * C + 3) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  exact refute_core (by omega) (by omega) (le_trans h2 h1) (by omega)

/-- R7 refuted in decreasing in-degree, with the default private hexagons. -/
theorem falling_not_quadratic : ¬ ∃ C : ℕ, ∀ w, 3 ≤ w → ∀ o1,
    ChainGraph.AntiOn ((graph w (P w)).highIn (4 * (w + 1))) (graph w (P w)).indeg o1 →
    ∀ o2 pos pos',
    (graph w (P w)).splitValue (4 * (w + 1)) true o1 o2 pos pos' ≤
      C * (w + 1) ^ 2 * (graph w (P w)).E.card := by
  rintro ⟨C, hC⟩
  have hw : 3 ≤ 114 * C + 3 := by omega
  obtain ⟨o1, ho1⟩ := exists_antiOn ((graph (114 * C + 3) (P (114 * C + 3))).highIn
    (4 * (114 * C + 3 + 1))) (graph (114 * C + 3) (P (114 * C + 3))).indeg
  have h1 := hC _ hw o1 ho1 o1 o1 o1
  have h2 := split_falling hw ho1 o1 o1 o1
  rw [card_N (by omega)] at h1
  have hP := P_bounds (114 * C + 3)
  have hMw : M (114 * C + 3) = (114 * C + 3) ^ 3 := by
    unfold M
    ring
  have hMP : 6 * (M (114 * C + 3) * P (114 * C + 3)) ≤ 9 * (114 * C + 3) ^ 6 +
      12 * (114 * C + 3) ^ 3 := by
    have : 2 * P (114 * C + 3) ≤ 3 * M (114 * C + 3) + 4 := by omega
    have h6 : M (114 * C + 3) * (2 * P (114 * C + 3)) ≤ M (114 * C + 3) *
        (3 * M (114 * C + 3) + 4) := Nat.mul_le_mul_left _ this
    rw [hMw] at h6 ⊢
    nlinarith [h6]
  have w1 : (114 * C + 3) ^ 3 ≤ (114 * C + 3) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  have w2 : (114 * C + 3) ^ 4 ≤ (114 * C + 3) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  have w3 : (114 * C + 3) ^ 5 ≤ (114 * C + 3) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  exact refute_core (by omega) (by omega) (le_trans h2 h1) (by omega)

end TightP

end BaseMonoidLattice
