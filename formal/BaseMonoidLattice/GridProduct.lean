/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.Grid
public import BaseMonoidLattice.FlatCycles

/-!
# The hub grid's best value is linear: one product per hub

`docs/MULTI_BASE_LATTICE.md`: the hub grid breaks the lemma that the meeting values are `O(w N)`
(`Grid.lean`) against a linear best value, one product per hub. The grid's hexagons as raw value
tuples (`hexagons`, the flat 6-cycles of `FlatCycles.lean` through its six relations) are
exactly, for each hub `(c, c2)`, the hexagons `(v, x1, h, z, h, x5)` with `x1` and `x5` in
alpha `v`'s run in chain `c` and `z` in the hub's block, and each alpha's private hexagons
(`hexagon_cases`, `hubHex_mem`, `privHex_mem`, `hexagons_eq`). Each hub's hexagons are the
product of its `4 M` alpha sides `(v, x1, x5)` with its `D = 2 M` block values (`hubProd`,
`card_hubProd`), products of distinct hubs are disjoint (`disjoint_hubProd`, `card_hubSet`),
and none meets the `M P` private hexagons (`privSet`, `card_privSet`, `disjoint_hub_priv`).
Stored as one product per hub, each side by its three values with four entries for the product
and its shared ends, and the private hexagons listed by their six tuples, the value costs
`18 M^2 + 4 M + 6 M P` (`productCost_eq`) against `N = 4 w M + 8 M^2 + 6 M P`
(`Grid.card_N`), at most `9 N / 4` (`productCost_le`). Every tuple lies on a hexagon
(`tuple_on_hexagon`), so a value holding every hexagon holds every one of the `N` tuples.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace Grid

variable {w : ℕ}

/-- A bound on every raw value of the grid. -/
def bound (w : ℕ) : ℕ := off w + M w * P w

/-- The grid's hexagons as raw value tuples: closed walks through its six relations. -/
def hexagons (w : ℕ) : Finset (Fin 6 → ℕ) :=
  FlatCycles.cycles 6 (by norm_num) (range (bound w)) (rel w)

lemma mem_hexagons {x : Fin 6 → ℕ} :
    x ∈ hexagons w ↔ (∀ i, x i < bound w) ∧ (x 0, x 1) ∈ rel w 0 ∧ (x 1, x 2) ∈ rel w 1 ∧
      (x 2, x 3) ∈ rel w 2 ∧ (x 3, x 4) ∈ rel w 3 ∧ (x 4, x 5) ∈ rel w 4 ∧
      (x 5, x 0) ∈ rel w 5 := by
  unfold hexagons FlatCycles.cycles
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  simp only [Finset.mem_range]
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨hx, h 0, h 1, h 2, h 3, h 4, h 5⟩
  · rintro ⟨hx, h0, h1, h2, h3, h4, h5⟩
    refine ⟨hx, fun i => ?_⟩
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5

lemma M_pos (hw : 1 ≤ w) : 0 < M w := by
  unfold M
  positivity

lemma D_pos (hw : 1 ≤ w) : 0 < D w := by
  unfold D M
  positivity

/-- The hexagon through hub `(c, c2)`, alpha `v`, its run values `k` and `k'` in chain `c`, and
the hub's block value `s`. -/
def hubHex (w c c2 v k k' s : ℕ) : Fin 6 → ℕ :=
  ![v, xid w c v k, hid w c c2, zid w (hid w c c2) s, hid w c c2, xid w c v k']

/-- Alpha `v`'s private hexagon `s`. -/
def privHex (w v s : ℕ) : Fin 6 → ℕ :=
  ![v, yid w v s, yid w v s, yid w v s, yid w v s, yid w v s]

lemma hubHex_mem (hw : 1 ≤ w) {c c2 v k k' s : ℕ} (hc : c < w) (hc2 : c2 < w) (hv : v < M w)
    (hk : k < 2) (hk' : k' < 2) (hs : s < D w) : hubHex w c c2 v k k' s ∈ hexagons w := by
  have hh := hid_lt_M hc hc2
  have hx := xid_lt_off hc hv hk
  have hx' := xid_lt_off hc hv hk'
  have hz := zid_lt_off hh hs
  have hMo := M_le_off hw
  refine mem_hexagons.mpr ⟨fun i => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold bound
    fin_cases i <;> simp [hubHex] <;> omega
  · exact mem_rel0.mpr (Or.inl ⟨c, v, k, ⟨hc, hv, hk⟩, rfl⟩)
  · exact mem_rel1.mpr (Or.inl ⟨c, v, k, c2, ⟨hc, hv, hk, hc2⟩, rfl⟩)
  · exact mem_rel2.mpr (Or.inl ⟨hid w c c2, s, ⟨hh, hs⟩, rfl⟩)
  · exact mem_rel3.mpr (Or.inl ⟨hid w c c2, s, ⟨hh, hs⟩, rfl⟩)
  · exact mem_rel4.mpr (Or.inl ⟨c, c2, v, k', ⟨hc, hc2, hv, hk'⟩, rfl⟩)
  · exact mem_rel5.mpr (Or.inl ⟨c, v, k', ⟨hc, hv, hk'⟩, rfl⟩)

lemma yid_lt_bound {v s : ℕ} (hv : v < M w) (hs : s < P w) : yid w v s < bound w := by
  have : v * P w + s < M w * P w :=
    calc v * P w + s < v * P w + P w := by omega
      _ = (v + 1) * P w := by ring
      _ ≤ M w * P w := Nat.mul_le_mul_right _ hv
  unfold bound yid
  omega

lemma privHex_mem (hw : 1 ≤ w) {v s : ℕ} (hv : v < M w) (hs : s < P w) :
    privHex w v s ∈ hexagons w := by
  have hy := yid_lt_bound hv hs
  have hMo := M_le_off hw
  have hd : (yid w v s, yid w v s) ∈ diag w := mem_diag.mpr ⟨v, s, ⟨hv, hs⟩, rfl⟩
  refine mem_hexagons.mpr ⟨fun i => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold bound at hy ⊢
    fin_cases i <;> simp [privHex] <;> omega
  · exact mem_rel0.mpr (Or.inr ⟨v, s, ⟨hv, hs⟩, rfl⟩)
  · exact mem_rel1.mpr (Or.inr hd)
  · exact mem_rel2.mpr (Or.inr hd)
  · exact mem_rel3.mpr (Or.inr hd)
  · exact mem_rel4.mpr (Or.inr hd)
  · exact mem_rel5.mpr (Or.inr ⟨v, s, ⟨hv, hs⟩, rfl⟩)

/-- Every hexagon of the grid is a hub hexagon or a private one: each step is forced. -/
lemma hexagon_cases (hw : 1 ≤ w) {x : Fin 6 → ℕ} (hx : x ∈ hexagons w) :
    (∃ c < w, ∃ c2 < w, ∃ v < M w, ∃ k < 2, ∃ k' < 2, ∃ s < D w,
      x = hubHex w c c2 v k k' s) ∨ (∃ v < M w, ∃ s < P w, x = privHex w v s) := by
  obtain ⟨-, h0, h1, h2, h3, h4, h5⟩ := mem_hexagons.mp hx
  have hMo := M_le_off hw
  rcases mem_rel0.mp h0 with ⟨c, v, k, ⟨hc, hv, hk⟩, e0⟩ | ⟨v, s, ⟨hv, hs⟩, e0⟩
  · have x0 : v = x 0 := congrArg Prod.fst e0
    have x1 : xid w c v k = x 1 := congrArg Prod.snd e0
    have hxo := xid_lt_off hc hv hk
    rw [← x1] at h1
    rcases mem_rel1.mp h1 with ⟨c', v', k', c2, ⟨hc', hv', hk', hc2⟩, e1⟩ | hd1
    · have e1a : xid w c' v' k' = xid w c v k := congrArg Prod.fst e1
      have x2 : hid w c' c2 = x 2 := congrArg Prod.snd e1
      obtain ⟨hcc, -, -⟩ := xid_inj hv' hk' hv hk e1a
      rw [hcc] at x2
      have hhM := hid_lt_M hc hc2
      rw [← x2] at h2
      rcases mem_rel2.mp h2 with ⟨h, s, ⟨-, hs⟩, e2⟩ | hd2
      · have e2a : h = hid w c c2 := congrArg Prod.fst e2
        have x3 : zid w h s = x 3 := congrArg Prod.snd e2
        rw [e2a] at x3
        have hzo := zid_lt_off hhM hs
        rw [← x3] at h3
        rcases mem_rel3.mp h3 with ⟨h', s', ⟨-, hs'⟩, e3⟩ | hd3
        · have e3a : zid w h' s' = zid w (hid w c c2) s := congrArg Prod.fst e3
          have x4 : h' = x 4 := congrArg Prod.snd e3
          obtain ⟨hh', -⟩ := zid_inj hs' hs e3a
          rw [hh'] at x4
          rw [← x4] at h4
          rcases mem_rel4.mp h4 with ⟨c4, c24, v4, k4, ⟨hc4, hc24, hv4, hk4⟩, e4⟩ | hd4
          · have e4a : hid w c4 c24 = hid w c c2 := congrArg Prod.fst e4
            have x5 : xid w c4 v4 k4 = x 5 := congrArg Prod.snd e4
            obtain ⟨hc4c, -⟩ := hid_inj hc24 hc2 e4a
            rw [hc4c] at x5
            rw [← x5] at h5
            rcases mem_rel5.mp h5 with ⟨c5, v5, k5, ⟨-, hv5, hk5⟩, e5⟩ | ⟨v5, s5, -, e5⟩
            · have e5a : xid w c5 v5 k5 = xid w c v4 k4 := congrArg Prod.fst e5
              have e5b : v5 = x 0 := congrArg Prod.snd e5
              obtain ⟨-, hv54, -⟩ := xid_inj hv5 hk5 hv4 hk4 e5a
              have hv4v : v4 = v := by omega
              rw [hv4v] at x5
              left
              refine ⟨c, hc, c2, hc2, v, hv, k, hk, k4, hk4, s, hs, ?_⟩
              funext i
              fin_cases i
              · exact x0.symm
              · exact x1.symm
              · exact x2.symm
              · exact x3.symm
              · exact x4.symm
              · exact x5.symm
            · have := congrArg Prod.fst e5
              dsimp only at this
              have := off_le_yid w v5 s5
              have := xid_lt_off hc hv4 hk4
              omega
          · obtain ⟨v4, s4, -, e4⟩ := mem_diag.mp hd4
            have := congrArg Prod.fst e4
            dsimp only at this
            have := off_le_yid w v4 s4
            omega
        · obtain ⟨v3, s3, -, e3⟩ := mem_diag.mp hd3
          have := congrArg Prod.fst e3
          dsimp only at this
          have := off_le_yid w v3 s3
          omega
      · obtain ⟨v2, s2, -, e2⟩ := mem_diag.mp hd2
        have := congrArg Prod.fst e2
        dsimp only at this
        have := off_le_yid w v2 s2
        omega
    · obtain ⟨v1, s1, -, e1⟩ := mem_diag.mp hd1
      have := congrArg Prod.fst e1
      dsimp only at this
      have := off_le_yid w v1 s1
      omega
  · have x0 : v = x 0 := congrArg Prod.fst e0
    have x1 : yid w v s = x 1 := congrArg Prod.snd e0
    have hy := off_le_yid w v s
    rw [← x1] at h1
    rcases mem_rel1.mp h1 with ⟨c', v', k', c2, ⟨hc', hv', hk', -⟩, e1⟩ | hd1
    · have := congrArg Prod.fst e1
      dsimp only at this
      have := xid_lt_off hc' hv' hk'
      omega
    · obtain ⟨v1, s1, -, e1⟩ := mem_diag.mp hd1
      have a1 : yid w v1 s1 = yid w v s := congrArg Prod.fst e1
      have x2 : yid w v1 s1 = x 2 := congrArg Prod.snd e1
      rw [a1] at x2
      rw [← x2] at h2
      rcases mem_rel2.mp h2 with ⟨h, s', ⟨hh, -⟩, e2⟩ | hd2
      · have := congrArg Prod.fst e2
        dsimp only at this
        omega
      · obtain ⟨v2, s2, -, e2⟩ := mem_diag.mp hd2
        have a2 : yid w v2 s2 = yid w v s := congrArg Prod.fst e2
        have x3 : yid w v2 s2 = x 3 := congrArg Prod.snd e2
        rw [a2] at x3
        rw [← x3] at h3
        rcases mem_rel3.mp h3 with ⟨h, s', ⟨hh, hs'⟩, e3⟩ | hd3
        · have := congrArg Prod.fst e3
          dsimp only at this
          have := zid_lt_off hh hs'
          omega
        · obtain ⟨v3, s3, -, e3⟩ := mem_diag.mp hd3
          have a3 : yid w v3 s3 = yid w v s := congrArg Prod.fst e3
          have x4 : yid w v3 s3 = x 4 := congrArg Prod.snd e3
          rw [a3] at x4
          rw [← x4] at h4
          rcases mem_rel4.mp h4 with ⟨c4, c24, v4, k4, ⟨hc4, hc24, -, -⟩, e4⟩ | hd4
          · have := congrArg Prod.fst e4
            dsimp only at this
            have := hid_lt_M hc4 hc24
            omega
          · obtain ⟨v4, s4, -, e4⟩ := mem_diag.mp hd4
            have a4 : yid w v4 s4 = yid w v s := congrArg Prod.fst e4
            have x5 : yid w v4 s4 = x 5 := congrArg Prod.snd e4
            rw [a4] at x5
            right
            refine ⟨v, hv, s, hs, ?_⟩
            funext i
            fin_cases i
            · exact x0.symm
            · exact x1.symm
            · exact x2.symm
            · exact x3.symm
            · exact x4.symm
            · exact x5.symm

/-- Hub `(c, c2)`'s hexagons: the product of its `4 M` alpha sides `(v, k, k')` with its `D`
block values. -/
def hubProd (w c c2 : ℕ) : Finset (Fin 6 → ℕ) :=
  ((range (M w) ×ˢ range 2 ×ˢ range 2) ×ˢ range (D w)).image
    (fun p => hubHex w c c2 p.1.1 p.1.2.1 p.1.2.2 p.2)

/-- The hub hexagons: one product per hub. -/
def hubSet (w : ℕ) : Finset (Fin 6 → ℕ) :=
  (range w ×ˢ range w).biUnion (fun q => hubProd w q.1 q.2)

/-- The private hexagons, `P` per alpha. -/
def privSet (w : ℕ) : Finset (Fin 6 → ℕ) :=
  (range (M w) ×ˢ range (P w)).image (fun p => privHex w p.1 p.2)

/-- The hexagons are one product per hub and the private ones. -/
theorem hexagons_eq (hw : 1 ≤ w) : hexagons w = hubSet w ∪ privSet w := by
  ext x
  rw [Finset.mem_union]
  constructor
  · intro hx
    rcases hexagon_cases hw hx with
      ⟨c, hc, c2, hc2, v, hv, k, hk, k', hk', s, hs, rfl⟩ | ⟨v, hv, s, hs, rfl⟩
    · left
      refine Finset.mem_biUnion.mpr ⟨(c, c2), Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hc, Finset.mem_range.mpr hc2⟩, ?_⟩
      exact Finset.mem_image.mpr ⟨((v, k, k'), s), by
        simp only [Finset.mem_product, Finset.mem_range]
        exact ⟨⟨hv, hk, hk'⟩, hs⟩, rfl⟩
    · right
      exact Finset.mem_image.mpr ⟨(v, s), by
        simp only [Finset.mem_product, Finset.mem_range]
        exact ⟨hv, hs⟩, rfl⟩
  · rintro (hx | hx)
    · obtain ⟨⟨c, c2⟩, hq, hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨⟨⟨v, k, k'⟩, s⟩, hp, rfl⟩ := Finset.mem_image.mp hx
      simp only [Finset.mem_product, Finset.mem_range] at hq hp
      exact hubHex_mem hw hq.1 hq.2 hp.1.1 hp.1.2.1 hp.1.2.2 hp.2
    · obtain ⟨⟨v, s⟩, hp, rfl⟩ := Finset.mem_image.mp hx
      simp only [Finset.mem_product, Finset.mem_range] at hp
      exact privHex_mem hw hp.1 hp.2

/-- One hexagon per alpha side and block value: `4 M D` per hub. -/
theorem card_hubProd {c c2 : ℕ} : (hubProd w c c2).card = 4 * M w * D w := by
  unfold hubProd
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_product, Finset.card_product,
    Finset.card_range, Finset.card_range, Finset.card_range]
  · ring
  rintro ⟨⟨v, k, k'⟩, s⟩ hp ⟨⟨v', l, l'⟩, s'⟩ hp' h
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hp hp'
  have h0 : v = v' := congrFun h 0
  have h1 : xid w c v k = xid w c v' l := congrFun h 1
  have h3 : zid w (hid w c c2) s = zid w (hid w c c2) s' := congrFun h 3
  have h5 : xid w c v k' = xid w c v' l' := congrFun h 5
  obtain ⟨-, -, hkl⟩ := xid_inj hp.1.1 hp.1.2.1 hp'.1.1 hp'.1.2.1 h1
  obtain ⟨-, -, hkl'⟩ := xid_inj hp.1.1 hp.1.2.2 hp'.1.1 hp'.1.2.2 h5
  obtain ⟨-, hss⟩ := zid_inj hp.2 hp'.2 h3
  rw [h0, hkl, hkl', hss]

/-- Distinct hubs' products are disjoint: a hexagon names its hub. -/
theorem disjoint_hubProd {c c2 c' c2' : ℕ} (hc2 : c2 < w) (hc2' : c2' < w)
    (hne : (c, c2) ≠ (c', c2')) : Disjoint (hubProd w c c2) (hubProd w c' c2') := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨p', -, h⟩ := Finset.mem_image.mp hx'
  have h2 : hid w c' c2' = hid w c c2 := congrFun h 2
  obtain ⟨e1, e2⟩ := hid_inj hc2' hc2 h2
  exact hne (Prod.ext e1.symm e2.symm)

/-- The hub hexagons number `M` products of `4 M D`. -/
theorem card_hubSet : (hubSet w).card = M w * (4 * M w * D w) := by
  unfold hubSet
  rw [Finset.card_biUnion]
  · rw [Finset.sum_congr rfl (fun q _ => card_hubProd), Finset.sum_const, Finset.card_product,
      Finset.card_range, smul_eq_mul]
    unfold M
    ring
  · intro q hq q' hq' hne
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hq hq'
    exact disjoint_hubProd hq.2 hq'.2 hne

/-- One private hexagon per alpha and `s < P`. -/
theorem card_privSet : (privSet w).card = M w * P w := by
  unfold privSet
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
  rintro ⟨v, s⟩ hp ⟨v', s'⟩ hp' h
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hp hp'
  have h1 : yid w v s = yid w v' s' := congrFun h 1
  obtain ⟨hv, hs⟩ := yid_inj hp.2 hp'.2 h1
  rw [hv, hs]

/-- No private hexagon passes a run value `x1`: the two kinds are disjoint. -/
theorem disjoint_hub_priv : Disjoint (hubSet w) (privSet w) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨⟨c, c2⟩, hq, hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨⟨⟨v, k, k'⟩, s⟩, hp, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨⟨v', s'⟩, -, h⟩ := Finset.mem_image.mp hx'
  simp only [Finset.mem_product, Finset.mem_range] at hq hp
  have h1 : yid w v' s' = xid w c v k := congrFun h 1
  have := off_le_yid w v' s'
  have := xid_lt_off hq.1 hp.1.1 hp.1.2.1
  omega

/-- Every tuple of the grid lies on a hexagon. -/
theorem tuple_on_hexagon (hw : 1 ≤ w) {i : ℕ} (hi : i < 6) {t : ℕ × ℕ} (ht : t ∈ rel w i) :
    ∃ x ∈ hexagons w, (x ⟨i, hi⟩, x ⟨(i + 1) % 6, Nat.mod_lt _ (by norm_num)⟩) = t := by
  have hM := M_pos hw
  have hD := D_pos hw
  interval_cases i
  · rcases mem_rel0.mp ht with ⟨c, v, k, ⟨hc, hv, hk⟩, rfl⟩ | ⟨v, s, ⟨hv, hs⟩, rfl⟩
    · exact ⟨hubHex w c 0 v k 0 0, hubHex_mem hw hc (by omega) hv hk (by omega) hD, rfl⟩
    · exact ⟨privHex w v s, privHex_mem hw hv hs, rfl⟩
  · rcases mem_rel1.mp ht with ⟨c, v, k, c2, ⟨hc, hv, hk, hc2⟩, rfl⟩ | hd
    · exact ⟨hubHex w c c2 v k 0 0, hubHex_mem hw hc hc2 hv hk (by omega) hD, rfl⟩
    · obtain ⟨v, s, ⟨hv, hs⟩, rfl⟩ := mem_diag.mp hd
      exact ⟨privHex w v s, privHex_mem hw hv hs, rfl⟩
  · rcases mem_rel2.mp ht with ⟨h, s, ⟨hh, hs⟩, rfl⟩ | hd
    · obtain ⟨c, c2, hc, hc2, rfl⟩ := hub_split hh
      exact ⟨hubHex w c c2 0 0 0 s, hubHex_mem hw hc hc2 hM (by omega) (by omega) hs, rfl⟩
    · obtain ⟨v, s, ⟨hv, hs⟩, rfl⟩ := mem_diag.mp hd
      exact ⟨privHex w v s, privHex_mem hw hv hs, rfl⟩
  · rcases mem_rel3.mp ht with ⟨h, s, ⟨hh, hs⟩, rfl⟩ | hd
    · obtain ⟨c, c2, hc, hc2, rfl⟩ := hub_split hh
      exact ⟨hubHex w c c2 0 0 0 s, hubHex_mem hw hc hc2 hM (by omega) (by omega) hs, rfl⟩
    · obtain ⟨v, s, ⟨hv, hs⟩, rfl⟩ := mem_diag.mp hd
      exact ⟨privHex w v s, privHex_mem hw hv hs, rfl⟩
  · rcases mem_rel4.mp ht with ⟨c, c2, v, k, ⟨hc, hc2, hv, hk⟩, rfl⟩ | hd
    · exact ⟨hubHex w c c2 v 0 k 0, hubHex_mem hw hc hc2 hv (by omega) hk hD, rfl⟩
    · obtain ⟨v, s, ⟨hv, hs⟩, rfl⟩ := mem_diag.mp hd
      exact ⟨privHex w v s, privHex_mem hw hv hs, rfl⟩
  · rcases mem_rel5.mp ht with ⟨c, v, k, ⟨hc, hv, hk⟩, rfl⟩ | ⟨v, s, ⟨hv, hs⟩, rfl⟩
    · exact ⟨hubHex w c 0 v 0 k 0, hubHex_mem hw hc (by omega) hv (by omega) hk hD, rfl⟩
    · exact ⟨privHex w v s, privHex_mem hw hv hs, rfl⟩

/-- The value with one product per hub: each alpha side `(v, x1, x5)` and each block path
`(h, z, h)` by its three values, four entries more for the product, its root and its shared ends,
and each private hexagon by its six tuples. -/
def productCost (w : ℕ) : ℕ := M w * (3 * (4 * M w) + 3 * D w + 4) + 6 * (M w * P w)

theorem productCost_eq : productCost w = 18 * (M w * M w) + 4 * M w + 6 * (M w * P w) := by
  unfold productCost D
  ring

/-- One product per hub costs at most `9 N / 4`: the grid's best value is linear. -/
theorem productCost_le (hw : 1 ≤ w) : 4 * productCost w ≤ 9 * (graph w hw).E.card := by
  rw [productCost_eq, card_N hw]
  have hwM : M w ≤ w * M w := Nat.le_mul_of_pos_left _ (by omega)
  nlinarith

end Grid

end BaseMonoidLattice
