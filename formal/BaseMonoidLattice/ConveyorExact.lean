/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.ConveyorWalker
public import BaseMonoidLattice.FlatCycles

/-!
# R14's meeting values, hexagons and limit, exactly

`docs/MULTI_BASE_LATTICE.md`, refutation R14, on the conveyor walker family. Whatever is done, a
wedge at a walker meets only hub-bound values (`meetVals_sub`), so with only walkers' wedges done a
walker wedge meets exactly the `T r` hub-bound values (`meetVals_walker_eq`, `card_zhub`), and in
any order non-increasing in local degree the walker wedges meet exactly `k w T r` summed
(`meet_in_order_eq`). The family's hexagons are one per walker wedge and hub-bound value
(`hexagons_eq`, `card_hexagons`), as many as those meeting values (`card_hexagons_eq_meet`). With
`k = r` growing at fixed `w`, the meeting values summed over `w^2 N` tend to `(w + 1) / 4`
(`tendsto_meet`). Once `k > w` all `k w` walker wedges meet every hub-bound value, more than `w^2`
of them, so each walker wedge's `T r` meeting values are all popular (`popular_in_order`):
`(w + 1) r / (2 (r + k + w + 1))` times `w L` for its local degree `L = r + k + w + 1`
(`popular_ratio`), which no constant bounds (`popular_unbounded`).
-/

@[expose] public section

open Finset Filter Topology

namespace BaseMonoidLattice

namespace ConveyorWalker

open SixDomains

/-- The hub-bound meeting values `(p w + j) r + u`, `(p, j) ∈ S`, `u < r`, as graph values. -/
def zhub (w r : ℕ) : Finset ℕ :=
  (S w ×ˢ range r).image (fun x => 6 * ((x.1.1 * w + x.1.2) * r + x.2) + 3)

theorem card_zhub (w r : ℕ) : (zhub w r).card = (S w).card * r := by
  unfold zhub
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range]
  intro x hx y hy hxy
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio,
    Finset.mem_coe, S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx hy
  have h : (x.1.1 * w + x.1.2) * r + x.2 = (y.1.1 * w + y.1.2) * r + y.2 := by
    have h' : 6 * ((x.1.1 * w + x.1.2) * r + x.2) + 3 =
        6 * ((y.1.1 * w + y.1.2) * r + y.2) + 3 := hxy
    omega
  obtain ⟨h1, h2⟩ := radix_inj (a := x.1.1 * w + x.1.2) (a' := y.1.1 * w + y.1.2) hx.2 hy.2 h
  obtain ⟨h3, h4⟩ := radix_inj (a := x.1.1) (a' := y.1.1) hx.1.1.2 hy.1.1.2 h1
  exact Prod.ext (Prod.ext h3 h4) h2

/-- A bound on every raw value of the conveyor family. -/
def bound (w k r : ℕ) : ℕ := k * P w k r + w * w * r + k + w

/-- The conveyor family's hexagons as raw value tuples: closed walks through its six relations. -/
def hexagons (w k r : ℕ) : Finset (Fin 6 → ℕ) :=
  FlatCycles.cycles 6 (by norm_num) (range (bound w k r)) (rel w k r)

lemma mem_hexagons {w k r : ℕ} {x : Fin 6 → ℕ} :
    x ∈ hexagons w k r ↔ (∀ i, x i < bound w k r) ∧ (x 0, x 1) ∈ rel w k r 0 ∧
      (x 1, x 2) ∈ rel w k r 1 ∧ (x 2, x 3) ∈ rel w k r 2 ∧ (x 3, x 4) ∈ rel w k r 3 ∧
      (x 4, x 5) ∈ rel w k r 4 ∧ (x 5, x 0) ∈ rel w k r 5 := by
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

/-- The hexagon through walker `i`, its out-chain `b` and the hub-bound value `(p w + j) r + u`:
`x = ((i, b), ((p, j), u))`. -/
def hex (w r P' : ℕ) (x : (ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) : Fin 6 → ℕ :=
  ![x.1.1, x.1.2, x.2.1.2, (x.2.1.1 * w + x.2.1.2) * r + x.2.2, x.2.1.2, x.1.1 * P']

/-- Every hexagon runs from a walker through one of its out-chains to a hub-bound value and back
through that value's hub: one per walker wedge and hub-bound value. -/
theorem hexagons_eq (w k r : ℕ) : hexagons w k r =
    ((range k ×ˢ range w) ×ˢ (S w ×ˢ range r)).image (hex w r (P w k r)) := by
  ext x
  rw [mem_hexagons, Finset.mem_image]
  constructor
  · rintro ⟨-, h0, h1, h2, h3, h4, h5⟩
    obtain ⟨hx0, hx1⟩ := mem_rel0.mp h0
    obtain ⟨a, c, u, ⟨⟨ha, hc⟩, hu⟩, e2⟩ := mem_rel2.mp h2
    obtain ⟨p, j, u', ⟨⟨⟨hp, hj⟩, hpj⟩, hu'⟩, e3⟩ := mem_rel3.mp h3
    obtain ⟨j', i', ⟨-, hi'⟩, e4⟩ := mem_rel4.mp h4
    obtain ⟨i'', v, ⟨-, hv⟩, e5⟩ := mem_rel5.mp h5
    have x2 : a = x 2 := congrArg Prod.fst e2
    have x3 : (c * w + a) * r + u = x 3 := congrArg Prod.snd e2
    have x3' : (p * w + j) * r + u' = x 3 := congrArg Prod.fst e3
    have x4 : j = x 4 := congrArg Prod.snd e3
    have x5 : i' * P w k r = x 5 := congrArg Prod.snd e4
    have x5' : i'' * P w k r + v = x 5 := congrArg Prod.fst e5
    have x0 : i'' = x 0 := congrArg Prod.snd e5
    obtain ⟨h31, -⟩ := radix_inj (a := c * w + a) (a' := p * w + j) hu hu' (by omega)
    obtain ⟨-, h34⟩ := radix_inj (a := c) (a' := p) ha hj h31
    have hP : 0 < P w k r := by omega
    obtain ⟨h51, -⟩ := radix_inj (a := i'') (a' := i') hv hP (by omega)
    have x2' : j = x 2 := by rw [← h34]; exact x2
    have x5'' : x 0 * P w k r = x 5 := by rw [← x0, h51]; exact x5
    refine ⟨((x 0, x 1), ((p, j), u')), ?_, ?_⟩
    · simp only [S, Finset.mem_product, Finset.mem_filter, Finset.mem_range]
      exact ⟨⟨hx0, hx1⟩, ⟨⟨hp, hj⟩, hpj⟩, hu'⟩
    · funext t
      fin_cases t
      · rfl
      · rfl
      · exact x2'
      · exact x3'
      · exact x4
      · exact x5''
  · rintro ⟨⟨⟨i, b⟩, ⟨⟨p, j⟩, u⟩⟩, hx, rfl⟩
    simp only [S, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨⟨hi, hb⟩, ⟨⟨hp, hj⟩, hpj⟩, hu⟩ := hx
    have hP : 0 < P w k r := by unfold P; omega
    have e1 : p * w + j + 1 ≤ w * w :=
      calc p * w + j + 1 ≤ p * w + w := by omega
        _ = (p + 1) * w := by ring
        _ ≤ w * w := Nat.mul_le_mul_right w hp
    have e2 : (p * w + j) * r + u < w * w * r :=
      calc (p * w + j) * r + u < (p * w + j) * r + r := by omega
        _ = (p * w + j + 1) * r := by ring
        _ ≤ w * w * r := Nat.mul_le_mul_right r e1
    have e3 : i * P w k r < k * P w k r := Nat.mul_lt_mul_of_pos_right hi hP
    refine ⟨fun t => ?_, mem_rel0.mpr ⟨hi, hb⟩, mem_rel1.mpr ⟨hb, hj⟩,
      mem_rel2.mpr ⟨j, p, u, ⟨⟨hj, hp⟩, hu⟩, rfl⟩,
      mem_rel3.mpr ⟨p, j, u, ⟨⟨⟨hp, hj⟩, hpj⟩, hu⟩, rfl⟩, mem_rel4.mpr ⟨j, i, ⟨hj, hi⟩, rfl⟩,
      mem_rel5.mpr ⟨i, 0, ⟨hi, hP⟩, by simp [hex]⟩⟩
    unfold bound
    fin_cases t <;> simp [hex] <;> omega

/-- R14 has exactly `k w T r` hexagons. -/
theorem card_hexagons (w k r : ℕ) : (hexagons w k r).card = k * w * ((S w).card * r) := by
  rw [hexagons_eq, Finset.card_image_of_injOn, Finset.card_product, Finset.card_product,
    Finset.card_product, Finset.card_range, Finset.card_range, Finset.card_range]
  intro a ha a' ha' h
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio, Finset.mem_coe,
    S, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ha ha'
  have h0 : a.1.1 = a'.1.1 := congrFun h 0
  have h1 : a.1.2 = a'.1.2 := congrFun h 1
  have h3 : (a.2.1.1 * w + a.2.1.2) * r + a.2.2 = (a'.2.1.1 * w + a'.2.1.2) * r + a'.2.2 :=
    congrFun h 3
  obtain ⟨h4, h5⟩ := radix_inj (a := a.2.1.1 * w + a.2.1.2) (a' := a'.2.1.1 * w + a'.2.1.2)
    ha.2.2 ha'.2.2 h3
  obtain ⟨h6, h7⟩ := radix_inj (a := a.2.1.1) (a' := a'.2.1.1) ha.2.1.1.2 ha'.2.1.1.2 h4
  exact Prod.ext (Prod.ext h0 h1) (Prod.ext (Prod.ext h6 h7) h5)

/-- `T r` is `(w + 1) r / (2 (r + k + w + 1))` times `w L` for `L = r + k + w + 1`. -/
theorem popular_ratio (w k r : ℕ) :
    (S w).card * r * (2 * (P w k r + 1)) = (w + 1) * r * (w * (P w k r + 1)) := by
  have h := card_S w
  calc (S w).card * r * (2 * (P w k r + 1)) = 2 * (S w).card * (r * (P w k r + 1)) := by ring
    _ = w * (w + 1) * (r * (P w k r + 1)) := by rw [h]
    _ = (w + 1) * r * (w * (P w k r + 1)) := by ring

/-- No constant bounds a walker wedge's popular meeting values by `C W L`: with `k = r`,
`w ≥ 4 C + 1` and `r > 2 C (w + 1)`, its `T r` exceed `C w L` for `L = 2 r + w + 1`. -/
theorem popular_unbounded (C w r : ℕ) (hw : 4 * C + 1 ≤ w) (hr : 2 * C * (w + 1) < r) :
    C * (w * (P w r r + 1)) < (S w).card * r := by
  have h := card_S w
  have hw0 : 0 < w := by omega
  have h0 : (4 * C + 2) * r ≤ (w + 1) * r := Nat.mul_le_mul_right r (by omega)
  have e0 : (4 * C + 2) * r = 4 * (C * r) + 2 * r := by ring
  have e : 2 * C * (2 * r + w + 1) = 4 * (C * r) + 2 * C * (w + 1) := by ring
  have h1 : 2 * C * (2 * r + w + 1) < (w + 1) * r := by omega
  have h2 : w * (2 * C * (2 * r + w + 1)) < w * ((w + 1) * r) :=
    Nat.mul_lt_mul_of_pos_left h1 hw0
  have e1 : 2 * (C * (w * (P w r r + 1))) = w * (2 * C * (2 * r + w + 1)) := by
    unfold P
    ring
  have e2 : 2 * ((S w).card * r) = w * ((w + 1) * r) := by
    rw [← Nat.mul_assoc, h]
    ring
  omega

variable {w k r : ℕ} [NeZero w] [NeZero k] [NeZero r]

/-- Whatever is done, every meeting value of a wedge at a walker is hub-bound. -/
theorem meetVals_sub (D : Finset (ℕ × Fin w × Fin w)) {q : ℕ × Fin w × Fin w}
    (hq : q.1 % 6 = 0) : (graph w k r).meetVals D q ⊆ zhub w r := by
  intro z hz
  obtain ⟨⟨z', c, c'⟩, hp, rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨⟨⟨f, fc⟩, ⟨g, gc⟩⟩, hfg, he⟩ := Finset.mem_image.mp hp
  obtain ⟨hfg', h1, -⟩ := Finset.mem_filter.mp hfg
  obtain ⟨-, hg⟩ := Finset.mem_product.mp hfg'
  have hzf : f = z' := congrArg Prod.fst he
  have hfg1 : f = g := h1
  unfold ChainGraph.wb3 at hg
  obtain ⟨s2, hs2, hE3, -, -⟩ := ChainGraph.mem_bstep.mp hg
  unfold ChainGraph.wb2 at hs2
  obtain ⟨s1, hs1, hE2, -, -⟩ := ChainGraph.mem_bstep.mp hs2
  unfold ChainGraph.wb1 at hs1
  obtain ⟨y, hy, hys⟩ := Finset.mem_image.mp hs1
  obtain ⟨hE1, -⟩ := (graph w k r).mem_inRun.mp hy
  have hsy : s1.1 = y := by rw [← hys]
  have hE3' : (g, s2.1) ∈ (graph w k r).E := hE3
  have hd1 := decode (R := rel w k r) hE1
  have hd2 := decode (R := rel w k r) hE2
  have hd3 := decode (R := rel w k r) hE3'
  have hy5 : y % 6 = 5 := by omega
  have hs4 : s2.1 % 6 = 4 := by omega
  have hg3 : g % 6 = 3 := by omega
  rw [hg3] at hd3
  obtain ⟨a, b, u, ⟨⟨⟨ha, hb⟩, hab⟩, hu⟩, he3⟩ := mem_rel3.mp hd3.1
  have hg' : (a * w + b) * r + u = g / 6 := congrArg Prod.fst he3
  refine Finset.mem_image.mpr ⟨((a, b), u), ?_, ?_⟩
  · simp only [S, Finset.mem_product, Finset.mem_filter, Finset.mem_range]
    exact ⟨⟨⟨ha, hb⟩, hab⟩, hu⟩
  · dsimp only
    omega

/-- With only walkers' wedges done, a walker wedge meets exactly the hub-bound values. -/
theorem meetVals_walker_eq {D : Finset (ℕ × Fin w × Fin w)} (hD : ∀ p ∈ D, p.1 % 6 = 0)
    {i b : ℕ} (hi : i < k) (hb : b < w) :
    (graph w k r).meetVals D (walkerWedge i b) = zhub w r := by
  refine Finset.Subset.antisymm (meetVals_sub D (Nat.mul_mod_right 6 i)) ?_
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
  simp only [S, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hx
  exact walk_meet hD hi hb hx.1.1.1 hx.1.1.2 hx.1.2 hx.2

theorem card_walkers : (walkers w k r).card = k * w := by
  unfold walkers
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
  intro x hx y hy hxy
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
  simp only [walkerWedge, Prod.mk.injEq] at hxy
  obtain ⟨h1, -, h3⟩ := hxy
  exact Prod.ext (by omega) (ClosedWalker.fin_inj hx.2 hy.2 h3)

/-- In an order non-increasing in local degree, every wedge done before a walker wedge is at a
walker. -/
lemma done_at_walkers {H : Finset (ℕ × Fin w × Fin w)} {pos : ℕ × Fin w × Fin w → ℕ}
    (hH : walkers w k r ⊆ H)
    (hmono : ∀ q ∈ H, ∀ q' ∈ H, pos q < pos q' →
      (graph w k r).localDeg q'.1 q'.2.1 q'.2.2 ≤ (graph w k r).localDeg q.1 q.2.1 q.2.2)
    {q : ℕ × Fin w × Fin w} (hq : q ∈ walkers w k r) :
    ∀ p ∈ H.filter (fun p => pos p < pos q), p.1 % 6 = 0 := by
  intro p hp
  obtain ⟨hpH, hpq⟩ := Finset.mem_filter.mp hp
  have h1 := hmono p hpH q (hH hq) hpq
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
  simp only [Finset.mem_product, Finset.mem_range] at hx
  have h1' : (graph w k r).localDeg (6 * x.1) (ClosedWalker.fin w 0) (ClosedWalker.fin w x.2) ≤
      (graph w k r).localDeg p.1 p.2.1 p.2.2 := h1
  rw [localDeg_walker hx.1 hx.2] at h1'
  by_contra hne
  have h3 := localDeg_le (k := k) (r := r) hne p.2.1 p.2.2
  omega

/-- In any order of a set `H` of wedges holding the walker wedges, non-increasing in local degree,
each walker wedge meets exactly the hub-bound values. -/
theorem meetVals_in_order {H : Finset (ℕ × Fin w × Fin w)} {pos : ℕ × Fin w × Fin w → ℕ}
    (hH : walkers w k r ⊆ H)
    (hmono : ∀ q ∈ H, ∀ q' ∈ H, pos q < pos q' →
      (graph w k r).localDeg q'.1 q'.2.1 q'.2.2 ≤ (graph w k r).localDeg q.1 q.2.1 q.2.2)
    {q : ℕ × Fin w × Fin w} (hq : q ∈ walkers w k r) :
    (graph w k r).meetVals (H.filter (fun p => pos p < pos q)) q = zhub w r := by
  have hD := done_at_walkers hH hmono hq
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
  simp only [Finset.mem_product, Finset.mem_range] at hx
  exact meetVals_walker_eq hD hx.1 hx.2

/-- R14 exactly: in any order of a set `H` of wedges holding the walker wedges, non-increasing in
local degree, the walker wedges meet exactly `k w T r = k w^2 (w + 1) r / 2` values summed. -/
theorem meet_in_order_eq (H : Finset (ℕ × Fin w × Fin w)) (pos : ℕ × Fin w × Fin w → ℕ)
    (hH : walkers w k r ⊆ H)
    (hmono : ∀ q ∈ H, ∀ q' ∈ H, pos q < pos q' →
      (graph w k r).localDeg q'.1 q'.2.1 q'.2.2 ≤ (graph w k r).localDeg q.1 q.2.1 q.2.2) :
    ∑ q ∈ walkers w k r, ((graph w k r).meetVals (H.filter (fun p => pos p < pos q)) q).card =
      k * w * ((S w).card * r) := by
  rw [Finset.sum_congr rfl (fun q hq => by rw [meetVals_in_order hH hmono hq, card_zhub]),
    Finset.sum_const, card_walkers, smul_eq_mul]

/-- One hexagon per walker wedge and meeting value: the hexagons are as many as the meeting values
the walker wedges meet in such an order. -/
theorem card_hexagons_eq_meet (H : Finset (ℕ × Fin w × Fin w)) (pos : ℕ × Fin w × Fin w → ℕ)
    (hH : walkers w k r ⊆ H)
    (hmono : ∀ q ∈ H, ∀ q' ∈ H, pos q < pos q' →
      (graph w k r).localDeg q'.1 q'.2.1 q'.2.2 ≤ (graph w k r).localDeg q.1 q.2.1 q.2.2) :
    (hexagons w k r).card =
      ∑ q ∈ walkers w k r, ((graph w k r).meetVals (H.filter (fun p => pos p < pos q)) q).card := by
  rw [card_hexagons, meet_in_order_eq H pos hH hmono]

/-- Once `k > w`, in any order of a set `H` of wedges holding the walker wedges, non-increasing in
local degree, every meeting value of a walker wedge is met by more than `w^2` wedges of `H`: each
walker wedge has exactly `T r` popular meeting values. -/
theorem popular_in_order (hkw : w < k) (H : Finset (ℕ × Fin w × Fin w))
    (pos : ℕ × Fin w × Fin w → ℕ) (hH : walkers w k r ⊆ H)
    (hmono : ∀ q ∈ H, ∀ q' ∈ H, pos q < pos q' →
      (graph w k r).localDeg q'.1 q'.2.1 q'.2.2 ≤ (graph w k r).localDeg q.1 q.2.1 q.2.2)
    {q : ℕ × Fin w × Fin w} (hq : q ∈ walkers w k r) :
    (((graph w k r).meetVals (H.filter (fun p => pos p < pos q)) q).filter (fun z =>
      w ^ 2 < (H.filter (fun q' =>
        z ∈ (graph w k r).meetVals (H.filter (fun p => pos p < pos q')) q')).card)).card =
      (S w).card * r := by
  rw [meetVals_in_order hH hmono hq, Finset.filter_true_of_mem, card_zhub]
  intro z hz
  have hsub : walkers w k r ⊆ H.filter (fun q' =>
      z ∈ (graph w k r).meetVals (H.filter (fun p => pos p < pos q')) q') := by
    intro q' hq'
    exact Finset.mem_filter.mpr ⟨hH hq', by rw [meetVals_in_order hH hmono hq']; exact hz⟩
  calc w ^ 2 = w * w := sq w
    _ < k * w := Nat.mul_lt_mul_of_pos_right hkw (NeZero.pos w)
    _ = (walkers w k r).card := card_walkers.symm
    _ ≤ _ := Finset.card_le_card hsub

section Limit

variable (w) in
/-- With `k = r = m`, `N / m^2` tends to `2`. -/
theorem tendsto_card_diag :
    Tendsto (fun m : ℕ => ((graph w (m + 1) (m + 1)).E.card : ℝ) / ((m : ℝ) + 1) ^ 2) atTop
      (𝓝 2) := by
  have hx : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h := ((tendsto_const_nhds (x := (2 : ℝ))).add
    ((tendsto_const_nhds (x := (w : ℝ) ^ 2 + 3 * w + ((S w).card : ℝ))).mul hx)).add
    ((tendsto_const_nhds (x := (w : ℝ) ^ 2)).mul (hx.pow 2))
  have hval : (2 + ((w : ℝ) ^ 2 + 3 * w + ((S w).card : ℝ)) * 0 + (w : ℝ) ^ 2 * 0 ^ 2 : ℝ) =
      2 := by ring
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with m _
  have hm0 : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [card_N]
  unfold P
  push_cast
  field_simp
  ring

variable (w) in
/-- R14: with `k = r` growing at fixed `w`, the walker wedges' meeting values summed, `k w T r`,
over `w^2 N` tend to `(w + 1) / 4`. -/
theorem tendsto_meet :
    Tendsto (fun m : ℕ => (((m + 1) * w * ((S w).card * (m + 1)) : ℕ) : ℝ) /
      ((w : ℝ) ^ 2 * ((graph w (m + 1) (m + 1)).E.card : ℝ))) atTop
      (𝓝 (((w : ℝ) + 1) / 4)) := by
  have hw := NeZero.pos w
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hw0 : (w : ℝ) ≠ 0 := by linarith
  have hT : (2 : ℝ) * ((S w).card : ℝ) = (w : ℝ) * ((w : ℝ) + 1) := by exact_mod_cast card_S w
  have hden := (tendsto_card_diag w).const_mul ((w : ℝ) ^ 2)
  have hv : (w : ℝ) * ((S w).card : ℝ) / ((w : ℝ) ^ 2 * 2) = ((w : ℝ) + 1) / 4 := by
    rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hw0) two_ne_zero) (by norm_num)]
    linear_combination 2 * (w : ℝ) * hT
  have h : Tendsto (fun m : ℕ => (w : ℝ) * ((S w).card : ℝ) /
      ((w : ℝ) ^ 2 * (((graph w (m + 1) (m + 1)).E.card : ℝ) / ((m : ℝ) + 1) ^ 2))) atTop
      (𝓝 (((w : ℝ) + 1) / 4)) := by
    have := (tendsto_const_nhds (x := (w : ℝ) * ((S w).card : ℝ))).div hden
      (mul_ne_zero (pow_ne_zero 2 hw0) two_ne_zero)
    rw [hv] at this
    exact this
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with m _
  have hm0 : (m : ℝ) + 1 ≠ 0 := by positivity
  have e : (((m + 1) * w * ((S w).card * (m + 1)) : ℕ) : ℝ) / ((m : ℝ) + 1) ^ 2 =
      (w : ℝ) * ((S w).card : ℝ) := by
    push_cast
    field_simp
  rw [← e, ← mul_div_assoc, div_div_div_cancel_right₀ (pow_ne_zero 2 hm0)]

end Limit

end ConveyorWalker

end BaseMonoidLattice
