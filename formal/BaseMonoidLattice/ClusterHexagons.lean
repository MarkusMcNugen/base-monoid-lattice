/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.ClusterLimits
public import BaseMonoidLattice.FlatCycles

/-!
# The cluster family's hexagons

`docs/MULTI_BASE_LATTICE.md`, R9 and O5: R9's cluster family has `509 359 104` hexagons at
`w = 12`, one per B entry of the opposite-rest value. The hexagons are the closed walks through
the family's six relations (`hexagons`, `mem_hexagons`). Each runs through one holder `m`: from
`m`'s value it steps to the value `m + d` of `m`'s band whose block holds its two-step value
`x2`, takes a tuple `(x2, x3)` of relation 2, and returns through the `x4` of `x3`'s chain and a
rest value `m w + i` of `m` (`hex_shape`). Holder, rest value and tuple fix the hexagon, and
every such triple closes one, so for `g` holders the family has `g w^2 (w 2^(w-1) - w)` hexagons
(`card_hexagons`), the opposite-rest value's B entries (`card_hexagons_eq_bEntries`): at the
default `w^2` holders `w^4 (w 2^(w-1) - w)` (`card_hexagons_default`), `509 359 104` at `w = 12`
(`hexagons_12`), and over `W^3 N` they tend to `1 / 3` (`tendsto_hexagons`).
-/

@[expose] public section

open Finset Filter Topology

namespace BaseMonoidLattice

namespace ClusterFamily

variable {w g : ℕ}

/-- Above every value of the cluster family: the sum of the six domains' value bounds. -/
def bound (w g : ℕ) : ℕ :=
  g * (w + 1) + (nY1 w g + g * pad w g) + nQ w + w * w + w * X5 w g + X5 w g

/-- The cluster family's hexagons as raw value tuples: closed walks through its six relations. -/
noncomputable def hexagons (w g : ℕ) : Finset (Fin 6 → ℕ) :=
  FlatCycles.cycles 6 (by norm_num) (range (bound w g)) (rel w g)

lemma mem_hexagons {x : Fin 6 → ℕ} :
    x ∈ hexagons w g ↔ (∀ i, x i < bound w g) ∧ (x 0, x 1) ∈ rel w g 0 ∧
      (x 1, x 2) ∈ rel w g 1 ∧ (x 2, x 3) ∈ rel w g 2 ∧ (x 3, x 4) ∈ rel w g 3 ∧
      (x 4, x 5) ∈ rel w g 4 ∧ (x 5, x 0) ∈ rel w g 5 := by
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

/-- Within `b` consecutive values from `m`, the residue mod `b` fixes the value. -/
lemma window_unique {b m d d' : ℕ} (hd : d < b) (hd' : d' < b)
    (h : (m + d) % b = (m + d') % b) : d = d' := by
  have h' : d ≡ d' [MOD b] := Nat.ModEq.add_left_cancel' m h
  unfold Nat.ModEq at h'
  rwa [Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt hd'] at h'

/-- Every hexagon runs through one holder `m`: from `m`'s value it steps to a value `m + d` of
`m`'s band whose block holds its two-step value `x2`, takes a tuple `(x2, x3)` of relation 2, and
returns through the `x4` of `x3`'s chain and a rest value `m w + i` of `m`. -/
lemma hex_shape {x : Fin 6 → ℕ} (hx : x ∈ hexagons w g) :
    ∃ m i d, (m < g ∧ i < w ∧ d < band w) ∧ x 0 = m * (w + 1) ∧ x 1 = m + d ∧
      (m + d) % band w = x 2 / part w ∧ (x 2, x 3) ∈ rel w g 2 ∧
      x 4 = x 3 / w * X5 w g + x 5 ∧ x 5 = m * w + i := by
  obtain ⟨-, h0, h1, h2, h3, h4, h5⟩ := mem_hexagons.mp hx
  obtain ⟨k, j, ⟨⟨hk, hj⟩, -⟩, e1⟩ := mem_rel1.mp h1
  have x1 : k = x 1 := congrArg Prod.fst e1
  have x2 : k % band w * part w + j = x 2 := congrArg Prod.snd e1
  have hkY : k < nY1 w g := lt_of_lt_of_le hk (min_le_left _ _)
  obtain ⟨s, _, b, ⟨⟨⟨hs, -⟩, -⟩, -⟩, e2⟩ := mem_rel2.mp h2
  have x3 : b * w + s = x 3 := congrArg Prod.snd e2
  obtain ⟨j3, s3, y3, ⟨⟨-, hs3⟩, hy3⟩, e3⟩ := mem_rel3.mp h3
  have x3' : j3 * w + s3 = x 3 := congrArg Prod.fst e3
  have x4 : j3 * X5 w g + y3 = x 4 := congrArg Prod.snd e3
  obtain ⟨j4, y4, ⟨-, hy4⟩, e4⟩ := mem_rel4.mp h4
  have x4' : j4 * X5 w g + y4 = x 4 := congrArg Prod.fst e4
  have x5 : y4 = x 5 := congrArg Prod.snd e4
  obtain ⟨hjb, -⟩ := radix_inj hs3 hs (x3'.trans x3.symm)
  obtain ⟨-, hy⟩ := radix_inj hy3 hy4 (x4.trans x4'.symm)
  have hdiv : x 3 / w = b := by
    rw [← x3]
    exact radix_div hs
  rcases mem_rel0.mp h0 with ⟨m, d, ⟨hm, hd⟩, e0⟩ | ⟨m, p, -, e0⟩
  · have x0 : m * (w + 1) = x 0 := congrArg Prod.fst e0
    have x1' : m + d = x 1 := congrArg Prod.snd e0
    rcases mem_rel5.mp h5 with ⟨m5, i, ⟨-, hi⟩, e5⟩ | ⟨m5, i, ⟨-, hi⟩, e5⟩
    · have x5' : m5 * w + i = x 5 := congrArg Prod.fst e5
      have x0' : m5 * (w + 1) = x 0 := congrArg Prod.snd e5
      have hmm : m5 = m := Nat.eq_of_mul_eq_mul_right (by omega) (x0'.trans x0.symm)
      refine ⟨m, i, d, ⟨hm, hi, hd⟩, x0.symm, x1'.symm, ?_, h2, ?_, ?_⟩
      · rw [← x2, radix_div hj, x1', x1]
      · rw [hdiv, ← x4, ← x5, hjb, hy]
      · rw [← x5', hmm]
    · exfalso
      have x0' : m5 * (w + 1) + w - i = x 0 := congrArg Prod.snd e5
      have e : m5 * (w + 1) + (w - i) = m * (w + 1) + 0 := by omega
      have := radix_inj (show w - i < w + 1 by omega) (show 0 < w + 1 by omega) e
      omega
  · exfalso
    have x1' : nY1 w g + m * pad w g + p = x 1 := congrArg Prod.snd e0
    omega

/-- Relation 2 holds `w (w 2^(w-1) - w)` tuples. -/
lemma card_rel2_eq (hw : 1 ≤ w) : (rel w g 2).card = w * (w * 2 ^ (w - 1) - w) := by
  have h := card_rel2 (w := w) (g := g)
  have h2 : (2 : ℕ) ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hle : w ≤ w * 2 ^ (w - 1) := Nat.le_mul_of_pos_right w (by positivity)
  obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le hle
  rw [hc, Nat.add_sub_cancel_left]
  have e : w * (w * 2 ^ w) = 2 * (w * w) + 2 * (w * c) := by
    rw [h2]
    have : w * (w * (2 * 2 ^ (w - 1))) = 2 * (w * (w * 2 ^ (w - 1))) := by ring
    rw [this, hc]
    ring
  omega

/-- While the first steps stay within `w` laps of the band, the cluster family with `g` holders
has `g w^2 (w 2^(w-1) - w)` hexagons: one per holder `m`, rest value `m w + i` of `m` and tuple
of relation 2. -/
theorem card_hexagons (hw : 2 ≤ w) (hL : nY1 w g ≤ w * band w) :
    (hexagons w g).card = g * w * w * (w * 2 ^ (w - 1) - w) := by
  have hcard : (hexagons w g).card = ((range g ×ˢ range w) ×ˢ rel w g 2).card := by
    apply Finset.card_nbij (fun x : Fin 6 → ℕ => ((x 0 / (w + 1), x 5 % w), (x 2, x 3)))
    · intro x hx
      obtain ⟨m, i, _, ⟨hm, hi, -⟩, x0, -, -, h2, -, x5⟩ := hex_shape (Finset.mem_coe.mp hx)
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
      rw [x0, x5, Nat.mul_div_cancel _ (by omega : 0 < w + 1), radix_mod hi]
      exact ⟨⟨hm, hi⟩, h2⟩
    · intro x hx y hy hxy
      obtain ⟨m, i, d, ⟨-, hi, hd⟩, x0, x1, hxd, -, x4, x5⟩ := hex_shape (Finset.mem_coe.mp hx)
      obtain ⟨m', i', d', ⟨-, hi', hd'⟩, y0, y1, hyd, -, y4, y5⟩ :=
        hex_shape (Finset.mem_coe.mp hy)
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨⟨h0, h5⟩, h2, h3⟩ := hxy
      rw [x0, y0, Nat.mul_div_cancel _ (by omega : 0 < w + 1),
        Nat.mul_div_cancel _ (by omega : 0 < w + 1)] at h0
      rw [x5, y5, radix_mod hi, radix_mod hi'] at h5
      subst h0 h5
      have hdd : d = d' := window_unique hd hd' (by rw [hxd, hyd, h2])
      subst hdd
      have e0 : x 0 = y 0 := by rw [x0, y0]
      have e1 : x 1 = y 1 := by rw [x1, y1]
      have e4 : x 4 = y 4 := by rw [x4, y4, h3, x5, y5]
      have e5 : x 5 = y 5 := by rw [x5, y5]
      funext t
      fin_cases t
      · exact e0
      · exact e1
      · exact h2
      · exact h3
      · exact e4
      · exact e5
    · rintro ⟨⟨m, i⟩, t1, t2⟩ hmem
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hmem
      obtain ⟨⟨hm, hi⟩, ht⟩ := hmem
      obtain ⟨s, i', b, ⟨⟨⟨hs, hi'⟩, hb⟩, -⟩, e2⟩ := mem_rel2.mp ht
      simp only [Prod.mk.injEq] at e2
      obtain ⟨rfl, rfl⟩ := e2
      have hb0 : 0 < band w := by
        unfold band
        omega
      have hp := part_pos hw
      have hq := nQ_le (w := w)
      have hx2 : s * nS w + i' < nQ w := by
        have := radix_lt (b' := 0) hi' hs
        unfold nQ
        omega
      have hr : (s * nS w + i') / part w < band w :=
        (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
      obtain ⟨d, hd, hdr⟩ := exists_band (m := m) hb0 hr
      have hx1 : m + d < nY1 w g := band_lt_nY1 hm hd
      have hk : m + d < nL w g := by
        unfold nL
        rw [min_eq_left hL]
        exact hx1
      have hsplit : (m + d) % band w * part w + (s * nS w + i') % part w = s * nS w + i' := by
        rw [hdr, Nat.div_add_mod']
      have hx5 : m * w + i < X5 w g := by
        have := radix_lt (b' := 0) hi hm
        unfold X5
        omega
      have hx0 : m * (w + 1) < g * (w + 1) := Nat.mul_lt_mul_of_pos_right hm (by omega)
      have hx3 : b * w + s < w * w := by
        have := radix_lt (b' := 0) hs hb
        omega
      have hx4 : b * X5 w g + (m * w + i) < w * X5 w g := by
        have := radix_lt (b' := 0) hx5 hb
        omega
      refine ⟨![m * (w + 1), m + d, s * nS w + i', b * w + s, b * X5 w g + (m * w + i),
        m * w + i], Finset.mem_coe.mpr (mem_hexagons.mpr ⟨fun t => ?_,
        mem_rel0.mpr (Or.inl ⟨m, d, ⟨hm, hd⟩, rfl⟩),
        mem_rel1.mpr ⟨m + d, (s * nS w + i') % part w,
          ⟨⟨hk, Nat.mod_lt _ hp⟩, by rw [hsplit]; exact hx2⟩, Prod.ext rfl hsplit⟩,
        ht, mem_rel3.mpr ⟨b, s, m * w + i, ⟨⟨hb, hs⟩, hx5⟩, rfl⟩,
        mem_rel4.mpr ⟨b, m * w + i, ⟨hb, hx5⟩, rfl⟩,
        mem_rel5.mpr (Or.inl ⟨m, i, ⟨hm, hi⟩, rfl⟩)⟩), ?_⟩
      · fin_cases t
        · exact lt_of_lt_of_le hx0 (by unfold bound; omega)
        · exact lt_of_lt_of_le hx1 (by unfold bound; omega)
        · exact lt_of_lt_of_le hx2 (by unfold bound; omega)
        · exact lt_of_lt_of_le hx3 (by unfold bound; omega)
        · exact lt_of_lt_of_le hx4 (by unfold bound; omega)
        · exact lt_of_lt_of_le hx5 (by unfold bound; omega)
      · change ((m * (w + 1) / (w + 1), (m * w + i) % w), (s * nS w + i', b * w + s)) = _
        rw [Nat.mul_div_cancel _ (by omega : 0 < w + 1), radix_mod hi]
  rw [hcard, Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range,
    card_rel2_eq (by omega)]
  ring

/-- The cluster family's hexagons are the opposite-rest value's B entries: one entry per
hexagon, in any order non-increasing in degree. -/
theorem card_hexagons_eq_bEntries [NeZero w] (hw : 3 ≤ w) (hg : 2 ≤ g)
    (hL : nY1 w g ≤ w * band w) {pos : ℕ → ℕ}
    (hpos : ∀ u v, pos u < pos v → (graph w g).deg v ≤ (graph w g).deg u) :
    (hexagons w g).card = (graph w g).bEntries pos := by
  rw [card_hexagons (by omega) hL, bEntries_eq hw hg hL hpos]

/-- At its default `w^2` holders, from `w = 3` on, the cluster family has
`w^4 (w 2^(w-1) - w)` hexagons. -/
theorem card_hexagons_default (hw : 3 ≤ w) :
    (hexagons w (w * w)).card = w ^ 4 * (w * 2 ^ (w - 1) - w) := by
  rw [card_hexagons (by omega) (nY1_default hw)]
  ring

/-- At `w = 12` the cluster family has `509 359 104` hexagons. -/
theorem hexagons_12 : (hexagons 12 (12 * 12)).card = 509359104 :=
  (card_hexagons_default (w := 12) (by norm_num)).trans (by norm_num)

/-- The cluster family's hexagons over `W^3 N`, `W = w`, tend to `1 / 3` as `w` grows. -/
theorem tendsto_hexagons :
    Tendsto (fun w : ℕ => ((hexagons w (w * w)).card : ℝ) / ((w : ℝ) ^ 3 * Ncf w)) atTop
      (𝓝 (1 / 3)) := by
  refine tendsto_count.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with w hw
  rw [countR, card_hexagons_default hw]

end ClusterFamily

end BaseMonoidLattice
