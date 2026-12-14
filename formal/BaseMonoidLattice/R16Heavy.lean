/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.CaseCPairs
public import BaseMonoidLattice.ShiftLattice

/-!
# R16's heavy pairs are not `O(w N)`

`docs/MULTI_BASE_LATTICE.md`, O4: R16's shift lattice (`ShiftLattice.lean`) read by the checker's
classification (`CaseCPairs.lean`) under its design cover (`chN`, the cover `ch` of `w + 1`
chains), so its largest width is at most `w + 1` (`width_rel_le`, `maxWidth_le`). A holder whose
block of `w` holders is full is held by each of its `w` rest starts (`mem_holders_of`); holder `i`
reaches meeting value `β s + u` through a hub when `i ≤ β < i + w^3` (`witness_ne`); meeting value
`β s + u` reaches rest start `(β + c w) / w + e w` through `x4 = β + c w`, thin (`reach_of`); and
for `w^3 ≤ β < n` and `w ≤ t < w^2` all `w^2` holders of rest start `β / w + t` use the pair
(`users_card`), more than `2 (w + 1)` from `w = 3`. So every meeting value `β s + u` with
`w^3 ≤ β < n` sits in a heavy pair with each holder `i` with `β / w - w^2 < i / w < β / w`
(`heavy_ge`): `(n - w^3) s w (w^2 - 1)` heavy pairs, of order `w^2` times `N` at `s = w^2`, so
they are not `O(w N)` (`heavy_not_linear`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace R16Heavy

open FlatCycles CaseCPairs ShiftLattice SixDomains

/-- R16's design cover, chain numbers as naturals. -/
def chN (w n s j : ℕ) (t : ℕ × ℕ) : ℕ := (ch w n s j t).val

variable {w n s : ℕ}

lemma width_rel_le {j : ℕ} (hj : j < 6) : width (rel w n s j) ≤ w + 1 :=
  FlatCycles.width_le ⟨fun c => (rel w n s j).filter (fun t => ch w n s j t = c),
    fun t ht => Finset.mem_biUnion.mpr ⟨ch w n s j t, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨ht, rfl⟩⟩,
    fun _ t ht t' ht' => ch_chain w n s j hj t (Finset.mem_filter.mp ht).1 t'
      (Finset.mem_filter.mp ht').1
      ((Finset.mem_filter.mp ht).2.trans (Finset.mem_filter.mp ht').2.symm)⟩

/-- R16's largest width is at most `w + 1`. -/
theorem maxWidth_le : maxWidth (rel w n s) ≤ w + 1 :=
  Finset.sup_le (fun _ hj => width_rel_le (Finset.mem_range.mp hj))

lemma chN5 {i a : ℕ} (ha : a < w) : chN w n s 5 (i / w + w * w + a, i) = a := by
  unfold chN
  rw [ch5, ShiftLattice.fin_val (by omega)]

lemma chN0 {i b e : ℕ} (hi : i < n) (hb : b < w) (he : e < 2) :
    chN w n s 0 (i, 2 * (i + b) + e) = b := by
  unfold chN
  rw [ch0 hi hb he, ShiftLattice.fin_val (by omega)]

lemma chN4 {q e : ℕ} (he : e < w) : chN w n s 4 (q, q / w + e * w) = e := by
  unfold chN
  rw [ch4 he, ShiftLattice.fin_val (by omega)]

/-- A holder whose block of `w` holders is full is held by each of its `w` rest starts. -/
lemma mem_holders_of (hw : 2 ≤ w) {i a : ℕ} (hfull : (i / w) * w + w ≤ n) (ha : a < w) :
    i ∈ holders (rel w n s) (chN w n s) (i / w + w * w + a) := by
  have hd := Nat.div_add_mod' i w
  have hm := Nat.mod_lt i (by omega : 0 < w)
  have hi : i < n := by omega
  rw [mem_holders]
  refine ⟨mem_rel5.mpr ⟨i, a, ⟨hi, ha⟩, rfl⟩, ?_, ?_⟩
  · unfold inRun
    rw [Finset.card_eq_one]
    refine ⟨(i / w + w * w + a, i), Finset.ext (fun t => ?_)⟩
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨ht, h2, h3⟩
      obtain ⟨i', a', ⟨hi', ha'⟩, rfl⟩ := mem_rel5.mp ht
      dsimp only at h2
      subst h2
      rw [chN5 ha', chN5 ha] at h3
      rw [h3]
    · rintro rfl
      exact ⟨mem_rel5.mpr ⟨i, a, ⟨hi, ha⟩, rfl⟩, rfl, rfl⟩
  · unfold outRun
    have hq0 : (i / w * w) / w = i / w := Nat.mul_div_cancel _ (by omega)
    have hq1 : (i / w * w + 1) / w = i / w := radix_div (by omega)
    have hsub : ({(i / w + w * w + a, i / w * w), (i / w + w * w + a, i / w * w + 1)} :
        Finset (ℕ × ℕ)) ⊆ (rel w n s 5).filter (fun t => t.1 = (i / w + w * w + a, i).1 ∧
          chN w n s 5 t = chN w n s 5 (i / w + w * w + a, i)) := by
      intro t ht
      rw [Finset.mem_insert, Finset.mem_singleton] at ht
      rw [Finset.mem_filter]
      rcases ht with rfl | rfl
      · have e : (i / w + w * w + a, i / w * w) = ((i / w * w) / w + w * w + a, i / w * w) := by
          rw [hq0]
        refine ⟨by rw [e]; exact mem_rel5.mpr ⟨_, a, ⟨by omega, ha⟩, rfl⟩, rfl, ?_⟩
        rw [e, chN5 ha, chN5 ha]
      · have e : (i / w + w * w + a, i / w * w + 1) =
            ((i / w * w + 1) / w + w * w + a, i / w * w + 1) := by
          rw [hq1]
        refine ⟨by rw [e]; exact mem_rel5.mpr ⟨_, a, ⟨by omega, ha⟩, rfl⟩, rfl, ?_⟩
        rw [e, chN5 ha, chN5 ha]
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair (fun h => by simp only [Prod.mk.injEq] at h; omega)] at hcard
    exact hcard

/-- Holder `i` reaches meeting value `β s + u` through hub `i + b + c w` when `i ≤ β < i + w^3`. -/
lemma witness_ne (hw : 1 ≤ w) {i β u : ℕ} (hi : i < n) (hiβ : i ≤ β)
    (hβ : β < i + w * w * w) (hu : u < s) :
    (witness (rel w n s) (chN w n s) i (β * s + u)).Nonempty := by
  have hd1 := Nat.div_add_mod' (β - i) (w * w)
  have hd2 := Nat.div_add_mod' ((β - i) % (w * w)) w
  have hb : (β - i) % (w * w) % w < w := Nat.mod_lt _ (by omega)
  have hr : (β - i) % (w * w) < w * w := Nat.mod_lt _ (by positivity)
  have hc : (β - i) % (w * w) / w < w := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hr)
  have hc' : (β - i) / (w * w) < w := Nat.div_lt_of_lt_mul (by omega)
  set b := (β - i) % (w * w) % w
  set c := (β - i) % (w * w) / w
  set c' := (β - i) / (w * w)
  have hcw : c * w + w ≤ w * w := by
    have := Nat.mul_le_mul_right w (show c + 1 ≤ w by omega)
    rwa [Nat.add_mul, one_mul] at this
  have hsum : i + b + c * w + c' * (w * w) = β := by omega
  refine ⟨i + b + c * w, mem_witness.mpr ⟨2 * (i + b) + 0, ?_, ?_, ?_, ?_⟩⟩
  · exact mem_rel0.mpr (Or.inl ⟨i, b, 0, ⟨⟨hi, hb⟩, by norm_num⟩, rfl⟩)
  · unfold outRun
    have hsub : ({(i, 2 * (i + b) + 0), (i, 2 * (i + b) + 1)} : Finset (ℕ × ℕ)) ⊆
        (rel w n s 0).filter (fun t => t.1 = (i, 2 * (i + b) + 0).1 ∧
          chN w n s 0 t = chN w n s 0 (i, 2 * (i + b) + 0)) := by
      intro t ht
      rw [Finset.mem_insert, Finset.mem_singleton] at ht
      rw [Finset.mem_filter]
      rcases ht with rfl | rfl
      · exact ⟨mem_rel0.mpr (Or.inl ⟨i, b, 0, ⟨⟨hi, hb⟩, by norm_num⟩, rfl⟩), rfl, rfl⟩
      · refine ⟨mem_rel0.mpr (Or.inl ⟨i, b, 1, ⟨⟨hi, hb⟩, by norm_num⟩, rfl⟩), rfl, ?_⟩
        rw [chN0 hi hb (by norm_num), chN0 hi hb (by norm_num)]
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair (fun h => by simp only [Prod.mk.injEq] at h; omega)] at hcard
    exact hcard
  · exact mem_rel1.mpr ⟨i + b, 0, c, ⟨⟨by unfold nb; omega, by norm_num⟩, hc⟩, rfl⟩
  · refine mem_rel2.mpr ⟨i + b + c * w, c', u, ⟨⟨by unfold nh nb; omega, hc'⟩, hu⟩, ?_⟩
    rw [hsum]

/-- Meeting value `β s + u` reaches rest start `(β + c w) / w + e w` through `x4 = β + c w`, whose
tuple there is thin. -/
lemma reach_of {β u c e : ℕ} (hβ : β < nz w n) (hu : u < s) (hc : c < w)
    (he : e < w) (hne : (holders (rel w n s) (chN w n s) ((β + c * w) / w + e * w)).Nonempty) :
    Reach (rel w n s) (chN w n s) (β * s + u) ((β + c * w) / w + e * w) := by
  have hcw : c * w + w ≤ w * w := by
    have := Nat.mul_le_mul_right w (show c + 1 ≤ w by omega)
    rwa [Nat.add_mul, one_mul] at this
  refine ⟨⟨(β + c * w, (β + c * w) / w + e * w), mem_rel4.mpr ⟨β + c * w, e,
    ⟨by unfold nq; omega, he⟩, rfl⟩, rfl, ?_, mem_rel3.mpr ⟨β, u, c, ⟨⟨hβ, hu⟩, hc⟩, rfl⟩⟩, hne⟩
  unfold outRun
  rw [Finset.card_eq_one]
  refine ⟨(β + c * w, (β + c * w) / w + e * w), Finset.ext (fun t => ?_)⟩
  rw [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨ht, h1, h2⟩
    obtain ⟨q, e', ⟨hq', he'⟩, rfl⟩ := mem_rel4.mp ht
    dsimp only at h1
    subst h1
    rw [chN4 he', chN4 he] at h2
    rw [h2]
  · rintro rfl
    exact ⟨mem_rel4.mpr ⟨β + c * w, e, ⟨by unfold nq; omega, he⟩, rfl⟩, rfl, rfl⟩

/-- Holder `g w + j` uses the pair `(β s + u, β / w + t)` when it is held there through `a`,
`β / w + t = g + w^2 + a`, for `w^3 ≤ β < n` and `w ≤ t < w^2`. -/
lemma mem_users_of (hw : 3 ≤ w) {β u t g j a : ℕ} (hβ1 : w * w * w ≤ β) (hβ2 : β < n)
    (hu : u < s) (ht1 : w ≤ t) (ht2 : t < w * w) (hj : j < w) (ha : a < w)
    (hg : β / w + t = g + w * w + a) :
    g * w + j ∈ users (rel w n s) (chN w n s) (β * s + u) (β / w + t) := by
  have hw0 : 0 < w := by omega
  have hβw : w * w ≤ β / w := by
    rw [Nat.le_div_iff_mul_le hw0]
    exact hβ1
  have hdβ := Nat.div_add_mod' β w
  have hmβ := Nat.mod_lt β hw0
  have hgdiv : (g * w + j) / w = g := radix_div hj
  have hg1 : (g + 1) * w ≤ β / w * w := Nat.mul_le_mul_right w (by omega)
  rw [Nat.add_mul, one_mul] at hg1
  have hg2 : β / w * w ≤ (g + (w * w - 1)) * w := Nat.mul_le_mul_right w (by omega)
  rw [Nat.add_mul] at hg2
  have hg3 : (w * w - 1) * w = w * w * w - w := by rw [Nat.sub_mul, one_mul]
  have hwww : w ≤ w * w * w := by nlinarith
  rw [mem_users]
  refine ⟨?_, witness_ne (by omega) (by omega) (by omega) (by omega) hu⟩
  have hr : β / w + t = (g * w + j) / w + w * w + a := by rw [hgdiv, hg]
  rw [hr]
  refine mem_holders_of (by omega) ?_ ha
  rw [hgdiv]
  omega

/-- At meeting value `β s + u`, `w^3 ≤ β < n`, and rest start `β / w + t`, `w ≤ t < w^2`, the
`w^2` holders of the rest start all use the pair. -/
lemma users_card (hw : 3 ≤ w) {β u t : ℕ} (hβ1 : w * w * w ≤ β) (hβ2 : β < n) (hu : u < s)
    (ht1 : w ≤ t) (ht2 : t < w * w) :
    w * w ≤ (users (rel w n s) (chN w n s) (β * s + u) (β / w + t)).card := by
  have hw0 : 0 < w := by omega
  have hβw : w * w ≤ β / w := by
    rw [Nat.le_div_iff_mul_le hw0]
    exact hβ1
  calc w * w = (range w ×ˢ range w).card := by rw [Finset.card_product, Finset.card_range]
    _ ≤ _ := Finset.card_le_card_of_injOn (fun x => (β / w + t - w * w - x.1) * w + x.2)
        (fun x hx => ?_) (fun x hx y hy hxy => ?_)
  · obtain ⟨ha, hj⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hx)
    rw [Finset.mem_range] at ha hj
    exact Finset.mem_coe.mpr (mem_users_of hw hβ1 hβ2 hu ht1 ht2 hj ha (by omega))
  · obtain ⟨ha, hj⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hx)
    obtain ⟨ha', hj'⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hy)
    rw [Finset.mem_range] at ha hj ha' hj'
    obtain ⟨h1, h2⟩ := radix_inj hj hj' hxy
    exact Prod.ext (by omega) h2

/-- Every meeting value `β s + u` with `w^3 ≤ β < n` sits in a heavy pair with each holder `i` with
`β / w - w^2 < i / w < β / w`: at least `(n - w^3) s (w^2 - 1) w` heavy pairs. -/
theorem heavy_ge (hw : 3 ≤ w) :
    (n - w * w * w) * s * ((w * w - 1) * w) ≤ (heavyPairs (rel w n s) (chN w n s)).card := by
  have hw0 : 0 < w := by omega
  calc (n - w * w * w) * s * ((w * w - 1) * w)
      = ((Finset.Ico (w * w * w) n ×ˢ range s) ×ˢ (range (w * w - 1) ×ˢ range w)).card := by
        rw [Finset.card_product, Finset.card_product, Finset.card_product, Nat.card_Ico,
          Finset.card_range, Finset.card_range, Finset.card_range]
    _ ≤ _ := Finset.card_le_card_of_injOn
        (fun x => ((x.1.1 / w - (w * w - 1) + x.2.1) * w + x.2.2, x.1.1 * s + x.1.2))
        (fun x hx => ?_) (fun x hx y hy hxy => ?_)
  · obtain ⟨⟨hβ, hu⟩, hδ, hj⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hx) |>.imp
      Finset.mem_product.mp Finset.mem_product.mp
    rw [Finset.mem_Ico] at hβ
    rw [Finset.mem_range] at hu hδ hj
    have hβw : w * w ≤ x.1.1 / w := by
      rw [Nat.le_div_iff_mul_le hw0]
      exact hβ.1
    have hww : 3 * w ≤ w * w := Nat.mul_le_mul_right w hw
    have hu' := mem_users_of (n := n) (s := s) hw hβ.1 hβ.2 hu
      (t := x.2.1 + 1 + (w - (x.2.1 + 1))) (g := x.1.1 / w - (w * w - 1) + x.2.1)
      (a := w - (x.2.1 + 1)) (by omega) (by omega) hj (by omega) (by omega)
    have hheld := (mem_users.mp hu').1
    refine Finset.mem_coe.mpr (mem_heavyPairs.mpr ⟨x.1.1 / w + (x.2.1 + 1 + (w - (x.2.1 + 1))),
      ?_, ?_, hu'⟩)
    · set t := x.2.1 + 1 + (w - (x.2.1 + 1))
      have ht : t < w * w := by omega
      have hrw : x.1.1 / w + t = (x.1.1 + t % w * w) / w + t / w * w := by
        rw [Nat.add_mul_div_right _ _ hw0]
        have := Nat.div_add_mod' t w
        omega
      rw [hrw] at hheld ⊢
      exact reach_of (by unfold nz nh nb; omega) hu (Nat.mod_lt _ hw0)
        (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at ht)) ⟨_, hheld⟩
    · have h1 := maxWidth_le (w := w) (n := n) (s := s)
      have h2 := users_card (n := n) (s := s) hw hβ.1 hβ.2 hu
        (t := x.2.1 + 1 + (w - (x.2.1 + 1))) (by omega) (by omega)
      omega
  · obtain ⟨⟨hβ, hu⟩, hδ, hj⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hx) |>.imp
      Finset.mem_product.mp Finset.mem_product.mp
    obtain ⟨⟨hβ', hu'⟩, hδ', hj'⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hy) |>.imp
      Finset.mem_product.mp Finset.mem_product.mp
    rw [Finset.mem_range] at hu hδ hj hu' hδ' hj'
    rw [Finset.mem_Ico] at hβ hβ'
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨hz1, hz2⟩ := radix_inj hu hu' hxy.2
    obtain ⟨hg1, hg2⟩ := radix_inj hj hj' hxy.1
    have hβw : w * w ≤ x.1.1 / w := by
      rw [Nat.le_div_iff_mul_le hw0]
      exact hβ.1
    rw [hz1] at hg1
    exact Prod.ext (Prod.ext hz1 hz2) (Prod.ext (by omega) hg2)

/-- R16's heavy pairs are not `O(w N)`: for every `C`, at `w = 8 C + 10`, `n = 2 w^3` holders and
`s = w^2` meeting values per base and chain, its heavy pairs exceed `C (w + 1) N`, `w + 1` bounding
its largest width. -/
theorem heavy_not_linear (C : ℕ) : ∃ w n s, maxWidth (rel w n s) ≤ w + 1 ∧
    C * (w + 1) * (graph w n s).E.card < (heavyPairs (rel w n s) (chN w n s)).card := by
  set w := 8 * C + 10 with hw
  refine ⟨w, 2 * (w * w * w), w * w, maxWidth_le, ?_⟩
  have hge := heavy_ge (w := w) (n := 2 * (w * w * w)) (s := w * w) (by omega)
  have hN := card_N_le (w := w) (n := 2 * (w * w * w)) (s := w * w)
  have e1 : 2 * (w * w * w) * (2 * w) + 2 * (w * w * w) * pad w (w * w) +
      nb w (2 * (w * w * w)) * 2 * w + nh w (2 * (w * w * w)) * w * (w * w) +
      nz w (2 * (w * w * w)) * (w * w) * w + nq w (2 * (w * w * w)) * w +
      2 * (w * w * w) * w = 7 * w ^ 6 + 6 * w ^ 5 + 19 * w ^ 4 + 4 * w ^ 3 + 3 * w ^ 2 := by
    unfold pad top nq nz nh nb
    ring
  have hw10 : 10 ≤ w := by omega
  have a5 : w ^ 5 * 10 ≤ w ^ 6 := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hw10
  have a4 : w ^ 4 * 10 ≤ w ^ 5 := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hw10
  have a3 : w ^ 3 * 10 ≤ w ^ 4 := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hw10
  have a2 : w ^ 2 * 10 ≤ w ^ 3 := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hw10
  have hN8 : (graph w (2 * (w * w * w)) (w * w)).E.card ≤ 8 * w ^ 6 := by omega
  have hk : (8 * C + 9) * (w + 1) + 1 = w * w := by rw [hw]; ring
  have hsub : 2 * (w * w * w) - w * w * w = w * w * w := by omega
  have hR : w * w * w * (w * w) * ((w * w - 1) * w) = w ^ 6 * (w * w - 1) := by ring
  rw [hsub, hR] at hge
  have hpos : 0 < (w + 1) * w ^ 6 := by positivity
  calc C * (w + 1) * (graph w (2 * (w * w * w)) (w * w)).E.card
      ≤ C * (w + 1) * (8 * w ^ 6) := Nat.mul_le_mul_left _ hN8
    _ = 8 * C * ((w + 1) * w ^ 6) := by ring
    _ < (8 * C + 9) * ((w + 1) * w ^ 6) := (Nat.mul_lt_mul_right hpos).mpr (by omega)
    _ = w ^ 6 * ((8 * C + 9) * (w + 1)) := by ring
    _ ≤ w ^ 6 * (w * w - 1) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := hge

end R16Heavy

end BaseMonoidLattice
