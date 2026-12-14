/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.SplitValue
public import BaseMonoidLattice.Grid

/-!
# R4 and R6: the fan-in hub

`docs/MULTI_BASE_LATTICE.md`, R4 and R6. The instance is
`fanin_instance(k, 8, fat)` of `tools/multi_base/multi_base_hexagon_split.py`
with run length `r` (`r = 1` without `fat`, `r = 2` with it): the hub, value
`0` of domain 5, has `k` in-neighbours in domain 4 and feeds the `k` values
`u = j` of domain 0; each `u` has eight private in-neighbours and the
hexagon `u -> v -> a -> z -> b -> p -> u` through the first of them, by `r`
values `v` of one run. The relations have `W = 2` chains, and the split
threshold is `4 W = 8`. In increasing in-degree every `u`, of in-degree 9,
splits before the hub and its product lists the hub's `k` in-neighbours,
so the split value is at least `2 k^2` against `N = (2 r + 13) k`.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace FanIn

open SixDomains

/-- Relation `i` of the fan-in hub. -/
def rel (k r : ℕ) : ℕ → Finset (ℕ × ℕ)
  | 0 => (range k ×ˢ range r).image (fun x => (x.1, x.1 * r + x.2))
  | 1 => (range k ×ˢ range r).image (fun x => (x.1 * r + x.2, x.1))
  | 2 => (range k).image (fun j => (j, j))
  | 3 => (range k).image (fun j => (j, k + j))
  | 4 => (range k).image (fun j => (j, 0)) ∪ (range k).image (fun j => (k + j, 1 + 8 * j))
  | 5 => (range k).image (fun j => (0, j)) ∪
      (range k ×ˢ range 8).image (fun x => (1 + 8 * x.1 + x.2, x.1))
  | _ => ∅

lemma mem_rel0 {k r : ℕ} {t : ℕ × ℕ} :
    t ∈ rel k r 0 ↔ ∃ j s, (j < k ∧ s < r) ∧ (j, j * r + s) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel1 {k r : ℕ} {t : ℕ × ℕ} :
    t ∈ rel k r 1 ↔ ∃ j s, (j < k ∧ s < r) ∧ (j * r + s, j) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel2 {k r : ℕ} {t : ℕ × ℕ} : t ∈ rel k r 2 ↔ ∃ j < k, (j, j) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_range]

lemma mem_rel3 {k r : ℕ} {t : ℕ × ℕ} : t ∈ rel k r 3 ↔ ∃ j < k, (j, k + j) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_range]

lemma mem_rel4 {k r : ℕ} {t : ℕ × ℕ} :
    t ∈ rel k r 4 ↔ (∃ j < k, (j, 0) = t) ∨ ∃ j < k, (k + j, 1 + 8 * j) = t := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_range]

lemma mem_rel5 {k r : ℕ} {t : ℕ × ℕ} :
    t ∈ rel k r 5 ↔ (∃ j < k, (0, j) = t) ∨ ∃ j s, (j < k ∧ s < 8) ∧ (1 + 8 * j + s, j) = t := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

/-- The chains: the private tuples of relation 5 form chain 1, every other
class is chain 0. -/
def ch (i : ℕ) (t : ℕ × ℕ) : Fin 2 := if i = 5 ∧ 1 ≤ t.1 then 1 else 0

lemma ch_chain (k r : ℕ) :
    ∀ i < 6, ∀ t ∈ rel k r i, ∀ t' ∈ rel k r i, ch i t = ch i t' → Comparable t t' := by
  intro i hi t ht t' ht' h
  unfold Comparable
  interval_cases i
  · obtain ⟨j, s, ⟨-, hs⟩, rfl⟩ := mem_rel0.mp ht
    obtain ⟨j', s', ⟨-, hs'⟩, rfl⟩ := mem_rel0.mp ht'
    dsimp only
    rcases lt_trichotomy j j' with h1 | rfl | h1
    · exact Or.inl ⟨h1.le, (radix_lt (b' := s') hs h1).le⟩
    · omega
    · exact Or.inr ⟨h1.le, (radix_lt (b' := s) hs' h1).le⟩
  · obtain ⟨j, s, ⟨-, hs⟩, rfl⟩ := mem_rel1.mp ht
    obtain ⟨j', s', ⟨-, hs'⟩, rfl⟩ := mem_rel1.mp ht'
    dsimp only
    rcases lt_trichotomy j j' with h1 | rfl | h1
    · exact Or.inl ⟨(radix_lt (b' := s') hs h1).le, h1.le⟩
    · omega
    · exact Or.inr ⟨(radix_lt (b' := s) hs' h1).le, h1.le⟩
  · obtain ⟨j, -, rfl⟩ := mem_rel2.mp ht
    obtain ⟨j', -, rfl⟩ := mem_rel2.mp ht'
    dsimp only
    omega
  · obtain ⟨j, -, rfl⟩ := mem_rel3.mp ht
    obtain ⟨j', -, rfl⟩ := mem_rel3.mp ht'
    dsimp only
    omega
  · rcases mem_rel4.mp ht with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ <;>
      rcases mem_rel4.mp ht' with ⟨j', hj', rfl⟩ | ⟨j', hj', rfl⟩ <;> dsimp only <;> omega
  · rcases mem_rel5.mp ht with ⟨j, -, rfl⟩ | ⟨j, s, ⟨-, hs⟩, rfl⟩ <;>
      rcases mem_rel5.mp ht' with ⟨j', -, rfl⟩ | ⟨j', s', ⟨-, hs'⟩, rfl⟩
    · dsimp only
      omega
    · simp [ch] at h
    · simp [ch] at h
    · dsimp only
      omega

/-- The fan-in hub as a chain graph with two chains per relation. -/
abbrev graph (k r : ℕ) : ChainGraph ℕ ℕ 2 := SixDomains.graph ch (ch_chain k r)

lemma card_rel (k r : ℕ) :
    (rel k r 0).card = k * r ∧ (rel k r 1).card = k * r ∧ (rel k r 2).card = k ∧
    (rel k r 3).card = k ∧ (rel k r 4).card = k + k ∧ (rel k r 5).card = k + k * 8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [rel]
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨-, h2⟩ := radix_inj hx.2 hy.2 (by rw [hxy.1] at hxy; exact hxy.2)
    exact Prod.ext hxy.1 h2
  · simp only [rel]
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨-, h2⟩ := radix_inj hx.2 hy.2 (by rw [hxy.2] at hxy; exact hxy.1)
    exact Prod.ext hxy.2 h2
  · simp only [rel]
    rw [Finset.card_image_of_injective _ (fun a b h => by simp only [Prod.mk.injEq] at h; omega),
      Finset.card_range]
  · simp only [rel]
    rw [Finset.card_image_of_injective _ (fun a b h => by simp only [Prod.mk.injEq] at h; omega),
      Finset.card_range]
  · simp only [rel]
    rw [Grid.card_union_disj,
      Finset.card_image_of_injective _ (fun a b h => by simp only [Prod.mk.injEq] at h; omega),
      Finset.card_image_of_injective _ (fun a b h => by simp only [Prod.mk.injEq] at h; omega),
      Finset.card_range]
    intro t ht t' ht' he
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨j', -, rfl⟩ := Finset.mem_image.mp ht'
    simp only [Prod.mk.injEq] at he
    omega
  · simp only [rel]
    rw [Grid.card_union_disj,
      Finset.card_image_of_injective _ (fun a b h => by simp only [Prod.mk.injEq] at h; omega),
      Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
    · intro x hx y hy hxy
      simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
      simp only [Prod.mk.injEq] at hxy
      exact Prod.ext hxy.2 (by omega)
    · intro t ht t' ht' he
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp ht'
      simp only [Prod.mk.injEq] at he
      omega

/-- `N`, the fan-in hub's tuples: `(2 r + 13) k`. -/
theorem card_N (k r : ℕ) : (graph k r).E.card = (2 * r + 13) * k := by
  change (E (rel k r)).card = _
  rw [card_E]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := card_rel k r
  rw [h0, h1, h2, h3, h4, h5]
  ring

lemma indeg_eq' (k r v : ℕ) :
    (graph k r).indeg v = ((rel k r ((v % 6 + 5) % 6)).filter (fun t => t.2 = v / 6)).card :=
  SixDomains.indeg_eq v

/-- A value `u = j` has in-degree 9: the hub and its eight private
in-neighbours. -/
lemma indeg_alpha {k r j : ℕ} (hj : j < k) : (graph k r).indeg (6 * j) = 9 := by
  rw [indeg_eq']
  have e1 : ((6 * j) % 6 + 5) % 6 = 5 := by omega
  have e2 : (6 * j) / 6 = j := by omega
  rw [e1, e2]
  have hset : (rel k r 5).filter (fun t => t.2 = j) =
      {(0, j)} ∪ (range 8).image (fun s => (1 + 8 * j + s, j)) := by
    ext t
    rw [Finset.mem_filter, mem_rel5, Finset.mem_union, Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro ⟨⟨j', -, rfl⟩ | ⟨j', s, ⟨-, hs⟩, rfl⟩, h⟩ <;> simp only at h <;> subst h
      · exact Or.inl rfl
      · exact Or.inr ⟨s, Finset.mem_range.mpr hs, rfl⟩
    · rintro (rfl | ⟨s, hs, rfl⟩)
      · exact ⟨Or.inl ⟨j, hj, rfl⟩, rfl⟩
      · exact ⟨Or.inr ⟨j, s, ⟨hj, Finset.mem_range.mp hs⟩, rfl⟩, rfl⟩
  rw [hset, Grid.card_union_disj, Finset.card_singleton,
    Finset.card_image_of_injective _ (fun a b h => by simp only [Prod.mk.injEq] at h; omega),
    Finset.card_range]
  intro t ht t' ht' he
  rw [Finset.mem_singleton] at ht
  subst ht
  obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp ht'
  simp only [Prod.mk.injEq] at he
  omega

/-- The hub has in-degree at least `k`. -/
lemma indeg_hub (k r : ℕ) : k ≤ (graph k r).indeg 5 := by
  rw [indeg_eq']
  have hsub : (range k).image (fun j => (j, 0)) ⊆
      (rel k r ((5 % 6 + 5) % 6)).filter (fun t => t.2 = 5 / 6) := by
    intro t ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_filter.mpr ⟨mem_rel4.mpr (Or.inl ⟨j, Finset.mem_range.mp hj, rfl⟩), rfl⟩
  calc k = ((range k).image (fun j => ((j, 0) : ℕ × ℕ))).card := by
        rw [Finset.card_image_of_injective _
          (fun a b h => by simp only [Prod.mk.injEq] at h; exact h.1), Finset.card_range]
    _ ≤ _ := Finset.card_le_card hsub

/-- Every value other than the `u = j` and the hub has in-degree at most `r`
or one. -/
lemma indeg_small {k r y : ℕ} (hr : 1 ≤ r) (hy : ¬ (y % 6 = 0 ∧ y / 6 < k)) (h5 : y ≠ 5) :
    (graph k r).indeg y ≤ r := by
  rw [indeg_eq']
  obtain ⟨d, hd⟩ : ∃ d, y % 6 = d := ⟨_, rfl⟩
  have hd6 : d < 6 := hd ▸ Nat.mod_lt _ (by norm_num)
  rw [hd]
  interval_cases d
  · simp only [Nat.reduceAdd, Nat.reduceMod]
    have : (rel k r 5).filter (fun t => t.2 = y / 6) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro t ht htx
      rcases mem_rel5.mp ht with ⟨j, hj, rfl⟩ | ⟨j, s, ⟨hj, -⟩, rfl⟩ <;>
      · simp only at htx
        exact hy ⟨hd, by omega⟩
    rw [this, Finset.card_empty]
    omega
  · simp only [Nat.reduceAdd, Nat.reduceMod]
    refine le_trans ?_ hr
    rw [Finset.card_le_one]
    intro t ht t' ht'
    rw [Finset.mem_filter] at ht ht'
    obtain ⟨⟨j, s, ⟨-, hs⟩, rfl⟩, h1⟩ := And.intro (mem_rel0.mp ht.1) ht.2
    obtain ⟨⟨j', s', ⟨-, hs'⟩, rfl⟩, h1'⟩ := And.intro (mem_rel0.mp ht'.1) ht'.2
    simp only at h1 h1'
    obtain ⟨e1, e2⟩ := radix_inj hs hs' (h1.trans h1'.symm)
    rw [e1, e2]
  · simp only [Nat.reduceAdd, Nat.reduceMod]
    apply card_le_of_injOn' (fun t => t.1 % r)
    · intro t _
      exact Nat.mod_lt _ (by omega)
    · intro t ht t' ht' he
      rw [Finset.mem_filter] at ht ht'
      obtain ⟨⟨j, s, ⟨-, hs⟩, rfl⟩, h1⟩ := And.intro (mem_rel1.mp ht.1) ht.2
      obtain ⟨⟨j', s', ⟨-, hs'⟩, rfl⟩, h1'⟩ := And.intro (mem_rel1.mp ht'.1) ht'.2
      simp only at h1 h1' he
      rw [radix_mod hs, radix_mod hs'] at he
      have e1 : j = j' := h1.trans h1'.symm
      rw [e1, he]
  · simp only [Nat.reduceAdd, Nat.reduceMod]
    refine le_trans ?_ hr
    rw [Finset.card_le_one]
    intro t ht t' ht'
    rw [Finset.mem_filter] at ht ht'
    obtain ⟨⟨j, -, rfl⟩, h1⟩ := And.intro (mem_rel2.mp ht.1) ht.2
    obtain ⟨⟨j', -, rfl⟩, h1'⟩ := And.intro (mem_rel2.mp ht'.1) ht'.2
    simp only at h1 h1'
    rw [h1.trans h1'.symm]
  · simp only [Nat.reduceAdd, Nat.reduceMod]
    refine le_trans ?_ hr
    rw [Finset.card_le_one]
    intro t ht t' ht'
    rw [Finset.mem_filter] at ht ht'
    obtain ⟨⟨j, -, rfl⟩, h1⟩ := And.intro (mem_rel3.mp ht.1) ht.2
    obtain ⟨⟨j', -, rfl⟩, h1'⟩ := And.intro (mem_rel3.mp ht'.1) ht'.2
    simp only at h1 h1'
    have : j = j' := by omega
    rw [this]
  · simp only [Nat.reduceAdd, Nat.reduceMod]
    refine le_trans ?_ hr
    rw [Finset.card_le_one]
    intro t ht t' ht'
    rw [Finset.mem_filter] at ht ht'
    have hy0 : y / 6 ≠ 0 := by omega
    rcases mem_rel4.mp ht.1 with ⟨j, -, rfl⟩ | ⟨j, -, rfl⟩ <;>
      rcases mem_rel4.mp ht'.1 with ⟨j', -, rfl⟩ | ⟨j', -, rfl⟩ <;>
      · have h1 := ht.2
        have h1' := ht'.2
        simp only at h1 h1'
        first
        | omega
        | (have : j = j' := by omega
           rw [this])

/-- The order of the in-degree split is increasing in in-degree. -/
abbrev Rising (k r : ℕ) (o1 : ℕ → ℕ) : Prop :=
  ChainGraph.MonoOn ((graph k r).highIn 8) (graph k r).indeg o1

lemma alpha_mem_high {k r j : ℕ} (hr : 1 ≤ r) (hj : j < k) : 6 * j ∈ (graph k r).highIn 8 := by
  unfold ChainGraph.highIn
  rw [Finset.mem_filter, indeg_alpha hj]
  refine ⟨?_, by norm_num⟩
  unfold ChainGraph.support
  have hm : (6 * j, 6 * (j * r) + 1) ∈ E (rel k r) :=
    mem_E_of (i := 0) (a := j) (b := j * r + 0) (by norm_num)
      (mem_rel0.mpr ⟨j, 0, ⟨hj, hr⟩, rfl⟩)
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hm, rfl⟩)

lemma hub_mem_high {k r : ℕ} (hk : 10 ≤ k) : 5 ∈ (graph k r).highIn 8 := by
  unfold ChainGraph.highIn
  rw [Finset.mem_filter]
  refine ⟨?_, le_trans (by omega) (indeg_hub k r)⟩
  unfold ChainGraph.support
  have hm : ((5 : ℕ), 6 * 0) ∈ E (rel k r) :=
    mem_E_of (i := 5) (a := 0) (b := 0) (by norm_num) (mem_rel5.mpr (Or.inl ⟨0, by omega, rfl⟩))
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hm, rfl⟩)

/-- When the in-degree split reaches `u = j` in increasing in-degree, every
tuple out of a value other than another `u` is live. -/
lemma live1_of {k r : ℕ} (hk : 10 ≤ k) (hr : 1 ≤ r) (hr2 : r ≤ 2) {nf : Bool} {o1 : ℕ → ℕ}
    (ho1 : Rising k r o1) {j : ℕ} (hj : j < k) {e : ℕ × ℕ} (he : e ∈ E (rel k r))
    (h1 : e.1 % 6 = 0 → e.1 = 6 * j) : e ∈ (graph k r).live1 8 nf o1 (6 * j) := by
  rw [(graph k r).mem_live1]
  refine ⟨he, fun ⟨hθ, hlt, _⟩ => ?_⟩
  by_cases hh : e.1 = 5
  · have hmono := ho1.2 e.1 (hh ▸ hub_mem_high hk) (6 * j) (alpha_mem_high hr hj) hlt
    rw [indeg_alpha hj] at hmono
    have := indeg_hub k r
    rw [← hh] at this
    omega
  · by_cases ha : e.1 % 6 = 0 ∧ e.1 / 6 < k
    · rw [h1 ha.1] at hlt
      exact lt_irrefl _ hlt
    · have := indeg_small hr ha hh
      omega

/-- In increasing in-degree, each `u = j` is charged at least `2 k`: its
product lists the hub's `k` in-neighbours and their tuples. -/
lemma product_ge {k r : ℕ} (hk : 10 ≤ k) (hr : 1 ≤ r) (hr2 : r ≤ 2) {nf : Bool}
    (hnf : nf = true → 2 ≤ r) {o1 : ℕ → ℕ} (ho1 : Rising k r o1) {j : ℕ} (hj : j < k) :
    2 * k ≤ ChainGraph.productSize ((graph k r).live1 8 nf o1 (6 * j))
      ((graph k r).targets1 8 nf o1 (6 * j)) ((graph k r).backs1 8 nf o1 (6 * j)) := by
  have LV : ∀ {e : ℕ × ℕ}, e ∈ E (rel k r) → (e.1 % 6 = 0 → e.1 = 6 * j) →
      e ∈ (graph k r).live1 8 nf o1 (6 * j) := fun he h1 => live1_of hk hr hr2 ho1 hj he h1
  have t01 : (6 * j, 6 * (j * r) + 1) ∈ E (rel k r) :=
    mem_E_of (i := 0) (a := j) (b := j * r + 0) (by norm_num) (mem_rel0.mpr ⟨j, 0, ⟨hj, hr⟩, rfl⟩)
  have t12 : (6 * (j * r) + 1, 6 * j + 2) ∈ E (rel k r) :=
    mem_E_of (i := 1) (a := j * r + 0) (b := j) (by norm_num)
      (mem_rel1.mpr ⟨j, 0, ⟨hj, hr⟩, rfl⟩)
  have t23 : (6 * j + 2, 6 * j + 3) ∈ E (rel k r) :=
    mem_E_of (i := 2) (a := j) (b := j) (by norm_num) (mem_rel2.mpr ⟨j, hj, rfl⟩)
  have t34 : (6 * j + 3, 6 * (k + j) + 4) ∈ E (rel k r) :=
    mem_E_of (i := 3) (a := j) (b := k + j) (by norm_num) (mem_rel3.mpr ⟨j, hj, rfl⟩)
  have t45 : (6 * (k + j) + 4, 6 * (1 + 8 * j) + 5) ∈ E (rel k r) :=
    mem_E_of (i := 4) (a := k + j) (b := 1 + 8 * j) (by norm_num)
      (mem_rel4.mpr (Or.inr ⟨j, hj, rfl⟩))
  have t50 : (6 * (1 + 8 * j) + 5, 6 * j) ∈ E (rel k r) :=
    mem_E_of (i := 5) (a := 1 + 8 * j + 0) (b := j) (by norm_num)
      (mem_rel5.mpr (Or.inr ⟨j, 0, ⟨hj, by norm_num⟩, rfl⟩))
  have thub : ((5 : ℕ), 6 * j) ∈ E (rel k r) :=
    mem_E_of (i := 5) (a := 0) (b := j) (by norm_num) (mem_rel5.mpr (Or.inl ⟨j, hj, rfl⟩))
  have tx4 : ∀ j' < k, (6 * j' + 4, (5 : ℕ)) ∈ E (rel k r) := fun j' hj' =>
    mem_E_of (i := 4) (a := j') (b := 0) (by norm_num) (mem_rel4.mpr (Or.inl ⟨j', hj', rfl⟩))
  have hthin : ¬ (graph k r).FatIn (6 * j, 6 * (j * r) + 1) := by
    rintro ⟨e', he', h2, hne, -⟩
    have hr0 := raw_mem (a := e'.1) (b := e'.2) he'
    have hd0 := dom_step (a := e'.1) (b := e'.2) he'
    simp only at h2 hne
    rw [h2] at hr0 hd0
    have hx : e'.1 % 6 = 0 := by omega
    have e3 : (6 * (j * r) + 1) / 6 = j * r := by omega
    rw [hx, e3] at hr0
    obtain ⟨j', s', ⟨-, hs'⟩, h'⟩ := mem_rel0.mp hr0
    simp only [Prod.mk.injEq] at h'
    obtain ⟨e4, -⟩ := radix_inj (a := j') (a' := j) (b := s') (b' := 0) hs' hr (by omega)
    exact hne (by omega)
  have hfat : nf = true → (graph k r).FatOut (6 * j, 6 * (j * r) + 1) := by
    intro h
    have h2 := hnf h
    have hm : (6 * j, 6 * (j * r + 1) + 1) ∈ E (rel k r) :=
      mem_E_of (i := 0) (a := j) (b := j * r + 1) (by norm_num)
        (mem_rel0.mpr ⟨j, 1, ⟨hj, by omega⟩, rfl⟩)
    exact ⟨_, hm, rfl, by simp only; omega, rfl⟩
  have hv0 : 6 * (j * r) + 1 ∈ (graph k r).targets1 8 nf o1 (6 * j) :=
    (graph k r).mem_targets1.mpr ⟨LV t01 (fun _ => rfl), hthin, hfat⟩
  have hhub : 5 ∈ (graph k r).backs1 8 nf o1 (6 * j) :=
    (graph k r).mem_backs1.mpr (LV thub (by omega))
  have hp : 6 * (1 + 8 * j) + 5 ∈ (graph k r).backs1 8 nf o1 (6 * j) :=
    (graph k r).mem_backs1.mpr (LV t50 (by omega))
  have hz : 6 * j + 3 ∈ ChainGraph.meetZ ((graph k r).live1 8 nf o1 (6 * j))
      ((graph k r).targets1 8 nf o1 (6 * j)) ((graph k r).backs1 8 nf o1 (6 * j)) := by
    unfold ChainGraph.meetZ
    rw [Finset.mem_inter, ChainGraph.mem_fwd1, ChainGraph.mem_bwd1]
    exact ⟨⟨6 * j + 2, ChainGraph.mem_fwd1.mpr ⟨_, hv0, LV t12 (by omega)⟩, LV t23 (by omega)⟩,
      ⟨6 * (k + j) + 4, ChainGraph.mem_bwd1.mpr ⟨_, hp, LV t45 (by omega)⟩, LV t34 (by omega)⟩⟩
  have hne : ChainGraph.meetZ ((graph k r).live1 8 nf o1 (6 * j))
      ((graph k r).targets1 8 nf o1 (6 * j)) ((graph k r).backs1 8 nf o1 (6 * j)) ≠ ∅ :=
    Finset.ne_empty_of_mem hz
  have hinj : Function.Injective (fun j' : ℕ => 6 * j' + 4) := fun a b h => by
    simp only at h
    omega
  have hB1 : k ≤ (ChainGraph.bwd1 ((graph k r).live1 8 nf o1 (6 * j))
      ((graph k r).backs1 8 nf o1 (6 * j))).card := by
    have hsub : (range k).image (fun j' => 6 * j' + 4) ⊆ ChainGraph.bwd1
        ((graph k r).live1 8 nf o1 (6 * j)) ((graph k r).backs1 8 nf o1 (6 * j)) := by
      intro x hx
      obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hx
      exact ChainGraph.mem_bwd1.mpr ⟨5, hhub, LV (tx4 j' (Finset.mem_range.mp hj')) (by omega)⟩
    calc k = ((range k).image (fun j' => 6 * j' + 4)).card := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
      _ ≤ _ := Finset.card_le_card hsub
  have hEB : k ≤ (((graph k r).live1 8 nf o1 (6 * j)).filter
      (fun e => e.2 ∈ (graph k r).backs1 8 nf o1 (6 * j))).card := by
    have hsub : (range k).image (fun j' => (6 * j' + 4, (5 : ℕ))) ⊆
        ((graph k r).live1 8 nf o1 (6 * j)).filter
          (fun e => e.2 ∈ (graph k r).backs1 8 nf o1 (6 * j)) := by
      intro e he
      obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp he
      exact Finset.mem_filter.mpr ⟨LV (tx4 j' (Finset.mem_range.mp hj')) (by omega), hhub⟩
    calc k = ((range k).image (fun j' => (6 * j' + 4, (5 : ℕ)))).card := by
          rw [Finset.card_image_of_injective _ (fun a b h => by
            simp only [Prod.mk.injEq] at h
            omega), Finset.card_range]
      _ ≤ _ := Finset.card_le_card hsub
  rw [ChainGraph.productSize_of_ne hne]
  omega

/-- The in-degree split's charge at `u`. -/
noncomputable def prod1 (k r : ℕ) (nf : Bool) (o1 : ℕ → ℕ) (u : ℕ) : ℕ :=
  ChainGraph.productSize ((graph k r).live1 8 nf o1 u) ((graph k r).targets1 8 nf o1 u)
    ((graph k r).backs1 8 nf o1 u)

lemma phase1_eq (k r : ℕ) (nf : Bool) (o1 : ℕ → ℕ) :
    (graph k r).phase1 8 nf o1 = ∑ u ∈ (graph k r).highIn 8, prod1 k r nf o1 u := rfl

/-- In increasing in-degree the in-degree split alone is charged at least
`2 k^2`. -/
theorem phase1_ge {k r : ℕ} (hk : 10 ≤ k) (hr : 1 ≤ r) (hr2 : r ≤ 2) {nf : Bool}
    (hnf : nf = true → 2 ≤ r) {o1 : ℕ → ℕ} (ho1 : Rising k r o1) :
    2 * k * k ≤ (graph k r).phase1 8 nf o1 := by
  have hsub : (range k).image (fun j => 6 * j) ⊆ (graph k r).highIn 8 := by
    intro u hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
    exact alpha_mem_high hr (Finset.mem_range.mp hj)
  have himg : ∑ u ∈ (range k).image (fun j => 6 * j), prod1 k r nf o1 u =
      ∑ j ∈ range k, prod1 k r nf o1 (6 * j) :=
    Finset.sum_image (fun a _ b _ h => by omega)
  have hsum : ∑ u ∈ (range k).image (fun j => 6 * j), prod1 k r nf o1 u ≤
      ∑ u ∈ (graph k r).highIn 8, prod1 k r nf o1 u :=
    Finset.sum_le_sum_of_subset hsub
  have hlow : ∑ _j ∈ range k, 2 * k ≤ ∑ j ∈ range k, prod1 k r nf o1 (6 * j) :=
    Finset.sum_le_sum (fun j hj => product_ge hk hr hr2 hnf ho1 (Finset.mem_range.mp hj))
  have hconst : ∑ _j ∈ range k, 2 * k = 2 * k * k := by
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring
  rw [phase1_eq]
  omega

/-- R4 (`r = 1`) and R6 (`r = 2` with the near-end rule): in increasing
in-degree, at threshold `4 W = 8` with `W = 2` chains per relation, the split
value is at least `2 k^2` against `N = (2 r + 13) k`, whatever the later
orders. -/
theorem fanin_split_ge {k r : ℕ} (hk : 10 ≤ k) (hr : 1 ≤ r) (hr2 : r ≤ 2) {nf : Bool}
    (hnf : nf = true → 2 ≤ r) {o1 : ℕ → ℕ} (ho1 : Rising k r o1) (o2 pos pos' : ℕ → ℕ) :
    2 * k * k ≤ (graph k r).splitValue 8 nf o1 o2 pos pos' :=
  le_trans (phase1_ge hk hr hr2 hnf ho1) ((graph k r).phase1_le_splitValue 8 nf o1 o2 pos pos')

/-- R4 and R6 refuted: no constant `C` bounds the split value in increasing
in-degree by `C N` on the fan-in hub, at width two. -/
theorem fanin_not_linear {r : ℕ} (hr : 1 ≤ r) (hr2 : r ≤ 2) {nf : Bool}
    (hnf : nf = true → 2 ≤ r) :
    ¬ ∃ C : ℕ, ∀ k, 10 ≤ k → ∀ o1, Rising k r o1 → ∀ o2 pos pos',
      (graph k r).splitValue 8 nf o1 o2 pos pos' ≤ C * (graph k r).E.card := by
  rintro ⟨C, hC⟩
  have hk : 10 ≤ 9 * C + 10 := by omega
  obtain ⟨o1, ho1⟩ := exists_monoOn ((graph (9 * C + 10) r).highIn 8) (graph (9 * C + 10) r).indeg
  have h1 := hC (9 * C + 10) hk o1 ho1 o1 o1 o1
  have h2 := fanin_split_ge hk hr hr2 hnf ho1 o1 o1 o1
  rw [card_N] at h1
  have h3 : 2 * (9 * C + 10) * (9 * C + 10) ≤ (C * (2 * r + 13)) * (9 * C + 10) := by
    calc 2 * (9 * C + 10) * (9 * C + 10) ≤ _ := le_trans h2 h1
      _ = (C * (2 * r + 13)) * (9 * C + 10) := by ring
  have h4 := Nat.le_of_mul_le_mul_right h3 (by omega)
  have h5 : C * (2 * r + 13) ≤ C * 17 := Nat.mul_le_mul_left C (by omega)
  omega

end FanIn

end BaseMonoidLattice
