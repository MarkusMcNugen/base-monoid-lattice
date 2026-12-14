/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.CaseCPairs
public import BaseMonoidLattice.GreedyCover
public import BaseMonoidLattice.SixDomains

/-!
# No bound per holder on the case (c) pairs

`docs/MULTI_BASE_LATTICE.md`, O4. Holder `0` of rest start `0` steps through first step `0` along
a run of `R1` to the two-step values `t (2 W + 1)`, `t < q`, each the only way in for meeting
value `t`, which `2 W` more holders `priv W t k` of the same rest start reach through two-step
values of their own (`H`, `priv`, `r0` to `r5`, `rel`). Every relation is one chain but `R1`,
which is two (`coveredBy_r1`, `maxWidth_le`), so for `W ≥ 2` each pair `(t, 0)` is in case (c)
through its `2 W + 1` users (`caseC_iff`). Under any cover keeping each holder's two first tuples
in one chain and the rest start's tuples in one, as the checker's greedy cover does
(`greedyCh_r0`, `greedyCh_r5`), the separated pairs are holder `0` with each meeting value and each
private holder with its own (`mem_sepPairs_iff`, `sepPairs_eq`): holder `0` sits in `q` of them
(`card_pairs_zero`), more than any bound (`no_bound_per_holder`), while they total `(2 W + 1) q`
(`card_sepPairs`) against `N = 10 W q + 3 q + 4` tuples (`card_rel`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace PerHolder

open FlatCycles CaseCPairs Greedy

/-- The holders: `0`, then `2 W` per meeting value. -/
def H (W q : ℕ) : ℕ := 1 + 2 * W * q

/-- Meeting value `t`'s `k`-th private holder. -/
def priv (W t k : ℕ) : ℕ := 1 + (t * (2 * W) + k)

/-- From holders to first steps: holder `h` to its first step `2 h` and the dead end `2 h + 1`. -/
def r0 (W q : ℕ) : Finset (ℕ × ℕ) :=
  (range (H W q) ×ˢ range 2).image (fun x => (x.1, 2 * x.1 + x.2))

/-- From first steps to two-step values: holder `0`'s first step along the run of the two-step
values `t (2 W + 1)`, and each private holder's first step to a two-step value of its own. -/
def r1 (W q : ℕ) : Finset (ℕ × ℕ) :=
  (range q).image (fun t => (0, t * (2 * W + 1))) ∪
    (range q ×ˢ range (2 * W)).image
      (fun x => (2 * priv W x.1 x.2, x.1 * (2 * W + 1) + (1 + x.2)))

/-- From two-step values to meeting values: the `2 W + 1` two-step values from `t (2 W + 1)` into
meeting value `t`. -/
def r2 (W q : ℕ) : Finset (ℕ × ℕ) :=
  (range q ×ˢ range (2 * W + 1)).image (fun x => (x.1 * (2 * W + 1) + x.2, x.1))

/-- From meeting values to `x4` values: every meeting value to `x4 = 0`. -/
def r3 (q : ℕ) : Finset (ℕ × ℕ) := (range q).image (fun t => (t, 0))

/-- From `x4` values to rest starts: `x4 = 0` to rest start `0`. -/
def r4 : Finset (ℕ × ℕ) := {(0, 0)}

/-- From rest starts to holders: rest start `0` to every holder. -/
def r5 (W q : ℕ) : Finset (ℕ × ℕ) := (range (H W q)).image (fun h => (0, h))

/-- The family's six relations, `R0` to `R5`. -/
def rel (W q : ℕ) : ℕ → Finset (ℕ × ℕ)
  | 0 => r0 W q
  | 1 => r1 W q
  | 2 => r2 W q
  | 3 => r3 q
  | 4 => r4
  | 5 => r5 W q
  | _ => ∅

variable {W q : ℕ}

lemma mem_r0 {x y : ℕ} : (x, y) ∈ r0 W q ↔ x < H W q ∧ (y = 2 * x ∨ y = 2 * x + 1) := by
  unfold r0
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨p, e⟩, he, h⟩
    simp only [Finset.mem_product, Finset.mem_range] at he
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨he.1, by omega⟩
  · rintro ⟨hx, hy⟩
    refine ⟨(x, y - 2 * x), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hx,
      Finset.mem_range.mpr (by omega)⟩, Prod.ext rfl ?_⟩
    dsimp only
    omega

lemma priv_inj {t t' k k' : ℕ} (hk : k < 2 * W) (hk' : k' < 2 * W)
    (h : priv W t k = priv W t' k') : t = t' ∧ k = k' := by
  unfold priv at h
  exact radix_inj hk hk' (by omega)

lemma priv_lt {t k : ℕ} (ht : t < q) (hk : k < 2 * W) : priv W t k < H W q := by
  unfold priv H
  have h1 : (t + 1) * (2 * W) ≤ q * (2 * W) := Nat.mul_le_mul_right _ (by omega)
  have h2 : 2 * W * q = q * (2 * W) := by ring
  rw [Nat.add_mul, one_mul] at h1
  omega

lemma H_two (hW : 0 < W) (hq : 0 < q) : 2 ≤ H W q := by
  unfold H
  have : 0 < 2 * W * q := Nat.mul_pos (by omega) hq
  omega

/-- Every holder other than `0` is a private holder. -/
lemma holder_cases (hW : 0 < W) {h : ℕ} (hh : h < H W q) :
    h = 0 ∨ ∃ t < q, ∃ k < 2 * W, h = priv W t k := by
  rcases Nat.eq_zero_or_pos h with rfl | hpos
  · exact Or.inl rfl
  · right
    have h2W : 0 < 2 * W := by omega
    have e := Nat.div_add_mod (h - 1) (2 * W)
    refine ⟨(h - 1) / (2 * W), ?_, (h - 1) % (2 * W), Nat.mod_lt _ h2W, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul h2W]
      unfold H at hh
      have : 2 * W * q = q * (2 * W) := by ring
      omega
    · unfold priv
      rw [Nat.mul_comm ((h - 1) / (2 * W))]
      omega

lemma mem_r1 {x y : ℕ} : (x, y) ∈ r1 W q ↔ (x = 0 ∧ ∃ t < q, y = t * (2 * W + 1)) ∨
    ∃ t < q, ∃ k < 2 * W, x = 2 * priv W t k ∧ y = t * (2 * W + 1) + (1 + k) := by
  unfold r1
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro (⟨t, ht, h⟩ | ⟨⟨t, k⟩, hx, h⟩)
    · simp only [Prod.mk.injEq] at h
      exact Or.inl ⟨h.1.symm, t, Finset.mem_range.mp ht, h.2.symm⟩
    · simp only [Finset.mem_product, Finset.mem_range] at hx
      simp only [Prod.mk.injEq] at h
      exact Or.inr ⟨t, hx.1, k, hx.2, h.1.symm, h.2.symm⟩
  · rintro (⟨rfl, t, ht, rfl⟩ | ⟨t, ht, k, hk, rfl, rfl⟩)
    · exact Or.inl ⟨t, Finset.mem_range.mpr ht, rfl⟩
    · exact Or.inr ⟨(t, k), by simp [ht, hk], rfl⟩

lemma mem_r2 {x y : ℕ} : (x, y) ∈ r2 W q ↔ y < q ∧ ∃ c < 2 * W + 1, x = y * (2 * W + 1) + c := by
  unfold r2
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨t, c⟩, hx, h⟩
    simp only [Finset.mem_product, Finset.mem_range] at hx
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hx.1, c, hx.2, rfl⟩
  · rintro ⟨hy, c, hc, rfl⟩
    exact ⟨(y, c), by simp [hy, hc], rfl⟩

lemma mem_r3 {x y : ℕ} : (x, y) ∈ r3 q ↔ x < q ∧ y = 0 := by
  unfold r3
  rw [Finset.mem_image]
  constructor
  · rintro ⟨t, ht, h⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Finset.mem_range.mp ht, rfl⟩
  · rintro ⟨hx, hy⟩
    subst y
    exact ⟨x, Finset.mem_range.mpr hx, rfl⟩

lemma mem_r4 {x y : ℕ} : (x, y) ∈ r4 ↔ x = 0 ∧ y = 0 := by
  unfold r4
  rw [Finset.mem_singleton, Prod.mk.injEq]

lemma mem_r5 {x y : ℕ} : (x, y) ∈ r5 W q ↔ x = 0 ∧ y < H W q := by
  unfold r5
  rw [Finset.mem_image]
  constructor
  · rintro ⟨h, hh, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨rfl, Finset.mem_range.mp hh⟩
  · rintro ⟨hx, hy⟩
    subst x
    exact ⟨y, Finset.mem_range.mpr hy, rfl⟩

lemma isChain_r0 : IsChain' (r0 W q) := by
  intro p hp p' hp'
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := p'
  obtain ⟨-, hy⟩ := mem_r0.mp hp
  obtain ⟨-, hy'⟩ := mem_r0.mp hp'
  unfold Comparable
  dsimp only
  omega

lemma isChain_r2 : IsChain' (r2 W q) := by
  intro p hp p' hp'
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := p'
  obtain ⟨-, c, hc, rfl⟩ := mem_r2.mp hp
  obtain ⟨-, c', hc', rfl⟩ := mem_r2.mp hp'
  unfold Comparable
  dsimp only
  rcases lt_trichotomy y y' with h | rfl | h
  · have := radix_lt (b' := c') hc h
    exact Or.inl ⟨by omega, h.le⟩
  · rcases le_total c c' with h | h
    · exact Or.inl ⟨by omega, le_rfl⟩
    · exact Or.inr ⟨by omega, le_rfl⟩
  · have := radix_lt (b' := c) hc' h
    exact Or.inr ⟨by omega, h.le⟩

lemma isChain_r3 : IsChain' (r3 q) := by
  intro p hp p' hp'
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := p'
  obtain ⟨-, hy⟩ := mem_r3.mp hp
  obtain ⟨-, hy'⟩ := mem_r3.mp hp'
  unfold Comparable
  dsimp only
  omega

lemma isChain_r4 : IsChain' r4 := by
  intro p hp p' hp'
  rw [Finset.mem_singleton.mp hp, Finset.mem_singleton.mp hp']
  exact Or.inl ⟨le_rfl, le_rfl⟩

lemma isChain_r5 : IsChain' (r5 W q) := by
  intro p hp p' hp'
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := p'
  obtain ⟨hx, -⟩ := mem_r5.mp hp
  obtain ⟨hx', -⟩ := mem_r5.mp hp'
  unfold Comparable
  dsimp only
  omega

/-- `R1` is two chains: holder `0`'s run and the private steps. -/
lemma coveredBy_r1 : CoveredBy (r1 W q) 2 := by
  refine ⟨fun i => if i.val = 0 then (range q).image (fun t => (0, t * (2 * W + 1)))
    else (range q ×ˢ range (2 * W)).image
      (fun x => (2 * priv W x.1 x.2, x.1 * (2 * W + 1) + (1 + x.2))), fun p hp => ?_,
    fun i => ?_⟩
  · rcases Finset.mem_union.mp hp with h | h
    · exact Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, by simpa using h⟩
    · exact Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, by simpa using h⟩
  · dsimp only
    split_ifs with hi
    · intro p hp p' hp'
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨t', -, rfl⟩ := Finset.mem_image.mp hp'
      unfold Comparable
      dsimp only
      rcases le_total t t' with h | h
      · exact Or.inl ⟨le_rfl, Nat.mul_le_mul_right _ h⟩
      · exact Or.inr ⟨le_rfl, Nat.mul_le_mul_right _ h⟩
    · intro p hp p' hp'
      obtain ⟨⟨t, k⟩, hx, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨⟨t', k'⟩, hx', rfl⟩ := Finset.mem_image.mp hp'
      simp only [Finset.mem_product, Finset.mem_range] at hx hx'
      unfold Comparable priv
      dsimp only
      rcases lt_trichotomy t t' with h | rfl | h
      · have h1 := radix_lt (B := 2 * W) (b' := k') hx.2 h
        have h2 := radix_lt (B := 2 * W + 1) (b' := 1 + k')
          (show 1 + k < 2 * W + 1 by omega) h
        exact Or.inl ⟨by omega, by omega⟩
      · rcases le_total k k' with h | h
        · exact Or.inl ⟨by omega, by omega⟩
        · exact Or.inr ⟨by omega, by omega⟩
      · have h1 := radix_lt (B := 2 * W) (b' := k) hx'.2 h
        have h2 := radix_lt (B := 2 * W + 1) (b' := 1 + k)
          (show 1 + k' < 2 * W + 1 by omega) h
        exact Or.inr ⟨by omega, by omega⟩

/-- Every relation is one chain but `R1`, two: the family is at most `2` wide. -/
theorem maxWidth_le : maxWidth (rel W q) ≤ 2 := by
  unfold maxWidth
  refine Finset.sup_le (fun j hj => ?_)
  have hj6 := Finset.mem_range.mp hj
  have one : ∀ {R : Finset (ℕ × ℕ)}, IsChain' R → width R ≤ 2 := fun {R} h =>
    (width_le ⟨fun _ : Fin 1 => R, fun _ hx => Finset.mem_biUnion.mpr
      ⟨0, Finset.mem_univ _, hx⟩, fun _ => h⟩).trans (by norm_num)
  interval_cases j
  · exact one isChain_r0
  · exact width_le coveredBy_r1
  · exact one isChain_r2
  · exact one isChain_r3
  · exact one isChain_r4
  · exact one isChain_r5

variable {ch : ℕ → ℕ × ℕ → ℕ}

/-- A holder's first tuple is fat once its two first tuples share a chain. -/
lemma fat_r0 (h0 : ∀ h < H W q, ch 0 (h, 2 * h) = ch 0 (h, 2 * h + 1)) {h : ℕ}
    (hh : h < H W q) : 2 ≤ outRun (rel W q) ch 0 (h, 2 * h) := by
  unfold outRun
  have hsub : ({(h, 2 * h), (h, 2 * h + 1)} : Finset (ℕ × ℕ)) ⊆ (r0 W q).filter
      (fun u => u.1 = (h, 2 * h).1 ∧ ch 0 u = ch 0 (h, 2 * h)) := by
    intro u hu
    rw [Finset.mem_insert, Finset.mem_singleton] at hu
    rw [Finset.mem_filter]
    rcases hu with rfl | rfl
    · exact ⟨mem_r0.mpr ⟨hh, Or.inl rfl⟩, rfl, rfl⟩
    · exact ⟨mem_r0.mpr ⟨hh, Or.inr rfl⟩, rfl, (h0 _ hh).symm⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair (fun e => by simp only [Prod.mk.injEq] at e; omega)] at hcard
  exact hcard

/-- `x4 = 0` has one tuple, so it is thin to rest start `0`. -/
lemma outRun_r4 : outRun (rel W q) ch 4 (0, 0) = 1 := by
  unfold outRun
  have e : (rel W q 4).filter (fun u => u.1 = (0, 0).1 ∧ ch 4 u = ch 4 (0, 0)) = {(0, 0)} := by
    ext u
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hu, -⟩
      exact Finset.mem_singleton.mp hu
    · rintro rfl
      exact ⟨Finset.mem_singleton_self _, rfl, rfl⟩
  rw [e, Finset.card_singleton]

/-- With the rest start's tuples in one chain, rest start `0` holds every holder, and no other
value holds any. -/
lemma mem_holders_iff (hW : 0 < W) (hq : 0 < q)
    (h5 : ∀ h < H W q, ∀ h' < H W q, ch 5 (0, h) = ch 5 (0, h')) {x5 v : ℕ} :
    v ∈ holders (rel W q) ch x5 ↔ x5 = 0 ∧ v < H W q := by
  rw [mem_holders]
  constructor
  · rintro ⟨h5', -, -⟩
    exact mem_r5.mp h5'
  · rintro ⟨hx5, hv⟩
    subst x5
    refine ⟨mem_r5.mpr ⟨rfl, hv⟩, ?_, ?_⟩
    · unfold inRun
      rw [Finset.card_eq_one]
      refine ⟨(0, v), Finset.ext (fun u => ?_)⟩
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hu, h2, -⟩
        obtain ⟨x, y⟩ := u
        change (x, y) ∈ r5 W q at hu
        obtain ⟨hx, -⟩ := mem_r5.mp hu
        dsimp only at h2
        rw [hx, h2]
      · rintro rfl
        exact ⟨mem_r5.mpr ⟨rfl, hv⟩, rfl, rfl⟩
    · have hH := H_two hW hq
      obtain ⟨v', hv', hne⟩ : ∃ v' < H W q, v' ≠ v := by
        rcases Nat.eq_zero_or_pos v with rfl | hpos
        · exact ⟨1, by omega, by omega⟩
        · exact ⟨0, by omega, by omega⟩
      unfold outRun
      have hsub : ({(0, v), (0, v')} : Finset (ℕ × ℕ)) ⊆ (r5 W q).filter
          (fun u => u.1 = (0, v).1 ∧ ch 5 u = ch 5 (0, v)) := by
        intro u hu
        rw [Finset.mem_insert, Finset.mem_singleton] at hu
        rw [Finset.mem_filter]
        rcases hu with rfl | rfl
        · exact ⟨mem_r5.mpr ⟨rfl, hv⟩, rfl, rfl⟩
        · exact ⟨mem_r5.mpr ⟨rfl, hv'⟩, rfl, h5 v' hv' v hv⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair (fun e => hne (Prod.mk.inj e).2.symm)] at hcard
      exact hcard

/-- Holder `0` reaches meeting value `z < q` through two-step value `z (2 W + 1)` alone. -/
lemma mem_witness_zero (hW : 0 < W) (hq : 0 < q)
    (h0 : ∀ h < H W q, ch 0 (h, 2 * h) = ch 0 (h, 2 * h + 1)) {z y2 : ℕ} :
    y2 ∈ witness (rel W q) ch 0 z ↔ z < q ∧ y2 = z * (2 * W + 1) := by
  rw [mem_witness]
  constructor
  · rintro ⟨y1, h0', -, h1, h2⟩
    change (0, y1) ∈ r0 W q at h0'
    change (y1, y2) ∈ r1 W q at h1
    change (y2, z) ∈ r2 W q at h2
    obtain ⟨-, hy1⟩ := mem_r0.mp h0'
    obtain ⟨hz, c, hc, hc2⟩ := mem_r2.mp h2
    rcases mem_r1.mp h1 with ⟨-, t, -, hy⟩ | ⟨t, -, k, -, hy, -⟩
    · subst hy
      obtain ⟨htz, -⟩ := radix_inj (B := 2 * W + 1) (b := 0) (by omega) hc
        (by omega : t * (2 * W + 1) + 0 = z * (2 * W + 1) + c)
      subst htz
      exact ⟨hz, rfl⟩
    · exfalso
      unfold priv at hy
      omega
  · rintro ⟨hz, hy⟩
    subst y2
    have hH := H_two hW hq
    exact ⟨0, mem_r0.mpr ⟨by omega, Or.inl rfl⟩, fat_r0 h0 (by omega),
      mem_r1.mpr (Or.inl ⟨rfl, z, hz, rfl⟩), mem_r2.mpr ⟨hz, 0, by omega, rfl⟩⟩

/-- Private holder `priv W t k` reaches meeting value `t` alone, through a two-step value of its
own. -/
lemma mem_witness_priv (h0 : ∀ h < H W q, ch 0 (h, 2 * h) = ch 0 (h, 2 * h + 1)) {t k z y2 : ℕ}
    (ht : t < q) (hk : k < 2 * W) :
    y2 ∈ witness (rel W q) ch (priv W t k) z ↔ z = t ∧ y2 = t * (2 * W + 1) + (1 + k) := by
  rw [mem_witness]
  constructor
  · rintro ⟨y1, h0', -, h1, h2⟩
    change (priv W t k, y1) ∈ r0 W q at h0'
    change (y1, y2) ∈ r1 W q at h1
    change (y2, z) ∈ r2 W q at h2
    obtain ⟨-, hy1⟩ := mem_r0.mp h0'
    obtain ⟨-, c, hc, hc2⟩ := mem_r2.mp h2
    rcases mem_r1.mp h1 with ⟨hy0, -⟩ | ⟨t', -, k', hk', hy, hy2⟩
    · exfalso
      unfold priv at hy1
      omega
    · have hpp : priv W t' k' = priv W t k := by omega
      obtain ⟨htt, hkk⟩ := priv_inj hk' hk hpp
      subst htt hkk
      subst hy2
      obtain ⟨hz, -⟩ := radix_inj (B := 2 * W + 1) (show 1 + k' < 2 * W + 1 by omega) hc hc2
      exact ⟨hz.symm, rfl⟩
  · rintro ⟨hz, hy⟩
    subst z
    subst y2
    have hp := priv_lt (W := W) ht hk
    exact ⟨2 * priv W t k, mem_r0.mpr ⟨hp, Or.inl rfl⟩, fat_r0 h0 hp,
      mem_r1.mpr (Or.inr ⟨t, ht, k, hk, rfl, rfl⟩), mem_r2.mpr ⟨ht, 1 + k, by omega, rfl⟩⟩

/-- The users of `(z, 0)`: holder `0` and meeting value `z`'s private holders. -/
lemma users_eq (hW : 0 < W) (hq : 0 < q)
    (h0 : ∀ h < H W q, ch 0 (h, 2 * h) = ch 0 (h, 2 * h + 1))
    (h5 : ∀ h < H W q, ∀ h' < H W q, ch 5 (0, h) = ch 5 (0, h')) {z : ℕ} (hz : z < q) :
    users (rel W q) ch z 0 = insert 0 ((range (2 * W)).image (priv W z)) := by
  ext v
  rw [mem_users, mem_holders_iff hW hq h5, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro ⟨⟨-, hv⟩, y2, hy2⟩
    rcases holder_cases hW hv with rfl | ⟨t, ht, k, hk, rfl⟩
    · exact Or.inl rfl
    · obtain ⟨hzt, -⟩ := (mem_witness_priv h0 ht hk).mp hy2
      subst hzt
      exact Or.inr ⟨k, Finset.mem_range.mpr hk, rfl⟩
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · have hH := H_two hW hq
      exact ⟨⟨rfl, by omega⟩, z * (2 * W + 1), (mem_witness_zero hW hq h0).mpr ⟨hz, rfl⟩⟩
    · have hk' := Finset.mem_range.mp hk
      exact ⟨⟨rfl, priv_lt hz hk'⟩, _, (mem_witness_priv h0 hz hk').mpr ⟨rfl, rfl⟩⟩

/-- For `W ≥ 2`, `(z, x5)` is in case (c) exactly when `x5 = 0` and `z < q`. -/
lemma caseC_iff (hW : 2 ≤ W) (hq : 0 < q)
    (h0 : ∀ h < H W q, ch 0 (h, 2 * h) = ch 0 (h, 2 * h + 1))
    (h5 : ∀ h < H W q, ∀ h' < H W q, ch 5 (0, h) = ch 5 (0, h')) {z x5 : ℕ} :
    CaseC (rel W q) ch z x5 ↔ x5 = 0 ∧ z < q := by
  have hW0 : 0 < W := by omega
  constructor
  · rintro ⟨⟨⟨t, ht, ht2, -, ht3⟩, -⟩, -, -⟩
    obtain ⟨x, y⟩ := t
    change (x, y) ∈ r4 at ht
    obtain ⟨hx, hy⟩ := mem_r4.mp ht
    subst hx hy
    change (z, 0) ∈ r3 q at ht3
    exact ⟨ht2.symm, (mem_r3.mp ht3).1⟩
  · rintro ⟨hx5, hz⟩
    subst x5
    have hU := users_eq hW0 hq h0 h5 hz
    have h0n : (0 : ℕ) ∉ (range (2 * W)).image (priv W z) := by
      intro h
      obtain ⟨k, -, hk⟩ := Finset.mem_image.mp h
      unfold priv at hk
      omega
    have hcardU : (users (rel W q) ch z 0).card = 2 * W + 1 := by
      rw [hU, Finset.card_insert_of_notMem h0n, Finset.card_image_of_injOn
        (fun k hk k' hk' e => (priv_inj (Finset.mem_range.mp (Finset.mem_coe.mp hk))
          (Finset.mem_range.mp (Finset.mem_coe.mp hk')) e).2), Finset.card_range]
    have hH := H_two hW0 hq
    refine ⟨⟨⟨(0, 0), Finset.mem_singleton_self _, rfl, outRun_r4, mem_r3.mpr ⟨hz, rfl⟩⟩,
      ⟨0, (mem_holders_iff hW0 hq h5).mpr ⟨rfl, by omega⟩⟩⟩, ?_, ?_⟩
    · rw [hcardU]
      have := maxWidth_le (W := W) (q := q)
      omega
    · rw [Finset.card_biUnion]
      intro v hv v' hv' hne
      rw [Function.onFun, Finset.disjoint_left]
      intro y hy hy'
      have hv2 := Finset.mem_coe.mp hv
      have hv2' := Finset.mem_coe.mp hv'
      rw [hU, Finset.mem_insert, Finset.mem_image] at hv2 hv2'
      rcases hv2 with rfl | ⟨k, hk, rfl⟩ <;> rcases hv2' with rfl | ⟨k', hk', rfl⟩
      · exact hne rfl
      · have h1 := ((mem_witness_zero hW0 hq h0).mp hy).2
        have h2 := ((mem_witness_priv h0 hz (Finset.mem_range.mp hk')).mp hy').2
        omega
      · have h1 := ((mem_witness_priv h0 hz (Finset.mem_range.mp hk)).mp hy).2
        have h2 := ((mem_witness_zero hW0 hq h0).mp hy').2
        omega
      · have h1 := ((mem_witness_priv h0 hz (Finset.mem_range.mp hk)).mp hy).2
        have h2 := ((mem_witness_priv h0 hz (Finset.mem_range.mp hk')).mp hy').2
        exact hne (by rw [show k = k' by omega])

/-- The separated pairs: holder `0` with each meeting value, and each private holder with its own
meeting value. -/
lemma mem_sepPairs_iff (hW : 2 ≤ W) (hq : 0 < q)
    (h0 : ∀ h < H W q, ch 0 (h, 2 * h) = ch 0 (h, 2 * h + 1))
    (h5 : ∀ h < H W q, ∀ h' < H W q, ch 5 (0, h) = ch 5 (0, h')) {v z : ℕ} :
    (v, z) ∈ sepPairs (rel W q) ch ↔ z < q ∧ (v = 0 ∨ ∃ k < 2 * W, v = priv W z k) := by
  have hW0 : 0 < W := by omega
  rw [mem_sepPairs]
  constructor
  · rintro ⟨x5, hc, hu⟩
    obtain ⟨hx5, hz⟩ := (caseC_iff hW hq h0 h5).mp hc
    subst x5
    rw [users_eq hW0 hq h0 h5 hz, Finset.mem_insert, Finset.mem_image] at hu
    rcases hu with rfl | ⟨k, hk, rfl⟩
    · exact ⟨hz, Or.inl rfl⟩
    · exact ⟨hz, Or.inr ⟨k, Finset.mem_range.mp hk, rfl⟩⟩
  · rintro ⟨hz, hv⟩
    refine ⟨0, (caseC_iff hW hq h0 h5).mpr ⟨rfl, hz⟩, ?_⟩
    rw [users_eq hW0 hq h0 h5 hz, Finset.mem_insert, Finset.mem_image]
    rcases hv with rfl | ⟨k, hk, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨k, Finset.mem_range.mpr hk, rfl⟩

theorem sepPairs_eq (hW : 2 ≤ W) (hq : 0 < q)
    (h0 : ∀ h < H W q, ch 0 (h, 2 * h) = ch 0 (h, 2 * h + 1))
    (h5 : ∀ h < H W q, ∀ h' < H W q, ch 5 (0, h) = ch 5 (0, h')) :
    sepPairs (rel W q) ch = (range q).image (fun z => (0, z)) ∪
      (range q ×ˢ range (2 * W)).image (fun x => (priv W x.1 x.2, x.1)) := by
  ext ⟨v, z⟩
  rw [mem_sepPairs_iff hW hq h0 h5, Finset.mem_union, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨hz, rfl | ⟨k, hk, rfl⟩⟩
    · exact Or.inl ⟨z, Finset.mem_range.mpr hz, rfl⟩
    · exact Or.inr ⟨(z, k), by simp [hz, hk], rfl⟩
  · rintro (⟨z', hz', he⟩ | ⟨⟨t, k⟩, hx, he⟩)
    · simp only [Prod.mk.injEq] at he
      obtain ⟨hv, hzz⟩ := he
      subst hv hzz
      exact ⟨Finset.mem_range.mp hz', Or.inl rfl⟩
    · simp only [Finset.mem_product, Finset.mem_range] at hx
      simp only [Prod.mk.injEq] at he
      obtain ⟨hv, hzz⟩ := he
      subst hv hzz
      exact ⟨hx.1, Or.inr ⟨k, hx.2, rfl⟩⟩

/-- The separated pairs total `(2 W + 1) q`. -/
theorem card_sepPairs (hW : 2 ≤ W) (hq : 0 < q)
    (h0 : ∀ h < H W q, ch 0 (h, 2 * h) = ch 0 (h, 2 * h + 1))
    (h5 : ∀ h < H W q, ∀ h' < H W q, ch 5 (0, h) = ch 5 (0, h')) :
    (sepPairs (rel W q) ch).card = (2 * W + 1) * q := by
  have hdisj : Disjoint ((range q).image (fun z => ((0 : ℕ), z)))
      ((range q ×ˢ range (2 * W)).image (fun x => (priv W x.1 x.2, x.1))) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨⟨t, k⟩, -, he⟩ := Finset.mem_image.mp hp'
    simp only [Prod.mk.injEq] at he
    unfold priv at he
    omega
  have hinj : Set.InjOn (fun x : ℕ × ℕ => (priv W x.1 x.2, x.1))
      ↑(range q ×ˢ range (2 * W)) := by
    rintro ⟨t, k⟩ hx ⟨t', k'⟩ hx' e
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hx hx'
    simp only [Prod.mk.injEq] at e
    obtain ⟨htt, hkk⟩ := priv_inj hx.2 hx'.2 e.1
    subst htt hkk
    rfl
  rw [sepPairs_eq hW hq h0 h5, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun a b e => (Prod.mk.inj e).2), Finset.card_range,
    Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range, Finset.card_range]
  ring

/-- Holder `0` sits in `q` separated pairs. -/
theorem card_pairs_zero (hW : 2 ≤ W) (hq : 0 < q)
    (h0 : ∀ h < H W q, ch 0 (h, 2 * h) = ch 0 (h, 2 * h + 1))
    (h5 : ∀ h < H W q, ∀ h' < H W q, ch 5 (0, h) = ch 5 (0, h')) :
    ((sepPairs (rel W q) ch).filter (fun p => p.1 = 0)).card = q := by
  have e : (sepPairs (rel W q) ch).filter (fun p => p.1 = 0) =
      (range q).image (fun z => ((0 : ℕ), z)) := by
    ext ⟨v, z⟩
    rw [Finset.mem_filter, mem_sepPairs_iff hW hq h0 h5, Finset.mem_image]
    constructor
    · rintro ⟨⟨hz, -⟩, hv⟩
      dsimp only at hv
      subst hv
      exact ⟨z, Finset.mem_range.mpr hz, rfl⟩
    · rintro ⟨z', hz', he⟩
      simp only [Prod.mk.injEq] at he
      obtain ⟨hv, hzz⟩ := he
      subst hv hzz
      exact ⟨⟨Finset.mem_range.mp hz', Or.inl rfl⟩, rfl⟩
  rw [e, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), Finset.card_range]

lemma card_r0 : (r0 W q).card = H W q * 2 := by
  unfold r0
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
  intro x hx y hy h
  have hx2 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_coe.mp hx)).2
  have hy2 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_coe.mp hy)).2
  simp only [Prod.mk.injEq] at h
  exact Prod.ext h.1 (by omega)

lemma card_r1 : (r1 W q).card = q + q * (2 * W) := by
  have hdisj : Disjoint ((range q).image (fun t => ((0 : ℕ), t * (2 * W + 1))))
      ((range q ×ˢ range (2 * W)).image
        (fun x => (2 * priv W x.1 x.2, x.1 * (2 * W + 1) + (1 + x.2)))) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨⟨t', k⟩, -, he⟩ := Finset.mem_image.mp hp'
    simp only [Prod.mk.injEq] at he
    unfold priv at he
    omega
  have hinj1 : Function.Injective (fun t : ℕ => ((0 : ℕ), t * (2 * W + 1))) := fun a b h => by
    simp only [Prod.mk.injEq] at h
    exact Nat.eq_of_mul_eq_mul_right (by omega) h.2
  have hinj2 : Set.InjOn (fun x : ℕ × ℕ => (2 * priv W x.1 x.2, x.1 * (2 * W + 1) + (1 + x.2)))
      ↑(range q ×ˢ range (2 * W)) := by
    rintro ⟨t, k⟩ hx ⟨t', k'⟩ hx' e
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hx hx'
    simp only [Prod.mk.injEq] at e
    obtain ⟨htt, hkk⟩ := priv_inj (t := t) (t' := t') hx.2 hx'.2 (by omega)
    subst htt hkk
    rfl
  unfold r1
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj1,
    Finset.card_range, Finset.card_image_of_injOn hinj2, Finset.card_product, Finset.card_range,
    Finset.card_range]

lemma card_r2 : (r2 W q).card = q * (2 * W + 1) := by
  unfold r2
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
  rintro ⟨t, c⟩ hx ⟨t', c'⟩ hx' e
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hx hx'
  simp only [Prod.mk.injEq] at e
  obtain ⟨h1, h2⟩ := e
  subst h2
  exact Prod.ext rfl (by omega)

lemma card_r3 : (r3 q).card = q := by
  unfold r3
  rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Finset.card_range]

lemma card_r4 : r4.card = 1 := Finset.card_singleton _

lemma card_r5 : (r5 W q).card = H W q := by
  unfold r5
  rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), Finset.card_range]

/-- `N`: the six relations hold `10 W q + 3 q + 4` tuples. -/
theorem card_rel : ∑ j ∈ range 6, (rel W q j).card = 10 * W * q + 3 * q + 4 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, rel, card_r0, card_r1, card_r2,
    card_r3, card_r4, card_r5]
  unfold H
  ring

variable (W q) in
/-- The checker's greedy cover: `chain_partition` on each relation's tuples in lexicographic
order. -/
def greedyCh (j : ℕ) (t : ℕ × ℕ) : ℕ := chainIn (sortedList (rel W q j)) t

/-- The greedy cover keeps each holder's two first tuples in one chain. -/
lemma greedyCh_r0 : ∀ h < H W q, greedyCh W q 0 (h, 2 * h) = greedyCh W q 0 (h, 2 * h + 1) := by
  intro h hh
  have mono : ∀ a ∈ rel W q 0, ∀ b ∈ rel W q 0, LexLt a b → a.2 ≤ b.2 := by
    rintro ⟨x, y⟩ ha ⟨x', y'⟩ hb hab
    obtain ⟨-, hy⟩ := mem_r0.mp ha
    obtain ⟨-, hy'⟩ := mem_r0.mp hb
    unfold LexLt at hab
    dsimp only at hab ⊢
    omega
  unfold greedyCh
  rw [chainIn_eq_zero_of_mono mono (mem_r0.mpr ⟨hh, Or.inl rfl⟩),
    chainIn_eq_zero_of_mono mono (mem_r0.mpr ⟨hh, Or.inr rfl⟩)]

/-- The greedy cover keeps the rest start's tuples in one chain. -/
lemma greedyCh_r5 :
    ∀ h < H W q, ∀ h' < H W q, greedyCh W q 5 (0, h) = greedyCh W q 5 (0, h') := by
  intro h hh h' hh'
  have mono : ∀ a ∈ rel W q 5, ∀ b ∈ rel W q 5, LexLt a b → a.2 ≤ b.2 := by
    rintro ⟨x, y⟩ ha ⟨x', y'⟩ hb hab
    obtain ⟨hx, -⟩ := mem_r5.mp ha
    obtain ⟨hx', -⟩ := mem_r5.mp hb
    unfold LexLt at hab
    dsimp only at hab ⊢
    omega
  unfold greedyCh
  rw [chainIn_eq_zero_of_mono mono (mem_r5.mpr ⟨rfl, hh⟩),
    chainIn_eq_zero_of_mono mono (mem_r5.mpr ⟨rfl, hh'⟩)]

/-- Under the checker's greedy cover holder `0` sits in `q` separated pairs. -/
theorem card_pairs_zero_greedy (hW : 2 ≤ W) (hq : 0 < q) :
    ((sepPairs (rel W q) (greedyCh W q)).filter (fun p => p.1 = 0)).card = q :=
  card_pairs_zero hW hq greedyCh_r0 greedyCh_r5

/-- Under the checker's greedy cover the separated pairs total `(2 W + 1) q`. -/
theorem card_sepPairs_greedy (hW : 2 ≤ W) (hq : 0 < q) :
    (sepPairs (rel W q) (greedyCh W q)).card = (2 * W + 1) * q :=
  card_sepPairs hW hq greedyCh_r0 greedyCh_r5

/-- No bound per holder: at largest width at most `2`, one holder's separated pairs exceed any
bound. -/
theorem no_bound_per_holder (B : ℕ) : ∃ W q, maxWidth (rel W q) ≤ 2 ∧
    B < ((sepPairs (rel W q) (greedyCh W q)).filter (fun p => p.1 = 0)).card :=
  ⟨2, B + 1, maxWidth_le, by rw [card_pairs_zero_greedy le_rfl (Nat.succ_pos B)]; omega⟩

end PerHolder

end BaseMonoidLattice
