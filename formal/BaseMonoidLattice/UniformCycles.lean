/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.BandCycles

/-!
# Flat cycle output on uniform data

`docs/MULTI_BASE_LATTICE.md`, results table: flat `k`-cycle output tracks `N w^(k - 2)` on
uniform data. The uniform data of `tools/multi_base/multi_base_width_cycles.py` draws each of the
`k` relations as `s` distinct pairs on `m` values, uniformly (`uniform_random`). Here a draw is a
family of `k` such sets (`fams k m s`), every family equally likely, and a draw's output is the
number of its `k`-cycles (`count`).

* The mean is exact: the draws' outputs sum to `m^k C(m² - 1, s - 1)^k` (`sum_count`), so the
  mean output is `m^k (s / m²)^k` (`mean_eq`).
* The width is pinned whatever the draw: a relation on `m` values is covered by its `m` rows
  (`coveredBy_rows`), and one of `s` pairs covered by `w` chains has `s ≤ w (2 m - 1)` (Lemma A),
  so the draw's width `W`, its widest relation's (`famWidth`), has `W ≤ m` and
  `s ≤ W (2 m - 1)` (`famWidth_le`, `card_le_famWidth`).
* The output concentrates: two tuples that share no position's pair close together at most as
  often as independent ones would (`bt_le`), and the pairs of tuples that share one are few, so
  the squared outputs exceed the squared mean by at most `k m^(2 k - 2) C(m² - 1, s - 1)^k` per
  draw (`sum_count_sq`, `var_bound`). By Chebyshev (`chebyshev`), the draws whose output is at
  most half the mean or at least one and a half times it (`bad`) are at most a
  `4 k / (m² ρ^k)` share of all draws, `ρ = s / m²` (`card_bad_le`).
* On every other draw, with `N = k s`,
  `ρ^(k - 1) N W^(k - 2) / (2 k) < output < 3 · 2^(k - 2) N W^(k - 2) / (2 k)`
  (`good_tracks`): the output tracks `N W^(k - 2)` within factors of `k` and the density alone.
-/

@[expose] public section

namespace BaseMonoidLattice

namespace FlatCycles

variable {k : ℕ}

/-- All pairs on `m` values. -/
def pairs (m : ℕ) : Finset (ℕ × ℕ) := Finset.range m ×ˢ Finset.range m

lemma card_pairs (m : ℕ) : (pairs m).card = m * m := by
  rw [pairs, Finset.card_product, Finset.card_range]

/-- The `k`-tuples of values below `m`. -/
def tuples (k m : ℕ) : Finset (Fin k → ℕ) := Fintype.piFinset (fun _ => Finset.range m)

lemma card_tuples (k m : ℕ) : (tuples k m).card = m ^ k := by
  rw [tuples, Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ,
    Fintype.card_fin]

/-- The uniform draws: `k` relations, each a set of `s` pairs on `m` values. -/
def fams (k m s : ℕ) : Finset (Fin k → Finset (ℕ × ℕ)) :=
  Fintype.piFinset (fun _ => (pairs m).powersetCard s)

lemma card_fams (k m s : ℕ) : (fams k m s).card = ((m * m).choose s) ^ k := by
  rw [fams, Fintype.card_piFinset, Finset.prod_const, Finset.card_powersetCard, card_pairs,
    Finset.card_univ, Fintype.card_fin]

/-- Position `i`'s successor round the cycle. -/
def nxt (hk : 0 < k) (i : Fin k) : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩

lemma nxt_ne (hk : 0 < k) (hk2 : 2 ≤ k) (i : Fin k) : i ≠ nxt hk i := by
  intro h
  have h' := congrArg Fin.val h
  unfold nxt at h'
  dsimp only at h'
  have hi := i.isLt
  by_cases hlt : i.val + 1 < k
  · rw [Nat.mod_eq_of_lt hlt] at h'
    omega
  · rw [show i.val + 1 = k by omega, Nat.mod_self] at h'
    omega

/-- The pair a tuple takes at position `i`. -/
def edge (hk : 0 < k) (x : Fin k → ℕ) (i : Fin k) : ℕ × ℕ := (x i, x (nxt hk i))

lemma edge_mem (hk : 0 < k) {m : ℕ} {x : Fin k → ℕ} (hx : x ∈ tuples k m) (i : Fin k) :
    edge hk x i ∈ pairs m := by
  have h : ∀ l, x l ∈ Finset.range m := Fintype.mem_piFinset.mp hx
  exact Finset.mem_product.mpr ⟨h i, h (nxt hk i)⟩

/-- A draw as relations indexed by position. -/
def relOf (F : Fin k → Finset (ℕ × ℕ)) (i : ℕ) : Finset (ℕ × ℕ) :=
  if h : i < k then F ⟨i, h⟩ else ∅

lemma relOf_val (F : Fin k → Finset (ℕ × ℕ)) (i : Fin k) : relOf F i.val = F i := by
  unfold relOf
  split_ifs with h
  · rfl
  · exact absurd i.isLt h

/-- A draw's output: its `k`-cycles on `m` values. -/
def count (hk : 0 < k) (m : ℕ) (F : Fin k → Finset (ℕ × ℕ)) : ℕ :=
  (cycles k hk (Finset.range m) (relOf F)).card

/-- `1` when the tuple closes a cycle through the draw, `0` otherwise. -/
def ind (hk : 0 < k) (x : Fin k → ℕ) (F : Fin k → Finset (ℕ × ℕ)) : ℕ :=
  ∏ i, if edge hk x i ∈ F i then 1 else 0

lemma count_eq (hk : 0 < k) (m : ℕ) (F : Fin k → Finset (ℕ × ℕ)) :
    count hk m F = ∑ x ∈ tuples k m, ind hk x F := by
  unfold count cycles tuples
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  unfold ind
  split_ifs with h
  · refine (Finset.prod_eq_one (fun i _ => ?_)).symm
    have hi : edge hk x i ∈ F i := by
      have := h i
      rw [relOf_val] at this
      exact this
    simp [hi]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    rw [relOf_val] at hi
    have hi' : edge hk x i ∉ F i := hi
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi']

/-- Summing over the draws a product with one factor per relation multiplies the sums over each
relation's draws. -/
lemma sum_fams_prod (m s : ℕ) (f : Fin k → Finset (ℕ × ℕ) → ℕ) :
    ∑ F ∈ fams k m s, ∏ i, f i (F i) = ∏ i, ∑ T ∈ (pairs m).powersetCard s, f i T :=
  (Finset.prod_univ_sum (fun _ => (pairs m).powersetCard s) f).symm

/-- The `s`-sets of `U` holding all of `A` are as many as the `(s - |A|)`-sets of `U \ A`. -/
lemma card_filter_superset {α : Type*} [DecidableEq α] {U A : Finset α} (hA : A ⊆ U) {s : ℕ}
    (hs : A.card ≤ s) :
    ((U.powersetCard s).filter (fun T => A ⊆ T)).card =
      (U.card - A.card).choose (s - A.card) := by
  rw [← Finset.card_sdiff_of_subset hA, ← Finset.card_powersetCard]
  refine Finset.card_nbij' (fun T => T \ A) (fun V => V ∪ A) ?_ ?_ ?_ ?_
  · intro T hT
    dsimp only
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hT
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    exact ⟨Finset.sdiff_subset_sdiff hT.1.1 le_rfl,
      by rw [Finset.card_sdiff_of_subset hT.2, hT.1.2]⟩
  · intro V hV
    dsimp only
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hV
    have hdis : Disjoint V A := Finset.disjoint_of_subset_left hV.1 Finset.sdiff_disjoint
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.union_subset (hV.1.trans Finset.sdiff_subset) hA, ?_⟩,
      Finset.subset_union_right⟩
    rw [Finset.card_union_of_disjoint hdis, hV.2]
    omega
  · intro T hT
    dsimp only
    rw [Finset.mem_coe, Finset.mem_filter] at hT
    exact Finset.sdiff_union_of_subset hT.2
  · intro V hV
    dsimp only
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hV
    exact Finset.union_sdiff_cancel_right
      (Finset.disjoint_of_subset_left hV.1 Finset.sdiff_disjoint)

/-- One relation's draws holding a given pair: `C(m² - 1, s - 1)`. -/
lemma card_mem {m s : ℕ} {p : ℕ × ℕ} (hp : p ∈ pairs m) (hs : 1 ≤ s) :
    (((pairs m).powersetCard s).filter (fun T => p ∈ T)).card =
      (m * m - 1).choose (s - 1) := by
  have e : ((pairs m).powersetCard s).filter (fun T => p ∈ T) =
      ((pairs m).powersetCard s).filter (fun T => {p} ⊆ T) :=
    Finset.filter_congr (fun T _ => Finset.singleton_subset_iff.symm)
  rw [e, card_filter_superset (Finset.singleton_subset_iff.mpr hp)
    (by rw [Finset.card_singleton]; exact hs), Finset.card_singleton, card_pairs]

/-- One relation's draws holding two given pairs: `C(m² - 2, s - 2)`. -/
lemma card_mem2 {m s : ℕ} {p q : ℕ × ℕ} (hp : p ∈ pairs m) (hq : q ∈ pairs m) (hpq : p ≠ q)
    (hs : 2 ≤ s) :
    (((pairs m).powersetCard s).filter (fun T => p ∈ T ∧ q ∈ T)).card =
      (m * m - 2).choose (s - 2) := by
  have hcard : ({p, q} : Finset (ℕ × ℕ)).card = 2 := Finset.card_pair hpq
  have e : ((pairs m).powersetCard s).filter (fun T => p ∈ T ∧ q ∈ T) =
      ((pairs m).powersetCard s).filter (fun T => {p, q} ⊆ T) := by
    refine Finset.filter_congr (fun T _ => ?_)
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
  have hsub : ({p, q} : Finset (ℕ × ℕ)) ⊆ pairs m := by
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hp, hq⟩
  rw [e, card_filter_superset hsub (by rw [hcard]; exact hs), hcard, card_pairs]

lemma choose_rel1 {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) :
    n * (n - 1).choose (s - 1) = s * n.choose s := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [Nat.add_one_mul_choose_eq, Nat.mul_comm]

lemma choose_rel2 {n s : ℕ} (hn : 2 ≤ n) (hs : 2 ≤ s) :
    (n - 1) * (n - 2).choose (s - 2) = (s - 1) * (n - 1).choose (s - 1) := by
  have h := choose_rel1 (n := n - 1) (s := s - 1) (by omega) (by omega)
  rwa [show n - 1 - 1 = n - 2 by omega, show s - 1 - 1 = s - 2 by omega] at h

/-- A uniform set holds two given pairs at most as often as independent draws would: with
`a = C(n - 1, s - 1)`, `b = C(n - 2, s - 2)` and `t = C(n, s)`, `b t ≤ a²`. -/
lemma bt_le {n s a b t : ℕ} (hs : 2 ≤ s) (hsn : s ≤ n) (h1 : n * a = s * t)
    (h2 : (n - 1) * b = (s - 1) * a) : b * t ≤ a * a := by
  have key : s * (n - 1) * (b * t) = (s - 1) * n * (a * a) := by
    calc s * (n - 1) * (b * t) = ((n - 1) * b) * (s * t) := by ring
      _ = ((s - 1) * a) * (n * a) := by rw [h2, ← h1]
      _ = (s - 1) * n * (a * a) := by ring
  have hle : (s - 1) * n ≤ s * (n - 1) := by
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    nlinarith
  have hpos : 0 < s * (n - 1) := Nat.mul_pos (by omega) (by omega)
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  rw [key]
  exact Nat.mul_le_mul_right _ hle

/-- One relation's draws holding the pairs `p` and `q`. -/
def gcount (m s : ℕ) (p q : ℕ × ℕ) : ℕ :=
  (((pairs m).powersetCard s).filter (fun T => p ∈ T ∧ q ∈ T)).card

lemma gcount_le {m s : ℕ} {p : ℕ × ℕ} (hp : p ∈ pairs m) (hs : 1 ≤ s) (q : ℕ × ℕ) :
    gcount m s p q ≤ (m * m - 1).choose (s - 1) := by
  rw [← card_mem hp hs]
  refine Finset.card_le_card (fun T hT => ?_)
  rw [Finset.mem_filter] at hT ⊢
  exact ⟨hT.1, hT.2.1⟩

lemma gcount_ne {m s : ℕ} {p q : ℕ × ℕ} (hp : p ∈ pairs m) (hq : q ∈ pairs m) (hpq : p ≠ q)
    (hs : 2 ≤ s) : gcount m s p q = (m * m - 2).choose (s - 2) :=
  card_mem2 hp hq hpq hs

/-- The draws' outputs sum to `m^k C(m² - 1, s - 1)^k`. -/
theorem sum_count (hk : 0 < k) {m s : ℕ} (hs : 1 ≤ s) :
    ∑ F ∈ fams k m s, count hk m F = m ^ k * ((m * m - 1).choose (s - 1)) ^ k := by
  have hx : ∀ x ∈ tuples k m,
      ∑ F ∈ fams k m s, ind hk x F = ((m * m - 1).choose (s - 1)) ^ k := by
    intro x hx
    unfold ind
    rw [sum_fams_prod m s (fun i T => if edge hk x i ∈ T then 1 else 0)]
    calc ∏ i : Fin k, ∑ T ∈ (pairs m).powersetCard s, (if edge hk x i ∈ T then 1 else 0)
        = ∏ _i : Fin k, (m * m - 1).choose (s - 1) := by
          refine Finset.prod_congr rfl (fun i _ => ?_)
          rw [← Finset.card_filter]
          exact card_mem (edge_mem hk hx i) hs
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc ∑ F ∈ fams k m s, count hk m F
      = ∑ F ∈ fams k m s, ∑ x ∈ tuples k m, ind hk x F :=
        Finset.sum_congr rfl (fun F _ => count_eq hk m F)
    _ = ∑ x ∈ tuples k m, ∑ F ∈ fams k m s, ind hk x F := Finset.sum_comm
    _ = ∑ _x ∈ tuples k m, ((m * m - 1).choose (s - 1)) ^ k := Finset.sum_congr rfl hx
    _ = m ^ k * ((m * m - 1).choose (s - 1)) ^ k := by
        rw [Finset.sum_const, card_tuples, smul_eq_mul]

/-- The mean output is `m^k (s / m²)^k`: `m^(2 k)` times the outputs' sum is `m^k s^k` times the
number of draws. -/
theorem mean_eq (hk : 0 < k) {m s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ m * m) :
    (m * m) ^ k * ∑ F ∈ fams k m s, count hk m F = m ^ k * s ^ k * (fams k m s).card := by
  rw [sum_count hk hs, card_fams]
  have h1 := choose_rel1 (n := m * m) (s := s) (by omega) hs
  calc (m * m) ^ k * (m ^ k * (m * m - 1).choose (s - 1) ^ k)
      = m ^ k * (m * m * (m * m - 1).choose (s - 1)) ^ k := by
        rw [mul_pow (m * m) ((m * m - 1).choose (s - 1)) k]
        ring
    _ = m ^ k * s ^ k * (m * m).choose s ^ k := by
        rw [h1, mul_pow]
        ring

lemma ind_mul (hk : 0 < k) (x y : Fin k → ℕ) (F : Fin k → Finset (ℕ × ℕ)) :
    ind hk x F * ind hk y F =
      ∏ i, if edge hk x i ∈ F i ∧ edge hk y i ∈ F i then 1 else 0 := by
  unfold ind
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  by_cases h1 : edge hk x i ∈ F i <;> by_cases h2 : edge hk y i ∈ F i <;> simp [h1, h2]

lemma sum_ind_mul (hk : 0 < k) {m s : ℕ} (x y : Fin k → ℕ) :
    ∑ F ∈ fams k m s, ind hk x F * ind hk y F =
      ∏ i, gcount m s (edge hk x i) (edge hk y i) := by
  simp only [ind_mul]
  rw [sum_fams_prod m s
    (fun i T => if edge hk x i ∈ T ∧ edge hk y i ∈ T then 1 else 0)]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [← Finset.card_filter]
  rfl

/-- The tuples fixed at two distinct positions: `m^(k - 2)` of them. -/
lemma card_fix2 {m : ℕ} {i j : Fin k} (hij : i ≠ j) {c d : ℕ} (hc : c < m) (hd : d < m) :
    ((tuples k m).filter (fun y => y i = c ∧ y j = d)).card = m ^ (k - 2) := by
  have e : (tuples k m).filter (fun y => y i = c ∧ y j = d) =
      (Fintype.piFinset (Function.update (fun _ : Fin k => Finset.range m) i {c})).filter
        (fun y => y j = d) := by
    ext y
    simp only [tuples, Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    · rintro ⟨hall, hyi, hyj⟩
      refine ⟨fun l => ?_, hyj⟩
      by_cases hl : l = i
      · subst hl
        rw [Function.update_self]
        exact Finset.mem_singleton.mpr hyi
      · rw [Function.update_of_ne hl]
        exact hall l
    · rintro ⟨hall, hyj⟩
      have hyi : y i = c := by
        have := hall i
        rw [Function.update_self] at this
        exact Finset.mem_singleton.mp this
      refine ⟨fun l => ?_, hyi, hyj⟩
      by_cases hl : l = i
      · subst hl
        rw [hyi]
        exact Finset.mem_range.mpr hc
      · have := hall l
        rw [Function.update_of_ne hl] at this
        exact this
  have hdj : d ∈ Function.update (fun _ : Fin k => Finset.range m) i {c} j := by
    rw [Function.update_of_ne hij.symm]
    exact Finset.mem_range.mpr hd
  rw [e, Fintype.card_filter_piFinset_eq_of_mem
    (Function.update (fun _ : Fin k => Finset.range m) i {c}) j hdj]
  have hfac : ∀ l, (Function.update (fun _ : Fin k => Finset.range m) i {c} l).card =
      Function.update (fun _ : Fin k => m) i 1 l := by
    intro l
    by_cases hl : l = i
    · subst hl
      rw [Function.update_self, Function.update_self, Finset.card_singleton]
    · rw [Function.update_of_ne hl, Function.update_of_ne hl, Finset.card_range]
  have hi : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
  rw [Finset.prod_congr rfl (fun l _ => hfac l), Finset.prod_update_of_mem hi,
    Finset.prod_const, one_mul,
    Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hi),
    Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin,
    Finset.card_singleton, show k - 1 - 1 = k - 2 by omega]

/-- The tuples sharing a tuple's pair at position `i`: `m^(k - 2)` of them. -/
lemma card_shared (hk : 0 < k) (hk2 : 2 ≤ k) {m : ℕ} {x : Fin k → ℕ} (hx : x ∈ tuples k m)
    (i : Fin k) :
    ((tuples k m).filter (fun y => edge hk x i = edge hk y i)).card = m ^ (k - 2) := by
  have h : ∀ l, x l ∈ Finset.range m := Fintype.mem_piFinset.mp hx
  rw [← card_fix2 (nxt_ne hk hk2 i) (Finset.mem_range.mp (h i))
    (Finset.mem_range.mp (h (nxt hk i)))]
  congr 1
  refine Finset.filter_congr (fun y _ => ?_)
  unfold edge
  rw [Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1.symm, h2.symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1.symm, h2.symm⟩

/-- The draws' squared outputs: tuples sharing no position's pair close together as often as
`C(m² - 2, s - 2)^k` allows, and tuples sharing one are at most `k m^(2 k - 2)` pairs. -/
theorem sum_count_sq (hk : 0 < k) (hk2 : 2 ≤ k) {m s : ℕ} (hs : 2 ≤ s) :
    ∑ F ∈ fams k m s, count hk m F ^ 2 ≤
      m ^ k * m ^ k * ((m * m - 2).choose (s - 2)) ^ k +
        k * (m ^ k * m ^ (k - 2)) * ((m * m - 1).choose (s - 1)) ^ k := by
  have hbound : ∀ x ∈ tuples k m, ∀ y ∈ tuples k m,
      ∏ i, gcount m s (edge hk x i) (edge hk y i) ≤
        ((m * m - 2).choose (s - 2)) ^ k +
          ∑ i, (if edge hk x i = edge hk y i then ((m * m - 1).choose (s - 1)) ^ k else 0) := by
    intro x hx y hy
    by_cases h : ∃ i, edge hk x i = edge hk y i
    · obtain ⟨i0, hi0⟩ := h
      have h1 : ∏ i, gcount m s (edge hk x i) (edge hk y i) ≤
          ((m * m - 1).choose (s - 1)) ^ k := by
        calc ∏ i, gcount m s (edge hk x i) (edge hk y i)
            ≤ ((m * m - 1).choose (s - 1)) ^ (Finset.univ : Finset (Fin k)).card :=
              Finset.prod_le_pow_card _ _ _
                (fun i _ => gcount_le (edge_mem hk hx i) (by omega) _)
          _ = ((m * m - 1).choose (s - 1)) ^ k := by
              rw [Finset.card_univ, Fintype.card_fin]
      have h2 : ((m * m - 1).choose (s - 1)) ^ k ≤
          ∑ i, (if edge hk x i = edge hk y i then ((m * m - 1).choose (s - 1)) ^ k else 0) := by
        calc ((m * m - 1).choose (s - 1)) ^ k
            = (if edge hk x i0 = edge hk y i0 then ((m * m - 1).choose (s - 1)) ^ k else 0) := by
              simp [hi0]
          _ ≤ ∑ i, (if edge hk x i = edge hk y i then ((m * m - 1).choose (s - 1)) ^ k
                else 0) :=
              Finset.single_le_sum
                (f := fun i => if edge hk x i = edge hk y i then
                  ((m * m - 1).choose (s - 1)) ^ k else 0)
                (fun i _ => Nat.zero_le _) (Finset.mem_univ i0)
      omega
    · have h' : ∀ i, edge hk x i ≠ edge hk y i := fun i hi => h ⟨i, hi⟩
      have h1 : ∏ i, gcount m s (edge hk x i) (edge hk y i) =
          ((m * m - 2).choose (s - 2)) ^ k := by
        rw [Finset.prod_congr rfl (fun i _ =>
          gcount_ne (edge_mem hk hx i) (edge_mem hk hy i) (h' i) hs)]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      omega
  have hshared : ∀ x ∈ tuples k m, ∀ i : Fin k,
      ∑ y ∈ tuples k m, (if edge hk x i = edge hk y i then ((m * m - 1).choose (s - 1)) ^ k
        else 0) = m ^ (k - 2) * ((m * m - 1).choose (s - 1)) ^ k := by
    intro x hx i
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, card_shared hk hk2 hx i]
  calc ∑ F ∈ fams k m s, count hk m F ^ 2
      = ∑ F ∈ fams k m s, ∑ x ∈ tuples k m, ∑ y ∈ tuples k m, ind hk x F * ind hk y F := by
        refine Finset.sum_congr rfl (fun F _ => ?_)
        rw [sq, count_eq, Finset.sum_mul_sum]
    _ = ∑ x ∈ tuples k m, ∑ y ∈ tuples k m, ∑ F ∈ fams k m s, ind hk x F * ind hk y F := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.sum_comm]
    _ = ∑ x ∈ tuples k m, ∑ y ∈ tuples k m, ∏ i, gcount m s (edge hk x i) (edge hk y i) :=
        Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => sum_ind_mul hk x y))
    _ ≤ ∑ x ∈ tuples k m, ∑ y ∈ tuples k m,
          (((m * m - 2).choose (s - 2)) ^ k +
            ∑ i, (if edge hk x i = edge hk y i then ((m * m - 1).choose (s - 1)) ^ k else 0)) :=
        Finset.sum_le_sum (fun x hx => Finset.sum_le_sum (fun y hy => hbound x hx y hy))
    _ = ∑ x ∈ tuples k m, (m ^ k * ((m * m - 2).choose (s - 2)) ^ k +
          ∑ _i : Fin k, m ^ (k - 2) * ((m * m - 1).choose (s - 1)) ^ k) := by
        refine Finset.sum_congr rfl (fun x hx => ?_)
        rw [Finset.sum_add_distrib, Finset.sum_const, card_tuples, smul_eq_mul, Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl (fun i _ => hshared x hx i)
    _ = m ^ k * m ^ k * ((m * m - 2).choose (s - 2)) ^ k +
          k * (m ^ k * m ^ (k - 2)) * ((m * m - 1).choose (s - 1)) ^ k := by
        rw [Finset.sum_const, card_tuples, smul_eq_mul, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]
        ring

/-- The number of draws times the squared outputs' sum exceeds the outputs' sum squared by at
most `k m^(2 k - 2) C(m² - 1, s - 1)^k` per draw. -/
theorem var_bound (hk : 0 < k) (hk2 : 2 ≤ k) {m s : ℕ} (hs : 2 ≤ s) (hsn : s ≤ m * m) :
    (fams k m s).card * ∑ F ∈ fams k m s, count hk m F ^ 2 ≤
      (∑ F ∈ fams k m s, count hk m F) ^ 2 +
        k * (m ^ k * m ^ (k - 2)) * ((m * m - 1).choose (s - 1)) ^ k * (fams k m s).card := by
  have hS2 := sum_count_sq hk hk2 (m := m) hs
  rw [sum_count hk (by omega), card_fams]
  have h1 := choose_rel1 (n := m * m) (s := s) (by omega) (by omega)
  have h2 := choose_rel2 (n := m * m) (s := s) (by omega) hs
  have hbt := bt_le hs hsn h1 h2
  generalize (m * m - 1).choose (s - 1) = a at hS2 h1 h2 hbt ⊢
  generalize (m * m - 2).choose (s - 2) = b at hS2 h2 hbt ⊢
  generalize (m * m).choose s = t at h1 hbt ⊢
  generalize ∑ F ∈ fams k m s, count hk m F ^ 2 = S2 at hS2 ⊢
  calc t ^ k * S2 ≤ t ^ k * (m ^ k * m ^ k * b ^ k + k * (m ^ k * m ^ (k - 2)) * a ^ k) :=
        Nat.mul_le_mul_left _ hS2
    _ = m ^ k * m ^ k * (b * t) ^ k + k * (m ^ k * m ^ (k - 2)) * a ^ k * t ^ k := by
        rw [mul_pow b t k]
        ring
    _ ≤ m ^ k * m ^ k * (a * a) ^ k + k * (m ^ k * m ^ (k - 2)) * a ^ k * t ^ k := by
        gcongr
    _ = (m ^ k * a ^ k) ^ 2 + k * (m ^ k * m ^ (k - 2)) * a ^ k * t ^ k := by
        rw [mul_pow a a k]
        ring

/-- Chebyshev's inequality over a finite set of equally likely draws `D`: the draws `B` whose
value `C` is at most half the mean or at least one and a half times it number at most
`4 K T^2 / S1^2`, where `T = |D|`, `S1` is the values' sum, and `T S2 ≤ S1^2 + K T` bounds the
squared values' sum `S2`. -/
lemma chebyshev {ι : Type*} (D B : Finset ι) (hB : B ⊆ D) (C : ι → ℕ) (T S1 S2 K : ℕ)
    (hT : D.card = T) (hS1 : ∑ F ∈ D, C F = S1) (hS2 : ∑ F ∈ D, C F ^ 2 = S2)
    (hvar : T * S2 ≤ S1 ^ 2 + K * T)
    (hbad : ∀ F ∈ B, 2 * T * C F ≤ S1 ∨ 3 * S1 ≤ 2 * T * C F) :
    B.card * S1 ^ 2 ≤ 4 * K * T ^ 2 := by
  have key : ∀ F ∈ B, (S1 : ℤ) ^ 2 ≤ 4 * ((T : ℤ) * C F - S1) ^ 2 := by
    intro F hF
    have hS : (0 : ℤ) ≤ S1 := Nat.cast_nonneg _
    have hprod : 0 ≤ (2 * ((T : ℤ) * C F) - S1) * (2 * ((T : ℤ) * C F) - 3 * S1) := by
      rcases hbad F hF with h | h
      · have h' : ((2 * T * C F : ℕ) : ℤ) ≤ (S1 : ℤ) := by exact_mod_cast h
        push_cast at h'
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · have h' : ((3 * S1 : ℕ) : ℤ) ≤ ((2 * T * C F : ℕ) : ℤ) := by exact_mod_cast h
        push_cast at h'
        exact mul_nonneg (by linarith) (by linarith)
    linarith
  have hS1z : ∑ F ∈ D, (C F : ℤ) = S1 := by exact_mod_cast hS1
  have hS2z : ∑ F ∈ D, (C F : ℤ) ^ 2 = S2 := by exact_mod_cast hS2
  have hTz : (D.card : ℤ) = T := by exact_mod_cast hT
  have hsum : ∑ F ∈ D, ((T : ℤ) * C F - S1) ^ 2 = (T : ℤ) * ((T : ℤ) * S2 - (S1 : ℤ) ^ 2) := by
    calc ∑ F ∈ D, ((T : ℤ) * C F - S1) ^ 2
        = ∑ F ∈ D, ((T : ℤ) ^ 2 * (C F : ℤ) ^ 2 - (2 * T * S1) * (C F : ℤ) + (S1 : ℤ) ^ 2) :=
          Finset.sum_congr rfl (fun F _ => by ring)
      _ = (T : ℤ) ^ 2 * ∑ F ∈ D, (C F : ℤ) ^ 2 - (2 * T * S1) * ∑ F ∈ D, (C F : ℤ) +
            (D.card : ℤ) * (S1 : ℤ) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            Finset.sum_const, nsmul_eq_mul]
      _ = (T : ℤ) * ((T : ℤ) * S2 - (S1 : ℤ) ^ 2) := by
          rw [hS1z, hS2z, hTz]
          ring
  have hle : ∑ _F ∈ B, (S1 : ℤ) ^ 2 ≤ ∑ F ∈ D, 4 * ((T : ℤ) * C F - S1) ^ 2 :=
    calc ∑ _F ∈ B, (S1 : ℤ) ^ 2 ≤ ∑ F ∈ B, 4 * ((T : ℤ) * C F - S1) ^ 2 := Finset.sum_le_sum key
      _ ≤ ∑ F ∈ D, 4 * ((T : ℤ) * C F - S1) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hB (fun F _ _ => by positivity)
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, hsum] at hle
  have hvarz : (T : ℤ) * S2 ≤ (S1 : ℤ) ^ 2 + K * T := by exact_mod_cast hvar
  have hT0 : (0 : ℤ) ≤ T := Nat.cast_nonneg _
  have hfin : (B.card : ℤ) * (S1 : ℤ) ^ 2 ≤ 4 * K * (T : ℤ) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hvarz hT0]
  exact_mod_cast hfin

/-- The bad draws: those whose output is at most half the mean or at least one and a half times
it. -/
def bad (hk : 0 < k) (m s : ℕ) : Finset (Fin k → Finset (ℕ × ℕ)) :=
  (fams k m s).filter (fun F =>
    2 * (fams k m s).card * count hk m F ≤ ∑ G ∈ fams k m s, count hk m G ∨
      3 * ∑ G ∈ fams k m s, count hk m G ≤ 2 * (fams k m s).card * count hk m F)

/-- The bad draws are at most a `4 k / (m² ρ^k)` share of all draws, `ρ = s / m²`. -/
theorem card_bad_le (hk : 0 < k) (hk2 : 2 ≤ k) {m s : ℕ} (hm : 0 < m) (hs : 2 ≤ s)
    (hsn : s ≤ m * m) :
    (bad hk m s).card * (m * m) * s ^ k ≤ 4 * k * (m * m) ^ k * (fams k m s).card := by
  have hcheb := chebyshev (fams k m s) (bad hk m s) (Finset.filter_subset _ _) (count hk m)
    _ _ _ _ rfl rfl rfl (var_bound hk hk2 hs hsn) (fun F hF => (Finset.mem_filter.mp hF).2)
  rw [sum_count hk (by omega), card_fams] at hcheb
  rw [card_fams]
  have h1 := choose_rel1 (n := m * m) (s := s) (by omega) (by omega)
  have hapos : 0 < (m * m - 1).choose (s - 1) := Nat.choose_pos (by omega)
  have htpos : 0 < (m * m).choose s := Nat.choose_pos hsn
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  rw [show j + 2 - 2 = j by omega] at hcheb
  generalize (m * m - 1).choose (s - 1) = a at hcheb h1 hapos
  generalize (m * m).choose s = t at hcheb h1 htpos ⊢
  generalize (bad hk m s).card = B at hcheb ⊢
  have hQ : 0 < m ^ (j + 2) * m ^ j * a ^ (j + 2) :=
    Nat.mul_pos (Nat.mul_pos (pow_pos hm _) (pow_pos hm _)) (pow_pos hapos _)
  have hA : B * (m * m) * a ^ (j + 2) ≤ 4 * (j + 2) * (t ^ (j + 2)) ^ 2 := by
    refine Nat.le_of_mul_le_mul_right ?_ hQ
    calc B * (m * m) * a ^ (j + 2) * (m ^ (j + 2) * m ^ j * a ^ (j + 2))
        = B * (m ^ (j + 2) * a ^ (j + 2)) ^ 2 := by ring
      _ ≤ 4 * ((j + 2) * (m ^ (j + 2) * m ^ j) * a ^ (j + 2)) * (t ^ (j + 2)) ^ 2 := hcheb
      _ = 4 * (j + 2) * (t ^ (j + 2)) ^ 2 * (m ^ (j + 2) * m ^ j * a ^ (j + 2)) := by ring
  have hst : (m * m) ^ (j + 2) * a ^ (j + 2) = s ^ (j + 2) * t ^ (j + 2) := by
    rw [← mul_pow, ← mul_pow, h1]
  refine Nat.le_of_mul_le_mul_right ?_ (pow_pos htpos (j + 2))
  calc B * (m * m) * s ^ (j + 2) * t ^ (j + 2)
      = B * (m * m) * a ^ (j + 2) * (m * m) ^ (j + 2) := by
        rw [Nat.mul_assoc (B * (m * m)), ← hst]
        ring
    _ ≤ 4 * (j + 2) * (t ^ (j + 2)) ^ 2 * (m * m) ^ (j + 2) := Nat.mul_le_mul_right _ hA
    _ = 4 * (j + 2) * (m * m) ^ (j + 2) * t ^ (j + 2) * t ^ (j + 2) := by ring

/-- A relation on `m` values is covered by its `m` rows. -/
lemma coveredBy_rows {R : Finset (ℕ × ℕ)} {m : ℕ} (hR : R ⊆ pairs m) : CoveredBy R m := by
  refine ⟨fun i => R.filter (fun p => p.1 = i.val), fun p hp => ?_, fun i p hp q hq => ?_⟩
  · have hp1 : p.1 < m := Finset.mem_range.mp (Finset.mem_product.mp (hR hp)).1
    exact Finset.mem_biUnion.mpr ⟨⟨p.1, hp1⟩, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
  · rw [Finset.mem_filter] at hp hq
    obtain ⟨-, hp2⟩ := hp
    obtain ⟨-, hq2⟩ := hq
    unfold Comparable
    rcases le_total p.2 q.2 with h | h
    · exact Or.inl ⟨by omega, h⟩
    · exact Or.inr ⟨by omega, h⟩

/-- A draw's width: its widest relation's. -/
noncomputable def famWidth (F : Fin k → Finset (ℕ × ℕ)) : ℕ :=
  Finset.univ.sup (fun i => width (F i))

lemma famWidth_le {m s : ℕ} {F : Fin k → Finset (ℕ × ℕ)} (hF : F ∈ fams k m s) :
    famWidth F ≤ m := by
  unfold famWidth
  refine Finset.sup_le (fun i _ => width_le (coveredBy_rows ?_))
  exact (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hF i)).1

/-- Lemma A on the widest relation: `s ≤ W (2 m - 1)`. -/
lemma card_le_famWidth (hk : 0 < k) {m s : ℕ} {F : Fin k → Finset (ℕ × ℕ)}
    (hF : F ∈ fams k m s) : s ≤ famWidth F * (m + m - 1) := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin k))
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun i => width (F i))
  have hFi := Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hF i)
  obtain ⟨chains, hcover, hchains⟩ := coveredBy_width (F i)
  have hA := lemmaA (Finset.range m) (Finset.range m) (F i) chains hcover hchains
  have hsub : ∀ t ∈ F i, t ∈ Finset.range m ×ˢ Finset.range m := fun t ht => hFi.1 ht
  rw [Finset.filter_true_of_mem hsub, Finset.card_range, hFi.2] at hA
  unfold famWidth
  rw [hi]
  exact hA

/-- On every draw that is not bad, the output tracks `N W^(k - 2)`, with `N = k s` and `W` the
draw's width: `ρ^(k - 1) N W^(k - 2) / (2 k) < output < 3 · 2^(k - 2) N W^(k - 2) / (2 k)`,
`ρ = s / m²`. -/
theorem good_tracks (hk : 0 < k) (hk2 : 2 ≤ k) {m s : ℕ} (hm : 0 < m) (hs : 2 ≤ s)
    (hsn : s ≤ m * m) {F : Fin k → Finset (ℕ × ℕ)} (hF : F ∈ fams k m s)
    (hgood : F ∉ bad hk m s) :
    s ^ (k - 1) * (k * s) * famWidth F ^ (k - 2) < 2 * k * (m * m) ^ (k - 1) * count hk m F ∧
      2 * k * count hk m F < 3 * 2 ^ (k - 2) * (k * s) * famWidth F ^ (k - 2) := by
  have hgood' : ¬ (2 * (fams k m s).card * count hk m F ≤ ∑ G ∈ fams k m s, count hk m G ∨
      3 * ∑ G ∈ fams k m s, count hk m G ≤ 2 * (fams k m s).card * count hk m F) :=
    fun h => hgood (Finset.mem_filter.mpr ⟨hF, h⟩)
  rw [not_or, not_le, not_le] at hgood'
  obtain ⟨hlo, hhi⟩ := hgood'
  rw [sum_count hk (by omega), card_fams] at hlo hhi
  have hW1 : famWidth F ≤ m := famWidth_le hF
  have hW2 : s ≤ famWidth F * (m + m - 1) := card_le_famWidth hk hF
  have h1 := choose_rel1 (n := m * m) (s := s) (by omega) (by omega)
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  rw [show j + 2 - 1 = j + 1 by omega, show j + 2 - 2 = j by omega]
  generalize (m * m - 1).choose (s - 1) = a at hlo hhi h1
  generalize (m * m).choose s = t at hlo hhi h1
  generalize famWidth F = W at hW1 hW2 ⊢
  generalize count hk m F = C at hlo hhi ⊢
  have hst : (m * m) ^ (j + 2) * a ^ (j + 2) = s ^ (j + 2) * t ^ (j + 2) := by
    rw [← mul_pow, ← mul_pow, h1]
  constructor
  · have key : s ^ (j + 1) * ((j + 2) * s) * W ^ j * t ^ (j + 2) <
        2 * (j + 2) * (m * m) ^ (j + 1) * C * t ^ (j + 2) := by
      calc s ^ (j + 1) * ((j + 2) * s) * W ^ j * t ^ (j + 2)
          ≤ s ^ (j + 1) * ((j + 2) * s) * m ^ j * t ^ (j + 2) := by gcongr
        _ = (j + 2) * m ^ j * (s ^ (j + 2) * t ^ (j + 2)) := by ring
        _ = (j + 2) * m ^ j * ((m * m) ^ (j + 2) * a ^ (j + 2)) := by rw [hst]
        _ = (j + 2) * (m * m) ^ (j + 1) * (m ^ (j + 2) * a ^ (j + 2)) := by ring
        _ < (j + 2) * (m * m) ^ (j + 1) * (2 * t ^ (j + 2) * C) :=
            Nat.mul_lt_mul_of_pos_left hlo
              (Nat.mul_pos (by omega) (pow_pos (Nat.mul_pos hm hm) _))
        _ = 2 * (j + 2) * (m * m) ^ (j + 1) * C * t ^ (j + 2) := by ring
    exact Nat.lt_of_mul_lt_mul_right key
  · have hsW : s ≤ 2 * m * W := by
      calc s ≤ W * (m + m - 1) := hW2
        _ ≤ W * (2 * m) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * m * W := by ring
    have hsj : s ^ (j + 2) ≤ 2 ^ j * s * m ^ (j + 2) * W ^ j := by
      calc s ^ (j + 2) = s * s * s ^ j := by ring
        _ ≤ s * (m * m) * (2 * m * W) ^ j := by gcongr
        _ = 2 ^ j * s * m ^ (j + 2) * W ^ j := by
            rw [mul_pow (2 * m) W j, mul_pow 2 m j]
            ring
    have key : 2 * (j + 2) * C * (t ^ (j + 2) * m ^ (j + 2)) <
        3 * 2 ^ j * ((j + 2) * s) * W ^ j * (t ^ (j + 2) * m ^ (j + 2)) := by
      calc 2 * (j + 2) * C * (t ^ (j + 2) * m ^ (j + 2))
          = (j + 2) * m ^ (j + 2) * (2 * t ^ (j + 2) * C) := by ring
        _ < (j + 2) * m ^ (j + 2) * (3 * (m ^ (j + 2) * a ^ (j + 2))) :=
            Nat.mul_lt_mul_of_pos_left hhi (Nat.mul_pos (by omega) (pow_pos hm _))
        _ = 3 * (j + 2) * ((m * m) ^ (j + 2) * a ^ (j + 2)) := by
            rw [mul_pow m m (j + 2)]
            ring
        _ = 3 * (j + 2) * (s ^ (j + 2) * t ^ (j + 2)) := by rw [hst]
        _ ≤ 3 * (j + 2) * (2 ^ j * s * m ^ (j + 2) * W ^ j * t ^ (j + 2)) := by gcongr
        _ = 3 * 2 ^ j * ((j + 2) * s) * W ^ j * (t ^ (j + 2) * m ^ (j + 2)) := by ring
    exact Nat.lt_of_mul_lt_mul_right key

end FlatCycles

end BaseMonoidLattice
