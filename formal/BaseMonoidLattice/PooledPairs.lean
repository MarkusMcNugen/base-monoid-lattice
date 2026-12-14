/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.CaseCPairs
public import BaseMonoidLattice.PooledCaseC
public import BaseMonoidLattice.GreedyCover
public import BaseMonoidLattice.Konig

/-!
# The pooled family's case (c) pairs

The pooled case (c) family of `PooledCaseC.lean` read by the checker's case (c) classification
(`CaseCPairs.lean`). Its largest width is `w` (`maxWidth_rel`). Holder `pos w i a` reaches each
meeting value `z < w` through two-step value `a` alone once its two first tuples share a chain
(`witness_pos`), each `x4_i` is thin to `x5_i` (`outRun_r4`), and a holder of rest start `i` holds
exactly when another holder of `i` shares its chain (`mem_holders_pos`). Under any cover a user of
a case (c) pair `(z, x5)` is a holder of a rest start `x5` more than `2 w` of whose holders hold
(`caseC_users_imp`), so the family has at most `w^3 (2 w + 1)` separated pairs
(`card_sepPairs_le`). Under a cover keeping each holder's first tuples together, every holder of
such a rest start is a user of every `(z, x5)`, which is in case (c) (`caseC_users_of`): the
separated pairs are the pairs `(pos w i a, z)` of the rest starts `i` all of whose `2 w + 1`
holders hold (`fullStarts`, `sepPairs_eq`), `|fullStarts| (2 w + 1) w` of them (`card_sepPairs`),
and the case (c) triples join `(pos w i a, z)` to `(a, i)` (`leastWitness_pos`, `joins_eq`), so
their largest matching has `|fullStarts| (2 w + 1)` joins (`matching_le`, `exists_matching`).

Under a cover keeping each rest start's holders in one chain every rest start is full
(`fullStarts_rest`): the family has `w^3 (2 w + 1)` separated pairs (`card_sepPairs_rest`) and
the largest matching `w^2 (2 w + 1)` joins (`max_matching_rest`); the probe's cover by rest start
(`restCh`, a chain cover: `restCh_comparable`) is one (`restCh_r0`, `restCh_r5`,
`card_sepPairs_restCh`, `max_matching_restCh`). Under the checker's greedy cover (`greedyCh`) each
holder's first tuples share a chain (`greedy_r0`), a rest start `i` with `i % w = 0` keeps its
holders in one chain (`greedy_zero`), and any other rest start's last holder joins the chain of the
previous rest start's last holder, which no other holder of `i` joins (`greedy_split`). So the full
rest starts are the `w` with `i % w = 0` (`fullStarts_greedy`, `card_starts_zero`) and the greedy
cover sees `w^2 (2 w + 1)` separated pairs (`card_sepPairs_greedy`).

With `N = 9 w^3 + 7 w^2 + w` and `W = w`, `w^3 (2 w + 1)` is `w (2 w + 1) / (9 w^2 + 7 w + 1)` of
`W N` (`cube_ratio`, `ratio_rest`), rising with `w` (`restRatio_lt_succ`), below `2/9`
(`restRatio_lt`, so every cover's separated pairs are: `ratio_lt`) and tending to it
(`tendsto_restRatio`); and the holders, `w^2 (2 w + 1)`, the greedy cover's separated pairs and the
largest matching under a cover by rest start, are `(2 w + 1) / (9 w^2 + 7 w + 1)` of `W N`
(`square_ratio`, `ratio_greedy`), falling with `w` (`holderRatio_succ_lt`). To three places the
first is `0.196` and `0.215` at `w = 2` and `8`, the second `0.098`, `0.068`, `0.052` and `0.027` at
`w = 2`, `3`, `4` and `8` (`restRatio_two`, `restRatio_eight`, `holderRatio_two`,
`holderRatio_three`, `holderRatio_four`, `holderRatio_eight`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace Pooled

open FlatCycles CaseCPairs Greedy

lemma mem_r0 {w x y : ℕ} : (x, y) ∈ r0 w ↔ x < w * w * s w ∧ (y = 2 * x ∨ y = 2 * x + 1) := by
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

lemma mem_r1 {w x y : ℕ} : (x, y) ∈ r1 w ↔ y < s w ∧ ∃ i < w * w, x = 2 * pos w i y := by
  unfold r1
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨i, a⟩, ha, h⟩
    simp only [Finset.mem_product, Finset.mem_range] at ha
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨ha.2, i, ha.1, rfl⟩
  · rintro ⟨hy, i, hi, rfl⟩
    exact ⟨(i, y), by simp [hi, hy], rfl⟩

lemma mem_r2 {w x y : ℕ} : (x, y) ∈ r2 w ↔ x < s w ∧ y < w := by
  unfold r2
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]

lemma mem_r3 {w x y : ℕ} : (x, y) ∈ r3 w ↔ x < w ∧ y < w * w := by
  unfold r3
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]

lemma mem_r4 {w x y : ℕ} : (x, y) ∈ r4 w ↔ x < w * w ∧ y = x := by
  unfold r4
  rw [Finset.mem_image]
  constructor
  · rintro ⟨i, hi, h⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨Finset.mem_range.mp hi, rfl⟩
  · rintro ⟨hx, hy⟩
    subst y
    exact ⟨x, Finset.mem_range.mpr hx, rfl⟩

lemma mem_r5 {w x y : ℕ} : (x, y) ∈ r5 w ↔ x < w * w ∧ ∃ a < s w, y = pos w x a := by
  unfold r5
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨i, a⟩, ha, h⟩
    simp only [Finset.mem_product, Finset.mem_range] at ha
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨ha.1, a, ha.2, rfl⟩
  · rintro ⟨hx, a, ha, rfl⟩
    exact ⟨(x, a), by simp [hx, ha], rfl⟩

lemma pos_lt {w i a : ℕ} (hw : 0 < w) (hi : i < w * w) (ha : a < s w) :
    pos w i a < w * w * s w := by
  unfold pos
  have h1 : i / w < w := Nat.div_lt_of_lt_mul hi
  have h2 := inner_lt (i := i) hw ha
  have h3 : (i / w + 1) * (s w * w) ≤ w * (s w * w) := Nat.mul_le_mul_right _ h1
  have h4 : w * (s w * w) = w * w * s w := by ring
  rw [Nat.add_mul, one_mul] at h3
  omega

lemma pos_lt_pos_iff {w i a a' : ℕ} (hw : 0 < w) : pos w i a < pos w i a' ↔ a < a' := by
  unfold pos
  constructor
  · intro h
    by_contra hc
    have : a' * w ≤ a * w := Nat.mul_le_mul_right w (by omega)
    omega
  · intro h
    have : a * w < a' * w := Nat.mul_lt_mul_of_pos_right h hw
    omega

/-- Within a block, rest start `i`'s holder `a` comes one place after rest start `i - 1`'s. -/
lemma pos_pred {w i a : ℕ} (hw : 0 < w) (hr : i % w ≠ 0) : pos w i a = pos w (i - 1) a + 1 := by
  have e := Nat.div_add_mod i w
  have hlt := Nat.mod_lt i hw
  rw [Nat.mul_comm] at e
  have e1 : i - 1 = i / w * w + (i % w - 1) := by omega
  have h1 : (i - 1) / w = i / w := by rw [e1]; exact radix_div (by omega)
  have h2 : (i - 1) % w = i % w - 1 := by rw [e1]; exact radix_mod (by omega)
  unfold pos
  rw [h1, h2]
  omega

/-- Within a block, rest start `i`'s holders before its last come before rest start `i - 1`'s last
holder. -/
lemma pos_mid_lt {w i a : ℕ} (hw : 0 < w) (hr : i % w ≠ 0) (ha : a < 2 * w) :
    pos w i a < pos w (i - 1) (2 * w) := by
  rw [pos_pred hw hr]
  have hw2 : 2 ≤ w := by
    have := Nat.mod_lt i hw
    omega
  have h : a * w + w ≤ 2 * w * w := by
    have := Nat.mul_le_mul_right w (show a + 1 ≤ 2 * w by omega)
    rwa [Nat.add_mul, one_mul] at this
  unfold pos
  omega

/-- `W`: the family's largest width is `w`. -/
theorem maxWidth_rel {w : ℕ} (hw : 0 < w) : maxWidth (rel w) = w := by
  unfold maxWidth
  apply le_antisymm
  · refine Finset.sup_le (fun j hj => ?_)
    have hj6 := Finset.mem_range.mp hj
    interval_cases j
    · change width (r0 w) ≤ w
      rw [width_r0 hw]
      exact hw
    · change width (r1 w) ≤ w
      exact (width_r1 w).le
    · change width (r2 w) ≤ w
      exact (width_r2 w).le
    · change width (r3 w) ≤ w
      exact (width_r3 w).le
    · change width (r4 w) ≤ w
      rw [width_r4 hw]
      exact hw
    · change width (r5 w) ≤ w
      exact (width_r5 w).le
  · have h := Finset.le_sup (f := fun j => width (rel w j))
      (Finset.mem_range.mpr (show 1 < 6 by norm_num))
    change width (r1 w) ≤ _ at h
    rwa [width_r1] at h

variable {w : ℕ} {ch : ℕ → ℕ × ℕ → ℕ}

/-- Holder `pos w i a` reaches each meeting value through two-step value `a` alone, its two first
tuples in one chain. -/
lemma witness_pos (hw : 0 < w) (h0 : ∀ p < w * w * s w, ch 0 (p, 2 * p) = ch 0 (p, 2 * p + 1))
    {i a z : ℕ} (hi : i < w * w) (ha : a < s w) (hz : z < w) :
    witness (rel w) ch (pos w i a) z = {a} := by
  have hp := pos_lt hw hi ha
  ext y2
  rw [mem_witness, Finset.mem_singleton]
  constructor
  · rintro ⟨y1, h0', -, h1, -⟩
    change (pos w i a, y1) ∈ r0 w at h0'
    change (y1, y2) ∈ r1 w at h1
    obtain ⟨-, hy⟩ := mem_r0.mp h0'
    obtain ⟨hy2, i', -, rfl⟩ := mem_r1.mp h1
    have he : pos w i' y2 = pos w i a := by omega
    exact (pos_inj hw hy2 ha he).2
  · intro h
    rw [h]
    refine ⟨2 * pos w i a, mem_r0.mpr ⟨hp, Or.inl rfl⟩, ?_, mem_r1.mpr ⟨ha, i, hi, rfl⟩,
      mem_r2.mpr ⟨ha, hz⟩⟩
    have hsub : ({(pos w i a, 2 * pos w i a), (pos w i a, 2 * pos w i a + 1)} :
        Finset (ℕ × ℕ)) ⊆ (r0 w).filter (fun u => u.1 = pos w i a ∧
          ch 0 u = ch 0 (pos w i a, 2 * pos w i a)) := by
      intro u hu
      rw [Finset.mem_insert, Finset.mem_singleton] at hu
      rw [Finset.mem_filter]
      rcases hu with rfl | rfl
      · exact ⟨mem_r0.mpr ⟨hp, Or.inl rfl⟩, rfl, rfl⟩
      · exact ⟨mem_r0.mpr ⟨hp, Or.inr rfl⟩, rfl, (h0 _ hp).symm⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair (fun h => by simp only [Prod.mk.injEq] at h; omega)] at hcard
    exact hcard

/-- Each `x4_i` has one tuple, so it is thin to `x5_i`. -/
lemma outRun_r4 {i : ℕ} (hi : i < w * w) : outRun (rel w) ch 4 (i, i) = 1 := by
  unfold outRun
  rw [Finset.card_eq_one]
  refine ⟨(i, i), Finset.ext (fun u => ?_)⟩
  rw [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hu, h1, -⟩
    obtain ⟨x, y⟩ := u
    change (x, y) ∈ r4 w at hu
    obtain ⟨-, rfl⟩ := mem_r4.mp hu
    dsimp only at h1
    rw [h1]
  · rintro rfl
    exact ⟨mem_r4.mpr ⟨hi, rfl⟩, rfl, rfl⟩

/-- Each holder has one rest start, so its tuple from it is thin at the holder. -/
lemma inRun_r5 (hw : 0 < w) {i a : ℕ} (hi : i < w * w) (ha : a < s w) :
    inRun (rel w) ch 5 (i, pos w i a) = 1 := by
  unfold inRun
  rw [Finset.card_eq_one]
  refine ⟨(i, pos w i a), Finset.ext (fun u => ?_)⟩
  rw [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hu, h2, -⟩
    obtain ⟨x, y⟩ := u
    change (x, y) ∈ r5 w at hu
    obtain ⟨-, a', ha', rfl⟩ := mem_r5.mp hu
    dsimp only at h2
    obtain ⟨rfl, rfl⟩ := pos_inj hw ha' ha h2
    rfl
  · rintro rfl
    exact ⟨mem_r5.mpr ⟨hi, a, ha, rfl⟩, rfl, rfl⟩

/-- A holder's tuple from its rest start is fat there exactly when another holder of the rest start
shares its chain. -/
lemma two_le_outRun_r5 (hw : 0 < w) {i a : ℕ} (hi : i < w * w) (ha : a < s w) :
    2 ≤ outRun (rel w) ch 5 (i, pos w i a) ↔
      ∃ a' < s w, a' ≠ a ∧ ch 5 (i, pos w i a') = ch 5 (i, pos w i a) := by
  unfold outRun
  constructor
  · intro h
    by_contra hne
    simp only [not_exists, not_and] at hne
    have hsub : (rel w 5).filter (fun u => u.1 = (i, pos w i a).1 ∧
        ch 5 u = ch 5 (i, pos w i a)) ⊆ {(i, pos w i a)} := by
      intro u hu
      obtain ⟨hu, h1, h2⟩ := Finset.mem_filter.mp hu
      obtain ⟨x, y⟩ := u
      change (x, y) ∈ r5 w at hu
      obtain ⟨-, a', ha', rfl⟩ := mem_r5.mp hu
      dsimp only at h1
      subst h1
      rw [Finset.mem_singleton]
      by_cases haa : a' = a
      · rw [haa]
      · exact absurd h2 (hne a' ha' haa)
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton] at this
    omega
  · rintro ⟨a', ha', hne, hch⟩
    have hsub : ({(i, pos w i a), (i, pos w i a')} : Finset (ℕ × ℕ)) ⊆
        (rel w 5).filter (fun u => u.1 = (i, pos w i a).1 ∧ ch 5 u = ch 5 (i, pos w i a)) := by
      intro u hu
      rw [Finset.mem_insert, Finset.mem_singleton] at hu
      rw [Finset.mem_filter]
      rcases hu with rfl | rfl
      · exact ⟨mem_r5.mpr ⟨hi, a, ha, rfl⟩, rfl, rfl⟩
      · exact ⟨mem_r5.mpr ⟨hi, a', ha', rfl⟩, rfl, hch⟩
    have hcard := Finset.card_le_card hsub
    rwa [Finset.card_pair (fun h => hne ((pos_inj hw ha ha' (Prod.mk.inj h).2).2.symm))]
      at hcard

/-- The holders of rest start `i`: its holders that share a chain with another of them. -/
lemma mem_holders_pos (hw : 0 < w) {i v : ℕ} (hi : i < w * w) :
    v ∈ holders (rel w) ch i ↔ ∃ a < s w, v = pos w i a ∧
      ∃ a' < s w, a' ≠ a ∧ ch 5 (i, pos w i a') = ch 5 (i, pos w i a) := by
  rw [mem_holders]
  constructor
  · rintro ⟨h5, -, h2⟩
    change (i, v) ∈ r5 w at h5
    obtain ⟨-, a, ha, rfl⟩ := mem_r5.mp h5
    exact ⟨a, ha, rfl, (two_le_outRun_r5 hw hi ha).mp h2⟩
  · rintro ⟨a, ha, rfl, h⟩
    exact ⟨mem_r5.mpr ⟨hi, a, ha, rfl⟩, inRun_r5 hw hi ha, (two_le_outRun_r5 hw hi ha).mpr h⟩

lemma holders_subset (hw : 0 < w) {i : ℕ} (hi : i < w * w) :
    holders (rel w) ch i ⊆ (range (s w)).image (pos w i) := by
  intro v hv
  obtain ⟨a, ha, rfl, -⟩ := (mem_holders_pos hw hi).mp hv
  exact Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr ha, rfl⟩

lemma card_image_pos (hw : 0 < w) (i : ℕ) : ((range (s w)).image (pos w i)).card = s w := by
  rw [Finset.card_image_of_injOn (fun a ha a' ha' h => (pos_inj hw
    (Finset.mem_range.mp (Finset.mem_coe.mp ha)) (Finset.mem_range.mp (Finset.mem_coe.mp ha'))
      h).2), Finset.card_range]

variable (w ch) in
/-- The rest starts all of whose `2 w + 1` holders hold: more than `2 w` of them. -/
def fullStarts : Finset ℕ := (range (w * w)).filter (fun i => 2 * w < (holders (rel w) ch i).card)

/-- A user `v` of a case (c) pair `(z, x5)` of the family: `x5` is a rest start more than `2 w` of
whose holders hold, `z` a meeting value, and `v` a holder of `x5`. -/
lemma caseC_users_imp (hw : 0 < w) {v z x5 : ℕ}
    (h : CaseC (rel w) ch z x5 ∧ v ∈ users (rel w) ch z x5) :
    x5 < w * w ∧ 2 * w < (holders (rel w) ch x5).card ∧ z < w ∧ ∃ a < s w, v = pos w x5 a := by
  obtain ⟨⟨⟨⟨t, ht, ht2, -, ht3⟩, -⟩, hW, -⟩, hu⟩ := h
  obtain ⟨x, y⟩ := t
  change (x, y) ∈ r4 w at ht
  obtain ⟨hx, hy⟩ := mem_r4.mp ht
  subst y
  dsimp only at ht2
  subst ht2
  change (z, x) ∈ r3 w at ht3
  obtain ⟨hz, -⟩ := mem_r3.mp ht3
  rw [maxWidth_rel hw] at hW
  obtain ⟨a, ha, rfl, -⟩ := (mem_holders_pos hw hx).mp (mem_users.mp hu).1
  exact ⟨hx, lt_of_lt_of_le hW (Finset.card_le_card (Finset.filter_subset _ _)), hz, a, ha, rfl⟩

/-- With each holder's two first tuples in one chain, every holder of a full rest start `i` is a
user of `(z, i)`, which is in case (c), for every meeting value `z`. -/
lemma caseC_users_of (hw : 0 < w)
    (h0 : ∀ p < w * w * s w, ch 0 (p, 2 * p) = ch 0 (p, 2 * p + 1)) {i a z' : ℕ}
    (hi : i ∈ fullStarts w ch) (ha : a < s w) (hz : z' < w) :
    CaseC (rel w) ch z' i ∧ pos w i a ∈ users (rel w) ch z' i := by
  obtain ⟨hi, hfull⟩ := Finset.mem_filter.mp hi
  rw [Finset.mem_range] at hi
  have hhold : holders (rel w) ch i = (range (s w)).image (pos w i) :=
    Finset.eq_of_subset_of_card_le (holders_subset hw hi)
      (by rw [card_image_pos hw]; unfold s; omega)
  have hwit : ∀ a' < s w, witness (rel w) ch (pos w i a') z' = {a'} :=
    fun a' ha' => witness_pos hw h0 hi ha' hz
  have husers : users (rel w) ch z' i = (range (s w)).image (pos w i) := by
    unfold users
    rw [hhold, Finset.filter_true_of_mem]
    intro v hv
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp hv
    rw [hwit a' (Finset.mem_range.mp ha')]
    exact Finset.singleton_nonempty a'
  have hinj : Set.InjOn (pos w i) (range (s w) : Set ℕ) := fun x hx y hy h =>
    (pos_inj hw (Finset.mem_range.mp (Finset.mem_coe.mp hx))
      (Finset.mem_range.mp (Finset.mem_coe.mp hy)) h).2
  have hone : ∀ a' ∈ range (s w), (witness (rel w) ch (pos w i a') z').card = 1 :=
    fun a' ha' => by rw [hwit a' (Finset.mem_range.mp ha'), Finset.card_singleton]
  have hU : (range (s w)).biUnion (fun a' => witness (rel w) ch (pos w i a') z') =
      range (s w) := by
    ext y
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨a', ha', hy⟩
      rw [hwit a' (Finset.mem_range.mp ha'), Finset.mem_singleton] at hy
      rw [hy]
      exact ha'
    · intro hy
      exact ⟨y, hy, by rw [hwit y (Finset.mem_range.mp hy)]; exact Finset.mem_singleton_self y⟩
  refine ⟨⟨⟨⟨(i, i), mem_r4.mpr ⟨hi, rfl⟩, rfl, outRun_r4 hi, mem_r3.mpr ⟨hz, hi⟩⟩, ?_⟩,
    ?_, ?_⟩, ?_⟩
  · rw [hhold]
    exact ⟨pos w i 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by unfold s; omega), rfl⟩⟩
  · rw [husers, card_image_pos hw, maxWidth_rel hw]
    unfold s
    omega
  · rw [husers, Finset.sum_image hinj, Finset.sum_const_nat hone, Finset.image_biUnion, hU]
    rw [Finset.card_range, Nat.mul_one]
  · rw [husers]
    exact Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr ha, rfl⟩

/-- Under a cover keeping each holder's two first tuples in one chain, the separated pairs are the
pairs `(pos w i a, z)` of the full rest starts `i`, holders `a` and meeting values `z`. -/
theorem sepPairs_eq (hw : 0 < w) (h0 : ∀ p < w * w * s w, ch 0 (p, 2 * p) = ch 0 (p, 2 * p + 1)) :
    sepPairs (rel w) ch =
      ((fullStarts w ch ×ˢ range (s w)) ×ˢ range w).image (fun x => (pos w x.1.1 x.1.2, x.2)) := by
  ext ⟨v, z⟩
  rw [mem_sepPairs, Finset.mem_image]
  constructor
  · rintro ⟨x5, h⟩
    obtain ⟨hx, hfull, hz, a, ha, rfl⟩ := caseC_users_imp hw h
    exact ⟨((x5, a), z), Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx, hfull⟩, Finset.mem_range.mpr ha⟩,
      Finset.mem_range.mpr hz⟩, rfl⟩
  · rintro ⟨⟨⟨i, a⟩, z'⟩, hx, he⟩
    simp only [Finset.mem_product] at hx
    obtain ⟨⟨hi, ha⟩, hz⟩ := hx
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨i, caseC_users_of hw h0 hi (Finset.mem_range.mp ha) (Finset.mem_range.mp hz)⟩

/-- Under any cover the family has at most `w^3 (2 w + 1)` separated pairs. -/
theorem card_sepPairs_le (hw : 0 < w) : (sepPairs (rel w) ch).card ≤ w ^ 3 * (2 * w + 1) := by
  have hsub : sepPairs (rel w) ch ⊆ ((range (w * w) ×ˢ range (s w)) ×ˢ range w).image
      (fun x => (pos w x.1.1 x.1.2, x.2)) := by
    rintro ⟨v, z⟩ hp
    obtain ⟨x5, h⟩ := mem_sepPairs.mp hp
    obtain ⟨hx, -, hz, a, ha, rfl⟩ := caseC_users_imp hw h
    exact Finset.mem_image.mpr ⟨((x5, a), z), by simp [hx, ha, hz], rfl⟩
  calc (sepPairs (rel w) ch).card
      ≤ (((range (w * w) ×ˢ range (s w)) ×ˢ range w).image
          (fun x => (pos w x.1.1 x.1.2, x.2))).card := Finset.card_le_card hsub
    _ ≤ ((range (w * w) ×ˢ range (s w)) ×ˢ range w).card := Finset.card_image_le
    _ = w ^ 3 * (2 * w + 1) := by
      rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range,
        Finset.card_range]
      unfold s
      ring

/-- Under a cover keeping each holder's two first tuples in one chain, the separated pairs number
`|fullStarts| (2 w + 1) w`. -/
theorem card_sepPairs (hw : 0 < w)
    (h0 : ∀ p < w * w * s w, ch 0 (p, 2 * p) = ch 0 (p, 2 * p + 1)) :
    (sepPairs (rel w) ch).card = (fullStarts w ch).card * s w * w := by
  rw [sepPairs_eq hw h0, Finset.card_image_of_injOn, Finset.card_product, Finset.card_product,
    Finset.card_range, Finset.card_range]
  rintro ⟨⟨i, a⟩, z⟩ hx ⟨⟨i', a'⟩, z'⟩ hx' h
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hx hx'
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨rfl, rfl⟩ := pos_inj hw hx.1.2 hx'.1.2 h1
  rw [h2]

/-- Under a cover keeping each rest start's holders in one chain, every rest start is full. -/
lemma fullStarts_rest (hw : 0 < w)
    (h5 : ∀ i < w * w, ∀ a < s w, ∀ a' < s w, ch 5 (i, pos w i a) = ch 5 (i, pos w i a')) :
    fullStarts w ch = range (w * w) := by
  unfold fullStarts
  refine Finset.filter_true_of_mem (fun i hi => ?_)
  have hi' := Finset.mem_range.mp hi
  have hhold : holders (rel w) ch i = (range (s w)).image (pos w i) := by
    refine Finset.Subset.antisymm (holders_subset hw hi') (fun v hv => ?_)
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    have ha' := Finset.mem_range.mp ha
    have hmate : ∃ a' < s w, a' ≠ a := by
      rcases Nat.eq_zero_or_pos a with rfl | hpos
      · exact ⟨1, by unfold s; omega, by omega⟩
      · exact ⟨0, by unfold s; omega, by omega⟩
    obtain ⟨a', ha'', hne⟩ := hmate
    exact (mem_holders_pos hw hi').mpr ⟨a, ha', rfl, a', ha'', hne, h5 i hi' a' ha'' a ha'⟩
  rw [hhold, card_image_pos hw]
  unfold s
  omega

/-- Under a cover keeping each rest start's holders in one chain, and each holder's two first
tuples in one, every rest start is full: `w^3 (2 w + 1)` separated pairs. -/
theorem card_sepPairs_rest (hw : 0 < w)
    (h0 : ∀ p < w * w * s w, ch 0 (p, 2 * p) = ch 0 (p, 2 * p + 1))
    (h5 : ∀ i < w * w, ∀ a < s w, ∀ a' < s w, ch 5 (i, pos w i a) = ch 5 (i, pos w i a')) :
    (sepPairs (rel w) ch).card = w ^ 3 * (2 * w + 1) := by
  rw [card_sepPairs hw h0, fullStarts_rest hw h5, Finset.card_range]
  unfold s
  ring

variable (w) in
/-- The checker's greedy cover: `chain_partition` on each relation's tuples in lexicographic
order. -/
def greedyCh (j : ℕ) (t : ℕ × ℕ) : ℕ := chainIn (sortedList (rel w j)) t

variable (w) in
/-- The probe's cover by rest start (`pooled_casec_cover`): `R5` with one chain per rest start
residue mod `w`, the greedy cover elsewhere. -/
def restCh (j : ℕ) (t : ℕ × ℕ) : ℕ := if j = 5 then t.1 % w else greedyCh w j t

lemma lexLt_asymm {p q : ℕ × ℕ} (h : LexLt p q) (h' : LexLt q p) : False := by
  unfold LexLt at h h'
  omega

lemma lexLt_irrefl (p : ℕ × ℕ) : ¬ LexLt p p := fun h => lexLt_asymm h h

/-- The greedy cover keeps each holder's two first tuples in one chain. -/
lemma greedy_r0 {p : ℕ} (hp : p < w * w * s w) :
    greedyCh w 0 (p, 2 * p) = greedyCh w 0 (p, 2 * p + 1) := by
  have hL := sortedList_lexLt (rel w 0)
  have ha : (p, 2 * p) ∈ sortedList (rel w 0) := mem_sortedList.mpr (mem_r0.mpr ⟨hp, Or.inl rfl⟩)
  have hb : (p, 2 * p + 1) ∈ sortedList (rel w 0) :=
    mem_sortedList.mpr (mem_r0.mpr ⟨hp, Or.inr rfl⟩)
  obtain ⟨pre, post, hsplit⟩ := exists_split_adj hL ha hb (Or.inr ⟨rfl, Nat.lt_succ_self _⟩)
    (fun x _ hx => by
      obtain ⟨h1, h2⟩ := hx
      unfold LexLt at h1 h2
      dsimp only at h1 h2
      omega)
  have hpre : ∀ q ∈ pre, LexLt q (p, 2 * p) := by
    intro q hq
    have hL' := hL
    rw [hsplit] at hL'
    exact (List.pairwise_append.mp hL').2.2 q hq _ List.mem_cons_self
  unfold greedyCh
  refine (chainIn_next hL hsplit (Nat.le_succ _) (fun q hq => ?_)).symm
  have hqL : q ∈ sortedList (rel w 0) := by rw [hsplit]; exact List.mem_append_left _ hq
  have hlt := hpre q hq
  obtain ⟨x, y⟩ := q
  obtain ⟨-, hy⟩ := mem_r0.mp (mem_sortedList.mp hqL)
  unfold LexLt at hlt
  dsimp only at hlt ⊢
  omega

/-- Under the greedy cover a rest start `i` with `i % w = 0` keeps its holders in one chain: every
earlier tuple's second value lies below its holders'. -/
lemma greedy_zero (hw : 0 < w) {i : ℕ} (hi : i < w * w) (hr : i % w = 0) :
    ∀ a < s w, greedyCh w 5 (i, pos w i a) = greedyCh w 5 (i, pos w i 0) := by
  have hL := sortedList_lexLt (rel w 5)
  intro a
  induction a with
  | zero => intro _; rfl
  | succ a ih =>
    intro ha
    rw [← ih (by omega)]
    have hA : (i, pos w i a) ∈ sortedList (rel w 5) :=
      mem_sortedList.mpr (mem_r5.mpr ⟨hi, a, by omega, rfl⟩)
    have hB : (i, pos w i (a + 1)) ∈ sortedList (rel w 5) :=
      mem_sortedList.mpr (mem_r5.mpr ⟨hi, a + 1, ha, rfl⟩)
    have hlt : pos w i a < pos w i (a + 1) := (pos_lt_pos_iff hw).mpr (Nat.lt_succ_self a)
    obtain ⟨pre, post, hsplit⟩ := exists_split_adj hL hA hB (Or.inr ⟨rfl, hlt⟩) (fun x hx hx2 => by
      obtain ⟨h1, h2⟩ := hx2
      obtain ⟨x1, x2⟩ := x
      obtain ⟨-, a'', -, rfl⟩ := mem_r5.mp (mem_sortedList.mp hx)
      unfold LexLt at h1 h2
      dsimp only at h1 h2
      rcases h1 with h1 | ⟨rfl, h1⟩
      · rcases h2 with h2 | ⟨h2, -⟩ <;> omega
      · rcases h2 with h2 | ⟨-, h2⟩
        · omega
        · rw [pos_lt_pos_iff hw] at h1 h2
          omega)
    unfold greedyCh
    refine chainIn_next hL hsplit hlt.le (fun q hq => ?_)
    have hlex : LexLt q (i, pos w i a) := by
      have hL' := hL
      rw [hsplit] at hL'
      exact (List.pairwise_append.mp hL').2.2 q hq _ List.mem_cons_self
    have hqL : q ∈ sortedList (rel w 5) := by rw [hsplit]; exact List.mem_append_left _ hq
    obtain ⟨x1, x2⟩ := q
    obtain ⟨-, a'', ha'', rfl⟩ := mem_r5.mp (mem_sortedList.mp hqL)
    have hq2 : pos w x1 a'' < pos w i a := by
      unfold LexLt at hlex
      dsimp only at hlex
      rcases hlex with h | ⟨rfl, h⟩
      · have hd : x1 / w < i / w := by
          rw [Nat.div_lt_iff_lt_mul hw]
          have e := Nat.div_add_mod i w
          rw [hr, Nat.add_zero, Nat.mul_comm] at e
          rw [e]
          exact h
        unfold pos
        exact radix_lt (inner_lt (i := x1) hw ha'') hd
      · exact h
    dsimp only
    exact ⟨by omega, by omega⟩

/-- Under the greedy cover the last holder of a rest start `i` with `i % w ≠ 0` joins the chain of
the previous rest start's last holder, which no other holder of `i` joins. -/
lemma greedy_split (hw : 0 < w) {i : ℕ} (hi : i < w * w) (hr : i % w ≠ 0) :
    ∀ a < 2 * w, greedyCh w 5 (i, pos w i a) ≠ greedyCh w 5 (i, pos w i (2 * w)) := by
  have hL := sortedList_lexLt (rel w 5)
  have hi1 : 1 ≤ i := Nat.pos_of_ne_zero (fun h => hr (by rw [h, Nat.zero_mod]))
  have hs : 2 * w < s w := by unfold s; omega
  have hAL : (i - 1, pos w (i - 1) (2 * w)) ∈ sortedList (rel w 5) :=
    mem_sortedList.mpr (mem_r5.mpr ⟨by omega, 2 * w, hs, rfl⟩)
  have hBL : (i, pos w i (2 * w)) ∈ sortedList (rel w 5) :=
    mem_sortedList.mpr (mem_r5.mpr ⟨hi, 2 * w, hs, rfl⟩)
  have hpred : pos w i (2 * w) = pos w (i - 1) (2 * w) + 1 := pos_pred hw hr
  have hAB : LexLt (i - 1, pos w (i - 1) (2 * w)) (i, pos w i (2 * w)) :=
    Or.inl (by dsimp only; omega)
  obtain ⟨pre, rest, hsplit1⟩ := List.append_of_mem hAL
  have hL1 := hL
  rw [hsplit1] at hL1
  obtain ⟨-, hrestP, hpreA⟩ := List.pairwise_append.mp hL1
  obtain ⟨hArest, hrestP'⟩ := List.pairwise_cons.mp hrestP
  have hBrest : (i, pos w i (2 * w)) ∈ rest := by
    have h := hBL
    rw [hsplit1] at h
    rcases List.mem_append.mp h with h | h
    · exact absurd (hpreA _ h _ List.mem_cons_self) (fun h' => lexLt_asymm h' hAB)
    · rcases List.mem_cons.mp h with h | h
      · exfalso
        have := congrArg Prod.fst h
        dsimp only at this
        omega
      · exact h
  obtain ⟨mid, post, hsplit2⟩ := List.append_of_mem hBrest
  rw [hsplit2] at hArest hrestP'
  obtain ⟨-, hBP, hmidB⟩ := List.pairwise_append.mp hrestP'
  obtain ⟨hBpost, -⟩ := List.pairwise_cons.mp hBP
  have hsplit : sortedList (rel w 5) =
      pre ++ [(i - 1, pos w (i - 1) (2 * w))] ++ mid ++ (i, pos w i (2 * w)) :: post := by
    rw [hsplit1, hsplit2]
    simp
  have hbetween : ∀ x ∈ sortedList (rel w 5), LexLt (i - 1, pos w (i - 1) (2 * w)) x →
      LexLt x (i, pos w i (2 * w)) → x ∈ mid := by
    intro x hx h1 h2
    rw [hsplit1, hsplit2] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact absurd (hpreA _ hx _ List.mem_cons_self) (fun h => lexLt_asymm h h1)
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact absurd h1 (lexLt_irrefl _)
      · rcases List.mem_append.mp hx with hx | hx
        · exact hx
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact absurd h2 (lexLt_irrefl _)
          · exact absurd (hBpost _ hx) (fun h => lexLt_asymm h h2)
  have hmid : ∀ p ∈ mid, p.2 < (i - 1, pos w (i - 1) (2 * w)).2 := by
    intro p hp
    have hpL : p ∈ sortedList (rel w 5) := by
      rw [hsplit1, hsplit2]
      simp [hp]
    have h1 := hArest p (List.mem_append_left _ hp)
    have h2 := hmidB p hp _ List.mem_cons_self
    obtain ⟨x1, x2⟩ := p
    obtain ⟨-, a'', ha'', rfl⟩ := mem_r5.mp (mem_sortedList.mp hpL)
    unfold LexLt at h1 h2
    dsimp only at h1 h2 ⊢
    have hx1 : x1 = i := by
      rcases h1 with h1 | ⟨h1, h1'⟩
      · rcases h2 with h2 | ⟨h2, -⟩ <;> omega
      · exfalso
        rw [← h1, pos_lt_pos_iff hw] at h1'
        unfold s at ha''
        omega
    subst hx1
    have ha2 : a'' < 2 * w := by
      rcases h2 with h2 | ⟨-, h2⟩
      · omega
      · exact (pos_lt_pos_iff hw).mp h2
    exact pos_mid_lt hw hr ha2
  have hfresh : ∀ q ∈ pre, q.2 ≠ (i - 1, pos w (i - 1) (2 * w)).2 ∧
      ¬ ((i - 1, pos w (i - 1) (2 * w)).2 < q.2 ∧ q.2 ≤ (i, pos w i (2 * w)).2) := by
    intro q hq
    have hqA := hpreA q hq _ List.mem_cons_self
    have hqL : q ∈ sortedList (rel w 5) := by rw [hsplit1]; exact List.mem_append_left _ hq
    obtain ⟨x1, x2⟩ := q
    obtain ⟨-, a'', ha'', rfl⟩ := mem_r5.mp (mem_sortedList.mp hqL)
    dsimp only
    constructor
    · intro he
      obtain ⟨rfl, rfl⟩ := pos_inj hw ha'' hs he
      exact lexLt_irrefl _ hqA
    · rintro ⟨hlt, hle⟩
      have he : pos w x1 a'' = pos w i (2 * w) := by omega
      obtain ⟨rfl, rfl⟩ := pos_inj hw ha'' hs he
      exact lexLt_asymm hqA hAB
  have hjump := chainIn_jump hL hsplit (by dsimp only; omega) hmid hfresh
  intro a ha
  have hmem : (i, pos w i a) ∈ mid := hbetween _
    (mem_sortedList.mpr (mem_r5.mpr ⟨hi, a, by unfold s; omega, rfl⟩))
    (Or.inl (by dsimp only; omega)) (Or.inr ⟨rfl, (pos_lt_pos_iff hw).mpr ha⟩)
  unfold greedyCh
  rw [hjump.1]
  exact hjump.2 _ hmem

/-- Under the greedy cover the full rest starts are those with `i % w = 0`. -/
theorem fullStarts_greedy (hw : 0 < w) :
    fullStarts w (greedyCh w) = (range (w * w)).filter (fun i => i % w = 0) := by
  ext i
  simp only [fullStarts, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hi, hfull⟩
    refine ⟨hi, ?_⟩
    by_contra hr
    have hs : 2 * w < s w := by unfold s; omega
    have hnot : pos w i (2 * w) ∉ holders (rel w) (greedyCh w) i := by
      intro hmem
      obtain ⟨a, ha, he, a', ha', hne, hch⟩ := (mem_holders_pos hw hi).mp hmem
      have ha2 : a = 2 * w := (pos_inj hw hs ha he).2.symm
      subst ha2
      exact greedy_split hw hi hr a' (by unfold s at ha'; omega) hch
    have hsub : holders (rel w) (greedyCh w) i ⊆
        ((range (s w)).image (pos w i)).erase (pos w i (2 * w)) :=
      fun v hv => Finset.mem_erase.mpr ⟨fun h => hnot (h ▸ hv), holders_subset hw hi hv⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_image.mpr ⟨2 * w, Finset.mem_range.mpr hs, rfl⟩),
      card_image_pos hw] at hle
    unfold s at hle
    omega
  · rintro ⟨hi, hr⟩
    refine ⟨hi, ?_⟩
    have hhold : holders (rel w) (greedyCh w) i = (range (s w)).image (pos w i) := by
      refine Finset.Subset.antisymm (holders_subset hw hi) (fun v hv => ?_)
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
      have ha' := Finset.mem_range.mp ha
      have hmate : ∃ a' < s w, a' ≠ a := by
        rcases Nat.eq_zero_or_pos a with rfl | hpos
        · exact ⟨1, by unfold s; omega, by omega⟩
        · exact ⟨0, by unfold s; omega, by omega⟩
      obtain ⟨a', ha'', hne⟩ := hmate
      exact (mem_holders_pos hw hi).mpr ⟨a, ha', rfl, a', ha'', hne,
        by rw [greedy_zero hw hi hr a' ha'', greedy_zero hw hi hr a ha']⟩
    rw [hhold, card_image_pos hw]
    unfold s
    omega

lemma card_starts_zero (hw : 0 < w) :
    ((range (w * w)).filter (fun i => i % w = 0)).card = w := by
  have e : (range (w * w)).filter (fun i => i % w = 0) = (range w).image (fun b => b * w) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hi, hr⟩
      refine ⟨i / w, Nat.div_lt_of_lt_mul hi, ?_⟩
      have := Nat.div_add_mod i w
      rw [hr, Nat.add_zero, Nat.mul_comm] at this
      exact this
    · rintro ⟨b, hb, rfl⟩
      exact ⟨Nat.mul_lt_mul_of_pos_right hb hw, Nat.mul_mod_left b w⟩
  rw [e, Finset.card_image_of_injective _ (fun b b' h => Nat.eq_of_mul_eq_mul_right hw h),
    Finset.card_range]

/-- The greedy cover sees `w^2 (2 w + 1)` separated pairs. -/
theorem card_sepPairs_greedy (hw : 0 < w) :
    (sepPairs (rel w) (greedyCh w)).card = w ^ 2 * (2 * w + 1) := by
  rw [card_sepPairs hw (fun p hp => greedy_r0 hp), fullStarts_greedy hw, card_starts_zero hw]
  unfold s
  ring

/-- `restCh` is a chain cover: tuples of one relation in one class are comparable. -/
theorem restCh_comparable (hw : 0 < w) {j : ℕ} {t t' : ℕ × ℕ} (ht : t ∈ rel w j)
    (ht' : t' ∈ rel w j) (h : restCh w j t = restCh w j t') : Comparable t t' := by
  unfold restCh at h
  split_ifs at h with hj
  · subst hj
    obtain ⟨x, y⟩ := t
    obtain ⟨x', y'⟩ := t'
    change (x, y) ∈ r5 w at ht
    change (x', y') ∈ r5 w at ht'
    obtain ⟨-, a, ha, rfl⟩ := mem_r5.mp ht
    obtain ⟨-, a', ha', rfl⟩ := mem_r5.mp ht'
    exact comparable_r5 hw ha ha' h
  · exact chainIn_comparable (sortedList_lexLt _) (mem_sortedList.mpr ht)
      (mem_sortedList.mpr ht') h

lemma restCh_r0 {p : ℕ} (hp : p < w * w * s w) :
    restCh w 0 (p, 2 * p) = restCh w 0 (p, 2 * p + 1) := by
  simpa [restCh] using greedy_r0 hp

lemma restCh_r5 :
    ∀ i < w * w, ∀ a < s w, ∀ a' < s w, restCh w 5 (i, pos w i a) = restCh w 5 (i, pos w i a') :=
  fun i _ a _ a' _ => by simp [restCh]

/-- Under the probe's cover by rest start the family has `w^3 (2 w + 1)` separated pairs. -/
theorem card_sepPairs_restCh (hw : 0 < w) :
    (sepPairs (rel w) (restCh w)).card = w ^ 3 * (2 * w + 1) :=
  card_sepPairs_rest hw (fun _ hp => restCh_r0 hp) restCh_r5

lemma leastWitness_pos (hw : 0 < w)
    (h0 : ∀ p < w * w * s w, ch 0 (p, 2 * p) = ch 0 (p, 2 * p + 1)) {i a z : ℕ}
    (hi : i < w * w) (ha : a < s w) (hz : z < w) : leastWitness (rel w) ch (pos w i a) z = a := by
  simp [leastWitness, witness_pos hw h0 hi ha hz]

/-- With each holder's two first tuples in one chain, the case (c) triples join `(pos w i a, z)` to
`(a, i)` for the full rest starts `i`, holders `a` and meeting values `z`. -/
theorem joins_eq (hw : 0 < w) (h0 : ∀ p < w * w * s w, ch 0 (p, 2 * p) = ch 0 (p, 2 * p + 1)) :
    joins (rel w) ch = ((fullStarts w ch ×ˢ range (s w)) ×ˢ range w).image
      (fun x => ((pos w x.1.1 x.1.2, x.2), (x.1.2, x.1.1))) := by
  ext ⟨⟨v, z⟩, ⟨y, x5⟩⟩
  rw [mem_joins, Finset.mem_image]
  constructor
  · rintro ⟨hc, hu, rfl⟩
    obtain ⟨hx, hfull, hz, a, ha, rfl⟩ := caseC_users_imp hw ⟨hc, hu⟩
    refine ⟨((x5, a), z), Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hx, hfull⟩, Finset.mem_range.mpr ha⟩,
      Finset.mem_range.mpr hz⟩, ?_⟩
    rw [leastWitness_pos hw h0 hx ha hz]
  · rintro ⟨⟨⟨i, a⟩, z'⟩, hx, he⟩
    simp only [Finset.mem_product] at hx
    obtain ⟨⟨hi, ha⟩, hz⟩ := hx
    simp only [Prod.mk.injEq] at he
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := he
    obtain ⟨hc, hu⟩ := caseC_users_of hw h0 hi (Finset.mem_range.mp ha) (Finset.mem_range.mp hz)
    refine ⟨hc, hu, ?_⟩
    rw [leastWitness_pos hw h0 (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      (Finset.mem_range.mp ha) (Finset.mem_range.mp hz)]

open Konig in
/-- A matching of the case (c) triples' joins takes each pair `(a, i)` once: at most
`|fullStarts| (2 w + 1)` joins. -/
theorem matching_le (hw : 0 < w) (h0 : ∀ p < w * w * s w, ch 0 (p, 2 * p) = ch 0 (p, 2 * p + 1))
    {M : Finset ((ℕ × ℕ) × (ℕ × ℕ))} (hM : IsMatching (joins (rel w) ch) M) :
    M.card ≤ (fullStarts w ch).card * s w := by
  calc M.card ≤ ((joins (rel w) ch).image Prod.snd).card := card_matching_le_snd hM
    _ ≤ ((fullStarts w ch ×ˢ range (s w)).image (fun x => (x.2, x.1))).card := by
        apply Finset.card_le_card
        rw [joins_eq hw h0]
        intro p hp
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨⟨⟨i, a⟩, z⟩, hx, rfl⟩ := Finset.mem_image.mp he
        simp only [Finset.mem_product] at hx
        exact Finset.mem_image.mpr ⟨(i, a), Finset.mem_product.mpr hx.1, rfl⟩
    _ ≤ (fullStarts w ch ×ˢ range (s w)).card := Finset.card_image_le
    _ = (fullStarts w ch).card * s w := by rw [Finset.card_product, Finset.card_range]

open Konig in
/-- The joins at meeting value `0` form a matching of `|fullStarts| (2 w + 1)` joins. -/
theorem exists_matching (hw : 0 < w)
    (h0 : ∀ p < w * w * s w, ch 0 (p, 2 * p) = ch 0 (p, 2 * p + 1)) :
    ∃ M, IsMatching (joins (rel w) ch) M ∧ M.card = (fullStarts w ch).card * s w := by
  refine ⟨(fullStarts w ch ×ˢ range (s w)).image (fun x => ((pos w x.1 x.2, 0), (x.2, x.1))),
    ⟨?_, ?_, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨⟨i, a⟩, hx, rfl⟩ := Finset.mem_image.mp he
    rw [joins_eq hw h0]
    exact Finset.mem_image.mpr ⟨((i, a), 0), Finset.mem_product.mpr ⟨hx, Finset.mem_range.mpr hw⟩,
      rfl⟩
  · intro e he f hf h
    obtain ⟨⟨i, a⟩, hx, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨⟨i', a'⟩, hx', rfl⟩ := Finset.mem_image.mp hf
    simp only [Finset.mem_product, Finset.mem_range] at hx hx'
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := pos_inj hw hx.2 hx'.2 h.1
    rfl
  · intro e he f hf h
    obtain ⟨⟨i, a⟩, -, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨⟨i', a'⟩, -, rfl⟩ := Finset.mem_image.mp hf
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · rw [Finset.card_image_of_injective _ (fun x y h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2.2 h.2.1), Finset.card_product, Finset.card_range]

open Konig in
/-- Under a cover keeping each rest start's holders in one chain, and each holder's two first
tuples in one, the largest matching of the case (c) triples' joins has `w^2 (2 w + 1)` joins. -/
theorem max_matching_rest (hw : 0 < w)
    (h0 : ∀ p < w * w * s w, ch 0 (p, 2 * p) = ch 0 (p, 2 * p + 1))
    (h5 : ∀ i < w * w, ∀ a < s w, ∀ a' < s w, ch 5 (i, pos w i a) = ch 5 (i, pos w i a')) :
    (∀ M, IsMatching (joins (rel w) ch) M → M.card ≤ w ^ 2 * (2 * w + 1)) ∧
      ∃ M, IsMatching (joins (rel w) ch) M ∧ M.card = w ^ 2 * (2 * w + 1) := by
  have hc : (fullStarts w ch).card * s w = w ^ 2 * (2 * w + 1) := by
    rw [fullStarts_rest hw h5, Finset.card_range]
    unfold s
    ring
  obtain ⟨M, hM, hcard⟩ := exists_matching hw h0
  exact ⟨fun M' hM' => hc ▸ matching_le hw h0 hM', M, hM, hcard.trans hc⟩

open Konig in
/-- Under the probe's cover by rest start the largest matching has `w^2 (2 w + 1)` joins. -/
theorem max_matching_restCh (hw : 0 < w) :
    (∀ M, IsMatching (joins (rel w) (restCh w)) M → M.card ≤ w ^ 2 * (2 * w + 1)) ∧
      ∃ M, IsMatching (joins (rel w) (restCh w)) M ∧ M.card = w ^ 2 * (2 * w + 1) :=
  max_matching_rest hw (fun _ hp => restCh_r0 hp) restCh_r5

variable (w) in
/-- The separated pairs against `W N` under a cover keeping each rest start's holders in one
chain. -/
noncomputable def restRatio : ℝ := ((w : ℝ) * (2 * w + 1)) / (9 * (w : ℝ) ^ 2 + 7 * w + 1)

variable (w) in
/-- The holders, `w^2 (2 w + 1)`, against `W N`: the greedy cover's separated pairs and the
largest matching of the case (c) triples' joins. -/
noncomputable def holderRatio : ℝ := (2 * (w : ℝ) + 1) / (9 * (w : ℝ) ^ 2 + 7 * w + 1)

/-- `w^3 (2 w + 1)` against `W N`. -/
lemma cube_ratio (hw : 0 < w) : ((w ^ 3 * (2 * w + 1) : ℕ) : ℝ) /
    ((maxWidth (rel w) : ℝ) * ((∑ j ∈ range 6, (rel w j).card : ℕ) : ℝ)) = restRatio w := by
  rw [maxWidth_rel hw, card_rel hw]
  unfold restRatio
  have hw' : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd : (9 * (w : ℝ) ^ 2 + 7 * w + 1) ≠ 0 := by positivity
  push_cast
  field_simp

/-- `w^2 (2 w + 1)` against `W N`. -/
lemma square_ratio (hw : 0 < w) : ((w ^ 2 * (2 * w + 1) : ℕ) : ℝ) /
    ((maxWidth (rel w) : ℝ) * ((∑ j ∈ range 6, (rel w j).card : ℕ) : ℝ)) = holderRatio w := by
  rw [maxWidth_rel hw, card_rel hw]
  unfold holderRatio
  have hw' : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd : (9 * (w : ℝ) ^ 2 + 7 * w + 1) ≠ 0 := by positivity
  push_cast
  field_simp

theorem ratio_rest (hw : 0 < w) (h0 : ∀ p < w * w * s w, ch 0 (p, 2 * p) = ch 0 (p, 2 * p + 1))
    (h5 : ∀ i < w * w, ∀ a < s w, ∀ a' < s w, ch 5 (i, pos w i a) = ch 5 (i, pos w i a')) :
    ((sepPairs (rel w) ch).card : ℝ) /
      ((maxWidth (rel w) : ℝ) * ((∑ j ∈ range 6, (rel w j).card : ℕ) : ℝ)) = restRatio w := by
  rw [card_sepPairs_rest hw h0 h5]
  exact cube_ratio hw

theorem ratio_greedy (hw : 0 < w) :
    ((sepPairs (rel w) (greedyCh w)).card : ℝ) /
      ((maxWidth (rel w) : ℝ) * ((∑ j ∈ range 6, (rel w j).card : ℕ) : ℝ)) = holderRatio w := by
  rw [card_sepPairs_greedy hw]
  exact square_ratio hw

variable (w) in
/-- The ratio rises with `w`. -/
theorem restRatio_lt_succ : restRatio w < restRatio (w + 1) := by
  unfold restRatio
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  push_cast
  nlinarith [sq_nonneg (w : ℝ), (Nat.cast_nonneg w : (0 : ℝ) ≤ w)]

variable (w) in
/-- The ratio stays below `2/9`. -/
theorem restRatio_lt : restRatio w < 2 / 9 := by
  unfold restRatio
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [(Nat.cast_nonneg w : (0 : ℝ) ≤ w)]

/-- Under any cover the family's separated pairs stay below `2/9` of `W N`. -/
theorem ratio_lt (hw : 0 < w) :
    ((sepPairs (rel w) ch).card : ℝ) /
      ((maxWidth (rel w) : ℝ) * ((∑ j ∈ range 6, (rel w j).card : ℕ) : ℝ)) < 2 / 9 := by
  have hpos : (0 : ℝ) < (maxWidth (rel w) : ℝ) * ((∑ j ∈ range 6, (rel w j).card : ℕ) : ℝ) := by
    rw [maxWidth_rel hw, card_rel hw]
    exact mul_pos (Nat.cast_pos.mpr hw)
      (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le hw (Nat.le_add_left w _)))
  have hle : ((sepPairs (rel w) ch).card : ℝ) ≤ ((w ^ 3 * (2 * w + 1) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (card_sepPairs_le hw)
  calc ((sepPairs (rel w) ch).card : ℝ) /
        ((maxWidth (rel w) : ℝ) * ((∑ j ∈ range 6, (rel w j).card : ℕ) : ℝ))
      ≤ ((w ^ 3 * (2 * w + 1) : ℕ) : ℝ) /
        ((maxWidth (rel w) : ℝ) * ((∑ j ∈ range 6, (rel w j).card : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_right hle hpos.le
    _ = restRatio w := cube_ratio hw
    _ < 2 / 9 := restRatio_lt w

/-- The ratio tends to `2/9`. -/
theorem tendsto_restRatio : Filter.Tendsto restRatio Filter.atTop (nhds (2 / 9)) := by
  have hlow : Filter.Tendsto (fun n : ℕ => (2 / 9 : ℝ) - 1 / (n : ℝ)) Filter.atTop
      (nhds (2 / 9)) := by
    have := (tendsto_const_nhds (x := (2 / 9 : ℝ))).sub
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_
    (Filter.Eventually.of_forall (fun n => (restRatio_lt n).le))
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hd : (0 : ℝ) < 9 * (n : ℝ) ^ 2 + 7 * n + 1 := by positivity
  have key : (2 / 9 : ℝ) - restRatio n = (5 * n + 2) / (9 * (9 * (n : ℝ) ^ 2 + 7 * n + 1)) := by
    unfold restRatio
    field_simp
    ring
  have hb : (5 * (n : ℝ) + 2) / (9 * (9 * (n : ℝ) ^ 2 + 7 * n + 1)) ≤ 1 / n := by
    rw [div_le_div_iff₀ (by positivity) hpos]
    nlinarith
  change (2 / 9 : ℝ) - 1 / (n : ℝ) ≤ restRatio n
  linarith

variable (w) in
/-- The greedy cover's ratio falls with `w`. -/
theorem holderRatio_succ_lt : holderRatio (w + 1) < holderRatio w := by
  unfold holderRatio
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  push_cast
  nlinarith [sq_nonneg (w : ℝ), (Nat.cast_nonneg w : (0 : ℝ) ≤ w)]

theorem restRatio_two : restRatio 2 = 10 / 51 ∧ |restRatio 2 - 0.196| < 0.0005 := by
  have h : restRatio 2 = 10 / 51 := by
    unfold restRatio
    norm_num
  refine ⟨h, ?_⟩
  rw [h, abs_lt]
  constructor <;> norm_num

theorem restRatio_eight : restRatio 8 = 136 / 633 ∧ |restRatio 8 - 0.215| < 0.0005 := by
  have h : restRatio 8 = 136 / 633 := by
    unfold restRatio
    norm_num
  refine ⟨h, ?_⟩
  rw [h, abs_lt]
  constructor <;> norm_num

theorem holderRatio_two : holderRatio 2 = 5 / 51 ∧ |holderRatio 2 - 0.098| < 0.0005 := by
  have h : holderRatio 2 = 5 / 51 := by
    unfold holderRatio
    norm_num
  refine ⟨h, ?_⟩
  rw [h, abs_lt]
  constructor <;> norm_num

theorem holderRatio_eight : holderRatio 8 = 17 / 633 ∧ |holderRatio 8 - 0.027| < 0.0005 := by
  have h : holderRatio 8 = 17 / 633 := by
    unfold holderRatio
    norm_num
  refine ⟨h, ?_⟩
  rw [h, abs_lt]
  constructor <;> norm_num

theorem holderRatio_three : holderRatio 3 = 7 / 103 ∧ |holderRatio 3 - 0.068| < 0.0005 := by
  have h : holderRatio 3 = 7 / 103 := by
    unfold holderRatio
    norm_num
  refine ⟨h, ?_⟩
  rw [h, abs_lt]
  constructor <;> norm_num

theorem holderRatio_four : holderRatio 4 = 9 / 173 ∧ |holderRatio 4 - 0.052| < 0.0005 := by
  have h : holderRatio 4 = 9 / 173 := by
    unfold holderRatio
    norm_num
  refine ⟨h, ?_⟩
  rw [h, abs_lt]
  constructor <;> norm_num

end Pooled

end BaseMonoidLattice
