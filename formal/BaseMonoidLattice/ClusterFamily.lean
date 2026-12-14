/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.OppositeRest
public import BaseMonoidLattice.ClosedWalker
public import BaseMonoidLattice.SubsetSizes
public import BaseMonoidLattice.JointClosers

/-!
# R9's cluster family: the opposite-rest value's B entries exactly

`docs/MULTI_BASE_LATTICE.md`, R9, O5: the cluster family (`cluster_instance` of
`tools/multi_base/multi_base_hexagon_startkey.py`), its chain cover stated directly in `w` chains.
Holder `m < g`, the value `m (w + 1)`, runs fat into a band of `2 (w - 1)` first steps
`m, …, m + 2 w - 3` and into a padding run of dead ends; first step `k` joins block
`k mod 2 (w - 1)` of the `w (2^w - w - 1)` two-step values; the two-step value of segment `s` and
set `S` of two or more chains joins the meeting values `b w + s` for `b ∈ S`; meeting value
`j w + s` joins the fourth-domain values `j X5 + x5`, one per rest start `x5`, each joined thin to
`x5`; and holder `m`'s rest starts `m w + i` each feed it and one dead end `m (w + 1) + w - i`.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ClusterFamily

open SixDomains

/-- The band of first steps per holder, `2 (w - 1)`. -/
def band (w : ℕ) : ℕ := 2 * (w - 1)

/-- The sets of two or more of the `w` chains: `2^w - w - 1`. -/
def nS (w : ℕ) : ℕ := 2 ^ w - (w + 1)

/-- The two-step values: one per segment and set. -/
def nQ (w : ℕ) : ℕ := w * nS w

/-- The two-step values a first step reaches: a block of `⌈nQ / band⌉`. -/
def part (w : ℕ) : ℕ := (nQ w + band w - 1) / band w

/-- The first steps of the bands. -/
def nY1 (w g : ℕ) : ℕ := g + band w - 1

/-- The rest starts, `w` per holder. -/
def X5 (w g : ℕ) : ℕ := g * w

/-- A holder's padding run, as `cluster_instance` sets it. -/
def pad (w g : ℕ) : ℕ := max (2 ^ (w - 1) - 1 + X5 w g) (band w + part w) + 1 - band w - w

/-- The first steps joined to two-step values: at most `w` laps of the band. -/
def nL (w g : ℕ) : ℕ := min (nY1 w g) (w * band w)

/-- The sets of two or more of the `w` chains. -/
def bigSets (w : ℕ) : Finset (Finset ℕ) := (range w).powerset.filter (fun S => 2 ≤ S.card)

/-- The `i`-th set of two or more chains, in some fixed order. -/
noncomputable def setAt (w i : ℕ) : Finset ℕ :=
  if h : i < Fintype.card (bigSets w) then ((Fintype.equivFin (bigSets w)).symm ⟨i, h⟩).1
  else ∅

/-- The sets of fewer than two chains: the empty set and the singletons. -/
lemma small_sets (w : ℕ) : (range w).powerset.filter (fun S => ¬ 2 ≤ S.card) =
    insert ∅ ((range w).image (fun i => ({i} : Finset ℕ))) := by
  ext S
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_image,
    Finset.mem_range, not_le]
  constructor
  · rintro ⟨hS, hc⟩
    rcases Nat.lt_succ_iff.mp hc |>.lt_or_eq with h0 | h1
    · exact Or.inl (Finset.card_eq_zero.mp (by omega))
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      exact Or.inr ⟨a, Finset.mem_range.mp (hS (Finset.mem_singleton_self a)), rfl⟩
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨Finset.empty_subset _, by simp⟩
    · exact ⟨Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr hi), by simp⟩

lemma card_small_sets (w : ℕ) :
    ((range w).powerset.filter (fun S => ¬ 2 ≤ S.card)).card = w + 1 := by
  rw [small_sets, Finset.card_insert_of_notMem, Finset.card_image_of_injective _
    Finset.singleton_injective, Finset.card_range]
  intro h
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
  exact Finset.singleton_ne_empty i hi

lemma card_bigSets (w : ℕ) : (bigSets w).card = nS w := by
  have h := Finset.card_filter_add_card_filter_not (s := (range w).powerset)
    (p := fun S => 2 ≤ S.card)
  rw [Finset.card_powerset, Finset.card_range, card_small_sets] at h
  unfold bigSets nS
  omega

lemma card_fintype_bigSets (w : ℕ) : Fintype.card (bigSets w) = nS w := by
  rw [Fintype.card_coe, card_bigSets]

lemma setAt_mem {w i : ℕ} (hi : i < nS w) : setAt w i ∈ bigSets w := by
  have h : i < Fintype.card (bigSets w) := by rw [card_fintype_bigSets]; exact hi
  unfold setAt
  simp only [h, ↓reduceDIte]
  exact ((Fintype.equivFin (bigSets w)).symm ⟨i, h⟩).2

lemma setAt_sub {w i : ℕ} (hi : i < nS w) : setAt w i ⊆ range w :=
  Finset.mem_powerset.mp (Finset.mem_filter.mp (setAt_mem hi)).1

lemma two_le_card_setAt {w i : ℕ} (hi : i < nS w) : 2 ≤ (setAt w i).card :=
  (Finset.mem_filter.mp (setAt_mem hi)).2

lemma setAt_inj {w i j : ℕ} (hi : i < nS w) (hj : j < nS w) (h : setAt w i = setAt w j) :
    i = j := by
  have hi' : i < Fintype.card (bigSets w) := by rw [card_fintype_bigSets]; exact hi
  have hj' : j < Fintype.card (bigSets w) := by rw [card_fintype_bigSets]; exact hj
  unfold setAt at h
  simp only [hi', hj', ↓reduceDIte] at h
  have := (Fintype.equivFin (bigSets w)).symm.injective (Subtype.ext h)
  simpa using this

/-- Every set of two or more chains is one `setAt`. -/
lemma image_setAt (w : ℕ) : (range (nS w)).image (setAt w) = bigSets w := by
  apply Finset.eq_of_subset_of_card_le
  · intro S hS
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hS
    exact setAt_mem (Finset.mem_range.mp hi)
  · rw [Finset.card_image_of_injOn (fun i hi j hj h => setAt_inj
      (Finset.mem_range.mp (Finset.mem_coe.mp hi)) (Finset.mem_range.mp (Finset.mem_coe.mp hj))
      h), Finset.card_range, card_bigSets]

/-- The sets hold `w 2^(w-1) - w` chains in all. -/
lemma sum_card_setAt (w : ℕ) :
    2 * ∑ i ∈ range (nS w), (setAt w i).card + 2 * w = w * 2 ^ w := by
  have hinj : Set.InjOn (setAt w) ↑(range (nS w)) := fun i hi j hj h => setAt_inj
    (Finset.mem_range.mp (Finset.mem_coe.mp hi)) (Finset.mem_range.mp (Finset.mem_coe.mp hj)) h
  have h1 : ∑ i ∈ range (nS w), (setAt w i).card = ∑ S ∈ bigSets w, S.card := by
    rw [← image_setAt w, Finset.sum_image hinj]
  have h2 := Finset.sum_filter_add_sum_filter_not ((range w).powerset)
    (fun S => 2 ≤ S.card) (fun S => S.card)
  have h3 : ∑ S ∈ (range w).powerset.filter (fun S => ¬ 2 ≤ S.card), S.card = w := by
    rw [small_sets, Finset.sum_insert (fun h => by
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
      exact Finset.singleton_ne_empty i hi), Finset.card_empty, Nat.zero_add,
      Finset.sum_image (fun i _ j _ h => Finset.singleton_injective h)]
    simp
  have h4 := SubsetSizes.sum_card w
  rw [h1]
  unfold bigSets
  omega

/-- The sets of two or more chains holding chain `b < w`: `2^(w-1) - 1`. -/
lemma card_sets_mem {w b : ℕ} (hb : b < w) :
    ((bigSets w).filter (fun S => b ∈ S)).card + 1 = 2 ^ (w - 1) := by
  have hins : range w = insert b ((range w).erase b) := (Finset.insert_erase
    (Finset.mem_range.mpr hb)).symm
  have hall : ((range w).powerset.filter (fun S => b ∈ S)) =
      ((range w).erase b).powerset.image (insert b) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨hS, hbS⟩
      refine ⟨S.erase b, fun x hx => ?_, Finset.insert_erase hbS⟩
      obtain ⟨hxb, hxS⟩ := Finset.mem_erase.mp hx
      exact Finset.mem_erase.mpr ⟨hxb, hS hxS⟩
    · rintro ⟨T, hT, rfl⟩
      refine ⟨fun x hx => ?_, Finset.mem_insert_self b T⟩
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_range.mpr hb
      · exact (Finset.mem_erase.mp (hT hx)).2
  have hcard : ((range w).powerset.filter (fun S => b ∈ S)).card = 2 ^ (w - 1) := by
    rw [hall, Finset.card_image_of_injOn, Finset.card_powerset, Finset.card_erase_of_mem
      (Finset.mem_range.mpr hb), Finset.card_range]
    intro T hT T' hT' h
    have hbT : b ∉ T := fun h' => by
      have := (Finset.mem_powerset.mp (Finset.mem_coe.mp hT)) h'
      simp at this
    have hbT' : b ∉ T' := fun h' => by
      have := (Finset.mem_powerset.mp (Finset.mem_coe.mp hT')) h'
      simp at this
    rw [← Finset.erase_insert hbT, ← Finset.erase_insert hbT']
    exact congrArg (fun S => S.erase b) h
  have hsplit : (range w).powerset.filter (fun S => b ∈ S) =
      insert {b} ((bigSets w).filter (fun S => b ∈ S)) := by
    ext S
    simp only [bigSets, Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert]
    constructor
    · rintro ⟨hS, hbS⟩
      by_cases h2 : 2 ≤ S.card
      · exact Or.inr ⟨⟨hS, h2⟩, hbS⟩
      · left
        have h1 : S.card = 1 := by
          have := Finset.card_pos.mpr ⟨b, hbS⟩
          omega
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
        rw [Finset.mem_singleton.mp hbS]
    · rintro (rfl | ⟨⟨hS, -⟩, hbS⟩)
      · exact ⟨Finset.singleton_subset_iff.mpr (Finset.mem_range.mpr hb),
          Finset.mem_singleton_self b⟩
      · exact ⟨hS, hbS⟩
  have hnot : ({b} : Finset ℕ) ∉ (bigSets w).filter (fun S => b ∈ S) := by
    intro h
    have := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
    simp at this
  rw [hsplit, Finset.card_insert_of_notMem hnot] at hcard
  omega

/-- Relation `i` of the cluster family. -/
noncomputable def rel (w g : ℕ) : ℕ → Finset (ℕ × ℕ)
  | 0 => (range g ×ˢ range (band w)).image (fun x => (x.1 * (w + 1), x.1 + x.2)) ∪
      (range g ×ˢ range (pad w g)).image
        (fun x => (x.1 * (w + 1), nY1 w g + x.1 * pad w g + x.2))
  | 1 => ((range (nL w g) ×ˢ range (part w)).filter
        (fun x => x.1 % band w * part w + x.2 < nQ w)).image
          (fun x => (x.1, x.1 % band w * part w + x.2))
  | 2 => (((range w ×ˢ range (nS w)) ×ˢ range w).filter (fun x => x.2 ∈ setAt w x.1.2)).image
        (fun x => (x.1.1 * nS w + x.1.2, x.2 * w + x.1.1))
  | 3 => ((range w ×ˢ range w) ×ˢ range (X5 w g)).image
        (fun x => (x.1.1 * w + x.1.2, x.1.1 * X5 w g + x.2))
  | 4 => (range w ×ˢ range (X5 w g)).image (fun x => (x.1 * X5 w g + x.2, x.2))
  | 5 => (range g ×ˢ range w).image (fun x => (x.1 * w + x.2, x.1 * (w + 1))) ∪
      (range g ×ˢ range w).image (fun x => (x.1 * w + x.2, x.1 * (w + 1) + w - x.2))
  | _ => ∅

variable {w g : ℕ}

lemma mem_rel0 {t : ℕ × ℕ} : t ∈ rel w g 0 ↔
    (∃ m d, (m < g ∧ d < band w) ∧ (m * (w + 1), m + d) = t) ∨
    (∃ m p, (m < g ∧ p < pad w g) ∧ (m * (w + 1), nY1 w g + m * pad w g + p) = t) := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel1 {t : ℕ × ℕ} : t ∈ rel w g 1 ↔
    ∃ k j, ((k < nL w g ∧ j < part w) ∧ k % band w * part w + j < nQ w) ∧
      (k, k % band w * part w + j) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel2 {t : ℕ × ℕ} : t ∈ rel w g 2 ↔
    ∃ s i b, (((s < w ∧ i < nS w) ∧ b < w) ∧ b ∈ setAt w i) ∧
      (s * nS w + i, b * w + s) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel3 {t : ℕ × ℕ} : t ∈ rel w g 3 ↔
    ∃ j s x, ((j < w ∧ s < w) ∧ x < X5 w g) ∧ (j * w + s, j * X5 w g + x) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel4 {t : ℕ × ℕ} : t ∈ rel w g 4 ↔
    ∃ j x, (j < w ∧ x < X5 w g) ∧ (j * X5 w g + x, x) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel5 {t : ℕ × ℕ} : t ∈ rel w g 5 ↔
    (∃ m i, (m < g ∧ i < w) ∧ (m * w + i, m * (w + 1)) = t) ∨
    (∃ m i, (m < g ∧ i < w) ∧ (m * w + i, m * (w + 1) + w - i) = t) := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma band_lt_nY1 {m d : ℕ} (hm : m < g) (hd : d < band w) : m + d < nY1 w g := by
  unfold nY1
  omega

lemma nL_le : nL w g ≤ w * band w := min_le_right _ _

lemma lap_lt {k : ℕ} (hk : k < nL w g) : k / band w < w := by
  have h := nL_le (w := w) (g := g)
  rcases Nat.eq_zero_or_pos (band w) with h0 | h0
  · rw [h0, Nat.mul_zero] at h
    omega
  · exact (Nat.div_lt_iff_lt_mul h0).mpr (by omega)

/-- Pairs whose larger first value never has the smaller second value are comparable. -/
lemma comparable_of_lt {t t' : ℕ × ℕ} (h : t.1 < t'.1 → t.2 ≤ t'.2)
    (h' : t'.1 < t.1 → t'.2 ≤ t.2) : Comparable t t' := by
  unfold Comparable
  rcases lt_trichotomy t.1 t'.1 with h1 | h1 | h1
  · exact Or.inl ⟨h1.le, h h1⟩
  · rcases le_total t.2 t'.2 with h2 | h2
    · exact Or.inl ⟨h1.le, h2⟩
    · exact Or.inr ⟨h1.ge, h2⟩
  · exact Or.inr ⟨h1.le, h' h1⟩

variable (w g) [NeZero w]

/-- The chains: a band tuple by half its offset in the band, the padding in chain `w - 1`; a
first step's tuples by its lap; a two-step value's by the meeting value's chain; a meeting
value's by its segment; a fourth-domain value's by its chain; a rest start's by its index. -/
def ch : ℕ → ℕ × ℕ → Fin w
  | 0, t => if t.2 < nY1 w g then ClosedWalker.fin w ((t.2 - t.1 / (w + 1)) / 2)
      else ClosedWalker.fin w (w - 1)
  | 1, t => ClosedWalker.fin w (t.1 / band w)
  | 2, t => ClosedWalker.fin w (t.2 / w)
  | 3, t => ClosedWalker.fin w (t.1 % w)
  | 4, t => ClosedWalker.fin w (t.1 / X5 w g)
  | 5, t => ClosedWalker.fin w (t.1 % w)
  | _, _ => ClosedWalker.fin w 0

variable {w g}

lemma ch0_band {m d : ℕ} (hm : m < g) (hd : d < band w) :
    ch w g 0 (m * (w + 1), m + d) = ClosedWalker.fin w (d / 2) := by
  have h1 := band_lt_nY1 hm hd
  have h2 : m * (w + 1) / (w + 1) = m := by
    rw [Nat.mul_div_cancel _ (by omega)]
  simp only [ch, h1, ↓reduceIte, h2, Nat.add_sub_cancel_left]

lemma ch0_pad {m p : ℕ} :
    ch w g 0 (m * (w + 1), nY1 w g + m * pad w g + p) = ClosedWalker.fin w (w - 1) := by
  have h1 : ¬ (nY1 w g + m * pad w g + p < nY1 w g) := by omega
  simp only [ch, h1, ↓reduceIte]

lemma ch2 {s b y : ℕ} (hs : s < w) : ch w g 2 (y, b * w + s) = ClosedWalker.fin w b := by
  simp only [ch]
  rw [radix_div hs]

lemma ch3 {j s y : ℕ} (hs : s < w) : ch w g 3 (j * w + s, y) = ClosedWalker.fin w s := by
  simp only [ch]
  rw [radix_mod hs]

lemma ch4 {j x y : ℕ} (hx : x < X5 w g) :
    ch w g 4 (j * X5 w g + x, y) = ClosedWalker.fin w j := by
  simp only [ch]
  rw [radix_div hx]

lemma ch5 {m i y : ℕ} (hi : i < w) : ch w g 5 (m * w + i, y) = ClosedWalker.fin w i := by
  simp only [ch]
  rw [radix_mod hi]

omit [NeZero w] in
lemma half_lt {d : ℕ} (hd : d < band w) : d / 2 < w - 1 := by
  unfold band at hd
  omega

/-- Within one chain a larger first value never has a smaller second value. -/
lemma ch_mono {i : ℕ} (hi : i < 6) {t t' : ℕ × ℕ} (ht : t ∈ rel w g i) (ht' : t' ∈ rel w g i)
    (h : ch w g i t = ch w g i t') (hlt : t.1 < t'.1) : t.2 ≤ t'.2 := by
  interval_cases i
  · rcases mem_rel0.mp ht with ⟨m, d, ⟨hm, hd⟩, rfl⟩ | ⟨m, p, ⟨hm, hp⟩, rfl⟩ <;>
      rcases mem_rel0.mp ht' with ⟨m', d', ⟨hm', hd'⟩, rfl⟩ | ⟨m', p', ⟨hm', hp'⟩, rfl⟩ <;>
      dsimp only at hlt ⊢
    · rw [ch0_band hm hd, ch0_band hm' hd'] at h
      have hdd := ClosedWalker.fin_inj (by have := half_lt hd; omega)
        (by have := half_lt hd'; omega) h
      have hmm : m < m' := by
        by_contra hc
        have : m' * (w + 1) ≤ m * (w + 1) := Nat.mul_le_mul_right _ (by omega)
        omega
      omega
    · rw [ch0_band hm hd, ch0_pad] at h
      have := ClosedWalker.fin_inj (by have := half_lt hd; omega) (by omega) h
      have := half_lt hd
      omega
    · rw [ch0_pad, ch0_band hm' hd'] at h
      have := ClosedWalker.fin_inj (by omega) (by have := half_lt hd'; omega) h
      have := half_lt hd'
      omega
    · have hmm : m < m' := by
        by_contra hc
        have : m' * (w + 1) ≤ m * (w + 1) := Nat.mul_le_mul_right _ (by omega)
        omega
      have := radix_lt (b' := p') hp hmm
      omega
  · obtain ⟨k, j, ⟨⟨hk, hj⟩, -⟩, rfl⟩ := mem_rel1.mp ht
    obtain ⟨k', j', ⟨⟨hk', hj'⟩, -⟩, rfl⟩ := mem_rel1.mp ht'
    dsimp only at hlt ⊢
    simp only [ch] at h
    have hkk := ClosedWalker.fin_inj (lap_lt hk) (lap_lt hk') h
    have hb : 0 < band w := Nat.pos_of_ne_zero (by
      intro h0
      rw [h0, Nat.div_zero, Nat.div_zero] at hkk
      have := nL_le (w := w) (g := g)
      rw [h0, Nat.mul_zero] at this
      omega)
    have e1 := Nat.div_add_mod k (band w)
    have e2 := Nat.div_add_mod k' (band w)
    have hrr : k % band w < k' % band w := by
      rw [← hkk] at e2
      omega
    have := Nat.mul_le_mul_right (part w) (show k % band w + 1 ≤ k' % band w from hrr)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  · obtain ⟨s, i, b, ⟨⟨⟨hs, hi⟩, hb⟩, -⟩, rfl⟩ := mem_rel2.mp ht
    obtain ⟨s', i', b', ⟨⟨⟨hs', hi'⟩, hb'⟩, -⟩, rfl⟩ := mem_rel2.mp ht'
    dsimp only at hlt ⊢
    rw [ch2 hs, ch2 hs'] at h
    have hbb := ClosedWalker.fin_inj hb hb' h
    subst hbb
    have hss : s ≤ s' := by
      by_contra hc
      have := radix_lt (b' := i) hi' (show s' < s by omega)
      omega
    omega
  · obtain ⟨j, s, x, ⟨⟨hj, hs⟩, hx⟩, rfl⟩ := mem_rel3.mp ht
    obtain ⟨j', s', x', ⟨⟨hj', hs'⟩, hx'⟩, rfl⟩ := mem_rel3.mp ht'
    dsimp only at hlt ⊢
    rw [ch3 hs, ch3 hs'] at h
    have hss := ClosedWalker.fin_inj hs hs' h
    subst hss
    have hjj : j < j' := by
      by_contra hc
      have : j' * w ≤ j * w := Nat.mul_le_mul_right _ (by omega)
      omega
    exact (radix_lt (b' := x') hx hjj).le
  · obtain ⟨j, x, ⟨hj, hx⟩, rfl⟩ := mem_rel4.mp ht
    obtain ⟨j', x', ⟨hj', hx'⟩, rfl⟩ := mem_rel4.mp ht'
    dsimp only at hlt ⊢
    rw [ch4 hx, ch4 hx'] at h
    have hjj := ClosedWalker.fin_inj hj hj' h
    subst hjj
    omega
  · have key : ∀ {m i y m' i' y' : ℕ}, i < w → i' < w → y ≤ m * (w + 1) + w →
        m' * (w + 1) ≤ y' → ClosedWalker.fin w i = ClosedWalker.fin w i' →
        m * w + i < m' * w + i' → y ≤ y' := by
      intro m i y m' i' y' hi hi' hy hy' hii hlt
      have hi2 := ClosedWalker.fin_inj hi hi' hii
      subst hi2
      have hmm : m < m' := by
        by_contra hc
        have : m' * w ≤ m * w := Nat.mul_le_mul_right _ (by omega)
        omega
      have : (m + 1) * (w + 1) ≤ m' * (w + 1) := Nat.mul_le_mul_right _ hmm
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    rcases mem_rel5.mp ht with ⟨m, i, ⟨hm, hi⟩, rfl⟩ | ⟨m, i, ⟨hm, hi⟩, rfl⟩ <;>
      rcases mem_rel5.mp ht' with ⟨m', i', ⟨hm', hi'⟩, rfl⟩ | ⟨m', i', ⟨hm', hi'⟩, rfl⟩ <;>
      dsimp only at hlt ⊢ <;> rw [ch5 hi, ch5 hi'] at h <;>
      exact key hi hi' (by omega) (by omega) h hlt

variable (w g)

lemma ch_chain :
    ∀ i < 6, ∀ t ∈ rel w g i, ∀ t' ∈ rel w g i, ch w g i t = ch w g i t' →
      Comparable t t' := fun _ hi _ ht _ ht' h =>
  comparable_of_lt (ch_mono hi ht ht' h) (ch_mono hi ht' ht h.symm)

/-- The cluster family as a chain graph with `w` chains. -/
noncomputable abbrev graph : ChainGraph ℕ ℕ w := SixDomains.graph (ch w g) (ch_chain w g)

/-- A degree no value but the holders reaches. -/
def top : ℕ := max (2 ^ (w - 1) - 1 + X5 w g) (band w + part w)

variable {w g}

section Tuples

lemma t0 {m d : ℕ} (hm : m < g) (hd : d < band w) :
    (6 * (m * (w + 1)), 6 * (m + d) + 1) ∈ (graph w g).E := by
  change _ ∈ E (rel w g)
  simpa using mem_E_of (R := rel w g) (i := 0) (a := m * (w + 1)) (b := m + d) (by norm_num)
    (mem_rel0.mpr (Or.inl ⟨m, d, ⟨hm, hd⟩, rfl⟩))

lemma t0p {m p : ℕ} (hm : m < g) (hp : p < pad w g) :
    (6 * (m * (w + 1)), 6 * (nY1 w g + m * pad w g + p) + 1) ∈ (graph w g).E := by
  change _ ∈ E (rel w g)
  simpa using mem_E_of (R := rel w g) (i := 0) (a := m * (w + 1))
    (b := nY1 w g + m * pad w g + p) (by norm_num) (mem_rel0.mpr (Or.inr ⟨m, p, ⟨hm, hp⟩, rfl⟩))

lemma t1 {k j : ℕ} (hk : k < nL w g) (hj : j < part w) (hq : k % band w * part w + j < nQ w) :
    (6 * k + 1, 6 * (k % band w * part w + j) + 2) ∈ (graph w g).E := by
  change _ ∈ E (rel w g)
  simpa using mem_E_of (R := rel w g) (i := 1) (a := k) (b := k % band w * part w + j)
    (by norm_num) (mem_rel1.mpr ⟨k, j, ⟨⟨hk, hj⟩, hq⟩, rfl⟩)

lemma t2 {s i b : ℕ} (hs : s < w) (hi : i < nS w) (hb : b < w) (hbi : b ∈ setAt w i) :
    (6 * (s * nS w + i) + 2, 6 * (b * w + s) + 3) ∈ (graph w g).E := by
  change _ ∈ E (rel w g)
  simpa using mem_E_of (R := rel w g) (i := 2) (a := s * nS w + i) (b := b * w + s)
    (by norm_num) (mem_rel2.mpr ⟨s, i, b, ⟨⟨⟨hs, hi⟩, hb⟩, hbi⟩, rfl⟩)

lemma t3 {j s x : ℕ} (hj : j < w) (hs : s < w) (hx : x < X5 w g) :
    (6 * (j * w + s) + 3, 6 * (j * X5 w g + x) + 4) ∈ (graph w g).E := by
  change _ ∈ E (rel w g)
  simpa using mem_E_of (R := rel w g) (i := 3) (a := j * w + s) (b := j * X5 w g + x)
    (by norm_num) (mem_rel3.mpr ⟨j, s, x, ⟨⟨hj, hs⟩, hx⟩, rfl⟩)

lemma t4 {j x : ℕ} (hj : j < w) (hx : x < X5 w g) :
    (6 * (j * X5 w g + x) + 4, 6 * x + 5) ∈ (graph w g).E := by
  change _ ∈ E (rel w g)
  simpa using mem_E_of (R := rel w g) (i := 4) (a := j * X5 w g + x) (b := x) (by norm_num)
    (mem_rel4.mpr ⟨j, x, ⟨hj, hx⟩, rfl⟩)

lemma t5 {m i : ℕ} (hm : m < g) (hi : i < w) :
    (6 * (m * w + i) + 5, 6 * (m * (w + 1))) ∈ (graph w g).E := by
  change _ ∈ E (rel w g)
  simpa using mem_E_of (R := rel w g) (i := 5) (a := m * w + i) (b := m * (w + 1))
    (by norm_num) (mem_rel5.mpr (Or.inl ⟨m, i, ⟨hm, hi⟩, rfl⟩))

lemma t5d {m i : ℕ} (hm : m < g) (hi : i < w) :
    (6 * (m * w + i) + 5, 6 * (m * (w + 1) + w - i)) ∈ (graph w g).E := by
  change _ ∈ E (rel w g)
  simpa using mem_E_of (R := rel w g) (i := 5) (a := m * w + i) (b := m * (w + 1) + w - i)
    (by norm_num) (mem_rel5.mpr (Or.inr ⟨m, i, ⟨hm, hi⟩, rfl⟩))

lemma k0 {m d : ℕ} (hm : m < g) (hd : d < band w) :
    (graph w g).chainOf (6 * (m * (w + 1)), 6 * (m + d) + 1) = ClosedWalker.fin w (d / 2) := by
  rw [chainOf_eq]
  have h1 : 6 * (m * (w + 1)) % 6 = 0 := by omega
  have h2 : 6 * (m * (w + 1)) / 6 = m * (w + 1) := by omega
  have h3 : (6 * (m + d) + 1) / 6 = m + d := by omega
  simp only [h1, h2, h3]
  exact ch0_band hm hd

lemma k0p {m p : ℕ} :
    (graph w g).chainOf (6 * (m * (w + 1)), 6 * (nY1 w g + m * pad w g + p) + 1) =
      ClosedWalker.fin w (w - 1) := by
  rw [chainOf_eq]
  have h1 : 6 * (m * (w + 1)) % 6 = 0 := by omega
  have h2 : 6 * (m * (w + 1)) / 6 = m * (w + 1) := by omega
  have h3 : (6 * (nY1 w g + m * pad w g + p) + 1) / 6 = nY1 w g + m * pad w g + p := by omega
  simp only [h1, h2, h3]
  exact ch0_pad

lemma k2 {y b s : ℕ} (hs : s < w) :
    (graph w g).chainOf (6 * y + 2, 6 * (b * w + s) + 3) = ClosedWalker.fin w b := by
  rw [chainOf_eq]
  have h1 : (6 * y + 2) % 6 = 2 := by omega
  have h2 : (6 * y + 2) / 6 = y := by omega
  have h3 : (6 * (b * w + s) + 3) / 6 = b * w + s := by omega
  simp only [h1, h2, h3]
  exact ch2 hs

lemma k4 {j x y : ℕ} (hx : x < X5 w g) :
    (graph w g).chainOf (6 * (j * X5 w g + x) + 4, 6 * y + 5) = ClosedWalker.fin w j := by
  rw [chainOf_eq]
  have h1 : (6 * (j * X5 w g + x) + 4) % 6 = 4 := by omega
  have h2 : (6 * (j * X5 w g + x) + 4) / 6 = j * X5 w g + x := by omega
  simp only [h1, h2]
  exact ch4 hx

lemma k5 {m i y : ℕ} (hi : i < w) :
    (graph w g).chainOf (6 * (m * w + i) + 5, 6 * y) = ClosedWalker.fin w i := by
  rw [chainOf_eq]
  have h1 : (6 * (m * w + i) + 5) % 6 = 5 := by omega
  have h2 : (6 * (m * w + i) + 5) / 6 = m * w + i := by omega
  simp only [h1, h2]
  exact ch5 hi

end Tuples

section Degrees

/-- Holder `m`'s padding and band lift it above `top`. -/
lemma deg_holder {m : ℕ} (hm : m < g) : top w g + 1 ≤ (graph w g).deg (6 * (m * (w + 1))) := by
  have hsub0 : (range (band w)).image (fun d => (m * (w + 1), m + d)) ∪
      (range (pad w g)).image (fun p => (m * (w + 1), nY1 w g + m * pad w g + p)) ⊆
      (rel w g 0).filter (fun t => t.1 = m * (w + 1)) := by
    intro t ht
    rcases Finset.mem_union.mp ht with ht | ht
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_filter.mpr
        ⟨mem_rel0.mpr (Or.inl ⟨m, d, ⟨hm, Finset.mem_range.mp hd⟩, rfl⟩), rfl⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_filter.mpr
        ⟨mem_rel0.mpr (Or.inr ⟨m, p, ⟨hm, Finset.mem_range.mp hp⟩, rfl⟩), rfl⟩
  have hdisj : Disjoint ((range (band w)).image (fun d => (m * (w + 1), m + d)))
      ((range (pad w g)).image (fun p => (m * (w + 1), nY1 w g + m * pad w g + p))) := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨p, -, hp⟩ := Finset.mem_image.mp h2
    simp only [Prod.mk.injEq] at hp
    have := band_lt_nY1 hm (Finset.mem_range.mp hd)
    omega
  have hsub5 : (range w).image (fun i => (m * w + i, m * (w + 1))) ⊆
      (rel w g 5).filter (fun t => t.2 = m * (w + 1)) := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_filter.mpr
      ⟨mem_rel5.mpr (Or.inl ⟨m, i, ⟨hm, Finset.mem_range.mp hi⟩, rfl⟩), rfl⟩
  have c0 := Finset.card_le_card hsub0
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (fun d d' h => by
    simp only [Prod.mk.injEq] at h; omega), Finset.card_image_of_injective _ (fun p p' h => by
    simp only [Prod.mk.injEq] at h; omega), Finset.card_range, Finset.card_range] at c0
  have c5 := Finset.card_le_card hsub5
  rw [Finset.card_image_of_injective _ (fun i i' h => by
    simp only [Prod.mk.injEq] at h; omega), Finset.card_range] at c5
  unfold ChainGraph.deg
  rw [outdeg_eq, indeg_eq]
  have h6 : 6 * (m * (w + 1)) % 6 = 0 := by omega
  have h7 : 6 * (m * (w + 1)) / 6 = m * (w + 1) := by omega
  rw [h6, h7]
  simp only [Nat.zero_add, Nat.reduceMod]
  unfold top
  unfold pad at c0
  omega

omit [NeZero w] in
lemma out0_eq {x : ℕ} (hx : ∀ m < g, x ≠ m * (w + 1)) :
    ((rel w g 0).filter (fun t => t.1 = x)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t ht h
  rcases mem_rel0.mp ht with ⟨m, d, ⟨hm, -⟩, rfl⟩ | ⟨m, p, ⟨hm, -⟩, rfl⟩ <;>
    exact hx m hm h.symm

omit [NeZero w] in
lemma in0_le {x : ℕ} (hx : ∀ m < g, x ≠ m * (w + 1)) :
    ((rel w g 5).filter (fun t => t.2 = x)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun t ht t' ht' => ?_
  obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht', h1'⟩ := Finset.mem_filter.mp ht'
  rcases mem_rel5.mp ht with ⟨m, i, ⟨hm, -⟩, rfl⟩ | ⟨m, i, ⟨hm, hi⟩, rfl⟩
  · exact absurd h1.symm (hx m hm)
  rcases mem_rel5.mp ht' with ⟨m', i', ⟨hm', -⟩, rfl⟩ | ⟨m', i', ⟨hm', hi'⟩, rfl⟩
  · exact absurd h1'.symm (hx m' hm')
  dsimp only at h1 h1'
  have e : m * (w + 1) + (w - i) = m' * (w + 1) + (w - i') := by omega
  obtain ⟨rfl, h2⟩ := radix_inj (show w - i < w + 1 by omega) (show w - i' < w + 1 by omega) e
  rw [show i = i' by omega]

omit [NeZero w] in
lemma out1_le (x : ℕ) : ((rel w g 1).filter (fun t => t.1 = x)).card ≤ part w := by
  have hsub : (rel w g 1).filter (fun t => t.1 = x) ⊆
      (range (part w)).image (fun j => (x, x % band w * part w + j)) := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨k, j, ⟨⟨-, hj⟩, -⟩, rfl⟩ := mem_rel1.mp ht
    dsimp only at h1
    subst h1
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_range _).le)

omit [NeZero w] in
lemma out1_eq {x : ℕ} (hx : nY1 w g ≤ x) : ((rel w g 1).filter (fun t => t.1 = x)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t ht h
  obtain ⟨k, j, ⟨⟨hk, -⟩, -⟩, rfl⟩ := mem_rel1.mp ht
  have : nL w g ≤ nY1 w g := min_le_left _ _
  dsimp only at h
  omega

omit [NeZero w] in
lemma in1_le {x : ℕ} (hx : x < nY1 w g) :
    ((rel w g 0).filter (fun t => t.2 = x)).card ≤ band w := by
  have hsub : (rel w g 0).filter (fun t => t.2 = x) ⊆
      (range (band w)).image (fun d => ((x - d) * (w + 1), x)) := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    rcases mem_rel0.mp ht with ⟨m, d, ⟨-, hd⟩, rfl⟩ | ⟨m, p, -, rfl⟩
    · dsimp only at h1
      subst h1
      exact Finset.mem_image.mpr ⟨d, Finset.mem_range.mpr hd, by rw [Nat.add_sub_cancel]⟩
    · dsimp only at h1
      omega
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_range _).le)

omit [NeZero w] in
lemma in1_le' {x : ℕ} (hx : nY1 w g ≤ x) :
    ((rel w g 0).filter (fun t => t.2 = x)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun t ht t' ht' => ?_
  obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht', h1'⟩ := Finset.mem_filter.mp ht'
  rcases mem_rel0.mp ht with ⟨m, d, ⟨hm, hd⟩, rfl⟩ | ⟨m, p, ⟨-, hp⟩, rfl⟩
  · have := band_lt_nY1 hm hd
    dsimp only at h1
    omega
  rcases mem_rel0.mp ht' with ⟨m', d', ⟨hm', hd'⟩, rfl⟩ | ⟨m', p', ⟨-, hp'⟩, rfl⟩
  · have := band_lt_nY1 hm' hd'
    dsimp only at h1'
    omega
  dsimp only at h1 h1'
  obtain ⟨rfl, rfl⟩ := radix_inj hp hp' (by omega : m * pad w g + p = m' * pad w g + p')
  rfl

omit [NeZero w] in
lemma in2_le (x : ℕ) : ((rel w g 1).filter (fun t => t.2 = x)).card ≤ w := by
  refine card_le_of_injOn' (fun t => t.1 / band w) (fun t ht => ?_) (fun t ht t' ht' h => ?_)
  · obtain ⟨k, j, ⟨⟨hk, -⟩, -⟩, rfl⟩ := mem_rel1.mp (Finset.mem_filter.mp ht).1
    exact lap_lt hk
  · obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨ht', h1'⟩ := Finset.mem_filter.mp ht'
    obtain ⟨k, j, ⟨⟨hk, hj⟩, -⟩, rfl⟩ := mem_rel1.mp ht
    obtain ⟨k', j', ⟨⟨hk', hj'⟩, -⟩, rfl⟩ := mem_rel1.mp ht'
    dsimp only at h h1 h1'
    obtain ⟨hr, rfl⟩ := radix_inj hj hj' (by omega :
      k % band w * part w + j = k' % band w * part w + j')
    have e1 := Nat.div_add_mod k (band w)
    have e2 := Nat.div_add_mod k' (band w)
    rw [h, hr] at e1
    rw [show k = k' by omega]

omit [NeZero w] in
lemma out2_le (x : ℕ) : ((rel w g 2).filter (fun t => t.1 = x)).card ≤ w := by
  refine card_le_of_injOn' (fun t => t.2 / w) (fun t ht => ?_) (fun t ht t' ht' h => ?_)
  · obtain ⟨s, i, b, ⟨⟨⟨hs, -⟩, hb⟩, -⟩, rfl⟩ := mem_rel2.mp (Finset.mem_filter.mp ht).1
    dsimp only
    rw [radix_div hs]
    exact hb
  · obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨ht', h1'⟩ := Finset.mem_filter.mp ht'
    obtain ⟨s, i, b, ⟨⟨⟨hs, hi⟩, -⟩, -⟩, rfl⟩ := mem_rel2.mp ht
    obtain ⟨s', i', b', ⟨⟨⟨hs', hi'⟩, -⟩, -⟩, rfl⟩ := mem_rel2.mp ht'
    dsimp only at h h1 h1'
    rw [radix_div hs, radix_div hs'] at h
    obtain ⟨rfl, rfl⟩ := radix_inj hi hi' (by omega : s * nS w + i = s' * nS w + i')
    rw [h]

omit [NeZero w] in
/-- The sets of two or more chains holding `b`, by index. -/
lemma card_setAt_mem {b : ℕ} (hb : b < w) :
    ((range (nS w)).filter (fun i => b ∈ setAt w i)).card + 1 = 2 ^ (w - 1) := by
  have hinj : Set.InjOn (setAt w) ↑((range (nS w)).filter (fun i => b ∈ setAt w i)) :=
    fun i hi j hj h => setAt_inj (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) h
  have h : ((range (nS w)).filter (fun i => b ∈ setAt w i)).image (setAt w) =
      (bigSets w).filter (fun S => b ∈ S) := by
    rw [← image_setAt w, Finset.filter_image]
  rw [← Finset.card_image_of_injOn hinj, h]
  exact card_sets_mem hb

omit [NeZero w] in
lemma in3_le (x : ℕ) : ((rel w g 2).filter (fun t => t.2 = x)).card + 1 ≤ 2 ^ (w - 1) := by
  have hsub : (rel w g 2).filter (fun t => t.2 = x) ⊆
      ((range (nS w)).filter (fun i => x / w ∈ setAt w i)).image
        (fun i => (x % w * nS w + i, x)) := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨s, i, b, ⟨⟨⟨hs, hi⟩, -⟩, hbi⟩, rfl⟩ := mem_rel2.mp ht
    dsimp only at h1
    subst h1
    refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ?_⟩, ?_⟩
    · rw [radix_div hs]
      exact hbi
    · rw [radix_mod hs]
  have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
  by_cases hb : x / w < w
  · have := card_setAt_mem (w := w) hb
    omega
  · have h0 : (range (nS w)).filter (fun i => x / w ∈ setAt w i) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro i hi hmem
      exact hb (Finset.mem_range.mp (setAt_sub (Finset.mem_range.mp hi) hmem))
    rw [h0, Finset.card_empty] at h1
    have : 1 ≤ 2 ^ (w - 1) := Nat.one_le_two_pow
    omega

omit [NeZero w] in
lemma out3_le (x : ℕ) : ((rel w g 3).filter (fun t => t.1 = x)).card ≤ X5 w g := by
  have hsub : (rel w g 3).filter (fun t => t.1 = x) ⊆
      (range (X5 w g)).image (fun y => (x, x / w * X5 w g + y)) := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨j, s, y, ⟨⟨-, hs⟩, hy⟩, rfl⟩ := mem_rel3.mp ht
    dsimp only at h1
    subst h1
    refine Finset.mem_image.mpr ⟨y, Finset.mem_range.mpr hy, ?_⟩
    rw [radix_div hs]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_range _).le)

omit [NeZero w] in
lemma in4_le (x : ℕ) : ((rel w g 3).filter (fun t => t.2 = x)).card ≤ w := by
  have hsub : (rel w g 3).filter (fun t => t.2 = x) ⊆
      (range w).image (fun s => (x / X5 w g * w + s, x)) := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨j, s, y, ⟨⟨-, hs⟩, hy⟩, rfl⟩ := mem_rel3.mp ht
    dsimp only at h1
    subst h1
    refine Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs, ?_⟩
    rw [radix_div hy]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_range _).le)

omit [NeZero w] in
lemma out4_le (x : ℕ) : ((rel w g 4).filter (fun t => t.1 = x)).card ≤ 1 := by
  have hsub : (rel w g 4).filter (fun t => t.1 = x) ⊆ {(x, x % X5 w g)} := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨j, y, ⟨-, hy⟩, rfl⟩ := mem_rel4.mp ht
    dsimp only at h1
    subst h1
    rw [Finset.mem_singleton, radix_mod hy]
  exact (Finset.card_le_card hsub).trans (Finset.card_singleton _).le

omit [NeZero w] in
lemma in5_le (x : ℕ) : ((rel w g 4).filter (fun t => t.2 = x)).card ≤ w := by
  have hsub : (rel w g 4).filter (fun t => t.2 = x) ⊆
      (range w).image (fun j => (j * X5 w g + x, x)) := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨j, y, ⟨hj, -⟩, rfl⟩ := mem_rel4.mp ht
    dsimp only at h1
    subst h1
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_range _).le)

omit [NeZero w] in
lemma out5_le (x : ℕ) : ((rel w g 5).filter (fun t => t.1 = x)).card ≤ 2 := by
  have hsub : (rel w g 5).filter (fun t => t.1 = x) ⊆
      {(x, x / w * (w + 1)), (x, x / w * (w + 1) + w - x % w)} := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    rcases mem_rel5.mp ht with ⟨m, i, ⟨-, hi⟩, rfl⟩ | ⟨m, i, ⟨-, hi⟩, rfl⟩ <;>
      dsimp only at h1 <;> subst h1
    · refine Finset.mem_insert.mpr (Or.inl ?_)
      rw [radix_div hi]
    · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ?_))
      rw [radix_div hi, radix_mod hi]
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- From `w = 2` and `g = 2` on, every value but the holders has degree at most `top`. -/
lemma deg_le (hw : 2 ≤ w) (hg : 2 ≤ g) {v : ℕ} (hv : ∀ m < g, v ≠ 6 * (m * (w + 1))) :
    (graph w g).deg v ≤ top w g := by
  have hX : 2 * w ≤ X5 w g := by
    unfold X5
    exact Nat.mul_le_mul_right _ hg
  have hb : 2 ≤ band w := by
    unfold band
    omega
  unfold ChainGraph.deg
  rw [outdeg_eq, indeg_eq]
  unfold top
  have h6 : v % 6 = 0 ∨ v % 6 = 1 ∨ v % 6 = 2 ∨ v % 6 = 3 ∨ v % 6 = 4 ∨ v % 6 = 5 := by omega
  rcases h6 with h | h | h | h | h | h <;> rw [h] <;> simp only [Nat.reduceAdd, Nat.reduceMod]
  · have hx : ∀ m < g, v / 6 ≠ m * (w + 1) := fun m hm he => hv m hm (by omega)
    rw [out0_eq hx]
    have := in0_le hx
    omega
  · by_cases hx : v / 6 < nY1 w g
    · have h1 := out1_le (w := w) (g := g) (v / 6)
      have h2 := in1_le (w := w) (g := g) hx
      omega
    · rw [out1_eq (by omega)]
      have := in1_le' (w := w) (g := g) (x := v / 6) (by omega)
      omega
  · have h1 := out2_le (w := w) (g := g) (v / 6)
    have h2 := in2_le (w := w) (g := g) (v / 6)
    omega
  · have h1 := out3_le (w := w) (g := g) (v / 6)
    have h2 := in3_le (w := w) (g := g) (v / 6)
    omega
  · have h1 := out4_le (w := w) (g := g) (v / 6)
    have h2 := in4_le (w := w) (g := g) (v / 6)
    omega
  · have h1 := out5_le (w := w) (g := g) (v / 6)
    have h2 := in5_le (w := w) (g := g) (v / 6)
    omega

/-- So in an order non-increasing in degree only holders precede a holder. -/
lemma before_holder (hw : 2 ≤ w) (hg : 2 ≤ g) {pos : ℕ → ℕ}
    (hpos : ∀ u v, pos u < pos v → (graph w g).deg v ≤ (graph w g).deg u) {m u : ℕ}
    (hm : m < g) (hu : pos u < pos (6 * (m * (w + 1)))) : ∃ m' < g, u = 6 * (m' * (w + 1)) := by
  by_contra hne
  push Not at hne
  have h1 := hpos u _ hu
  have h2 := deg_le hw hg hne
  have h3 := deg_holder (w := w) hm
  omega

end Degrees

section Fat

omit [NeZero w] in
/-- Every padding run is long enough to be fat. -/
lemma pad_ge (hw : 1 ≤ w) (hg : 2 ≤ g) : 2 ≤ pad w g := by
  have h1 : w ≤ 2 ^ (w - 1) := by
    have := Nat.lt_two_pow_self (n := w - 1)
    omega
  have h2 : 2 * w ≤ X5 w g := by
    unfold X5
    exact Nat.mul_le_mul_right _ hg
  unfold pad band
  omega

/-- Every tuple out of the holders' domain is fat at its holder. -/
lemma fatOut0 (hw : 1 ≤ w) (hg : 2 ≤ g) {e : ℕ × ℕ} (he : e ∈ (graph w g).E)
    (h0 : e.1 % 6 = 0) : (graph w g).FatOut e := by
  have hd := decode (R := rel w g) (a := e.1) (b := e.2) he
  rw [h0] at hd
  rcases mem_rel0.mp hd.1 with ⟨m, d, ⟨hm, hdd⟩, h⟩ | ⟨m, p, ⟨hm, hp⟩, h⟩
  · simp only [Prod.mk.injEq] at h
    have hd' : d + 1 - 2 * (d % 2) < band w := by
      unfold band at hdd ⊢
      omega
    have he' : e = (6 * (m * (w + 1)), 6 * (m + d) + 1) := Prod.ext (by omega) (by omega)
    refine ⟨(6 * (m * (w + 1)), 6 * (m + (d + 1 - 2 * (d % 2))) + 1), t0 hm hd',
      by dsimp only; omega, by dsimp only; omega, ?_⟩
    rw [he', k0 hm hd', k0 hm hdd]
    congr 1
    omega
  · simp only [Prod.mk.injEq] at h
    have hp2 := pad_ge (g := g) hw hg
    have he' : e = (6 * (m * (w + 1)), 6 * (nY1 w g + m * pad w g + p) + 1) :=
      Prod.ext (by omega) (by omega)
    refine ⟨(6 * (m * (w + 1)), 6 * (nY1 w g + m * pad w g + (1 - p)) + 1), t0p hm (by omega),
      by dsimp only; omega, by dsimp only; omega, ?_⟩
    rw [he', k0p, k0p]

/-- Every tuple out of a rest start is fat there. -/
lemma fatOut5 {e : ℕ × ℕ} (he : e ∈ (graph w g).E) (h5 : e.1 % 6 = 5) :
    (graph w g).FatOut e := by
  have hd := decode (R := rel w g) (a := e.1) (b := e.2) he
  rw [h5] at hd
  rcases mem_rel5.mp hd.1 with ⟨m, i, ⟨hm, hi⟩, h⟩ | ⟨m, i, ⟨hm, hi⟩, h⟩
  · simp only [Prod.mk.injEq] at h
    have he' : e = (6 * (m * w + i) + 5, 6 * (m * (w + 1))) := Prod.ext (by omega) (by omega)
    refine ⟨(6 * (m * w + i) + 5, 6 * (m * (w + 1) + w - i)), t5d hm hi,
      by dsimp only; omega, by dsimp only; omega, ?_⟩
    rw [he', k5 hi, k5 hi]
  · simp only [Prod.mk.injEq] at h
    have he' : e = (6 * (m * w + i) + 5, 6 * (m * (w + 1) + w - i)) :=
      Prod.ext (by omega) (by omega)
    refine ⟨(6 * (m * w + i) + 5, 6 * (m * (w + 1))), t5 hm hi,
      by dsimp only; omega, by dsimp only; omega, ?_⟩
    rw [he', k5 hi, k5 hi]

/-- No tuple out of the fourth domain is fat at its first value: each has its own. -/
lemma not_fatOut4 {e : ℕ × ℕ} (he : e ∈ (graph w g).E) (h4 : e.1 % 6 = 4) :
    ¬ (graph w g).FatOut e := by
  rintro ⟨e', he', h1, h2, -⟩
  have hd := decode (R := rel w g) (a := e.1) (b := e.2) he
  have hd' := decode (R := rel w g) (a := e'.1) (b := e'.2) he'
  rw [h1] at hd'
  rw [h4] at hd hd'
  obtain ⟨j, x, ⟨-, hx⟩, h⟩ := mem_rel4.mp hd.1
  obtain ⟨j', x', ⟨-, hx'⟩, h'⟩ := mem_rel4.mp hd'.1
  simp only [Prod.mk.injEq] at h h'
  obtain ⟨-, hxx⟩ := radix_inj hx hx' (by omega : j * X5 w g + x = j' * X5 w g + x')
  apply h2
  omega

/-- From `w = 3` on every tuple into a meeting value is fat there: its chain holds at least two
sets. -/
lemma fatIn3 (hw : 3 ≤ w) {e : ℕ × ℕ} (he : e ∈ (graph w g).E) (h3 : e.2 % 6 = 3) :
    (graph w g).FatIn e := by
  have hd := decode (R := rel w g) (a := e.1) (b := e.2) he
  have h2 : e.1 % 6 = 2 := by omega
  rw [h2] at hd
  obtain ⟨s, i, b, ⟨⟨⟨hs, hi⟩, hb⟩, -⟩, h⟩ := mem_rel2.mp hd.1
  simp only [Prod.mk.injEq] at h
  have hc := card_setAt_mem (w := w) hb
  have h4 : 4 ≤ 2 ^ (w - 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨i', hi', hne⟩ : ∃ i' ∈ (range (nS w)).filter (fun i => b ∈ setAt w i), i' ≠ i := by
    by_contra hall
    push Not at hall
    have : ((range (nS w)).filter (fun i => b ∈ setAt w i)).card ≤ 1 :=
      Finset.card_le_one.mpr (fun a ha c hc => (hall a ha).trans (hall c hc).symm)
    omega
  obtain ⟨hi'r, hbi'⟩ := Finset.mem_filter.mp hi'
  have he' : e = (6 * (s * nS w + i) + 2, 6 * (b * w + s) + 3) := Prod.ext (by omega) (by omega)
  refine ⟨(6 * (s * nS w + i') + 2, 6 * (b * w + s) + 3),
    t2 hs (Finset.mem_range.mp hi'r) hb hbi', by rw [he'], by rw [he']; dsimp only; omega, ?_⟩
  rw [he', k2 hs, k2 hs]

end Fat

section Holder

variable {pos : ℕ → ℕ}

/-- At holder `m`'s turn every tuple whose ends are the holder or outside the holders' domain is
live. -/
lemma mem_live_holder (hw : 2 ≤ w) (hg : 2 ≤ g)
    (hpos : ∀ u v, pos u < pos v → (graph w g).deg v ≤ (graph w g).deg u) {m : ℕ} (hm : m < g)
    {e : ℕ × ℕ} (he : e ∈ (graph w g).E) (h1 : e.1 = 6 * (m * (w + 1)) ∨ e.1 % 6 ≠ 0)
    (h2 : e.2 = 6 * (m * (w + 1)) ∨ e.2 % 6 ≠ 0) :
    e ∈ (graph w g).liveAt pos (pos (6 * (m * (w + 1)))) := by
  rw [ChainGraph.mem_liveAt]
  have hdom : ∀ u, pos u < pos (6 * (m * (w + 1))) → u % 6 = 0 := by
    intro u hu
    obtain ⟨m', -, rfl⟩ := before_holder hw hg hpos hm hu
    omega
  refine ⟨he, fun hp => ?_, fun hp => ?_⟩
  · rcases h1 with h | h
    · rw [h] at hp
      exact lt_irrefl _ hp.1
    · exact h (hdom _ hp.1)
  · rcases h2 with h | h
    · rw [h] at hp
      exact lt_irrefl _ hp.1
    · exact h (hdom _ hp.1)

/-- At its turn, holder `m`'s rest starts are exactly its own `w`. -/
lemma restStarts_holder (hw : 2 ≤ w) (hg : 2 ≤ g)
    (hpos : ∀ u v, pos u < pos v → (graph w g).deg v ≤ (graph w g).deg u) {m : ℕ} (hm : m < g) :
    (graph w g).restStarts ((graph w g).liveAt pos (pos (6 * (m * (w + 1)))))
      (6 * (m * (w + 1))) = (range w).image (fun i => 6 * (m * w + i) + 5) := by
  ext x5
  rw [(graph w g).mem_restStarts, Finset.mem_image]
  constructor
  · rintro ⟨hl, -, -⟩
    have hE := ((graph w g).mem_liveAt.mp hl).1
    have hd := decode (R := rel w g) hE
    have h5 : x5 % 6 = 5 := by omega
    have h6 : 6 * (m * (w + 1)) / 6 = m * (w + 1) := by omega
    rw [h5, h6] at hd
    rcases mem_rel5.mp hd.1 with ⟨m', i, ⟨-, hi⟩, h⟩ | ⟨m', i, ⟨-, hi⟩, h⟩
    · simp only [Prod.mk.injEq] at h
      have hmm : m' = m := Nat.eq_of_mul_eq_mul_right (by omega) h.2
      rw [hmm] at h
      exact ⟨i, Finset.mem_range.mpr hi, by omega⟩
    · simp only [Prod.mk.injEq] at h
      exfalso
      have e : m' * (w + 1) + (w - i) = m * (w + 1) + 0 := by omega
      have := radix_inj (show w - i < w + 1 by omega) (show 0 < w + 1 by omega) e
      omega
  · rintro ⟨i, hi, rfl⟩
    have hi' := Finset.mem_range.mp hi
    refine ⟨mem_live_holder hw hg hpos hm (t5 hm hi') (Or.inr (by omega)) (Or.inl rfl), ?_,
      fatOut5 (t5 hm hi') (by omega)⟩
    rintro ⟨e', he', h2, h1, hch⟩
    have hd := decode (R := rel w g) (a := e'.1) (b := e'.2) he'
    rw [h2] at hd
    have h5 : e'.1 % 6 = 5 := by omega
    have h6 : 6 * (m * (w + 1)) / 6 = m * (w + 1) := by omega
    rw [h5, h6] at hd
    rcases mem_rel5.mp hd.1 with ⟨m', i', ⟨-, hi''⟩, h⟩ | ⟨m', i', ⟨-, hi''⟩, h⟩
    · simp only [Prod.mk.injEq] at h
      have hmm : m' = m := Nat.eq_of_mul_eq_mul_right (by omega) h.2
      rw [hmm] at h
      have he1 : e' = (6 * (m * w + i') + 5, 6 * (m * (w + 1))) := Prod.ext (by omega) h2
      rw [he1, k5 hi'', k5 hi'] at hch
      have := ClosedWalker.fin_inj hi'' hi' hch
      apply h1
      rw [he1]
      dsimp only
      rw [this]
    · simp only [Prod.mk.injEq] at h
      exfalso
      have e : m' * (w + 1) + (w - i') = m * (w + 1) + 0 := by omega
      have := radix_inj (show w - i' < w + 1 by omega) (show 0 < w + 1 by omega) e
      omega

omit [NeZero w] in
/-- Every residue mod the band meets holder `m`'s band. -/
lemma exists_band {m r : ℕ} (hb : 0 < band w) (hr : r < band w) :
    ∃ d < band w, (m + d) % band w = r := by
  have hm := Nat.div_add_mod' m (band w)
  have hmr := Nat.mod_lt m hb
  by_cases hsr : m % band w ≤ r
  · refine ⟨r - m % band w, by omega, ?_⟩
    have : m + (r - m % band w) = m / band w * band w + r := by omega
    rw [this, radix_mod hr]
  · refine ⟨r + band w - m % band w, by omega, ?_⟩
    have e : (m / band w + 1) * band w = m / band w * band w + band w := by ring
    have : m + (r + band w - m % band w) = (m / band w + 1) * band w + r := by omega
    rw [this, radix_mod hr]

omit [NeZero w] in
lemma part_pos (hw : 2 ≤ w) : 0 < part w := by
  have hS : 0 < nS w := by
    unfold nS
    have : w + 2 ≤ 2 ^ w := by
      obtain ⟨n, rfl⟩ : ∃ n, w = n + 2 := ⟨w - 2, by omega⟩
      have := Nat.lt_two_pow_self (n := n)
      rw [pow_add]
      norm_num
      omega
    omega
  unfold part
  apply Nat.div_pos _ (by unfold band; omega)
  unfold nQ
  have : 1 ≤ w * nS w := Nat.one_le_iff_ne_zero.mpr (by positivity)
  omega

omit [NeZero w] in
lemma nQ_le : nQ w ≤ band w * part w := by
  rcases Nat.eq_zero_or_pos (band w) with h0 | h0
  · unfold part
    rw [h0]
    simp only [Nat.zero_mul, Nat.add_zero, Nat.div_zero, nonpos_iff_eq_zero]
    unfold nQ nS band at *
    rcases Nat.lt_or_ge w 2 with h | h
    · interval_cases w <;> simp_all
    · omega
  · have h := Nat.div_add_mod (nQ w + band w - 1) (band w)
    have hr := Nat.mod_lt (nQ w + band w - 1) h0
    unfold part
    rw [Nat.mul_comm] at h ⊢
    omega

/-- Holder `m`'s band reaches every two-step value through a tuple fat at the holder. -/
lemma mem_fwdTwo_holder (hw : 2 ≤ w) (hg : 2 ≤ g) (hL : nY1 w g ≤ w * band w)
    (hpos : ∀ u v, pos u < pos v → (graph w g).deg v ≤ (graph w g).deg u) {m y : ℕ} (hm : m < g)
    (hy : y < nQ w) :
    6 * y + 2 ∈ (graph w g).fwdTwo ((graph w g).liveAt pos (pos (6 * (m * (w + 1)))))
      (6 * (m * (w + 1))) := by
  have hb : 0 < band w := by unfold band; omega
  have hp := part_pos hw
  have hq := nQ_le (w := w)
  have hr : y / part w < band w := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
  obtain ⟨d, hd, hdr⟩ := exists_band (m := m) hb hr
  have hk : m + d < nL w g := by
    have := band_lt_nY1 hm hd
    unfold nL
    rw [min_eq_left hL]
    exact this
  have hq' : (m + d) % band w * part w + y % part w < nQ w := by
    rw [hdr, Nat.div_add_mod' y (part w)]
    exact hy
  have e1 := t1 (w := w) (g := g) hk (Nat.mod_lt y hp) hq'
  rw [hdr, Nat.div_add_mod' y (part w)] at e1
  exact (graph w g).mem_fwdTwo
    (mem_live_holder hw hg hpos hm (t0 hm hd) (Or.inl rfl) (Or.inr (by omega)))
    (fatOut0 (by omega) hg (t0 hm hd) (by omega))
    (mem_live_holder hw hg hpos hm e1 (Or.inr (by omega)) (Or.inr (by omega)))

/-- At holder `m`'s turn a meeting value reaches a rest start through exactly one value of the
fourth domain. -/
lemma rIn_holder (hw : 2 ≤ w) (hg : 2 ≤ g)
    (hpos : ∀ u v, pos u < pos v → (graph w g).deg v ≤ (graph w g).deg u) {m b s x : ℕ}
    (hm : m < g) (hb : b < w) (hs : s < w) (hx : x < X5 w g) :
    (graph w g).rIn ((graph w g).liveAt pos (pos (6 * (m * (w + 1)))))
      (6 * (b * w + s) + 3) (6 * x + 5) = {6 * (b * X5 w g + x) + 4} := by
  ext x4
  rw [(graph w g).mem_rIn, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2, -⟩
    have hd := decode (R := rel w g) ((graph w g).mem_liveAt.mp h2).1
    have hd1 := decode (R := rel w g) ((graph w g).mem_liveAt.mp h1).1
    have h3 : (6 * (b * w + s) + 3) % 6 = 3 := by omega
    have h3' : (6 * (b * w + s) + 3) / 6 = b * w + s := by omega
    rw [h3, h3'] at hd1
    have h4 : x4 % 6 = 4 := by omega
    have h5 : (6 * x + 5) / 6 = x := by omega
    rw [h4, h5] at hd
    obtain ⟨j, y, ⟨-, hy⟩, h⟩ := mem_rel4.mp hd.1
    obtain ⟨j', s', y', ⟨⟨-, hs'⟩, hy'⟩, h'⟩ := mem_rel3.mp hd1.1
    simp only [Prod.mk.injEq] at h h'
    obtain ⟨hjb, -⟩ := radix_inj hs' hs h'.1
    obtain ⟨hjj, -⟩ := radix_inj hy hy' (by omega : j * X5 w g + y = j' * X5 w g + y')
    have hjx : j * X5 w g = b * X5 w g := by rw [hjj, hjb]
    omega
  · rintro rfl
    exact ⟨mem_live_holder hw hg hpos hm (t3 hb hs hx) (Or.inr (by omega)) (Or.inr (by omega)),
      mem_live_holder hw hg hpos hm (t4 hb hx) (Or.inr (by omega)) (Or.inr (by omega)),
      not_fatOut4 (t4 hb hx) (by omega)⟩

end Holder

/-- The B content of rest start `x` at the two-step value `s nS + i`: one pair per chain of the
set. -/
noncomputable def Bset (w g s i x : ℕ) : Finset (ℕ × Finset ℕ) :=
  (setAt w i).image (fun b => (6 * (b * w + s) + 3, {6 * (b * X5 w g + x) + 4}))

/-- At holder `m`'s turn the B content of a rest start at a two-step value is `Bset`. -/
lemma bnode_holder (hw : 2 ≤ w) (hg : 2 ≤ g) {pos : ℕ → ℕ}
    (hpos : ∀ u v, pos u < pos v → (graph w g).deg v ≤ (graph w g).deg u) {m s i x : ℕ}
    (hm : m < g) (hs : s < w) (hi : i < nS w) (hx : x < X5 w g) :
    (graph w g).bnode ((graph w g).liveAt pos (pos (6 * (m * (w + 1)))))
      (6 * (s * nS w + i) + 2) (6 * x + 5) = Bset w g s i x := by
  ext p
  constructor
  · intro hp
    obtain ⟨h1, h2⟩ := (graph w g).of_mem_bnode hp
    have hd := decode (R := rel w g) ((graph w g).mem_liveAt.mp h1).1
    have e2 : (6 * (s * nS w + i) + 2) % 6 = 2 := by omega
    have e2' : (6 * (s * nS w + i) + 2) / 6 = s * nS w + i := by omega
    rw [e2, e2'] at hd
    obtain ⟨s', i', b, ⟨⟨⟨hs', hi'⟩, hb⟩, hbi⟩, h⟩ := mem_rel2.mp hd.1
    simp only [Prod.mk.injEq] at h
    obtain ⟨hss, hii⟩ := radix_inj hi' hi h.1
    rw [hii] at hbi
    have hp1 : p.1 = 6 * (b * w + s) + 3 := by
      rw [← hss]
      omega
    refine Finset.mem_image.mpr ⟨b, hbi, Prod.ext hp1.symm ?_⟩
    rw [h2, hp1, rIn_holder hw hg hpos hm hb hs hx]
  · intro hp
    obtain ⟨b, hbi, rfl⟩ := Finset.mem_image.mp hp
    have hb := Finset.mem_range.mp (setAt_sub hi hbi)
    have h := (graph w g).mem_bnode
      (mem_live_holder hw hg hpos hm (t2 hs hi hb hbi) (Or.inr (by omega)) (Or.inr (by omega)))
      (by rw [rIn_holder hw hg hpos hm hb hs hx]; exact Finset.singleton_nonempty _)
    rwa [rIn_holder hw hg hpos hm hb hs hx] at h

omit [NeZero w] in
lemma card_Bset {s i x : ℕ} (hs : s < w) : (Bset w g s i x).card = (setAt w i).card := by
  unfold Bset
  refine Finset.card_image_of_injective _ (fun b b' h => ?_)
  simp only [Prod.mk.injEq] at h
  exact (radix_inj hs hs (by omega : b * w + s = b' * w + s)).1

omit [NeZero w] in
/-- Distinct segments, sets and rest starts give distinct B contents. -/
lemma Bset_inj {s i x s' i' x' : ℕ} (hs : s < w) (hi : i < nS w) (hx : x < X5 w g)
    (hs' : s' < w) (hi' : i' < nS w) (hx' : x' < X5 w g)
    (h : Bset w g s i x = Bset w g s' i' x') : s = s' ∧ i = i' ∧ x = x' := by
  have key : ∀ {s i x s' i' x'}, s < w → x < X5 w g → s' < w → x' < X5 w g →
      Bset w g s i x = Bset w g s' i' x' → ∀ b ∈ setAt w i, s = s' ∧ x = x' ∧ b ∈ setAt w i' := by
    intro s i x s' i' x' hs hx hs' hx' h b hb
    have hmem : (6 * (b * w + s) + 3, ({6 * (b * X5 w g + x) + 4} : Finset ℕ)) ∈
        Bset w g s' i' x' := h ▸ Finset.mem_image.mpr ⟨b, hb, rfl⟩
    obtain ⟨b', hb', hbb⟩ := Finset.mem_image.mp hmem
    simp only [Prod.mk.injEq, Finset.singleton_inj] at hbb
    obtain ⟨hb1, hs1⟩ := radix_inj hs' hs (by omega : b' * w + s' = b * w + s)
    obtain ⟨-, hx1⟩ := radix_inj hx' hx (by omega : b' * X5 w g + x' = b * X5 w g + x)
    exact ⟨hs1.symm, hx1.symm, hb1 ▸ hb'⟩
  obtain ⟨b, hb⟩ : (setAt w i).Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le (by norm_num) (two_le_card_setAt hi))
  obtain ⟨hss, hxx, -⟩ := key hs hx hs' hx' h b hb
  refine ⟨hss, setAt_inj hi hi' (Finset.Subset.antisymm (fun c hc => (key hs hx hs' hx' h c
    hc).2.2) (fun c hc => (key hs' hx' hs hx h.symm c hc).2.2)), hxx⟩

/-- R9 exactly: in any order non-increasing in degree, from `w = 3` on, with at least two holders
and the first steps within `w` laps of the band, the opposite-rest value's B contents are, for
each of the `g w` rest starts, each segment and each set of two or more chains, one content with
one pair per chain of the set: `g w^2 (w 2^(w-1) - w)` entries. -/
theorem bEntries_eq (hw : 3 ≤ w) (hg : 2 ≤ g) (hL : nY1 w g ≤ w * band w) {pos : ℕ → ℕ}
    (hpos : ∀ u v, pos u < pos v → (graph w g).deg v ≤ (graph w g).deg u) :
    (graph w g).bEntries pos = g * w * w * (w * 2 ^ (w - 1) - w) := by
  classical
  have hw2 : 2 ≤ w := by omega
  have hS : 0 < nS w := by
    have := card_setAt_mem (w := w) (b := 0) (by omega)
    have h4 : 4 ≤ 2 ^ (w - 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    by_contra h0
    push Not at h0
    have hz : nS w = 0 := by omega
    rw [hz] at this
    simp at this
    omega
  set K := ((range w ×ˢ range (nS w)) ×ˢ range (X5 w g)).image
    (fun p => Bset w g p.1.1 p.1.2 p.2) with hKdef
  have hU : (graph w g).support.biUnion ((graph w g).bkeys pos) = K := by
    apply Finset.Subset.antisymm
    · intro B hB
      obtain ⟨v, -, hBv⟩ := Finset.mem_biUnion.mp hB
      obtain ⟨y2, hy2, x5, hx5, rfl, hne⟩ := (graph w g).bnode_of_mem_bkeys hBv
      have hA : (graph w g).liveAt pos (pos v) ⊆ (graph w g).E :=
        fun e he => ((graph w g).mem_liveAt.mp he).1
      by_cases hv : ∃ m < g, v = 6 * (m * (w + 1))
      · obtain ⟨m, hm, rfl⟩ := hv
        rw [restStarts_holder hw2 hg hpos hm, Finset.mem_image] at hx5
        obtain ⟨i', hi', rfl⟩ := hx5
        obtain ⟨y1, h01, -, h12⟩ := (graph w g).fat_of_mem_fwdTwo hy2
        have hd0 := decode (R := rel w g) (hA h01)
        have hd1 := decode (R := rel w g) (hA h12)
        have hy1 : y1 % 6 = 1 := by omega
        rw [hy1] at hd1
        have hy2' : y2 % 6 = 2 := by omega
        obtain ⟨k, j, ⟨⟨-, -⟩, hq⟩, h⟩ := mem_rel1.mp hd1.1
        simp only [Prod.mk.injEq] at h
        have hyq : y2 / 6 < nQ w := by omega
        have hsl : y2 / 6 / nS w < w := by
          rw [Nat.div_lt_iff_lt_mul hS]
          unfold nQ at hyq
          exact hyq
        have hx' : m * w + i' < X5 w g := by
          unfold X5
          have := Nat.mul_le_mul_right w (show m + 1 ≤ g from hm)
          rw [Nat.add_mul, Nat.one_mul] at this
          have := Finset.mem_range.mp hi'
          omega
        have hy2e : y2 = 6 * (y2 / 6 / nS w * nS w + y2 / 6 % nS w) + 2 := by
          rw [Nat.div_add_mod']
          omega
        rw [hy2e, bnode_holder hw2 hg hpos hm hsl (Nat.mod_lt _ hS) hx']
        exact Finset.mem_image.mpr ⟨((y2 / 6 / nS w, y2 / 6 % nS w), m * w + i'),
          Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hsl,
            Finset.mem_range.mpr (Nat.mod_lt _ hS)⟩, Finset.mem_range.mpr hx'⟩, rfl⟩
      · exfalso
        push Not at hv
        obtain ⟨p, hp⟩ := hne
        obtain ⟨hyz, -⟩ := (graph w g).of_mem_bnode hp
        obtain ⟨x4, hx4⟩ := (graph w g).rIn_nonempty_of_mem_bnode hp
        obtain ⟨-, h45, hthin⟩ := (graph w g).mem_rIn.mp hx4
        obtain ⟨hl5, hin5, hout5⟩ := (graph w g).mem_restStarts.mp hx5
        obtain ⟨y1, h01, hf01, -⟩ := (graph w g).fat_of_mem_fwdTwo hy2
        have d01 := decode (R := rel w g) (hA h01)
        have d5 := decode (R := rel w g) (hA hl5)
        have d45 := decode (R := rel w g) (hA h45)
        have h6 : v % 6 = 0 ∨ v % 6 = 1 ∨ v % 6 = 2 ∨ v % 6 = 3 ∨ v % 6 = 4 ∨
            v % 6 = 5 := by omega
        rcases h6 with h | h | h | h | h | h
        · rw [h] at d01
          rcases mem_rel0.mp d01.1 with ⟨m, d, ⟨hm, -⟩, he⟩ | ⟨m, p, ⟨hm, -⟩, he⟩ <;>
            simp only [Prod.mk.injEq] at he <;> exact hv m hm (by omega)
        · exact hthin (fatOut5 (hA h45) (by omega))
        · exact hthin (fatOut0 (by omega) hg (hA h45) (by omega))
        · exact hin5 (fatIn3 hw (hA hl5) (by omega))
        · exact not_fatOut4 (hA h01) (by omega) hf01
        · exact not_fatOut4 (hA hl5) (by omega) hout5
    · intro B hB
      obtain ⟨⟨⟨s, i⟩, x⟩, hp, rfl⟩ := Finset.mem_image.mp hB
      simp only [Finset.mem_product, Finset.mem_range] at hp
      obtain ⟨⟨hs, hi⟩, hx⟩ := hp
      have hw0 : 0 < w := by omega
      have hm : x / w < g := by
        rw [Nat.div_lt_iff_lt_mul hw0]
        unfold X5 at hx
        exact hx
      have hxe : x = x / w * w + x % w := (Nat.div_add_mod' x w).symm
      refine Finset.mem_biUnion.mpr ⟨6 * (x / w * (w + 1)), ?_, ?_⟩
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨_, t0 (w := w) (g := g) (d := 0) hm (by unfold band; omega), rfl⟩)
      · have hy : s * nS w + i < nQ w := by
          unfold nQ
          have := Nat.mul_le_mul_right (nS w) (show s + 1 ≤ w from hs)
          rw [Nat.add_mul, Nat.one_mul] at this
          omega
        have hrs : 6 * x + 5 ∈ (graph w g).restStarts ((graph w g).liveAt pos
            (pos (6 * (x / w * (w + 1))))) (6 * (x / w * (w + 1))) := by
          rw [restStarts_holder hw2 hg hpos hm, Finset.mem_image]
          exact ⟨x % w, Finset.mem_range.mpr (Nat.mod_lt x hw0), by omega⟩
        have hB := (graph w g).mem_bkeys (mem_fwdTwo_holder hw2 hg hL hpos hm hy) hrs
        rw [bnode_holder hw2 hg hpos hm hs hi hx] at hB
        refine hB ?_
        unfold Bset
        exact (Finset.card_pos.mp (lt_of_lt_of_le (by norm_num) (two_le_card_setAt hi))).image _
  have hinj : Set.InjOn (fun p : (ℕ × ℕ) × ℕ => Bset w g p.1.1 p.1.2 p.2)
      ↑((range w ×ˢ range (nS w)) ×ˢ range (X5 w g)) := by
    intro p hp q hq h
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hp hq
    obtain ⟨h1, h2, h3⟩ := Bset_inj hp.1.1 hp.1.2 hp.2 hq.1.1 hq.1.2 hq.2 h
    exact Prod.ext (Prod.ext h1 h2) h3
  rw [(graph w g).bEntries_eq pos K hU, hKdef, Finset.sum_image hinj, Finset.sum_product,
    Finset.sum_product]
  have hcard : ∀ s ∈ range w, ∑ i ∈ range (nS w), ∑ _x ∈ range (X5 w g),
      (Bset w g s i _x).card = X5 w g * ∑ i ∈ range (nS w), (setAt w i).card := by
    intro s hs
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_congr rfl (fun x _ => card_Bset (g := g) (x := x) (i := i)
      (Finset.mem_range.mp hs)), Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [Finset.sum_congr rfl hcard, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h := sum_card_setAt w
  have h2 : 2 ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h3 : w * 2 ^ w = 2 * (w * 2 ^ (w - 1)) := by
    rw [h2]
    ring
  have hsum : ∑ i ∈ range (nS w), (setAt w i).card = w * 2 ^ (w - 1) - w := by omega
  rw [hsum]
  unfold X5
  ring

omit [NeZero w] in
/-- The default `w^2` holders keep the first steps within `w` laps of the band from `w = 3` on. -/
lemma nY1_default (hw : 3 ≤ w) : nY1 w (w * w) ≤ w * band w := by
  obtain ⟨n, rfl⟩ : ∃ n, w = n + 3 := ⟨w - 3, by omega⟩
  unfold nY1 band
  have e1 : n + 3 - 1 = n + 2 := by omega
  rw [e1]
  have e2 : (n + 3) * (n + 3) = n * n + 6 * n + 9 := by ring
  have e3 : (n + 3) * (2 * (n + 2)) = 2 * (n * n) + 10 * n + 12 := by ring
  omega

/-- R9's cluster family at its default, `w^2` holders, from `w = 3` on: in any order
non-increasing in degree the opposite-rest value's B contents hold exactly
`w^4 (w 2^(w-1) - w)` entries. -/
theorem bEntries_default (hw : 3 ≤ w) {pos : ℕ → ℕ}
    (hpos : ∀ u v, pos u < pos v → (graph w (w * w)).deg v ≤ (graph w (w * w)).deg u) :
    (graph w (w * w)).bEntries pos = w ^ 4 * (w * 2 ^ (w - 1) - w) := by
  rw [bEntries_eq hw (by nlinarith) (nY1_default hw) hpos]
  ring

section Size

omit [NeZero w] in
lemma card_rel0 : (rel w g 0).card = g * band w + g * pad w g := by
  have hrel : rel w g 0 = (range g ×ˢ range (band w)).image
        (fun x => (x.1 * (w + 1), x.1 + x.2)) ∪ (range g ×ˢ range (pad w g)).image
        (fun x => (x.1 * (w + 1), nY1 w g + x.1 * pad w g + x.2)) := rfl
  have hinj₁ : Set.InjOn (fun x : ℕ × ℕ => (x.1 * (w + 1), x.1 + x.2))
      ↑(range g ×ˢ range (band w)) := by
    intro x _ y _ h
    simp only [Prod.mk.injEq] at h
    have hx : x.1 = y.1 := Nat.eq_of_mul_eq_mul_right (by omega) h.1
    exact Prod.ext hx (by omega)
  have hinj₂ : Set.InjOn (fun x : ℕ × ℕ => (x.1 * (w + 1), nY1 w g + x.1 * pad w g + x.2))
      ↑(range g ×ˢ range (pad w g)) := by
    intro x _ y _ h
    simp only [Prod.mk.injEq] at h
    have hx : x.1 = y.1 := Nat.eq_of_mul_eq_mul_right (by omega) h.1
    rw [hx] at h
    exact Prod.ext hx (by omega)
  have hdisj : Disjoint ((range g ×ˢ range (band w)).image
      (fun x : ℕ × ℕ => (x.1 * (w + 1), x.1 + x.2))) ((range g ×ˢ range (pad w g)).image
      (fun x : ℕ × ℕ => (x.1 * (w + 1), nY1 w g + x.1 * pad w g + x.2))) := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨y, -, hy⟩ := Finset.mem_image.mp h2
    simp only [Finset.mem_product, Finset.mem_range] at hx
    simp only [Prod.mk.injEq] at hy
    have := band_lt_nY1 hx.1 hx.2
    omega
  rw [hrel, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj₁,
    Finset.card_image_of_injOn hinj₂]
  simp only [Finset.card_product, Finset.card_range]

/-- `R1`'s tuples: each first step within the laps takes its block. -/
noncomputable def r1 (w g : ℕ) : ℕ :=
  ((range (nL w g) ×ˢ range (part w)).filter (fun x => x.1 % band w * part w + x.2 < nQ w)).card

omit [NeZero w] in
lemma card_rel1 : (rel w g 1).card = r1 w g := by
  have hrel : rel w g 1 = ((range (nL w g) ×ˢ range (part w)).filter
      (fun x => x.1 % band w * part w + x.2 < nQ w)).image
        (fun x => (x.1, x.1 % band w * part w + x.2)) := rfl
  rw [hrel, Finset.card_image_of_injOn, r1]
  intro x _ y _ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [h1] at h2
  exact Prod.ext h1 (by omega)

omit [NeZero w] in
lemma card_rel2 : 2 * (rel w g 2).card + 2 * (w * w) = w * (w * 2 ^ w) := by
  have hrel : rel w g 2 = (((range w ×ˢ range (nS w)) ×ˢ range w).filter
      (fun x => x.2 ∈ setAt w x.1.2)).image (fun x => (x.1.1 * nS w + x.1.2, x.2 * w + x.1.1)) :=
    rfl
  have hinj : Set.InjOn (fun x : (ℕ × ℕ) × ℕ => (x.1.1 * nS w + x.1.2, x.2 * w + x.1.1))
      ↑(((range w ×ˢ range (nS w)) ×ˢ range w).filter (fun x => x.2 ∈ setAt w x.1.2)) := by
    intro x hx y hy h
    obtain ⟨hx1, -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
    obtain ⟨hy1, -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
    simp only [Finset.mem_product, Finset.mem_range] at hx1 hy1
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := radix_inj hx1.1.2 hy1.1.2 h.1
    obtain ⟨h3, -⟩ := radix_inj hx1.1.1 hy1.1.1 h.2
    exact Prod.ext (Prod.ext h1 h2) h3
  have hcard : (((range w ×ˢ range (nS w)) ×ˢ range w).filter
      (fun x => x.2 ∈ setAt w x.1.2)).card = w * ∑ i ∈ range (nS w), (setAt w i).card := by
    rw [Finset.card_filter, Finset.sum_product, Finset.sum_product]
    calc ∑ s ∈ range w, ∑ i ∈ range (nS w), ∑ b ∈ range w,
          (if b ∈ setAt w i then 1 else 0) =
          ∑ s ∈ range w, ∑ i ∈ range (nS w), (setAt w i).card :=
          Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun i hi => by
            rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
              Finset.inter_eq_right.mpr (setAt_sub (Finset.mem_range.mp hi))]))
      _ = w * ∑ i ∈ range (nS w), (setAt w i).card := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h := sum_card_setAt w
  rw [hrel, Finset.card_image_of_injOn hinj, hcard]
  nlinarith [h]

omit [NeZero w] in
lemma card_rel3 : (rel w g 3).card = w * w * X5 w g := by
  have hrel : rel w g 3 = ((range w ×ˢ range w) ×ˢ range (X5 w g)).image
      (fun x => (x.1.1 * w + x.1.2, x.1.1 * X5 w g + x.2)) := rfl
  rw [hrel, Finset.card_image_of_injOn, Finset.card_product, Finset.card_product,
    Finset.card_range, Finset.card_range]
  intro x hx y hy h
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := radix_inj hx.1.2 hy.1.2 h.1
  obtain ⟨-, h3⟩ := radix_inj hx.2 hy.2 (by rw [h1] at h; exact h.2 :
    y.1.1 * X5 w g + x.2 = y.1.1 * X5 w g + y.2)
  exact Prod.ext (Prod.ext h1 h2) h3

omit [NeZero w] in
lemma card_rel4 : (rel w g 4).card = w * X5 w g := by
  have hrel : rel w g 4 = (range w ×ˢ range (X5 w g)).image
      (fun x => (x.1 * X5 w g + x.2, x.2)) := rfl
  rw [hrel, Finset.card_image_of_injOn, Finset.card_product, Finset.card_range,
    Finset.card_range]
  intro x hx y hy h
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := radix_inj hx.2 hy.2 h.1
  exact Prod.ext h1 h2

omit [NeZero w] in
lemma card_rel5 : (rel w g 5).card = 2 * X5 w g := by
  have hrel : rel w g 5 = (range g ×ˢ range w).image (fun x => (x.1 * w + x.2, x.1 * (w + 1))) ∪
      (range g ×ˢ range w).image (fun x => (x.1 * w + x.2, x.1 * (w + 1) + w - x.2)) := rfl
  have hinj₁ : Set.InjOn (fun x : ℕ × ℕ => (x.1 * w + x.2, x.1 * (w + 1)))
      ↑(range g ×ˢ range w) := by
    intro x hx y hy h
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := radix_inj hx.2 hy.2 h.1
    exact Prod.ext h1 h2
  have hinj₂ : Set.InjOn (fun x : ℕ × ℕ => (x.1 * w + x.2, x.1 * (w + 1) + w - x.2))
      ↑(range g ×ˢ range w) := by
    intro x hx y hy h
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := radix_inj hx.2 hy.2 h.1
    exact Prod.ext h1 h2
  have hdisj : Disjoint ((range g ×ˢ range w).image
      (fun x : ℕ × ℕ => (x.1 * w + x.2, x.1 * (w + 1))))
      ((range g ×ˢ range w).image (fun x : ℕ × ℕ => (x.1 * w + x.2, x.1 * (w + 1) + w - x.2))) := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp h2
    simp only [Finset.mem_product, Finset.mem_range] at hx hy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := radix_inj hy.2 hx.2 hxy.1
    rw [h1, h2] at hxy
    omega
  rw [hrel, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj₁,
    Finset.card_image_of_injOn hinj₂, Finset.card_product, Finset.card_range, Finset.card_range,
    X5]
  ring

/-- `N`: the family's tuples, as `cluster_count` counts them. -/
theorem card_N : 2 * (graph w g).E.card + 2 * (w * w) = 2 * (g * band w + g * pad w g) +
    2 * r1 w g + w * (w * 2 ^ w) + 2 * (w * w * X5 w g + w * X5 w g + 2 * X5 w g) := by
  change 2 * (E (rel w g)).card + _ = _
  rw [card_E]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  have h2 := card_rel2 (w := w) (g := g)
  rw [card_rel0, card_rel1, card_rel3, card_rel4, card_rel5]
  omega

omit [NeZero w] in
/-- `R1`'s tuples as the first steps' blocks summed, as `cluster_count` sums them. -/
lemma r1_eq : r1 w g = ∑ k ∈ range (nL w g), min (part w) (nQ w - k % band w * part w) := by
  unfold r1
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  calc ∑ j ∈ range (part w), (if k % band w * part w + j < nQ w then 1 else 0)
      = ((range (part w)).filter (fun j => k % band w * part w + j < nQ w)).card :=
        (Finset.card_filter _ _).symm
    _ = min (part w) (nQ w - k % band w * part w) := by
        have h : (range (part w)).filter (fun j => k % band w * part w + j < nQ w) =
            range (min (part w) (nQ w - k % band w * part w)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
          omega
        rw [h, Finset.card_range]

/-- `N` read off the construction's formula. -/
lemma N_of_formula {n : ℕ} (h : 2 * (g * band w + g * pad w g) + 2 * r1 w g + w * (w * 2 ^ w) +
    2 * (w * w * X5 w g + w * X5 w g + 2 * X5 w g) = 2 * n + 2 * (w * w)) :
    (graph w g).E.card = n := by
  have := card_N (w := w) (g := g)
  omega

end Size

/-- The default sizes, `w^2` holders: `N` = 693, 2764, 8295, 20875, 46781 and 97338 for `w = 3`
to `8`, 379147 at `w = 10`, 1477288 at `w = 12`, 6275799 at `w = 14`, 675014868 at `w = 20` and
330869535544 at `w = 28`. -/
theorem default_N : (graph 3 (3 * 3)).E.card = 693 ∧ (graph 4 (4 * 4)).E.card = 2764 ∧
    (graph 5 (5 * 5)).E.card = 8295 ∧ (graph 6 (6 * 6)).E.card = 20875 ∧
    (graph 7 (7 * 7)).E.card = 46781 ∧ (graph 8 (8 * 8)).E.card = 97338 ∧
    (graph 10 (10 * 10)).E.card = 379147 ∧ (graph 12 (12 * 12)).E.card = 1477288 ∧
    (graph 14 (14 * 14)).E.card = 6275799 ∧ (graph 20 (20 * 20)).E.card = 675014868 ∧
    (graph 28 (28 * 28)).E.card = 330869535544 := by
  refine ⟨N_of_formula ?_, N_of_formula ?_, N_of_formula ?_, N_of_formula ?_, N_of_formula ?_,
    N_of_formula ?_, N_of_formula ?_, N_of_formula ?_, N_of_formula ?_, N_of_formula ?_,
    N_of_formula ?_⟩ <;> rw [r1_eq] <;> decide +kernel

/-- So the default counts are 0.117, 0.162, 0.226, 0.321, 0.462 and 0.668 `W^2 N` for `w = 3`
to `8`, 1.35 at `w = 10`, 2.39 at `w = 12`, 3.58 at `w = 14` and 6.21 at `w = 20`, with `W = w`,
to the figures given. -/
theorem default_ratios :
    (0.1165 : ℚ) ≤ 729 / (3 ^ 2 * 693) ∧ (729 : ℚ) / (3 ^ 2 * 693) < 0.1175 ∧
    (0.1615 : ℚ) ≤ 7168 / (4 ^ 2 * 2764) ∧ (7168 : ℚ) / (4 ^ 2 * 2764) < 0.1625 ∧
    (0.2255 : ℚ) ≤ 46875 / (5 ^ 2 * 8295) ∧ (46875 : ℚ) / (5 ^ 2 * 8295) < 0.2265 ∧
    (0.3205 : ℚ) ≤ 241056 / (6 ^ 2 * 20875) ∧ (241056 : ℚ) / (6 ^ 2 * 20875) < 0.3215 ∧
    (0.4615 : ℚ) ≤ 1058841 / (7 ^ 2 * 46781) ∧ (1058841 : ℚ) / (7 ^ 2 * 46781) < 0.4625 ∧
    (0.6675 : ℚ) ≤ 4161536 / (8 ^ 2 * 97338) ∧ (4161536 : ℚ) / (8 ^ 2 * 97338) < 0.6685 ∧
    (1.345 : ℚ) ≤ 51100000 / (10 ^ 2 * 379147) ∧ (51100000 : ℚ) / (10 ^ 2 * 379147) < 1.355 ∧
    (2.385 : ℚ) ≤ 509359104 / (12 ^ 2 * 1477288) ∧
      (509359104 : ℚ) / (12 ^ 2 * 1477288) < 2.395 ∧
    (3.575 : ℚ) ≤ 4405316384 / (14 ^ 2 * 6275799) ∧
      (4405316384 : ℚ) / (14 ^ 2 * 6275799) < 3.585 ∧
    (6.205 : ℚ) ≤ 1677718400000 / (20 ^ 2 * 675014868) ∧
      (1677718400000 : ℚ) / (20 ^ 2 * 675014868) < 6.215 := by
  norm_num

/-- The joint value's G node at value `v` and two-step value `y2` over the tuples `A`: the meeting
values `y2` joins whose U content is not empty. -/
noncomputable def gJoint (A : Finset (ℕ × ℕ)) (v y2 : ℕ) : Finset ℕ := by
  classical
  exact ((A.filter (fun e => e.1 = y2)).image Prod.snd).filter
    (fun z => (ChainGraph.jointU A v z).Nonempty)

/-- At holder `m`'s turn the joint value's G node at a two-step value holds its set's meeting
values. -/
lemma gJoint_holder (hw : 2 ≤ w) (hg : 2 ≤ g) {pos : ℕ → ℕ}
    (hpos : ∀ u v, pos u < pos v → (graph w g).deg v ≤ (graph w g).deg u) {m s i : ℕ}
    (hm : m < g) (hs : s < w) (hi : i < nS w) :
    gJoint ((graph w g).liveAt pos (pos (6 * (m * (w + 1))))) (6 * (m * (w + 1)))
      (6 * (s * nS w + i) + 2) = (setAt w i).image (fun b => 6 * (b * w + s) + 3) := by
  classical
  have hx : m * w + 0 < X5 w g := by
    unfold X5
    have := Nat.mul_le_mul_right w (show m + 1 ≤ g from hm)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  ext z
  unfold gJoint
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨e, ⟨he, h1⟩, rfl⟩, -⟩
    have hd := decode (R := rel w g) (a := e.1) (b := e.2) ((graph w g).mem_liveAt.mp he).1
    rw [h1] at hd
    have e2 : (6 * (s * nS w + i) + 2) % 6 = 2 := by omega
    have e2' : (6 * (s * nS w + i) + 2) / 6 = s * nS w + i := by omega
    rw [e2, e2'] at hd
    obtain ⟨s', i', b, ⟨⟨⟨hs', hi'⟩, -⟩, hbi⟩, h⟩ := mem_rel2.mp hd.1
    simp only [Prod.mk.injEq] at h
    obtain ⟨hss, hii⟩ := radix_inj hi' hi h.1
    rw [hii] at hbi
    exact ⟨b, hbi, by rw [← hss]; omega⟩
  · rintro ⟨b, hbi, rfl⟩
    have hb := Finset.mem_range.mp (setAt_sub hi hbi)
    refine ⟨⟨(6 * (s * nS w + i) + 2, 6 * (b * w + s) + 3), ⟨mem_live_holder hw hg hpos hm
      (t2 hs hi hb hbi) (Or.inr (by omega)) (Or.inr (by omega)), rfl⟩, rfl⟩, ?_⟩
    unfold ChainGraph.jointU
    refine ⟨(6 * (b * X5 w g + (m * w + 0)) + 4, ChainGraph.startsFrom
      ((graph w g).liveAt pos (pos (6 * (m * (w + 1))))) (6 * (m * (w + 1)))
      (6 * (b * X5 w g + (m * w + 0)) + 4)), Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨(6 * (b * w + s) + 3, 6 * (b * X5 w g + (m * w + 0)) + 4),
        Finset.mem_filter.mpr ⟨mem_live_holder hw hg hpos hm (t3 hb hs hx) (Or.inr (by omega))
          (Or.inr (by omega)), rfl⟩, rfl⟩, ⟨6 * (m * w + 0) + 5,
        ChainGraph.mem_startsFrom.mpr ⟨mem_live_holder hw hg hpos hm (t4 hb hx)
          (Or.inr (by omega)) (Or.inr (by omega)), mem_live_holder hw hg hpos hm
          (t5 hm (by omega)) (Or.inr (by omega)) (Or.inl rfl)⟩⟩⟩, rfl⟩⟩

/-- So the joint value's G nodes at a holder, each priced `1` plus `2` per entry over the
`w (2^w - w - 1)` two-step values, cost `w (2^w - w - 1) + 2 w (w 2^(w-1) - w)`: about
`w^2 2^w` per value. -/
theorem gJoint_cost (hw : 2 ≤ w) (hg : 2 ≤ g) {pos : ℕ → ℕ}
    (hpos : ∀ u v, pos u < pos v → (graph w g).deg v ≤ (graph w g).deg u) {m : ℕ} (hm : m < g) :
    ∑ s ∈ range w, ∑ i ∈ range (nS w), (1 + 2 * (gJoint ((graph w g).liveAt pos
      (pos (6 * (m * (w + 1))))) (6 * (m * (w + 1))) (6 * (s * nS w + i) + 2)).card) =
      w * nS w + 2 * (w * ∑ i ∈ range (nS w), (setAt w i).card) := by
  have hc : ∀ s ∈ range w, ∀ i ∈ range (nS w), (gJoint ((graph w g).liveAt pos
      (pos (6 * (m * (w + 1))))) (6 * (m * (w + 1))) (6 * (s * nS w + i) + 2)).card =
      (setAt w i).card := by
    intro s hs i hi
    rw [gJoint_holder hw hg hpos hm (Finset.mem_range.mp hs) (Finset.mem_range.mp hi),
      Finset.card_image_of_injective _ (fun b b' h => by
        have := radix_inj (Finset.mem_range.mp hs) (Finset.mem_range.mp hs)
          (by omega : b * w + s = b' * w + s)
        exact this.1)]
  rw [Finset.sum_congr rfl (fun s hs => Finset.sum_congr rfl (fun i hi => by rw [hc s hs i hi]))]
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, smul_eq_mul, ← Finset.mul_sum]
  ring

/-- The split trie's internal nodes over the sets of two or more of the chains below `w`, shared by
content, in the dyadic range of `2^d` chains from `lo`, as `subset_trie_nodes` counts them. -/
def trie (w : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | lo, d + 1 => (2 ^ (min (lo + 2 ^ d) w - lo) - 1) *
      (2 ^ (min (lo + 2 ^ (d + 1)) w - (lo + 2 ^ d)) - 1) + trie w lo d + trie w (lo + 2 ^ d) d

/-- One internal node per set of two or more chains of the range. -/
theorem trie_eq (w lo d : ℕ) :
    trie w lo d = 2 ^ (min (lo + 2 ^ d) w - lo) - (min (lo + 2 ^ d) w - lo) - 1 := by
  induction d generalizing lo with
  | zero =>
    simp only [trie, pow_zero]
    rcases (by omega : min (lo + 1) w - lo = 0 ∨ min (lo + 1) w - lo = 1) with h | h <;>
      rw [h] <;> norm_num
  | succ d ih =>
    rw [trie, ih lo, ih (lo + 2 ^ d)]
    have e : lo + 2 ^ d + 2 ^ d = lo + 2 ^ (d + 1) := by rw [pow_succ]; ring
    have e1 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
    rw [e]
    have hab : min (lo + 2 ^ (d + 1)) w - lo =
        (min (lo + 2 ^ d) w - lo) + (min (lo + 2 ^ (d + 1)) w - (lo + 2 ^ d)) := by omega
    rw [hab]
    generalize min (lo + 2 ^ d) w - lo = a
    generalize min (lo + 2 ^ (d + 1)) w - (lo + 2 ^ d) = b
    rw [pow_add]
    have hA : a < 2 ^ a := Nat.lt_two_pow_self
    have hB : b < 2 ^ b := Nat.lt_two_pow_self
    obtain ⟨A, hA'⟩ : ∃ A, 2 ^ a = A + 1 := ⟨2 ^ a - 1, by omega⟩
    obtain ⟨B, hB'⟩ : ∃ B, 2 ^ b = B + 1 := ⟨2 ^ b - 1, by omega⟩
    rw [hA', hB']
    have e2 : (A + 1) * (B + 1) = A * B + A + B + 1 := by ring
    rw [e2]
    simp only [Nat.add_sub_cancel]
    omega

omit [NeZero w] in
/-- So from the root of 64 chains there are `2^w - w - 1` internal nodes for `w ≤ 64`: one per set
of two or more chains. -/
theorem trie_nodes (hw : w ≤ 64) : trie w 0 6 = 2 ^ w - w - 1 := by
  rw [trie_eq]
  have h : min (0 + 2 ^ 6) w - 0 = w := by
    norm_num
    omega
  rw [h]

/-- Over the `w^4` pairs of segment and rest start, the B nodes at `1 + 2 |S|` per set and the split
trie at `3` per chain and `5` per internal node, at `w = 3`, `5`, `8`, `10`, `14`, `20` and `28`. -/
theorem cost_values : [3, 5, 8, 10, 14, 20, 28].map (fun w : ℕ =>
    (w ^ 4 * ∑ k ∈ Finset.Icc 2 w, Nat.choose w k * (1 + 2 * k),
      w ^ 4 * (3 * w + 5 * trie w 0 6))) =
    [(1782, 2349), (110000, 90625), (9334784, 5156864), (112330000, 50950000),
      (9439464272, 3145770992), (3523205600000, 838853600000),
      (4784868393405184, 824977280721664)] := by
  decide +kernel

/-- So the B nodes cost 0.29, 0.53, 1.50, 2.96, 7.67, 13.0 and 18.4 `W^2 N` and the split trie
0.38, 0.44, 0.83, 1.34, 2.56, 3.11 and 3.18, with `W = w` and `N` from `default_N`. -/
theorem cost_ratios :
    (0.285 : ℚ) ≤ 1782 / (3 ^ 2 * 693) ∧ (1782 : ℚ) / (3 ^ 2 * 693) < 0.295 ∧
    (0.525 : ℚ) ≤ 110000 / (5 ^ 2 * 8295) ∧ (110000 : ℚ) / (5 ^ 2 * 8295) < 0.535 ∧
    (1.495 : ℚ) ≤ 9334784 / (8 ^ 2 * 97338) ∧ (9334784 : ℚ) / (8 ^ 2 * 97338) < 1.505 ∧
    (2.955 : ℚ) ≤ 112330000 / (10 ^ 2 * 379147) ∧ (112330000 : ℚ) / (10 ^ 2 * 379147) < 2.965 ∧
    (7.665 : ℚ) ≤ 9439464272 / (14 ^ 2 * 6275799) ∧
      (9439464272 : ℚ) / (14 ^ 2 * 6275799) < 7.675 ∧
    (12.95 : ℚ) ≤ 3523205600000 / (20 ^ 2 * 675014868) ∧
      (3523205600000 : ℚ) / (20 ^ 2 * 675014868) < 13.05 ∧
    (18.35 : ℚ) ≤ 4784868393405184 / (28 ^ 2 * 330869535544) ∧
      (4784868393405184 : ℚ) / (28 ^ 2 * 330869535544) < 18.45 ∧
    (0.375 : ℚ) ≤ 2349 / (3 ^ 2 * 693) ∧ (2349 : ℚ) / (3 ^ 2 * 693) < 0.385 ∧
    (0.435 : ℚ) ≤ 90625 / (5 ^ 2 * 8295) ∧ (90625 : ℚ) / (5 ^ 2 * 8295) < 0.445 ∧
    (0.825 : ℚ) ≤ 5156864 / (8 ^ 2 * 97338) ∧ (5156864 : ℚ) / (8 ^ 2 * 97338) < 0.835 ∧
    (1.335 : ℚ) ≤ 50950000 / (10 ^ 2 * 379147) ∧ (50950000 : ℚ) / (10 ^ 2 * 379147) < 1.345 ∧
    (2.555 : ℚ) ≤ 3145770992 / (14 ^ 2 * 6275799) ∧
      (3145770992 : ℚ) / (14 ^ 2 * 6275799) < 2.565 ∧
    (3.105 : ℚ) ≤ 838853600000 / (20 ^ 2 * 675014868) ∧
      (838853600000 : ℚ) / (20 ^ 2 * 675014868) < 3.115 ∧
    (3.175 : ℚ) ≤ 824977280721664 / (28 ^ 2 * 330869535544) ∧
      (824977280721664 : ℚ) / (28 ^ 2 * 330869535544) < 3.185 := by
  norm_num

/-- And those counts are the formula's: 51100000 at `w = 10`, 509359104 at `w = 12`, 4405316384
at `w = 14` and 1677718400000 at `w = 20`. -/
theorem default_values' : [10, 12, 14, 20].map (fun w : ℕ => w ^ 4 * (w * 2 ^ (w - 1) - w)) =
    [51100000, 509359104, 4405316384, 1677718400000] := by
  decide +kernel

/-- The default counts for `w = 3` to `8`: 729, 7168, 46875, 241056, 1058841 and 4161536. -/
theorem default_values : [3, 4, 5, 6, 7, 8].map (fun w : ℕ => w ^ 4 * (w * 2 ^ (w - 1) - w)) =
    [729, 7168, 46875, 241056, 1058841, 4161536] := by
  decide

end ClusterFamily

end BaseMonoidLattice
