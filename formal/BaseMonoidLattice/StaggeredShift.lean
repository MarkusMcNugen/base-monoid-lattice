/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.ShiftLattice
public import BaseMonoidLattice.JointClosers

/-!
# The joint value on R16's staggered shift lattice

`docs/MULTI_BASE_LATTICE.md`, O2: no key per (value, meeting value) bounds the rest class by
itself, even with no subsets. The staggered shift lattice of
`tools/multi_base/multi_base_hexagon_probe.py` (`shift_lattice(w, n, stagger=True)`), in the
indexing of `ShiftLattice.lean`: relations `0` to `3` are the shift lattice's; a value `q` of the
fourth domain joins the rest starts `q / w + e (w + 1)`, chain `e`; and holder `i` holds, in chain
`a`, the rest start `i / w + w^2 + a`, one more once `w ≤ i % w + a` (`start`), so the holders of
one run each miss a different start of the run's `w + 1`.

The degrees are the shift lattice's, so in any order non-increasing in degree the holders come
first (`before_holder`), and at holder `i`'s turn the joint value's `U(z)` holds, for each value of
the fourth domain after `z`, the starts of the holder's window `[i / w + w^2, i / w + w^2 + w]` it
reaches (`mem_startsFrom_holder`, `mem_after_holder`). A run of the fourth domain meets the window
once (`tw`, `tw_spec`), and a base's `w` runs meet it at `w` different values (`tw_inj`), so at an
interior meeting value the holder's content holds at least `w - 1` entries (`card_jointU_ge`). Two
holders with the same content there have runs at most two apart (`run_le`) and are equal within a
run (`same_run`), so at most five indices share a content (`card_fiber_le`): the distinct U
contents hold at least `(w - 1)` entries per five interior triples (`joint_ge`), more than
`C (w + 1)^2 N` once `w ≥ 80 C + 8` and `n ≥ w^3` (`joint_not_quadratic`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace StaggeredShift

open SixDomains

open ShiftLattice (nb nh nz nq top pad)

/-- Holder `i`'s rest start in chain `a`: `i / w + w^2 + a`, one more once `w ≤ i % w + a`. -/
def start (w i a : ℕ) : ℕ := i / w + w * w + a + if w ≤ i % w + a then 1 else 0

/-- Relation `i` of the staggered shift lattice. -/
def rel (w n s : ℕ) : ℕ → Finset (ℕ × ℕ)
  | 4 => (range (nq w n) ×ˢ range w).image (fun x => (x.1, x.1 / w + x.2 * (w + 1)))
  | 5 => (range n ×ˢ range w).image (fun x => (start w x.1 x.2, x.1))
  | i => ShiftLattice.rel w n s i

lemma rel_eq {w n s i : ℕ} (hi : i < 4) : rel w n s i = ShiftLattice.rel w n s i := by
  interval_cases i <;> rfl

lemma mem_rel0 {w n s : ℕ} {t : ℕ × ℕ} : t ∈ rel w n s 0 ↔
    (∃ i b e, ((i < n ∧ b < w) ∧ e < 2) ∧ (i, 2 * (i + b) + e) = t) ∨
    (∃ i p, (i < n ∧ p < pad w s) ∧ (i, 2 * nb w n + i * pad w s + p) = t) := by
  rw [rel_eq (by norm_num)]
  exact ShiftLattice.mem_rel0

lemma mem_rel1 {w n s : ℕ} {t : ℕ × ℕ} : t ∈ rel w n s 1 ↔
    ∃ k e c, ((k < nb w n ∧ e < 2) ∧ c < w) ∧ (2 * k + e, k + c * w) = t := by
  rw [rel_eq (by norm_num)]
  exact ShiftLattice.mem_rel1

lemma mem_rel2 {w n s : ℕ} {t : ℕ × ℕ} : t ∈ rel w n s 2 ↔
    ∃ m c u, ((m < nh w n ∧ c < w) ∧ u < s) ∧ (m, (m + c * (w * w)) * s + u) = t := by
  rw [rel_eq (by norm_num)]
  exact ShiftLattice.mem_rel2

lemma mem_rel3 {w n s : ℕ} {t : ℕ × ℕ} : t ∈ rel w n s 3 ↔
    ∃ β u c, ((β < nz w n ∧ u < s) ∧ c < w) ∧ (β * s + u, β + c * w) = t := by
  rw [rel_eq (by norm_num)]
  exact ShiftLattice.mem_rel3

lemma mem_rel4 {w n s : ℕ} {t : ℕ × ℕ} : t ∈ rel w n s 4 ↔
    ∃ q e, (q < nq w n ∧ e < w) ∧ (q, q / w + e * (w + 1)) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel5 {w n s : ℕ} {t : ℕ × ℕ} : t ∈ rel w n s 5 ↔
    ∃ i a, (i < n ∧ a < w) ∧ (start w i a, i) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

/-- The chains: the shift lattice's for relations `0` to `3`, the rest-start chain `e` for a value
of the fourth domain, and the holder's in-chain `a`, read back from the start. -/
def ch (w n s : ℕ) : ℕ → ℕ × ℕ → Fin (w + 1)
  | 4, t => ClosedWalker.fin (w + 1) ((t.2 - t.1 / w) / (w + 1))
  | 5, t => ClosedWalker.fin (w + 1)
      (if t.1 - t.2 / w - w * w < w - t.2 % w then t.1 - t.2 / w - w * w
        else t.1 - t.2 / w - w * w - 1)
  | i, t => ShiftLattice.ch w n s i t

lemma ch_eq {w n s i : ℕ} (hi : i < 4) (t : ℕ × ℕ) : ch w n s i t = ShiftLattice.ch w n s i t := by
  interval_cases i <;> rfl

lemma ch4 {w n s q e : ℕ} :
    ch w n s 4 (q, q / w + e * (w + 1)) = ClosedWalker.fin (w + 1) e := by
  simp only [ch]
  congr 1
  rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (by omega : 0 < w + 1)]

lemma ch5 {w n s i a : ℕ} (ha : a < w) :
    ch w n s 5 (start w i a, i) = ClosedWalker.fin (w + 1) a := by
  simp only [ch, start]
  congr 1
  have hs : i % w < w := Nat.mod_lt _ (by omega)
  split_ifs <;> omega

/-- A holder's rest start in one chain grows with the holder. -/
lemma start_mono {w i i' a : ℕ} (h : i ≤ i') : start w i a ≤ start w i' a := by
  unfold start
  rcases Nat.lt_or_ge (i / w) (i' / w) with h1 | h1
  · split_ifs <;> omega
  · have h2 : i / w = i' / w := le_antisymm (Nat.div_le_div_right h) h1
    have h3 : i % w ≤ i' % w := by
      have e1 := Nat.div_add_mod i w
      have e2 := Nat.div_add_mod i' w
      rw [h2] at e1
      omega
    split_ifs <;> omega

lemma ch_chain (w n s : ℕ) :
    ∀ i < 6, ∀ t ∈ rel w n s i, ∀ t' ∈ rel w n s i, ch w n s i t = ch w n s i t' →
      Comparable t t' := by
  intro i hi t ht t' ht' h
  by_cases h4 : i < 4
  · rw [rel_eq h4] at ht ht'
    rw [ch_eq h4, ch_eq h4] at h
    exact ShiftLattice.ch_chain w n s i hi t ht t' ht' h
  · unfold Comparable
    have h45 : i = 4 ∨ i = 5 := by omega
    rcases h45 with rfl | rfl
    · obtain ⟨q, e, ⟨-, he⟩, rfl⟩ := mem_rel4.mp ht
      obtain ⟨q', e', ⟨-, he'⟩, rfl⟩ := mem_rel4.mp ht'
      rw [ch4, ch4] at h
      have hee := ClosedWalker.fin_inj (by omega) (by omega) h
      subst hee
      dsimp only
      rcases le_total q q' with h1 | h1
      · have h2 : q / w ≤ q' / w := Nat.div_le_div_right h1
        exact Or.inl ⟨h1, by omega⟩
      · have h2 : q' / w ≤ q / w := Nat.div_le_div_right h1
        exact Or.inr ⟨h1, by omega⟩
    · obtain ⟨j, a, ⟨-, ha⟩, rfl⟩ := mem_rel5.mp ht
      obtain ⟨j', a', ⟨-, ha'⟩, rfl⟩ := mem_rel5.mp ht'
      rw [ch5 ha, ch5 ha'] at h
      have haa := ClosedWalker.fin_inj (by omega) (by omega) h
      subst haa
      dsimp only
      rcases le_total j j' with h1 | h1
      · exact Or.inl ⟨start_mono h1, h1⟩
      · exact Or.inr ⟨start_mono h1, h1⟩

/-- The staggered shift lattice as a chain graph with `w + 1` chains. -/
abbrev graph (w n s : ℕ) : ChainGraph ℕ ℕ (w + 1) :=
  SixDomains.graph (ch w n s) (ch_chain w n s)

variable {w n s : ℕ}

lemma t0 {i b e : ℕ} (hi : i < n) (hb : b < w) (he : e < 2) :
    (6 * i, 6 * (2 * (i + b) + e) + 1) ∈ (graph w n s).E := by
  change _ ∈ E (rel w n s)
  simpa using mem_E_of (R := rel w n s) (i := 0) (a := i) (b := 2 * (i + b) + e) (by norm_num)
    (mem_rel0.mpr (Or.inl ⟨i, b, e, ⟨⟨hi, hb⟩, he⟩, rfl⟩))

lemma t0p {i p : ℕ} (hi : i < n) (hp : p < pad w s) :
    (6 * i, 6 * (2 * nb w n + i * pad w s + p) + 1) ∈ (graph w n s).E := by
  change _ ∈ E (rel w n s)
  simpa using mem_E_of (R := rel w n s) (i := 0) (a := i) (b := 2 * nb w n + i * pad w s + p)
    (by norm_num) (mem_rel0.mpr (Or.inr ⟨i, p, ⟨hi, hp⟩, rfl⟩))

lemma t1 {k e c : ℕ} (hk : k < nb w n) (he : e < 2) (hc : c < w) :
    (6 * (2 * k + e) + 1, 6 * (k + c * w) + 2) ∈ (graph w n s).E := by
  change _ ∈ E (rel w n s)
  simpa using mem_E_of (R := rel w n s) (i := 1) (a := 2 * k + e) (b := k + c * w) (by norm_num)
    (mem_rel1.mpr ⟨k, e, c, ⟨⟨hk, he⟩, hc⟩, rfl⟩)

lemma t2 {m c u : ℕ} (hm : m < nh w n) (hc : c < w) (hu : u < s) :
    (6 * m + 2, 6 * ((m + c * (w * w)) * s + u) + 3) ∈ (graph w n s).E := by
  change _ ∈ E (rel w n s)
  simpa using mem_E_of (R := rel w n s) (i := 2) (a := m) (b := (m + c * (w * w)) * s + u)
    (by norm_num) (mem_rel2.mpr ⟨m, c, u, ⟨⟨hm, hc⟩, hu⟩, rfl⟩)

lemma t3 {β u c : ℕ} (hβ : β < nz w n) (hu : u < s) (hc : c < w) :
    (6 * (β * s + u) + 3, 6 * (β + c * w) + 4) ∈ (graph w n s).E := by
  change _ ∈ E (rel w n s)
  simpa using mem_E_of (R := rel w n s) (i := 3) (a := β * s + u) (b := β + c * w)
    (by norm_num) (mem_rel3.mpr ⟨β, u, c, ⟨⟨hβ, hu⟩, hc⟩, rfl⟩)

lemma t4 {q e : ℕ} (hq : q < nq w n) (he : e < w) :
    (6 * q + 4, 6 * (q / w + e * (w + 1)) + 5) ∈ (graph w n s).E := by
  change _ ∈ E (rel w n s)
  simpa using mem_E_of (R := rel w n s) (i := 4) (a := q) (b := q / w + e * (w + 1))
    (by norm_num) (mem_rel4.mpr ⟨q, e, ⟨hq, he⟩, rfl⟩)

lemma t5 {i a : ℕ} (hi : i < n) (ha : a < w) :
    (6 * start w i a + 5, 6 * i) ∈ (graph w n s).E := by
  change _ ∈ E (rel w n s)
  simpa using mem_E_of (R := rel w n s) (i := 5) (a := start w i a) (b := i)
    (by norm_num) (mem_rel5.mpr ⟨i, a, ⟨hi, ha⟩, rfl⟩)

section Degrees

lemma out4 (q : ℕ) : ((rel w n s 4).filter (fun t => t.1 = q)).card ≤ w := by
  have hsub : (rel w n s 4).filter (fun t => t.1 = q) ⊆
      (range w).image (fun e => (q, q / w + e * (w + 1))) := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨q', e, ⟨-, he⟩, rfl⟩ := mem_rel4.mp ht
    dsimp only at h1
    subst h1
    exact Finset.mem_image.mpr ⟨e, Finset.mem_range.mpr he, rfl⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range w).card := Finset.card_image_le
    _ = w := Finset.card_range w

lemma out5 (k : ℕ) : ((rel w n s 5).filter (fun t => t.1 = k)).card ≤ w * w := by
  have hsub : (rel w n s 5).filter (fun t => t.1 = k) ⊆
      (range w ×ˢ range w).image (fun x => (k,
        (k - w * w - x.1 - (if w ≤ x.2 + x.1 then 1 else 0)) * w + x.2)) := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨j, a, ⟨-, ha⟩, rfl⟩ := mem_rel5.mp ht
    dsimp only at h1
    subst h1
    have hw : 0 < w := by omega
    refine Finset.mem_image.mpr ⟨(a, j % w), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr ha, Finset.mem_range.mpr (Nat.mod_lt _ hw)⟩, ?_⟩
    dsimp only
    have h2 : start w j a - w * w - a - (if w ≤ j % w + a then 1 else 0) = j / w := by
      unfold start
      generalize j / w = x
      split_ifs <;> omega
    rw [h2, Nat.div_add_mod']
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range w ×ˢ range w).card := Finset.card_image_le
    _ = w * w := by rw [Finset.card_product, Finset.card_range]

lemma in5 (k : ℕ) : ((rel w n s 4).filter (fun t => t.2 = k)).card ≤ w * w := by
  have hsub : (rel w n s 4).filter (fun t => t.2 = k) ⊆
      (range w ×ˢ range w).image (fun x => ((k - x.1 * (w + 1)) * w + x.2, k)) := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨q, e, ⟨-, he⟩, rfl⟩ := mem_rel4.mp ht
    dsimp only at h1
    subst h1
    have hw : 0 < w := by omega
    refine Finset.mem_image.mpr ⟨(e, q % w), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr he, Finset.mem_range.mpr (Nat.mod_lt _ hw)⟩, ?_⟩
    dsimp only
    rw [Nat.add_sub_cancel, Nat.div_add_mod']
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range w ×ˢ range w).card := Finset.card_image_le
    _ = w * w := by rw [Finset.card_product, Finset.card_range]

/-- Every value outside the holders' domain has degree at most `top`. -/
lemma deg_le (hw : 0 < w) {v : ℕ} (hv : v % 6 ≠ 0) : (graph w n s).deg v ≤ top w s := by
  unfold ChainGraph.deg
  rw [outdeg_eq, indeg_eq]
  have h6 : v % 6 = 1 ∨ v % 6 = 2 ∨ v % 6 = 3 ∨ v % 6 = 4 ∨ v % 6 = 5 := by omega
  have hww : w ≤ w * w := Nat.le_mul_self w
  unfold top
  rcases h6 with h | h | h | h | h <;> rw [h] <;> simp only [Nat.reduceAdd, Nat.reduceMod]
  · have h1 := ShiftLattice.out1 (w := w) (n := n) (s := s) (v / 6)
    have h2 := ShiftLattice.in1 (w := w) (n := n) (s := s) (v / 6)
    rw [rel_eq (by norm_num)]
    rw [rel_eq (by norm_num)]
    omega
  · have h1 := ShiftLattice.out2 (w := w) (n := n) (s := s) (v / 6)
    have h2 := ShiftLattice.in2 (w := w) (n := n) (s := s) (v / 6)
    rw [rel_eq (by norm_num)]
    rw [rel_eq (by norm_num)]
    omega
  · have h1 := ShiftLattice.out3 (w := w) (n := n) (s := s) (v / 6)
    have h2 := ShiftLattice.in3 (w := w) (n := n) (s := s) (v / 6)
    rw [rel_eq (by norm_num)]
    rw [rel_eq (by norm_num)]
    omega
  · have h1 := out4 (w := w) (n := n) (s := s) (v / 6)
    have h2 := ShiftLattice.in4 (w := w) (n := n) (s := s) (v / 6)
    rw [rel_eq (i := 3) (by norm_num)]
    omega
  · have h1 := out5 (w := w) (n := n) (s := s) (v / 6)
    have h2 := in5 (w := w) (n := n) (s := s) (v / 6)
    omega

/-- A holder's padding alone lifts its degree past `top`. -/
lemma deg_holder {i : ℕ} (hi : i < n) : top w s < (graph w n s).deg (6 * i) := by
  have hsub : (range (pad w s)).image (fun p => (i, 2 * nb w n + i * pad w s + p)) ⊆
      (rel w n s 0).filter (fun t => t.1 = i) := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_filter.mpr
      ⟨mem_rel0.mpr (Or.inr ⟨i, p, ⟨hi, Finset.mem_range.mp hp⟩, rfl⟩), rfl⟩
  have hinj : Function.Injective (fun p => (i, 2 * nb w n + i * pad w s + p)) := by
    intro p p' h
    simp only [Prod.mk.injEq] at h
    omega
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at h1
  unfold ChainGraph.deg
  rw [outdeg_eq]
  have h6 : 6 * i % 6 = 0 := by omega
  have h7 : 6 * i / 6 = i := by omega
  rw [h6, h7]
  unfold pad at h1
  omega

/-- A value of the holders' domain past the holders has no tuple. -/
lemma deg_idle {u : ℕ} (hu : u % 6 = 0) (hn : n ≤ u / 6) : (graph w n s).deg u ≤ top w s := by
  unfold ChainGraph.deg
  rw [outdeg_eq, indeg_eq, hu]
  simp only [Nat.zero_add, Nat.reduceMod]
  have h1 : (rel w n s 0).filter (fun t => t.1 = u / 6) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro t ht h
    rcases mem_rel0.mp ht with ⟨i, b, e, ⟨⟨hi, -⟩, -⟩, rfl⟩ | ⟨i, p, ⟨hi, -⟩, rfl⟩ <;>
      (dsimp only at h; omega)
  have h2 : (rel w n s 5).filter (fun t => t.2 = u / 6) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro t ht h
    obtain ⟨i, a, ⟨hi, -⟩, rfl⟩ := mem_rel5.mp ht
    dsimp only at h
    omega
  rw [h1, h2]
  simp

end Degrees

lemma k0 {i b e : ℕ} (hi : i < n) (hb : b < w) (he : e < 2) :
    (graph w n s).chainOf (6 * i, 6 * (2 * (i + b) + e) + 1) = ClosedWalker.fin (w + 1) b := by
  rw [chainOf_eq]
  have h1 : 6 * i % 6 = 0 := by omega
  have h2 : 6 * i / 6 = i := by omega
  have h3 : (6 * (2 * (i + b) + e) + 1) / 6 = 2 * (i + b) + e := by omega
  simp only [h1, h2, h3]
  rw [ch_eq (i := 0) (by norm_num)]
  exact ShiftLattice.ch0 hi hb he

/-- A holder's first steps are fat at the holder: two in each chain. -/
lemma fatOut0 {i b e : ℕ} (hi : i < n) (hb : b < w) (he : e < 2) :
    (graph w n s).FatOut (6 * i, 6 * (2 * (i + b) + e) + 1) := by
  refine ⟨(6 * i, 6 * (2 * (i + b) + (1 - e)) + 1), t0 hi hb (by omega), rfl, ?_, ?_⟩
  · dsimp only
    omega
  · rw [k0 hi hb (by omega), k0 hi hb he]

section Holder

variable {pos : ℕ → ℕ}
  (hpos : ∀ u v, pos u < pos v → (graph w n s).deg v ≤ (graph w n s).deg u)

include hpos in
/-- In an order non-increasing in degree, only holders come before a holder. -/
lemma before_holder (hw : 0 < w) {i u : ℕ} (hi : i < n) (hu : pos u < pos (6 * i)) :
    u % 6 = 0 ∧ u / 6 < n := by
  by_contra hne
  have h3 := hpos u _ hu
  have h5 := deg_holder (w := w) (n := n) (s := s) hi
  have h4 : (graph w n s).deg u ≤ top w s := by
    by_cases h6 : u % 6 = 0
    · exact deg_idle h6 (by omega)
    · exact deg_le hw h6
  omega

include hpos in
/-- At a holder's turn every tuple with no other value of the holders' domain is live. -/
lemma mem_live_holder (hw : 0 < w) {i : ℕ} (hi : i < n) {e : ℕ × ℕ}
    (he : e ∈ (graph w n s).E) (h1 : e.1 = 6 * i ∨ e.1 % 6 ≠ 0)
    (h2 : e.2 = 6 * i ∨ e.2 % 6 ≠ 0) : e ∈ (graph w n s).liveAt pos (pos (6 * i)) := by
  rw [ChainGraph.mem_liveAt]
  have hdom : ∀ u, pos u < pos (6 * i) → u % 6 = 0 := fun u hu =>
    (before_holder hpos hw hi hu).1
  refine ⟨he, fun hp => ?_, fun hp => ?_⟩
  · rcases h1 with h | h
    · rw [h] at hp
      exact lt_irrefl _ hp.1
    · exact h (hdom _ hp.1)
  · rcases h2 with h | h
    · rw [h] at hp
      exact lt_irrefl _ hp.1
    · exact h (hdom _ hp.1)

include hpos in
/-- At its turn holder `i` meets every meeting value of the bases `i` to `i + w^3 - 1`. -/
lemma mem_fwdMeet_holder (hw : 0 < w) {i d u : ℕ} (hi : i < n) (hd : d < w * w * w)
    (hu : u < s) :
    6 * ((i + d) * s + u) + 3 ∈
      (graph w n s).fwdMeet ((graph w n s).liveAt pos (pos (6 * i))) (6 * i) := by
  obtain ⟨c', c, b, hb, hc, hc', hdec⟩ : ∃ c' c b, b < w ∧ c < w ∧ c' < w ∧
      d = b + c * w + c' * (w * w) := by
    refine ⟨d / (w * w), d / w % w, d % w, Nat.mod_lt _ hw, Nat.mod_lt _ hw,
      Nat.div_lt_of_lt_mul hd, ?_⟩
    have h1 := Nat.div_add_mod d w
    have h2 := Nat.div_add_mod (d / w) w
    rw [Nat.div_div_eq_div_mul] at h2
    have h3 : w * (w * (d / (w * w)) + d / w % w) = w * (d / w) := by rw [h2]
    linarith
  have hcw : c * w < w * w := Nat.mul_lt_mul_of_pos_right hc hw
  have e0 := t0 (s := s) hi hb (by norm_num : 0 < 2)
  have e1 := t1 (n := n) (s := s) (k := i + b) (by unfold nb; omega) (by norm_num : 0 < 2) hc
  have e2 := t2 (n := n) (s := s) (m := i + b + c * w) (by unfold nh nb; omega) hc' hu
  have hz : i + d = i + b + c * w + c' * (w * w) := by omega
  rw [hz]
  exact (graph w n s).mem_fwdMeet
    (mem_live_holder hpos hw hi e0 (Or.inl rfl) (Or.inr (by omega))) (fatOut0 hi hb (by omega))
    (mem_live_holder hpos hw hi e1 (Or.inr (by omega)) (Or.inr (by omega)))
    (mem_live_holder hpos hw hi e2 (Or.inr (by omega)) (Or.inr (by omega)))

end Holder

section Windows

/-- The start of run `j` in the window `[r + w^2, r + w^2 + w]`: `j` plus the multiple of `w + 1`
that lands there. -/
def tw (w r j : ℕ) : ℕ := j + (r + w * w + w - j) / (w + 1) * (w + 1)

/-- For a run from `r + 3` to `r + w^2` the window holds its start, `j` plus fewer than `w`
multiples of `w + 1`. -/
lemma tw_spec {w r j : ℕ} (h1 : r + 3 ≤ j) (h2 : j ≤ r + w * w) :
    (r + w * w + w - j) / (w + 1) < w ∧ r + w * w ≤ tw w r j ∧ tw w r j ≤ r + w * w + w := by
  unfold tw
  generalize hD : r + w * w + w - j = D
  have hDj : D + j = r + w * w + w := by omega
  have h3 := Nat.div_add_mod D (w + 1)
  have h4 := Nat.mod_lt D (by omega : 0 < w + 1)
  have hc : D / (w + 1) * (w + 1) = (w + 1) * (D / (w + 1)) := Nat.mul_comm _ _
  have hww : (w + 1) * w = w * w + w := by ring
  refine ⟨Nat.div_lt_of_lt_mul (by omega), by omega, by omega⟩

/-- Distinct runs of one block of `w` give distinct starts in the window. -/
lemma tw_inj {w r J c c' : ℕ} (hc : c < w) (hc' : c' < w) (h : tw w r (J + c) = tw w r (J + c')) :
    c = c' := by
  unfold tw at h
  have h2 := radix_inj (B := w + 1)
    (a := (r + w * w + w - (J + c)) / (w + 1)) (a' := (r + w * w + w - (J + c')) / (w + 1))
    (b := c) (b' := c') (by omega) (by omega) (by omega)
  exact h2.2

lemma start_ge {w i a : ℕ} : i / w + w * w ≤ start w i a := by
  unfold start
  split_ifs <;> omega

lemma start_le {w i a : ℕ} (ha : a < w) : start w i a ≤ i / w + w * w + w := by
  unfold start
  split_ifs <;> omega

/-- A holder misses the start `i / w + w^2 + w - i % w` of its window. -/
lemma start_ne {w i a : ℕ} (hw : 0 < w) :
    start w i a ≠ i / w + w * w + w - i % w := by
  have hs : i % w < w := Nat.mod_lt _ hw
  unfold start
  generalize i / w = R at *
  generalize i % w = S at *
  generalize w * w = W2
  split_ifs <;> omega

/-- Every other value of the window is one of the holder's starts. -/
lemma exists_start {w i v : ℕ} (hw : 0 < w) (h1 : i / w + w * w ≤ v)
    (h2 : v ≤ i / w + w * w + w) (h3 : v ≠ i / w + w * w + w - i % w) :
    ∃ a < w, start w i a = v := by
  have hs : i % w < w := Nat.mod_lt _ hw
  by_cases hd : v - (i / w + w * w) < w - i % w
  · refine ⟨v - (i / w + w * w), by omega, ?_⟩
    unfold start
    split_ifs <;> omega
  · refine ⟨v - (i / w + w * w) - 1, by omega, ?_⟩
    unfold start
    split_ifs <;> omega

/-- A holder's miss lies in its window. -/
lemma miss_mem {R W2 w A : ℕ} (hA : A < w) :
    R + W2 + w - A ∈ Finset.Icc (R + W2) (R + W2 + w) :=
  Finset.mem_Icc.mpr ⟨by omega, by omega⟩

/-- Holders of one run with the same miss have the same position in the run. -/
lemma miss_inj {R W2 w A B : ℕ} (hA : A < w) (hB : B < w)
    (h : R + W2 + w - A = R + W2 + w - B) : A = B := by
  omega

end Windows

section Joint

variable {pos : ℕ → ℕ}
  (hpos : ∀ u v, pos u < pos v → (graph w n s).deg v ≤ (graph w n s).deg u)

include hpos in
/-- At holder `i`'s turn a value `q` of the fourth domain reaches exactly the holder's starts
among its own. -/
lemma mem_startsFrom_holder (hw : 0 < w) {i q x5 : ℕ} (hi : i < n) (hq : q < nq w n) :
    x5 ∈ ChainGraph.startsFrom ((graph w n s).liveAt pos (pos (6 * i))) (6 * i) (6 * q + 4) ↔
      ∃ e < w, ∃ a < w, q / w + e * (w + 1) = start w i a ∧ x5 = 6 * start w i a + 5 := by
  rw [ChainGraph.mem_startsFrom]
  constructor
  · rintro ⟨h1, h2⟩
    have hE1 := ((graph w n s).mem_liveAt.mp h1).1
    have hE2 := ((graph w n s).mem_liveAt.mp h2).1
    have hd1 := decode (R := rel w n s) hE1
    have hd2 := decode (R := rel w n s) hE2
    have h5 : x5 % 6 = 5 := by have := hd2.2; omega
    have h4 : (6 * q + 4) % 6 = 4 := by omega
    have hq6 : (6 * q + 4) / 6 = q := by omega
    have hi6 : 6 * i / 6 = i := by omega
    rw [h4, hq6] at hd1
    rw [h5, hi6] at hd2
    obtain ⟨q', e, ⟨-, he⟩, hqe⟩ := mem_rel4.mp hd1.1
    obtain ⟨i', a, ⟨-, ha⟩, hia⟩ := mem_rel5.mp hd2.1
    have f1 : q' = q := congrArg Prod.fst hqe
    have f2 : q' / w + e * (w + 1) = x5 / 6 := congrArg Prod.snd hqe
    have f3 : start w i' a = x5 / 6 := congrArg Prod.fst hia
    have f4 : i' = i := congrArg Prod.snd hia
    subst f1 f4
    exact ⟨e, he, a, ha, by omega, by omega⟩
  · rintro ⟨e, he, a, ha, h1, rfl⟩
    have e4 := t4 (s := s) hq he
    rw [h1] at e4
    exact ⟨mem_live_holder hpos hw hi e4 (Or.inr (by omega)) (Or.inr (by omega)),
      mem_live_holder hpos hw hi (t5 hi ha) (Or.inr (by omega)) (Or.inl rfl)⟩

include hpos in
/-- At holder `i`'s turn the values of the fourth domain after a meeting value of base `β` are
`β + c w`, one per chain. -/
lemma mem_after_holder (hw : 0 < w) {i β u x4 : ℕ} (hi : i < n) (hβ : β < nz w n)
    (hu : u < s) :
    x4 ∈ (((graph w n s).liveAt pos (pos (6 * i))).filter
      (fun e => e.1 = 6 * (β * s + u) + 3)).image Prod.snd ↔
      ∃ c < w, x4 = 6 * (β + c * w) + 4 := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨hl, he1⟩ := Finset.mem_filter.mp he
    have hE := ((graph w n s).mem_liveAt.mp hl).1
    have hd := decode (R := rel w n s) hE
    have h3 : e.1 % 6 = 3 := by omega
    have hz6 : e.1 / 6 = β * s + u := by omega
    rw [h3, hz6] at hd
    obtain ⟨β', u', c, ⟨⟨-, hu'⟩, hc⟩, hh⟩ := mem_rel3.mp hd.1
    have f1 : β' * s + u' = β * s + u := congrArg Prod.fst hh
    have f2 : β' + c * w = e.2 / 6 := congrArg Prod.snd hh
    obtain ⟨rfl, -⟩ := radix_inj hu' hu f1
    exact ⟨c, hc, by have := hd.2; omega⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨_, Finset.mem_filter.mpr ⟨mem_live_holder hpos hw hi (t3 hβ hu hc)
      (Or.inr (by omega)) (Or.inr (by omega)), rfl⟩, rfl⟩

/-- An entry of the joint value's `U(z)`: a value after `z` with the starts it reaches, when it
reaches one. -/
lemma mem_jointU {A : Finset (ℕ × ℕ)} {v z x4 : ℕ} {S : Finset ℕ} :
    (x4, S) ∈ ChainGraph.jointU A v z ↔
      x4 ∈ (A.filter (fun e => e.1 = z)).image Prod.snd ∧
        (ChainGraph.startsFrom A v x4).Nonempty ∧ ChainGraph.startsFrom A v x4 = S := by
  unfold ChainGraph.jointU
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, hyS⟩
    obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
    have h1 : y = x4 := congrArg Prod.fst hyS
    have h2 : ChainGraph.startsFrom A v y = S := congrArg Prod.snd hyS
    subst h1
    exact ⟨hy1, hy2, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨x4, Finset.mem_filter.mpr ⟨h1, h2⟩, by rw [h3]⟩

include hpos in
/-- An interior value `β + c w` of the fourth domain reaches its run's start in holder `i`'s window
unless that start is the one the holder misses. -/
lemma mem_startsFrom_tw (hw : 0 < w) {i β c : ℕ} (hi : i < n) (hq : β + c * w < nq w n)
    (h1 : i / w + 3 ≤ β / w + c) (h2 : β / w + c ≤ i / w + w * w)
    (hne : tw w (i / w) (β / w + c) ≠ i / w + w * w + w - i % w) :
    6 * tw w (i / w) (β / w + c) + 5 ∈ ChainGraph.startsFrom
      ((graph w n s).liveAt pos (pos (6 * i))) (6 * i) (6 * (β + c * w) + 4) := by
  obtain ⟨he, hlo, hhi⟩ := tw_spec h1 h2
  obtain ⟨a, ha, hst⟩ := exists_start hw hlo hhi hne
  have hdiv : (β + c * w) / w = β / w + c := by
    rw [Nat.add_mul_div_right _ _ hw]
  refine (mem_startsFrom_holder hpos hw hi hq).mpr ⟨_, he, a, ha, ?_, by rw [hst]⟩
  rw [hdiv, hst]
  rfl

include hpos in
/-- At an interior meeting value, holder `i`'s `U` content holds at least `w - 1` entries: one
for each run of the base whose start in the window is not the holder's miss. -/
lemma card_jointU_ge (hw : 0 < w) {i β u : ℕ} (hi : i < n) (hβ : β < nz w n) (hu : u < s)
    (h1 : i / w + 3 ≤ β / w) (h2 : β / w + w ≤ i / w + w * w + 1) :
    w - 1 ≤ (ChainGraph.jointU ((graph w n s).liveAt pos (pos (6 * i))) (6 * i)
      (6 * (β * s + u) + 3)).card := by
  classical
  set C := (range w).filter (fun c => tw w (i / w) (β / w + c) ≠ i / w + w * w + w - i % w)
    with hC
  have hcw : ∀ c < w, c * w < w * w := fun c hc => Nat.mul_lt_mul_of_pos_right hc hw
  have hmap : ∀ c ∈ C, (6 * (β + c * w) + 4, ChainGraph.startsFrom
      ((graph w n s).liveAt pos (pos (6 * i))) (6 * i) (6 * (β + c * w) + 4)) ∈
      ChainGraph.jointU ((graph w n s).liveAt pos (pos (6 * i))) (6 * i)
        (6 * (β * s + u) + 3) := by
    intro c hc
    obtain ⟨hc, hne⟩ := Finset.mem_filter.mp hc
    have hc' := Finset.mem_range.mp hc
    have hq : β + c * w < nq w n := by
      have := hcw c hc'
      unfold nq
      omega
    refine mem_jointU.mpr ⟨(mem_after_holder hpos hw hi hβ hu).mpr ⟨c, hc', rfl⟩,
      ⟨_, mem_startsFrom_tw hpos hw hi hq (by omega) (by omega) hne⟩, rfl⟩
  have hinj : Set.InjOn (fun c => (6 * (β + c * w) + 4, ChainGraph.startsFrom
      ((graph w n s).liveAt pos (pos (6 * i))) (6 * i) (6 * (β + c * w) + 4))) C := by
    intro c _ c' _ h
    have h3 := congrArg Prod.fst h
    simp only at h3
    have h4 : c * w = c' * w := by omega
    exact Nat.eq_of_mul_eq_mul_right hw h4
  have hle : C.card ≤ (ChainGraph.jointU ((graph w n s).liveAt pos (pos (6 * i))) (6 * i)
      (6 * (β * s + u) + 3)).card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card (fun x hx => by
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
      exact hmap c hc)
  have hmiss : ((range w).filter (fun c => ¬ tw w (i / w) (β / w + c) ≠
      i / w + w * w + w - i % w)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro c hc c' hc'
    obtain ⟨hc1, hc2⟩ := Finset.mem_filter.mp hc
    obtain ⟨hc1', hc2'⟩ := Finset.mem_filter.mp hc'
    exact tw_inj (Finset.mem_range.mp hc1) (Finset.mem_range.mp hc1')
      ((not_not.mp hc2).trans (not_not.mp hc2').symm)
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := range w) (fun c => tw w (i / w) (β / w + c) ≠ i / w + w * w + w - i % w)
  rw [Finset.card_range, ← hC] at hsplit
  omega

/-- The starts of a base's runs in holder `i`'s window: `w` of its `w + 1` values. -/
lemma card_twSet {w r J : ℕ} (h1 : r + 3 ≤ J) (h2 : J + w ≤ r + w * w + 1) :
    ((range w).image (fun c => tw w r (J + c))).card = w ∧
      (range w).image (fun c => tw w r (J + c)) ⊆ Finset.Icc (r + w * w) (r + w * w + w) := by
  refine ⟨?_, ?_⟩
  · rw [Finset.card_image_of_injOn (fun c hc c' hc' h => tw_inj (Finset.mem_range.mp hc)
      (Finset.mem_range.mp hc') h), Finset.card_range]
  · intro v hv
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hv
    have hc' := Finset.mem_range.mp hc
    obtain ⟨-, hlo, hhi⟩ := tw_spec (w := w) (r := r) (j := J + c) (by omega) (by omega)
    exact Finset.mem_Icc.mpr ⟨hlo, hhi⟩

include hpos in
/-- If two holders keep the same `U` content at an interior meeting value, the second's run is
at most two after the first's. -/
lemma run_le (hw : 2 ≤ w) {i i' β u : ℕ} (hi : i < n) (hi' : i' < n) (hβ : β < nz w n)
    (hu : u < s) (h1 : i / w + 3 ≤ β / w) (h2 : β / w + w ≤ i / w + w * w + 1)
    (heq : ChainGraph.jointU ((graph w n s).liveAt pos (pos (6 * i))) (6 * i)
        (6 * (β * s + u) + 3) =
      ChainGraph.jointU ((graph w n s).liveAt pos (pos (6 * i'))) (6 * i')
        (6 * (β * s + u) + 3)) :
    i' / w ≤ i / w + 2 := by
  classical
  have hw0 : 0 < w := by omega
  obtain ⟨hcard, hsub⟩ := card_twSet (r := i / w) (J := β / w) h1 h2
  set T := (range w).image (fun c => tw w (i / w) (β / w + c)) with hT
  set W := Finset.Icc (i / w + w * w) (i / w + w * w + w) with hW
  set m := i / w + w * w + w - i % w with hm
  have hWc : W.card = w + 1 := by
    rw [hW, Nat.card_Icc]
    omega
  have hWT : (W \ T).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, hWc, hcard]
    omega
  have hV : 2 ≤
      (({i / w + w * w, i / w + w * w + 1, i / w + w * w + 2} : Finset ℕ).erase m).card := by
    have h3 : ({i / w + w * w, i / w + w * w + 1, i / w + w * w + 2} : Finset ℕ).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
        Finset.card_singleton]
    have h4 := Finset.pred_card_le_card_erase (s := ({i / w + w * w, i / w + w * w + 1,
      i / w + w * w + 2} : Finset ℕ)) (a := m)
    omega
  obtain ⟨v, hvV, hvT⟩ : ∃ v ∈ ({i / w + w * w, i / w + w * w + 1, i / w + w * w + 2} :
      Finset ℕ).erase m, v ∈ T := by
    by_contra hno
    rw [not_exists] at hno
    have hsub2 : ({i / w + w * w, i / w + w * w + 1, i / w + w * w + 2} : Finset ℕ).erase m ⊆
        W \ T := by
      intro v hv
      refine Finset.mem_sdiff.mpr ⟨?_, fun hvT => hno v ⟨hv, hvT⟩⟩
      have hv' := (Finset.mem_erase.mp hv).2
      rw [hW, Finset.mem_Icc]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
      omega
    have := Finset.card_le_card hsub2
    omega
  obtain ⟨hvm, hv3⟩ := Finset.mem_erase.mp hvV
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hvT
  have hc' := Finset.mem_range.mp hc
  have hq : β + c * w < nq w n := by
    have := Nat.mul_lt_mul_of_pos_right hc' hw0
    unfold nq
    omega
  have hmem := mem_startsFrom_tw hpos hw0 hi hq (by omega) (by omega) hvm
  have hj := mem_jointU.mpr ⟨(mem_after_holder hpos hw0 hi hβ hu).mpr ⟨c, hc', rfl⟩,
    ⟨_, hmem⟩, rfl⟩
  rw [heq] at hj
  obtain ⟨-, -, hS⟩ := mem_jointU.mp hj
  rw [← hS] at hmem
  obtain ⟨e, -, a, -, -, hx⟩ := (mem_startsFrom_holder hpos hw0 hi' hq).mp hmem
  have hst := start_ge (w := w) (i := i') (a := a)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv3
  omega

include hpos in
/-- Two holders of one run keeping the same `U` content at an interior meeting value: the miss of
the first is not a start of the base's runs. -/
lemma miss_notMem (hw : 2 ≤ w) {i i' β u c : ℕ} (hi : i < n) (hi' : i' < n) (hβ : β < nz w n)
    (hu : u < s) (h1 : i / w + 3 ≤ β / w) (h2 : β / w + w ≤ i / w + w * w + 1)
    (hrun : i / w = i' / w) (hs : i % w ≠ i' % w) (hc : c < w)
    (heq : ChainGraph.jointU ((graph w n s).liveAt pos (pos (6 * i))) (6 * i)
        (6 * (β * s + u) + 3) =
      ChainGraph.jointU ((graph w n s).liveAt pos (pos (6 * i'))) (6 * i')
        (6 * (β * s + u) + 3)) :
    tw w (i / w) (β / w + c) ≠ i / w + w * w + w - i % w := by
  intro hmiss
  have hw0 : 0 < w := by omega
  have hsw : i % w < w := Nat.mod_lt _ hw0
  have hsw' : i' % w < w := Nat.mod_lt _ hw0
  have hq : β + c * w < nq w n := by
    have := Nat.mul_lt_mul_of_pos_right hc hw0
    unfold nq
    omega
  have hne' : tw w (i' / w) (β / w + c) ≠ i' / w + w * w + w - i' % w := by
    rw [← hrun, hmiss]
    exact fun h => hs (miss_inj hsw hsw' h)
  have hmem := mem_startsFrom_tw hpos hw0 hi' hq (by omega) (by omega) hne'
  have hj := mem_jointU.mpr ⟨(mem_after_holder hpos hw0 hi' hβ hu).mpr ⟨c, hc, rfl⟩,
    ⟨_, hmem⟩, rfl⟩
  rw [← heq] at hj
  obtain ⟨-, -, hS⟩ := mem_jointU.mp hj
  rw [← hS] at hmem
  obtain ⟨e, -, a, -, -, hx⟩ := (mem_startsFrom_holder hpos hw0 hi hq).mp hmem
  have hst := start_ne (w := w) (i := i) (a := a) hw0
  rw [← hrun] at hx
  apply hst
  rw [← hmiss]
  omega

include hpos in
/-- Two holders of one run keeping the same `U` content at an interior meeting value are the
same holder. -/
lemma same_run (hw : 2 ≤ w) {i i' β u : ℕ} (hi : i < n) (hi' : i' < n) (hβ : β < nz w n)
    (hu : u < s) (h1 : i / w + 3 ≤ β / w) (h2 : β / w + w ≤ i / w + w * w + 1)
    (hrun : i / w = i' / w)
    (heq : ChainGraph.jointU ((graph w n s).liveAt pos (pos (6 * i))) (6 * i)
        (6 * (β * s + u) + 3) =
      ChainGraph.jointU ((graph w n s).liveAt pos (pos (6 * i'))) (6 * i')
        (6 * (β * s + u) + 3)) :
    i = i' := by
  classical
  have hw0 : 0 < w := by omega
  by_contra hii
  have hs : i % w ≠ i' % w := by
    intro h
    apply hii
    rw [← Nat.div_add_mod i w, ← Nat.div_add_mod i' w, hrun, h]
  obtain ⟨hcard, hsub⟩ := card_twSet (r := i / w) (J := β / w) h1 h2
  set T := (range w).image (fun c => tw w (i / w) (β / w + c)) with hT
  set W := Finset.Icc (i / w + w * w) (i / w + w * w + w) with hW
  have hWc : W.card = w + 1 := by
    rw [hW, Nat.card_Icc]
    omega
  have hWT : (W \ T).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, hWc, hcard]
    omega
  have hsw : i % w < w := Nat.mod_lt _ hw0
  have hsw' : i' % w < w := Nat.mod_lt _ hw0
  have hm1 : i / w + w * w + w - i % w ∈ W \ T := by
    refine Finset.mem_sdiff.mpr ⟨miss_mem hsw, fun hT' => ?_⟩
    obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp hT'
    exact miss_notMem hpos hw hi hi' hβ hu h1 h2 hrun hs (Finset.mem_range.mp hc) heq hce
  have hm2 : i / w + w * w + w - i' % w ∈ W \ T := by
    refine Finset.mem_sdiff.mpr ⟨miss_mem hsw', fun hT' => ?_⟩
    obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp hT'
    have h1' : i' / w + 3 ≤ β / w := by omega
    have h2' : β / w + w ≤ i' / w + w * w + 1 := by omega
    have := miss_notMem hpos hw hi' hi hβ hu h1' h2' hrun.symm (Ne.symm hs)
      (Finset.mem_range.mp hc) heq.symm
    rw [← hrun] at this
    exact this hce
  exact hs (miss_inj hsw hsw' (Finset.card_le_one.mp (le_of_eq hWT) _ hm1 _ hm2))

end Joint

/-- The interior triples: holder `i`, the offset `t` of the base's run past `i / w + 3`, the
base's place `d` in its run, and a meeting value `u` of the base. -/
def idx (w n s : ℕ) : Finset ((ℕ × ℕ × ℕ) × ℕ) :=
  (range n ×ˢ (range (w * w - w - 1) ×ˢ range w)) ×ˢ range s

/-- An index's base: run `i / w + 3 + t`, place `d`. -/
def base (w : ℕ) (x : (ℕ × ℕ × ℕ) × ℕ) : ℕ := (x.1.1 / w + 3 + x.1.2.1) * w + x.1.2.2

/-- An index's meeting value with its holder's `U` content there. -/
noncomputable def key (w n s : ℕ) (pos : ℕ → ℕ) (x : (ℕ × ℕ × ℕ) × ℕ) :
    ℕ × Finset (ℕ × Finset ℕ) :=
  (6 * (base w x * s + x.2) + 3, ChainGraph.jointU
    ((graph w n s).liveAt pos (pos (6 * x.1.1))) (6 * x.1.1) (6 * (base w x * s + x.2) + 3))

lemma card_idx : (idx w n s).card = n * ((w * w - w - 1) * w) * s := by
  unfold idx
  rw [Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_range,
    Finset.card_range, Finset.card_range, Finset.card_range]

/-- An index's holder and meeting value lie in range, its base is interior to the holder's
window, and the holder reaches it. -/
lemma idx_facts (hw : 2 ≤ w) {x : (ℕ × ℕ × ℕ) × ℕ} (hx : x ∈ idx w n s) :
    x.1.1 < n ∧ x.2 < s ∧ base w x / w = x.1.1 / w + 3 + x.1.2.1 ∧ base w x < nz w n ∧
      x.1.1 / w + 3 ≤ base w x / w ∧ base w x / w + w ≤ x.1.1 / w + w * w + 1 ∧
      x.1.1 ≤ base w x ∧ base w x - x.1.1 < w * w * w := by
  obtain ⟨⟨hi, ht, hd⟩, hu⟩ : (x.1.1 < n ∧ x.1.2.1 < w * w - w - 1 ∧ x.1.2.2 < w) ∧ x.2 < s := by
    simp only [idx, Finset.mem_product, Finset.mem_range] at hx
    exact ⟨⟨hx.1.1, hx.1.2.1, hx.1.2.2⟩, hx.2⟩
  have hww : w + 2 ≤ w * w := by nlinarith
  have hdiv : base w x / w = x.1.1 / w + 3 + x.1.2.1 := by
    unfold base
    exact radix_div hd
  have hb1 : base w x < (x.1.1 / w + 3 + x.1.2.1 + 1) * w := by
    unfold base
    rw [Nat.add_one_mul]
    omega
  have hb2 : (x.1.1 / w + 3 + x.1.2.1 + 1) * w ≤ (x.1.1 / w + w * w) * w :=
    Nat.mul_le_mul_right _ (by omega)
  have hb3 : (x.1.1 / w + w * w) * w = x.1.1 / w * w + w * w * w := by ring
  have hb4 : x.1.1 / w * w ≤ x.1.1 := Nat.div_mul_le_self _ _
  have hb5 := Nat.div_add_mod' x.1.1 w
  have hb6 := Nat.mod_lt x.1.1 (by omega : 0 < w)
  have hb7 : (x.1.1 / w + 3) * w ≤ base w x := by
    unfold base
    have := Nat.mul_le_mul_right w (Nat.le_add_right (x.1.1 / w + 3) x.1.2.1)
    omega
  have hb8 : (x.1.1 / w + 3) * w = x.1.1 / w * w + 3 * w := by ring
  refine ⟨hi, hu, hdiv, ?_, by omega, by omega, by omega, by omega⟩
  unfold nz nh nb
  omega

variable {pos : ℕ → ℕ}
  (hpos : ∀ u v, pos u < pos v → (graph w n s).deg v ≤ (graph w n s).deg u)

include hpos in
/-- Each index's key is one of the joint value's U contents. -/
lemma key_mem (hw : 2 ≤ w) {x : (ℕ × ℕ × ℕ) × ℕ} (hx : x ∈ idx w n s) :
    key w n s pos x ∈ (graph w n s).jointContents pos := by
  classical
  obtain ⟨hi, hu, -, -, -, -, hle, hlt⟩ := idx_facts hw hx
  unfold ChainGraph.jointContents
  rw [Finset.mem_biUnion]
  refine ⟨6 * x.1.1, ?_, ?_⟩
  · unfold ChainGraph.support
    exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨_, t0 (s := s) hi (by omega : 0 < w) (by norm_num : 0 < 2), rfl⟩)
  · rw [Finset.mem_image]
    refine ⟨6 * (base w x * s + x.2) + 3, ?_, rfl⟩
    have := mem_fwdMeet_holder hpos (by omega) hi (d := base w x - x.1.1) hlt hu
    rwa [Nat.add_sub_cancel' hle] at this

include hpos in
/-- Each index's content holds at least `w - 1` entries. -/
lemma key_card (hw : 2 ≤ w) {x : (ℕ × ℕ × ℕ) × ℕ} (hx : x ∈ idx w n s) :
    w - 1 ≤ (key w n s pos x).2.card := by
  obtain ⟨hi, hu, -, hβ, h1, h2, -, -⟩ := idx_facts hw hx
  exact card_jointU_ge hpos (by omega) hi hβ hu h1 h2

include hpos in
/-- Two indices with one key have runs at most two apart, and are equal in one run. -/
lemma key_fiber (hw : 2 ≤ w) {x x' : (ℕ × ℕ × ℕ) × ℕ} (hx : x ∈ idx w n s)
    (hx' : x' ∈ idx w n s) (h : key w n s pos x = key w n s pos x') :
    x'.1.1 / w ≤ x.1.1 / w + 2 ∧ (x.1.1 / w = x'.1.1 / w → x = x') := by
  obtain ⟨hi, hu, hb, hβ, h1, h2, -, -⟩ := idx_facts hw hx
  obtain ⟨hi', hu', hb', -, -, -, -, -⟩ := idx_facts hw hx'
  have hz : base w x * s + x.2 = base w x' * s + x'.2 := by
    have := congrArg Prod.fst h
    simp only [key] at this
    omega
  obtain ⟨hbb, huu⟩ := radix_inj hu hu' hz
  have hU := congrArg Prod.snd h
  simp only [key] at hU
  rw [← hbb, ← huu] at hU
  refine ⟨run_le hpos hw hi hi' hβ hu h1 h2 hU, fun hrun => ?_⟩
  have hii := same_run hpos hw hi hi' hβ hu h1 h2 hrun hU
  have hd : x.1.2.2 < w := by
    simp only [idx, Finset.mem_product, Finset.mem_range] at hx
    exact hx.1.2.2
  have hd' : x'.1.2.2 < w := by
    simp only [idx, Finset.mem_product, Finset.mem_range] at hx'
    exact hx'.1.2.2
  have hbb' : (x.1.1 / w + 3 + x.1.2.1) * w + x.1.2.2 =
      (x'.1.1 / w + 3 + x'.1.2.1) * w + x'.1.2.2 := hbb
  obtain ⟨htt, hdd⟩ := radix_inj hd hd' hbb'
  have ht : x.1.2.1 = x'.1.2.1 := by
    rw [hii] at htt
    omega
  exact Prod.ext (Prod.ext hii (Prod.ext ht hdd)) huu

include hpos in
/-- At most five indices share a key. -/
lemma card_fiber_le (hw : 2 ≤ w) (y : ℕ × Finset (ℕ × Finset ℕ)) :
    ((idx w n s).filter (fun x => key w n s pos x = y)).card ≤ 5 := by
  classical
  rcases ((idx w n s).filter (fun x => key w n s pos x = y)).eq_empty_or_nonempty with hF | hF
  · rw [hF]
    simp
  · obtain ⟨x₀, hx₀⟩ := hF
    obtain ⟨hx₀i, hx₀k⟩ := Finset.mem_filter.mp hx₀
    have hinj : Set.InjOn (fun x : (ℕ × ℕ × ℕ) × ℕ => x.1.1 / w)
        ((idx w n s).filter (fun x => key w n s pos x = y)) := by
      intro x hx x' hx' h
      obtain ⟨hxi, hxk⟩ := Finset.mem_filter.mp hx
      obtain ⟨hxi', hxk'⟩ := Finset.mem_filter.mp hx'
      exact (key_fiber hpos hw hxi hxi' (hxk.trans hxk'.symm)).2 h
    rw [← Finset.card_image_of_injOn hinj]
    calc _ ≤ (Finset.Icc (x₀.1.1 / w - 2) (x₀.1.1 / w + 2)).card := by
          apply Finset.card_le_card
          intro r hr
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
          obtain ⟨hxi, hxk⟩ := Finset.mem_filter.mp hx
          have a1 := (key_fiber hpos hw hx₀i hxi (hx₀k.trans hxk.symm)).1
          have a2 := (key_fiber hpos hw hxi hx₀i (hxk.trans hx₀k.symm)).1
          generalize x.1.1 / w = A at a1 a2 ⊢
          generalize x₀.1.1 / w = B at a1 a2 ⊢
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      _ ≤ 5 := by
          rw [Nat.card_Icc]
          omega

include hpos in
/-- The joint value's distinct U contents: five times their entries are at least `w - 1` per
interior triple. -/
theorem joint_ge (hw : 2 ≤ w) :
    (w - 1) * (idx w n s).card ≤ 5 * (graph w n s).jointDistinct pos := by
  classical
  have h1 : (idx w n s).card ≤ 5 * ((idx w n s).image (key w n s pos)).card :=
    Finset.card_le_mul_card_image _ 5 (fun y _ => card_fiber_le hpos hw y)
  have h2 : (w - 1) * ((idx w n s).image (key w n s pos)).card ≤
      (graph w n s).jointDistinct pos := by
    unfold ChainGraph.jointDistinct
    calc (w - 1) * ((idx w n s).image (key w n s pos)).card
        = ∑ _c ∈ (idx w n s).image (key w n s pos), (w - 1) := by
          rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ c ∈ (idx w n s).image (key w n s pos), c.2.card :=
          Finset.sum_le_sum (fun c hc => by
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
            exact key_card hpos hw hx)
      _ ≤ ∑ c ∈ (graph w n s).jointContents pos, c.2.card :=
          Finset.sum_le_sum_of_subset (fun c hc => by
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
            exact key_mem hpos hw hx)
  calc (w - 1) * (idx w n s).card
      ≤ (w - 1) * (5 * ((idx w n s).image (key w n s pos)).card) := Nat.mul_le_mul_left _ h1
    _ = 5 * ((w - 1) * ((idx w n s).image (key w n s pos)).card) := by ring
    _ ≤ 5 * (graph w n s).jointDistinct pos := Nat.mul_le_mul_left _ h2

/-- `N`: the six relations' sizes summed, at most. -/
theorem card_N_le : (graph w n s).E.card ≤ n * (2 * w) + n * pad w s + nb w n * 2 * w +
    nh w n * w * s + nz w n * s * w + nq w n * w + n * w := by
  change (E (rel w n s)).card ≤ _
  rw [card_E]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  have c0 : (rel w n s 0).card ≤ n * (2 * w) + n * pad w s := by
    rw [rel_eq (i := 0) (by norm_num)]
    simp only [ShiftLattice.rel]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · calc _ ≤ ((range n ×ˢ range w) ×ˢ range 2).card := Finset.card_image_le
        _ = n * (2 * w) := by
          rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range,
            Finset.card_range]
          ring
    · calc _ ≤ (range n ×ˢ range (pad w s)).card := Finset.card_image_le
        _ = n * pad w s := by rw [Finset.card_product, Finset.card_range, Finset.card_range]
  have c1 : (rel w n s 1).card ≤ nb w n * 2 * w := by
    rw [rel_eq (i := 1) (by norm_num)]
    simp only [ShiftLattice.rel]
    calc _ ≤ ((range (nb w n) ×ˢ range 2) ×ˢ range w).card := Finset.card_image_le
      _ = nb w n * 2 * w := by
        rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range,
          Finset.card_range]
  have c2 : (rel w n s 2).card ≤ nh w n * w * s := by
    rw [rel_eq (i := 2) (by norm_num)]
    simp only [ShiftLattice.rel]
    calc _ ≤ ((range (nh w n) ×ˢ range w) ×ˢ range s).card := Finset.card_image_le
      _ = nh w n * w * s := by
        rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range,
          Finset.card_range]
  have c3 : (rel w n s 3).card ≤ nz w n * s * w := by
    rw [rel_eq (i := 3) (by norm_num)]
    simp only [ShiftLattice.rel]
    calc _ ≤ ((range (nz w n) ×ˢ range s) ×ˢ range w).card := Finset.card_image_le
      _ = nz w n * s * w := by
        rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range,
          Finset.card_range]
  have c4 : (rel w n s 4).card ≤ nq w n * w := by
    simp only [rel]
    calc _ ≤ (range (nq w n) ×ˢ range w).card := Finset.card_image_le
      _ = nq w n * w := by rw [Finset.card_product, Finset.card_range, Finset.card_range]
  have c5 : (rel w n s 5).card ≤ n * w := by
    simp only [rel]
    calc _ ≤ (range n ×ˢ range w).card := Finset.card_image_le
      _ = n * w := by rw [Finset.card_product, Finset.card_range, Finset.card_range]
  omega

/-- With `w ≥ 8` meeting values per base and chain and `n ≥ w^3` holders, `N ≤ 8 w^2 n`. -/
lemma card_N_le8 (hw : 8 ≤ w) (hn : w ^ 3 ≤ n) : (graph w n w).E.card ≤ 8 * (w * w) * n := by
  have hN := card_N_le (w := w) (n := n) (s := w)
  have h3' : w * w * w ≤ n := by
    have : w ^ 3 = w * w * w := by ring
    omega
  have hw0 : 0 < w := by omega
  have e1 : n * (2 * w) + n * pad w w + nb w n * 2 * w + nh w n * w * w + nz w n * w * w +
      nq w n * w + n * w = n * (5 * (w * w) + 8 * w + 1) +
        (w * w * (w * w * w) + 3 * (w * (w * w * w)) + 4 * (w * w * w) + 3 * (w * w)) := by
    unfold pad top nq nz nh nb
    ring
  have m1 : w * w * (w * w * w) ≤ w * w * n := Nat.mul_le_mul_left (w * w) h3'
  have m2 : w * (w * w * w) ≤ w * n := Nat.mul_le_mul_left w h3'
  have m3 : w * w ≤ w * w * w := Nat.le_mul_of_pos_right (w * w) hw0
  have m4 : 8 * w ≤ w * w := Nat.mul_le_mul_right w hw
  have e2 : w * w * (w * w * w) + 3 * (w * (w * w * w)) + 4 * (w * w * w) + 3 * (w * w) ≤
      n * (w * w + 3 * w + 7) := by nlinarith
  have e3 : n * (5 * (w * w) + 8 * w + 1) + n * (w * w + 3 * w + 7) ≤ 8 * (w * w) * n := by
    nlinarith
  omega

/-- `(k - 6) (k + 2)^2 < (k + 1) (k^2 + 3 k + 1)` once `k ≥ 6`. -/
lemma cubic_lt {k : ℕ} (hk : 6 ≤ k) :
    (k - 6) * ((k + 2) * (k + 2)) < (k + 1) * (k * k + 3 * k + 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 6 := ⟨k - 6, by omega⟩
  rw [show j + 6 - 6 = j by omega]
  nlinarith [sq_nonneg j]

/-- No key per (value, meeting value) bounds the rest class by itself, with no subsets: on the
staggered shift lattice with `w` meeting values per base and chain, `n ≥ w^3` holders and
`w ≥ 80 C + 8`, in any order non-increasing in degree, the joint value's distinct U contents
hold more than `C (w + 1)^2 N` entries. -/
theorem joint_not_quadratic (C : ℕ) (hw : 80 * C + 8 ≤ w) (hn : w ^ 3 ≤ n) {pos : ℕ → ℕ}
    (hpos : ∀ u v, pos u < pos v → (graph w n w).deg v ≤ (graph w n w).deg u) :
    C * (w + 1) ^ 2 * (graph w n w).E.card < (graph w n w).jointDistinct pos := by
  have hJ := joint_ge (s := w) hpos (by omega)
  rw [card_idx] at hJ
  have hN8 := card_N_le8 (w := w) (n := n) (by omega) hn
  have hsq : (w + 1) ^ 2 ≤ 2 * (w * w) := by
    have h1 : (w + 1) ^ 2 = w * w + 2 * w + 1 := by ring
    have h2 : 3 * w ≤ w * w := Nat.mul_le_mul_right w (by omega)
    omega
  have hpos0 : 0 < n := by
    have : 0 < w ^ 3 := pow_pos (by omega) 3
    omega
  generalize (graph w n w).E.card = N at hN8 ⊢
  generalize (graph w n w).jointDistinct pos = J at hJ ⊢
  obtain ⟨k, rfl⟩ : ∃ k, w = k + 2 := ⟨w - 2, by omega⟩
  have hk : 80 * C + 6 ≤ k := by omega
  have hsub : (k + 2) * (k + 2) - (k + 2) - 1 = k * k + 3 * k + 1 := by
    have : (k + 2) * (k + 2) = k * k + 4 * k + 4 := by ring
    omega
  rw [hsub] at hJ
  have hsub2 : k + 2 - 1 = k + 1 := by omega
  rw [hsub2] at hJ
  have hkey : 80 * C * ((k + 2) * (k + 2)) < (k + 1) * (k * k + 3 * k + 1) :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) (cubic_lt (by omega))
  have hlhs : 5 * (C * (k + 2 + 1) ^ 2 * N) ≤
      80 * C * ((k + 2) * (k + 2)) * ((k + 2) * (k + 2) * n) := by
    calc 5 * (C * (k + 2 + 1) ^ 2 * N)
        ≤ 5 * (C * (2 * ((k + 2) * (k + 2))) * (8 * ((k + 2) * (k + 2)) * n)) :=
          Nat.mul_le_mul_left 5 (Nat.mul_le_mul (Nat.mul_le_mul_left C hsq) hN8)
      _ = 80 * C * ((k + 2) * (k + 2)) * ((k + 2) * (k + 2) * n) := by ring
  have hmid : 80 * C * ((k + 2) * (k + 2)) * ((k + 2) * (k + 2) * n) <
      (k + 1) * (k * k + 3 * k + 1) * ((k + 2) * (k + 2) * n) :=
    Nat.mul_lt_mul_of_pos_right hkey (by positivity)
  have hrhs : (k + 1) * (k * k + 3 * k + 1) * ((k + 2) * (k + 2) * n) =
      (k + 1) * (n * ((k * k + 3 * k + 1) * (k + 2)) * (k + 2)) := by ring
  omega

end StaggeredShift

end BaseMonoidLattice
