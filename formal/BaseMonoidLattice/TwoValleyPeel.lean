/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.PeakChains
public import BaseMonoidLattice.PeelValue
public import BaseMonoidLattice.NoExitClasses

/-!
# Two unbalanced valleys, peeled pair by pair

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`. A cycle with two valleys whose long mountain is more than `k - floor(k/2)`
long is cut at the short peak's ends `q` and `q + d`, and its long window at depth
`a = k - d - 1 - e` from either end, `e = floor((k-1)/2)`: four windows of lengths `d`, `a`, `M`
and `a` (`CutPlan.shift`, `fourPlan`). The center four-cycles are kept by `peelVal`, each center
pair across the short window peeling its closing paths at the end with fewer pairs, so that it
pays the smaller count (`cost_choose`).

In the short window no tuple before a split is fat at its second value alone and none after it at
its first value alone, so Lemma A weighted over its center pairs under the run labels bounds those
minima by `(16 w)^d` times the center pairs of the two depth-`a` windows (`sum_min_le_of_peak`,
`sum_card_inTo_eq`, `sum_card_outOf_eq`, `card_centerE_window_le`). The two-step center paths glue
into arc sets of the two runs of `e + 1` positions around the middle window (`isArcSet_glue`,
`card_twoSteps_le`), and every run inside the long window has at most `(4 w)^(len - 1) |A|` arc
sets (`card_arcsFrom_le_peak4`, `card_arcsFrom_le_sub`). Since `d + a - 1 ≤ e`, the cycles have a
value of size at most `(8 k + 60) 4^d (4 w)^e |A| + 2` (`exists_twoValley_peel_value`); for event
classes, when the short peak's tuples are exits then entries around one split and the long
mountain has no entry before an exit (`exists_twoValley_peel_class_value`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

variable {k : ℕ}

/-- A cut plan with every cut moved by `q`. -/
def CutPlan.shift {m : ℕ} (P : CutPlan k m) (q : ZMod k) : CutPlan k m where
  c t := q + P.c t
  len := P.len
  len_pos := P.len_pos
  next t := by rw [add_assoc, P.next t]
  part i := by
    obtain ⟨p, hp, hu⟩ := P.part (i - q)
    refine ⟨p, ⟨hp.1, by rw [add_assoc, hp.2]; ring⟩, fun p' hp' => hu p' ⟨hp'.1, ?_⟩⟩
    rw [← hp'.2]
    ring

/-- The sorted starts `0 < d < d + a < d + a + M` of four windows. -/
def fourStarts (d a M : ℕ) : Fin 4 → ℕ := ![0, d, d + a, d + a + M]

lemma fourStarts_strictMono {d a M : ℕ} (hd : 0 < d) (ha : 0 < a) (hM : 0 < M) :
    StrictMono (fourStarts d a M) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i <;> simp [fourStarts] <;> omega

lemma fourStarts_lt {d a M : ℕ} (ha : 0 < a) (h : d + a + M + a = k) (j : Fin 4) :
    fourStarts d a M j < k := by
  fin_cases j <;> simp [fourStarts] <;> omega

variable [NeZero k]

/-- Four windows from `q`, of lengths `d`, `a`, `M` and `a`, with `d + 2 a + M = k`. -/
noncomputable def fourPlan (q : ZMod k) {d a M : ℕ} (hd : 0 < d) (ha : 0 < a) (hM : 0 < M)
    (h : d + a + M + a = k) : CutPlan k 4 :=
  (CutPlan.ofSorted (fourStarts d a M) (fourStarts_strictMono hd ha hM)
    (fourStarts_lt ha h)).shift q

variable {q : ZMod k} {d a M : ℕ} {hd : 0 < d} {ha : 0 < a} {hM : 0 < M} {h : d + a + M + a = k}

lemma fourPlan_c0 : (fourPlan q hd ha hM h).c 0 = q := by
  change q + ((fourStarts d a M 0 : ℕ) : ZMod k) = q
  simp [fourStarts]

lemma fourPlan_c1 : (fourPlan q hd ha hM h).c 1 = q + (d : ZMod k) := by
  change q + ((fourStarts d a M 1 : ℕ) : ZMod k) = _
  simp [fourStarts]

lemma fourPlan_c2 : (fourPlan q hd ha hM h).c 2 = q + ((d + a : ℕ) : ZMod k) := by
  change q + ((fourStarts d a M 2 : ℕ) : ZMod k) = _
  simp [fourStarts]

lemma fourPlan_c3 : (fourPlan q hd ha hM h).c 3 = q + ((d + a + M : ℕ) : ZMod k) := by
  change q + ((fourStarts d a M 3 : ℕ) : ZMod k) = _
  simp [fourStarts]

lemma fourPlan_len0 : (fourPlan q hd ha hM h).len 0 = d := by
  change lenOf k (fourStarts d a M) 0 = d
  rw [lenOf_lt (by norm_num)]
  simp [fourStarts]

lemma fourPlan_len1 : (fourPlan q hd ha hM h).len 1 = a := by
  change lenOf k (fourStarts d a M) 1 = a
  rw [lenOf_lt (by norm_num)]
  simp [fourStarts]

lemma fourPlan_len2 : (fourPlan q hd ha hM h).len 2 = M := by
  change lenOf k (fourStarts d a M) 2 = M
  rw [lenOf_lt (by norm_num)]
  simp [fourStarts]

lemma fourPlan_len3 : (fourPlan q hd ha hM h).len 3 = a := by
  change lenOf k (fourStarts d a M) (4 - 1) = a
  rw [lenOf_last]
  simp [fourStarts]
  omega

variable {V : Type*} [LinearOrder V] {w : ℕ} {G : ChainGraph V (ZMod k) w} {dom : V → ZMod k}
variable {A : Finset (V × V)}

/-- A run's arc sets, with no entry before a split offset and no exit after it, number at most
`(4 w)^(L - 1) |A|`. -/
lemma card_arcsFrom_le_peak4 (hAE : A ⊆ G.E) (i : ZMod k) {L j : ℕ}
    (hL : 1 ≤ L) (hLk : L ≤ k) (hj : j < L)
    (hent : ∀ e ∈ A, ∀ r : ℕ, r < j → dom e.1 = i + (r : ZMod k) → ¬ Entry G e)
    (hexit : ∀ e ∈ A, ∀ r : ℕ, j < r → r < L → dom e.1 = i + (r : ZMod k) → ¬ Exit G e) :
    (arcsFrom dom A i L).card ≤ (4 * w) ^ (L - 1) * A.card := by
  apply card_arcsFrom_le_peak A L j i hL hLk hj
  · intro r hr v
    have hc := G.card_into_cheap_le (A.filter (fun e => dom e.1 = i + (r : ZMod k)))
      ((Finset.filter_subset _ _).trans hAE)
      (fun e he => hent e (Finset.mem_filter.mp he).1 r hr (Finset.mem_filter.mp he).2) v
    rwa [Finset.filter_filter] at hc
  · intro r hr1 hr2 v
    have hc := G.card_out_cheap4_le (A.filter (fun e => dom e.1 = i + (r : ZMod k)))
      ((Finset.filter_subset _ _).trans hAE)
      (fun e he => hexit e (Finset.mem_filter.mp he).1 r hr1 hr2 (Finset.mem_filter.mp he).2) v
    rwa [Finset.filter_filter] at hc

/-- A run inside a longer run with a split offset (no entry before it, no exit after it) has at
most `(4 w)^(L - 1) |A|` arc sets. -/
lemma card_arcsFrom_le_sub (hAE : A ⊆ G.E) (i0 : ZMod k) {L0 j0 o L : ℕ} (hL : 1 ≤ L)
    (hLk : L ≤ k) (hoL : o + L ≤ L0)
    (hent : ∀ e ∈ A, ∀ r : ℕ, r < j0 → r < L0 → dom e.1 = i0 + (r : ZMod k) → ¬ Entry G e)
    (hexit : ∀ e ∈ A, ∀ r : ℕ, j0 < r → r < L0 → dom e.1 = i0 + (r : ZMod k) → ¬ Exit G e) :
    (arcsFrom dom A (i0 + (o : ZMod k)) L).card ≤ (4 * w) ^ (L - 1) * A.card := by
  refine card_arcsFrom_le_peak4 hAE _ hL hLk
    (j := if j0 ≤ o then 0 else min (j0 - o) (L - 1)) (by split_ifs <;> omega) ?_ ?_
  · intro e he r hr hed
    have hr' : o + r < j0 := by split_ifs at hr <;> omega
    have hrL : r < L := by split_ifs at hr <;> omega
    exact hent e he (o + r) hr' (by omega) (by rw [hed]; push_cast; ring)
  · intro e he r hr1 hr2 hed
    have hr' : j0 < o + r := by split_ifs at hr1 <;> omega
    exact hexit e he (o + r) hr' (by omega) (by rw [hed]; push_cast; ring)

variable [Fintype V]

omit [LinearOrder V] [NeZero k] in
/-- The center pairs over one window number at most its arc sets. -/
lemma card_centerE_window_le {m : ℕ} [NeZero m] (P : CutPlan k m)
    (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) (t : ZMod m) :
    ((centerE dom P A).filter (fun b => cdom dom P b.1 = t)).card ≤ (arcsOver dom P A t).card := by
  classical
  set C := (centerE dom P A).filter (fun b => cdom dom P b.1 = t) with hC
  have hdisj : Set.PairwiseDisjoint (C : Set (V × V)) (fun b => arcSets dom P A t b.1 b.2) := by
    intro b _ b' _ hbb
    rw [Function.onFun, Finset.disjoint_left]
    intro X hX hX'
    obtain ⟨h1, h2⟩ := eq_of_isArcFrom (mem_arcSets.mp hX) (mem_arcSets.mp hX')
    exact hbb (Prod.ext h1 h2)
  calc C.card = ∑ _b ∈ C, 1 := by rw [Finset.card_eq_sum_ones]
    _ ≤ ∑ b ∈ C, (arcSets dom P A t b.1 b.2).card := by
        apply Finset.sum_le_sum
        intro b hb
        obtain ⟨hbE, hbt⟩ := Finset.mem_filter.mp hb
        obtain ⟨t', X, hX⟩ := mem_centerE.mp hbE
        have ht : cdom dom P b.1 = t' := cdom_eq (dom_of_isArcFrom hA (mem_arcSets.mp hX)).1.symm
        rw [← hbt, ht]
        exact Finset.card_pos.mpr ⟨X, hX⟩
    _ = (C.biUnion (fun b => arcSets dom P A t b.1 b.2)).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (arcsOver dom P A t).card := by
        apply Finset.card_le_card
        intro X hX
        obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp hX
        have hXa := mem_arcSets.mp hb
        unfold arcsOver
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨hXa.1.1, hXa.1⟩

omit [NeZero k] [Fintype V] [LinearOrder V] in
/-- The run of two windows' lengths from a window's cut is the window and the next. -/
lemma mem_run_two_iff {m : ℕ} (P : CutPlan k m) (t : ZMod m) {j : ZMod k} :
    j ∈ run (P.c t) (P.len t + P.len (t + 1)) ↔ j ∈ P.window t ∨ j ∈ P.window (t + 1) := by
  rw [mem_run, P.mem_window, P.mem_window, ← P.next t]
  constructor
  · rintro ⟨r, hr, rfl⟩
    by_cases hr1 : r < P.len t
    · exact Or.inl ⟨r, hr1, rfl⟩
    · right
      refine ⟨r - P.len t, by omega, ?_⟩
      rw [add_assoc, ← Nat.cast_add]
      congr 2
      omega
  · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩)
    · exact ⟨r, by omega, rfl⟩
    · refine ⟨P.len t + r, by omega, ?_⟩
      rw [Nat.cast_add, add_assoc]

omit [NeZero k] [Fintype V] in
/-- Arc sets over two consecutive windows, the first ending where the second starts, glue into an
arc set over the run of both. -/
lemma isArcSet_glue {m : ℕ} (P : CutPlan k m) (hm1 : (1 : ZMod m) ≠ 0) (hm2 : (2 : ZMod m) ≠ 0)
    {t : ZMod m} {u v z : V} {X Y : Finset (V × V)} (hX : IsArcFrom dom P A t u v X)
    (hY : IsArcFrom dom P A (t + 1) v z Y) :
    IsArcSet dom A (run (P.c t) (P.len t + P.len (t + 1))) (X ∪ Y) := by
  classical
  have hne : t ≠ t + 1 := fun h => hm1 (by simpa using congrArg (· - t) h.symm)
  refine ⟨Finset.union_subset hX.1.1 hY.1.1, ?_, ?_, ?_⟩
  · intro j hj
    rcases (mem_run_two_iff P t).mp hj with hj | hj
    · obtain ⟨e, ⟨he, hed⟩, hu⟩ := hX.1.2.1 j hj
      refine ⟨e, ⟨Finset.mem_union_left _ he, hed⟩, ?_⟩
      rintro e' ⟨he', he'd⟩
      rcases Finset.mem_union.mp he' with he' | he'
      · exact hu e' ⟨he', he'd⟩
      · exact absurd (he'd ▸ hY.1.2.2.1 e' he')
          (Finset.disjoint_left.mp (P.window_disjoint hne) hj)
    · obtain ⟨e, ⟨he, hed⟩, hu⟩ := hY.1.2.1 j hj
      refine ⟨e, ⟨Finset.mem_union_right _ he, hed⟩, ?_⟩
      rintro e' ⟨he', he'd⟩
      rcases Finset.mem_union.mp he' with he' | he'
      · exact absurd (he'd ▸ hX.1.2.2.1 e' he')
          (Finset.disjoint_left.mp (P.window_disjoint hne.symm) hj)
      · exact hu e' ⟨he', he'd⟩
  · intro e he
    rcases Finset.mem_union.mp he with he | he
    · exact (mem_run_two_iff P t).mpr (Or.inl (hX.1.2.2.1 e he))
    · exact (mem_run_two_iff P t).mpr (Or.inr (hY.1.2.2.1 e he))
  · intro e he e' he' hee
    rcases Finset.mem_union.mp he with he | he <;> rcases Finset.mem_union.mp he' with he' | he'
    · exact hX.1.2.2.2 e he e' he' hee
    · have hw : dom e.1 ∈ P.window t := hX.1.2.2.1 e he
      have hw' : dom e.1 + 1 ∈ P.window (t + 1) := hee ▸ hY.1.2.2.1 e' he'
      obtain ⟨-, hcut⟩ := P.cross hw hw' hne
      obtain ⟨e0, he0, he0d, he02⟩ := hX.2.2
      obtain ⟨f0, hf0, hf0d, hf01⟩ := hY.2.1
      have h1 : e = e0 :=
        injOn_dom_of_isArcSet hX.1 he he0 (add_right_cancel (hcut.trans he0d.symm))
      have h2 : e' = f0 := injOn_dom_of_isArcSet hY.1 he' hf0 ((hee.trans hcut).trans hf0d.symm)
      rw [h1, h2, he02, hf01]
    · have hw : dom e.1 ∈ P.window (t + 1) := hY.1.2.2.1 e he
      have hw' : dom e.1 + 1 ∈ P.window t := hee ▸ hX.1.2.2.1 e' he'
      obtain ⟨h, -⟩ := P.cross hw hw' hne.symm
      exact absurd (by simpa [add_assoc, one_add_one_eq_two] using congrArg (· - t) h.symm) hm2
    · exact hY.1.2.2.2 e he e' he' hee

omit [NeZero k] in
/-- The two-step center paths from window `t` number at most the arc sets over the run of windows
`t` and `t + 1`. -/
lemma card_twoSteps_le {m : ℕ} [NeZero m] (P : CutPlan k m) (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1)
    (hm1 : (1 : ZMod m) ≠ 0) (hm2 : (2 : ZMod m) ≠ 0) (t : ZMod m) :
    (((centerE dom P A) ×ˢ (centerE dom P A)).filter
      (fun qr => qr.1.2 = qr.2.1 ∧ cdom dom P qr.1.1 = t)).card ≤
      (arcsFrom dom A (P.c t) (P.len t + P.len (t + 1))).card := by
  classical
  set S := ((centerE dom P A) ×ˢ (centerE dom P A)).filter
    (fun qr => qr.1.2 = qr.2.1 ∧ cdom dom P qr.1.1 = t) with hS
  have hpair : ∀ qr ∈ S, (arcSets dom P A t qr.1.1 qr.1.2).Nonempty ∧
      (arcSets dom P A (t + 1) qr.2.1 qr.2.2).Nonempty := by
    intro qr hqr
    obtain ⟨hmem, hlink, ht⟩ := Finset.mem_filter.mp hqr
    obtain ⟨hq, hr⟩ := Finset.mem_product.mp hmem
    obtain ⟨t1, X, hX⟩ := mem_centerE.mp hq
    obtain ⟨t2, Y, hY⟩ := mem_centerE.mp hr
    have ht1 : cdom dom P qr.1.1 = t1 := cdom_eq (dom_of_isArcFrom hA (mem_arcSets.mp hX)).1.symm
    have hq2 : cdom dom P qr.1.2 = t1 + 1 := by
      rw [cdom_eq (dom_of_isArcFrom hA (mem_arcSets.mp hX)).2.symm]
    have ht2 : cdom dom P qr.2.1 = t2 := cdom_eq (dom_of_isArcFrom hA (mem_arcSets.mp hY)).1.symm
    have h1 : t1 = t := ht1.symm.trans ht
    have h2 : t2 = t + 1 := by rw [← ht2, ← hlink, hq2, h1]
    exact ⟨⟨X, h1 ▸ hX⟩, ⟨Y, h2 ▸ hY⟩⟩
  set f : (V × V) × (V × V) → Finset (V × V) := fun qr =>
    (if h : (arcSets dom P A t qr.1.1 qr.1.2).Nonempty then h.choose else ∅) ∪
      (if h : (arcSets dom P A (t + 1) qr.2.1 qr.2.2).Nonempty then h.choose else ∅) with hf
  have hfX : ∀ qr ∈ S, ∃ X ∈ arcSets dom P A t qr.1.1 qr.1.2,
      ∃ Y ∈ arcSets dom P A (t + 1) qr.2.1 qr.2.2, f qr = X ∪ Y := by
    intro qr hqr
    obtain ⟨h1, h2⟩ := hpair qr hqr
    exact ⟨h1.choose, h1.choose_spec, h2.choose, h2.choose_spec, by
      simp only [hf, h1, h2, ↓reduceDIte]⟩
  have hlink : ∀ qr ∈ S, qr.1.2 = qr.2.1 := fun qr hqr => (Finset.mem_filter.mp hqr).2.1
  apply Finset.card_le_card_of_injOn f
  · intro qr hqr
    obtain ⟨X, hX, Y, hY, hfq⟩ := hfX qr (Finset.mem_coe.mp hqr)
    have hXa := mem_arcSets.mp hX
    have hYa := mem_arcSets.mp hY
    rw [hlink qr (Finset.mem_coe.mp hqr)] at hXa
    rw [Finset.mem_coe, hfq, mem_arcsFrom]
    exact isArcSet_glue P hm1 hm2 hXa hYa
  · intro qr hqr qr' hqr' hff
    obtain ⟨X, hX, Y, hY, hfq⟩ := hfX qr (Finset.mem_coe.mp hqr)
    obtain ⟨X', hX', Y', hY', hfq'⟩ := hfX qr' (Finset.mem_coe.mp hqr')
    have hXa := mem_arcSets.mp hX
    have hYa := mem_arcSets.mp hY
    have hXa' := mem_arcSets.mp hX'
    have hYa' := mem_arcSets.mp hY'
    have hl := hlink qr (Finset.mem_coe.mp hqr)
    have hl' := hlink qr' (Finset.mem_coe.mp hqr')
    have hZ : IsArcSet dom A (run (P.c t) (P.len t + P.len (t + 1))) (X ∪ Y) := by
      rw [hl] at hXa
      exact isArcSet_glue P hm1 hm2 hXa hYa
    have heq : X ∪ Y = X' ∪ Y' := by rw [← hfq, ← hfq', hff]
    obtain ⟨e0, he0, he0d, he01⟩ := hXa.2.1
    obtain ⟨e0', he0', he0'd, he0'1⟩ := hXa'.2.1
    obtain ⟨f0, hf0, hf0d, hf01⟩ := hYa.2.1
    obtain ⟨f0', hf0', hf0'd, hf0'1⟩ := hYa'.2.1
    obtain ⟨g0, hg0, hg0d, hg02⟩ := hYa.2.2
    obtain ⟨g0', hg0', hg0'd, hg0'2⟩ := hYa'.2.2
    have hinj := injOn_dom_of_isArcSet hZ
    have hm : ∀ {e e' : V × V}, e ∈ X ∪ Y → e' ∈ X' ∪ Y' → dom e.1 = dom e'.1 → e = e' :=
      fun he he' hd => hinj he (heq ▸ he') hd
    have h1 := hm (Finset.mem_union_left _ he0) (Finset.mem_union_left _ he0')
      (he0d.trans he0'd.symm)
    have h2 := hm (Finset.mem_union_right _ hf0) (Finset.mem_union_right _ hf0')
      (hf0d.trans hf0'd.symm)
    have h3 := hm (Finset.mem_union_right _ hg0) (Finset.mem_union_right _ hg0')
      (add_right_cancel (hg0d.trans hg0'd.symm))
    have hq1 : qr.1.1 = qr'.1.1 := by rw [← he01, ← he0'1, h1]
    have hr1 : qr.2.1 = qr'.2.1 := by rw [← hf01, ← hf0'1, h2]
    have hr2 : qr.2.2 = qr'.2.2 := by rw [← hg02, ← hg0'2, h3]
    exact Prod.ext (Prod.ext hq1 (by rw [hl, hl', hr1])) (Prod.ext hr1 hr2)

omit [LinearOrder V] [NeZero k] [Fintype V] in
/-- Choosing the end with fewer pairs, the peel costs the smaller count. -/
lemma cost_choose (E : Finset (V × V)) [DecidableEq V] (p : V × V) :
    cost E (fun p => decide ((outOf E p.2).card ≤ (inTo E p.1).card)) p =
      min (inTo E p.1).card (outOf E p.2).card := by
  unfold cost
  by_cases h : (outOf E p.2).card ≤ (inTo E p.1).card
  · simp only [h, decide_true, ↓reduceIte]
    exact (min_eq_right h).symm
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact (min_eq_left (by omega)).symm

omit [LinearOrder V] [NeZero k] [Fintype V] in
/-- Over distinct values, the pairs into them sum to the pairs into the set. -/
lemma sum_card_inTo_eq (E : Finset (V × V)) [DecidableEq V] (X : Finset V) :
    ∑ x ∈ X, (inTo E x).card = (E.filter (fun q => q.2 ∈ X)).card := by
  symm
  rw [Finset.card_eq_sum_card_fiberwise (s := E.filter (fun q => q.2 ∈ X)) (f := Prod.snd)
    (t := X) (fun q hq => (Finset.mem_filter.mp hq).2)]
  apply Finset.sum_congr rfl
  intro x hx
  unfold inTo
  rw [Finset.filter_filter]
  congr 1
  apply Finset.filter_congr
  intro q _
  constructor
  · rintro ⟨-, h⟩
    exact h
  · intro h
    exact ⟨h ▸ hx, h⟩

omit [LinearOrder V] [NeZero k] [Fintype V] in
/-- Over distinct values, the pairs out of them sum to the pairs out of the set. -/
lemma sum_card_outOf_eq (E : Finset (V × V)) [DecidableEq V] (Y : Finset V) :
    ∑ y ∈ Y, (outOf E y).card = (E.filter (fun q => q.1 ∈ Y)).card := by
  symm
  rw [Finset.card_eq_sum_card_fiberwise (s := E.filter (fun q => q.1 ∈ Y)) (f := Prod.fst)
    (t := Y) (fun q hq => (Finset.mem_filter.mp hq).2)]
  apply Finset.sum_congr rfl
  intro y hy
  unfold outOf
  rw [Finset.filter_filter]
  congr 1
  apply Finset.filter_congr
  intro q _
  constructor
  · rintro ⟨-, h⟩
    exact h
  · intro h
    exact ⟨h ▸ hy, h⟩

/-- Two valleys with the long mountain more than `k - floor(k/2)` long, cut at the short peak's
ends `q` and `q + d`: in the short window no tuple before a split `s` is fat at its second value
alone and none after it at its first value alone, and the long window has no entry before a split
`j` and no exit after it. Peeled pair by pair at depth `a = k - d - 1 - e` from the cheaper end,
`e = floor((k-1)/2)`, the cycles have a value of size at most `(8 k + 60) 4^d (4 w)^e |A| + 2`. -/
theorem exists_twoValley_peel_value (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) (hAE : A ⊆ G.E)
    (hrel : ∀ e ∈ G.E, G.rel e = dom e.1) (q : ZMod k) {d s j : ℕ} (hd2 : 2 ≤ d)
    (hs : s < d) (hj : j < k - d)
    (hin : ∀ e ∈ A, ∀ r : ℕ, r < s → dom e.1 = q + (r : ZMod k) →
      ¬ (G.FatIn e ∧ ¬ G.FatOut e))
    (hout : ∀ e ∈ A, ∀ r : ℕ, s < r → r < d → dom e.1 = q + (r : ZMod k) →
      ¬ (G.FatOut e ∧ ¬ G.FatIn e))
    (hent : ∀ e ∈ A, ∀ r : ℕ, r < j → r < k - d →
      dom e.1 = q + (d : ZMod k) + (r : ZMod k) → ¬ Entry G e)
    (hexit : ∀ e ∈ A, ∀ r : ℕ, j < r → r < k - d →
      dom e.1 = q + (d : ZMod k) + (r : ZMod k) → ¬ Exit G e)
    (hun : (k - 1) / 2 + 2 ≤ k - d) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom A).image tupleSet ∧
      t.size ≤ (8 * k + 60) * (4 ^ d * ((4 * w) ^ ((k - 1) / 2) * A.card)) + 2 := by
  classical
  set e := (k - 1) / 2 with he
  set a := k - d - 1 - e with haD
  set M := k - d - 2 * a with hMD
  have hk2 : k - 2 ≤ 2 * e := by omega
  have ha : 0 < a := by omega
  have hM : 0 < M := by omega
  have hsum : d + a + M + a = k := by omega
  have hd : 0 < d := by omega
  set P := fourPlan q hd ha hM hsum with hP
  have hc0 : P.c 0 = q := fourPlan_c0
  have hc1 : P.c 1 = q + (d : ZMod k) := fourPlan_c1
  have hc2 : P.c 2 = q + ((d + a : ℕ) : ZMod k) := fourPlan_c2
  have hc3 : P.c 3 = q + ((d + a + M : ℕ) : ZMod k) := fourPlan_c3
  have hl0 : P.len 0 = d := fourPlan_len0
  have hl1 : P.len 1 = a := fourPlan_len1
  have hl2 : P.len 2 = M := fourPlan_len2
  have hl3 : P.len 3 = a := fourPlan_len3
  set E := centerE dom P A with hEdef
  set κ : V → ZMod 4 := cdom dom P with hκ
  have hE : ∀ b ∈ E, κ b.2 = κ b.1 + 1 := fun b hb => cdom_centerE hA hb
  set ch : V × V → Bool := fun p => decide ((outOf E p.2).card ≤ (inTo E p.1).card) with hch
  obtain ⟨t, hv, hex, hsz⟩ := exists_cut_value P hA (valid_peelVal hE ch) (exp_peelVal E κ ch)
  refine ⟨t, hv, hex, hsz.trans ?_⟩
  set T := (4 * w) ^ e * A.card with hT
  -- the powers of `4 w` up to `e`, times the tuples, are at most `T`
  have hpow : ∀ x : ℕ, x ≤ e → (4 * w) ^ x * A.card ≤ T := by
    intro x hx
    rcases Nat.eq_zero_or_pos A.card with h0 | hpos
    · rw [h0, mul_zero]
      exact Nat.zero_le _
    · obtain ⟨e0, he0⟩ := Finset.card_pos.mp hpos
      have hw : 1 ≤ 4 * w := by
        have := (G.chainOf e0).pos
        omega
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hw hx)
  -- the window arc counts
  have hX0 : ∀ e' ∈ A, ∀ r : ℕ, r < s → dom e'.1 = P.c 0 + (r : ZMod k) → ¬ Entry G e' := by
    intro e' he' r hr hpos hE'
    rw [hc0] at hpos
    exact hin e' he' r hr hpos ⟨hE'.2.2, hE'.2.1⟩
  have hE0 : ∀ e' ∈ A, ∀ r : ℕ, s < r → r < P.len 0 → dom e'.1 = P.c 0 + (r : ZMod k) →
      ¬ Exit G e' := by
    intro e' he' r hr1 hr2 hpos hX'
    rw [hc0] at hpos
    rw [hl0] at hr2
    exact hout e' he' r hr1 hr2 hpos ⟨hX'.2.1, hX'.2.2⟩
  have hw0 : (arcsOver dom P A 0).card ≤ T :=
    (card_arcsOver_le_peak P hAE 0 (by rw [hl0]; exact hs) hX0 hE0).trans (hpow _ (by omega))
  have hsub : ∀ o L : ℕ, 1 ≤ L → o + L ≤ k - d → L - 1 ≤ e →
      (arcsFrom dom A (q + (d : ZMod k) + (o : ZMod k)) L).card ≤ T := by
    intro o L hL hoL hLe
    exact (card_arcsFrom_le_sub hAE (q + (d : ZMod k)) hL (by omega) hoL hent hexit).trans
      (hpow _ hLe)
  have hw1 : (arcsOver dom P A 1).card ≤ T := by
    rw [arcsOver_eq, hc1, hl1]
    have := hsub 0 a ha (by omega) (by omega)
    rwa [Nat.cast_zero, add_zero] at this
  have hw2 : (arcsOver dom P A 2).card ≤ T := by
    rw [arcsOver_eq, hc2, hl2]
    have := hsub a M hM (by omega) (by omega)
    rwa [show q + (d : ZMod k) + (a : ZMod k) = q + ((d + a : ℕ) : ZMod k) by push_cast; ring]
      at this
  have hw3 : (arcsOver dom P A 3).card ≤ T := by
    rw [arcsOver_eq, hc3, hl3]
    have := hsub (a + M) a ha (by omega) (by omega)
    rwa [show q + (d : ZMod k) + ((a + M : ℕ) : ZMod k) = q + ((d + a + M : ℕ) : ZMod k) by
      push_cast; ring] at this
  have hwin : ∑ s', (arcsOver dom P A s').card ≤ 4 * T := by
    have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    omega
  have hEcard : E.card ≤ 4 * T := (card_centerE_le P hA).trans hwin
  -- the peeled pairs
  have hcost : ∑ p ∈ E.filter (fun p => κ p.1 = 0), cost E ch p ≤ 2 * (4 ^ d * T) := by
    set E0 := E.filter (fun p => κ p.1 = 0) with hE0def
    have hC : ∀ b ∈ E0, (arcSets dom P A 0 b.1 b.2).Nonempty := by
      intro b hb
      obtain ⟨hbE, hb0⟩ := Finset.mem_filter.mp hb
      obtain ⟨t', X, hX⟩ := mem_centerE.mp hbE
      have ht : cdom dom P b.1 = t' := cdom_eq (dom_of_isArcFrom hA (mem_arcSets.mp hX)).1.symm
      have ht0 : t' = 0 := ht.symm.trans hb0
      exact ⟨X, ht0 ▸ hX⟩
    have hpk_in : ∀ e' ∈ A, ∀ r : ℕ, r < s → dom e'.1 = P.c 0 + (r : ZMod k) →
        ¬ (G.FatIn e' ∧ ¬ G.FatOut e') := by
      intro e' he' r hr hpos
      rw [hc0] at hpos
      exact hin e' he' r hr hpos
    have hpk_out : ∀ e' ∈ A, ∀ r : ℕ, s < r → r < P.len 0 → dom e'.1 = P.c 0 + (r : ZMod k) →
        ¬ (G.FatOut e' ∧ ¬ G.FatIn e') := by
      intro e' he' r hr1 hr2 hpos
      rw [hc0] at hpos
      rw [hl0] at hr2
      exact hout e' he' r hr1 hr2 hpos
    have hmin := sum_min_le_of_peak hrel hAE (by rw [hl0]; exact hs) hpk_in hpk_out E0 hC
      (fun x => (inTo E x).card) (fun y => (outOf E y).card)
    rw [hl0] at hmin
    have hrw : ∑ p ∈ E0, cost E ch p =
        ∑ b ∈ E0, min (inTo E b.1).card (outOf E b.2).card :=
      Finset.sum_congr rfl (fun p _ => cost_choose E p)
    have hin3 : ∑ x ∈ E0.image Prod.fst, (inTo E x).card ≤ (arcsOver dom P A 3).card := by
      rw [sum_card_inTo_eq]
      refine (Finset.card_le_card ?_).trans (card_centerE_window_le P hA 3)
      intro b hb
      obtain ⟨hbE, hbX⟩ := Finset.mem_filter.mp hb
      refine Finset.mem_filter.mpr ⟨hbE, ?_⟩
      obtain ⟨p, hp, hpb⟩ := Finset.mem_image.mp hbX
      have hp0 : κ p.1 = 0 := (Finset.mem_filter.mp hp).2
      have h1 := hE b hbE
      rw [← hpb, hp0] at h1
      change κ b.1 = 3
      calc κ b.1 = κ b.1 + 1 - 1 := by ring
        _ = 3 := by rw [← h1]; decide
    have hout1 : ∑ y ∈ E0.image Prod.snd, (outOf E y).card ≤ (arcsOver dom P A 1).card := by
      rw [sum_card_outOf_eq]
      refine (Finset.card_le_card ?_).trans (card_centerE_window_le P hA 1)
      intro b hb
      obtain ⟨hbE, hbY⟩ := Finset.mem_filter.mp hb
      refine Finset.mem_filter.mpr ⟨hbE, ?_⟩
      obtain ⟨p, hp, hpb⟩ := Finset.mem_image.mp hbY
      obtain ⟨hpE, hp0⟩ := Finset.mem_filter.mp hp
      have h1 := hE p hpE
      rw [hp0, hpb, zero_add] at h1
      exact h1
    have h16 : (16 * w) ^ d = 4 ^ d * (4 * w) ^ d := by
      rw [← mul_pow]
      congr 1
      ring
    have hwd : (16 * w) ^ d * (arcsOver dom P A 1).card ≤ 4 ^ d * T := by
      rw [h16, mul_assoc]
      refine Nat.mul_le_mul_left _ ?_
      calc (4 * w) ^ d * (arcsOver dom P A 1).card
          ≤ (4 * w) ^ d * ((4 * w) ^ (a - 1) * A.card) := by
            refine Nat.mul_le_mul_left _ ?_
            rw [arcsOver_eq, hc1, hl1]
            have := card_arcsFrom_le_sub hAE (q + (d : ZMod k)) (o := 0) (L := a) ha (by omega)
              (by omega) hent hexit
            rwa [Nat.cast_zero, add_zero] at this
        _ = (4 * w) ^ (d + (a - 1)) * A.card := by rw [pow_add]; ring
        _ ≤ T := hpow _ (by omega)
    have hwd3 : (16 * w) ^ d * (arcsOver dom P A 3).card ≤ 4 ^ d * T := by
      rw [h16, mul_assoc]
      refine Nat.mul_le_mul_left _ ?_
      calc (4 * w) ^ d * (arcsOver dom P A 3).card
          ≤ (4 * w) ^ d * ((4 * w) ^ (a - 1) * A.card) := by
            refine Nat.mul_le_mul_left _ ?_
            rw [arcsOver_eq, hc3, hl3]
            have := card_arcsFrom_le_sub hAE (q + (d : ZMod k)) (o := a + M) (L := a) ha
              (by omega) (by omega) hent hexit
            rwa [show q + (d : ZMod k) + ((a + M : ℕ) : ZMod k) =
              q + ((d + a + M : ℕ) : ZMod k) by push_cast; ring] at this
        _ = (4 * w) ^ (d + (a - 1)) * A.card := by rw [pow_add]; ring
        _ ≤ T := hpow _ (by omega)
    calc ∑ p ∈ E0, cost E ch p
        = ∑ b ∈ E0, min (inTo E b.1).card (outOf E b.2).card := hrw
      _ ≤ (16 * w) ^ d * (∑ x ∈ E0.image Prod.fst, (inTo E x).card +
            ∑ y ∈ E0.image Prod.snd, (outOf E y).card) := hmin
      _ ≤ (16 * w) ^ d * ((arcsOver dom P A 3).card + (arcsOver dom P A 1).card) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add hin3 hout1)
      _ ≤ 2 * (4 ^ d * T) := by rw [mul_add]; omega
  -- the two-step center paths
  have hpaths1 : (pathsFrom E κ 1).card ≤ T := by
    have h := card_twoSteps_le P hA (by decide) (by decide) (1 : ZMod 4)
    refine h.trans ?_
    rw [show (1 : ZMod 4) + 1 = 2 from rfl, hc1, hl1, hl2]
    have := hsub 0 (a + M) (by omega) (by omega) (by omega)
    rwa [Nat.cast_zero, add_zero] at this
  have hpaths2 : (pathsFrom E κ 2).card ≤ T := by
    have h := card_twoSteps_le P hA (by decide) (by decide) (2 : ZMod 4)
    refine h.trans ?_
    rw [show (2 : ZMod 4) + 1 = 3 from rfl, hc2, hl2, hl3]
    have := hsub a (M + a) (by omega) (by omega) (by omega)
    rwa [show q + (d : ZMod k) + (a : ZMod k) = q + ((d + a : ℕ) : ZMod k) by push_cast; ring]
      at this
  have hpeel := size_peelVal_le hE ch
  have hTU : T ≤ 4 ^ d * T := Nat.le_mul_of_pos_left T (pow_pos (by norm_num) d)
  have hpeel' : (peelVal E κ ch).size ≤ 20 * T + 6 * (4 ^ d * T) + 1 := by omega
  have hfin : 2 * (peelVal E κ ch).size + (2 * k + 2) * ∑ s', (arcsOver dom P A s').card ≤
      (8 * k + 60) * (4 ^ d * T) + 2 := by
    have h1 : (2 * k + 2) * ∑ s', (arcsOver dom P A s').card ≤ (2 * k + 2) * (4 * T) :=
      Nat.mul_le_mul_left _ hwin
    have h2 : (2 * k + 2) * (4 * T) ≤ (2 * k + 2) * (4 * (4 ^ d * T)) :=
      Nat.mul_le_mul_left _ (by omega)
    nlinarith
  exact hfin

/-- An event class with two valleys, its long mountain more than `k - floor(k/2)` long: read from
`q`, the short peak's tuples are exits before an offset `s` and entries after it up to `d`, and
from `q + d` on no entry comes before an exit. Its cycles have a value of size at most
`(8 k + 60) 4^d (4 w)^((k-1)/2)` times its tuples, plus two. -/
theorem exists_twoValley_peel_class_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (ε : ZMod k → Bool × Bool) (q : ZMod k) {d s : ℕ} (hd2 : 2 ≤ d) (hs : s < d)
    (hX : ∀ i : ℕ, i < s → (ε (q + (i : ZMod k))).2 = true)
    (hE : ∀ i : ℕ, s < i → i < d → (ε (q + (i : ZMod k) + 1)).1 = true)
    (hlong : ∀ a b : ℕ, d ≤ a → a < b → b < k →
      ¬ ((ε (q + (a : ZMod k) + 1)).1 = true ∧ (ε (q + (b : ZMod k))).2 = true))
    (hun : (k - 1) / 2 + 2 ≤ k - d) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (classSet G dom ε)).image tupleSet ∧
      t.size ≤ (8 * k + 60) * (4 ^ d * ((4 * w) ^ ((k - 1) / 2) * (classSet G dom ε).card)) +
        2 := by
  classical
  set A := classSet G dom ε with hAdef
  have hAE : A ⊆ G.E := classSet_subset ε
  have hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1 := fun e he => hdom e (hAE he)
  have hmem : ∀ e ∈ A, (Entry G e ↔ (ε (dom e.1 + 1)).1 = true) ∧
      (Exit G e ↔ (ε (dom e.1)).2 = true) := fun e he => (Finset.mem_filter.mp he).2
  set S := (Finset.range (k - d)).filter
    (fun r : ℕ => (ε (q + (d : ZMod k) + (r : ZMod k) + 1)).1 = true) with hS
  set j := if h : S.Nonempty then S.min' h else k - d - 1 with hjdef
  have hj : j < k - d := by
    by_cases h : S.Nonempty
    · simp only [hjdef, h, ↓reduceDIte]
      exact Finset.mem_range.mp (Finset.mem_filter.mp (S.min'_mem h)).1
    · simp only [hjdef, h, ↓reduceDIte]
      omega
  refine exists_twoValley_peel_value hA hAE hrel q hd2 hs hj ?_ ?_ ?_ ?_ hun
  · intro e he r hr hpos h
    have hx : Exit G e := (hmem e he).2.mpr (by rw [hpos]; exact hX r hr)
    exact h.2 hx.2.1
  · intro e he r hr1 hr2 hpos h
    have hx : Entry G e := (hmem e he).1.mpr (by rw [hpos]; exact hE r hr1 hr2)
    exact h.2 hx.2.2
  · intro e he r hr hrk hpos hEnt
    have hr' : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrk, by
      have := (hmem e he).1.mp hEnt
      rwa [hpos] at this⟩
    have hne : S.Nonempty := ⟨r, hr'⟩
    have hle := S.min'_le r hr'
    simp only [hjdef, hne, ↓reduceDIte] at hr
    omega
  · intro e he r hr hrk hpos hExit
    by_cases hne : S.Nonempty
    · have hm := Finset.mem_filter.mp (S.min'_mem hne)
      simp only [hjdef, hne, ↓reduceDIte] at hr
      apply hlong (d + S.min' hne) (d + r) (by omega) (by omega) (by omega)
      refine ⟨?_, ?_⟩
      · have := hm.2
        rwa [show q + ((d + S.min' hne : ℕ) : ZMod k) + 1 =
          q + (d : ZMod k) + ((S.min' hne : ℕ) : ZMod k) + 1 by push_cast; ring]
      · have := (hmem e he).2.mp hExit
        rwa [hpos, show q + (d : ZMod k) + (r : ZMod k) = q + ((d + r : ℕ) : ZMod k) by
          push_cast; ring] at this
    · simp only [hjdef, hne, ↓reduceDIte] at hr
      omega

end CutValue

end BaseMonoidLattice
