/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.CenterGraph

/-!
# Factorized `k`-cycle values linear in the number of tuples

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values. A tuple is an
entry when it enters a heavy value (degree at least `4 w`) thin at its first value and fat at its
second (`Entry`), and an exit when it leaves a heavy value fat there and thin at its second
(`Exit`). A cycle's events record, at each position, whether its tuple in is an entry and its
tuple out an exit (`events`). The tuples matching an event pattern `ε` form a set
(`classSet`), and the cycles of `G` are the disjoint union, over the patterns, of the cycles of
these sets (`mem_cycles_classSet_iff`, `image_cycles_eq_biUnion`, `disjoint_classes`).

The listing value keeps one product of leaves per cycle set (`listVal`): valid, standing for the
cycles, of size at most `2 k + 2` per cycle plus one (`exp_listVal`, `valid_listVal`,
`size_listVal_le`); over two positions the cycles number at most the tuples (`card_cycles_two_le`).

A cut plan's value substitutes each window's arcs into a center value (`exists_cut_value`). With no
exit in the class the arcs are counted forward from each cut, at most `4 w` choices per step
(`card_arcsOver_le_fwd`); with every entry at a cut they are counted backward
(`card_arcsOver_le_bwd`); either way the windows carry at most `k (4 w + 1)^k |A|` arcs
(`sum_arcsOver_le`). Two cuts list the center directly (`exists_two_cut_value`); three or more
leave a shorter center cycle over the cut positions, valued in `exists_cut_value_of`.

One class is valued in `exists_class_value`: with no exit it is cut at `0` and `k / 2`; otherwise
at its entries, padded to two cuts, and three or more entries hand the center cycles to the
shorter-cycle value through the center chain graph of width `card (Pat k w)`. Summing the `4^k`
classes gives `exists_linBound`: for every `k ≥ 2` and width `w` some `C` bounds a factorized value
of the `k`-cycles of every width-`w` chain graph by `C (N + 1)`, `N` the number of tuples
(`LinBound`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

section Listing

variable {V : Type*} [DecidableEq V] [Fintype V] {k : ℕ} [NeZero k] (dom : V → ZMod k)

/-- The listing value: one product of leaves per cycle set. -/
noncomputable def listVal (A : Finset (V × V)) : FVal (V × V) :=
  FVal.sumOver ((cycles dom A).image tupleSet) (fun S => FVal.prodList (S.toList.map FVal.leaf))

variable {dom}

omit [DecidableEq V] [Fintype V] [NeZero k] in
/-- The tuples of a cycle set sit at distinct positions. -/
lemma injOn_dom_of_isCycSet {A X : Finset (V × V)} (hX : IsCycSet dom A X) :
    Set.InjOn (fun e : V × V => dom e.1) X := by
  intro e he f hf h
  obtain ⟨g, _, hgu⟩ := hX.2.1 (dom e.1)
  exact (hgu e ⟨he, rfl⟩).trans (hgu f ⟨hf, h.symm⟩).symm

lemma exp_listVal (A : Finset (V × V)) :
    (listVal dom A).exp = (cycles dom A).image tupleSet := by
  ext S
  unfold listVal
  rw [FVal.mem_exp_sumOver]
  constructor
  · rintro ⟨S', hS', hS⟩
    rw [FVal.exp_prodList_leaf, Finset.toList_toFinset, Finset.mem_singleton] at hS
    rw [hS]
    exact hS'
  · intro hS
    exact ⟨S, hS, by rw [FVal.exp_prodList_leaf, Finset.toList_toFinset, Finset.mem_singleton]⟩

lemma valid_listVal {A : Finset (V × V)} (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) :
    (listVal dom A).Valid (fun e : V × V => dom e.1) := by
  unfold listVal
  apply FVal.valid_sumOver
  · intro S hS
    apply FVal.valid_prodList_leaf
    have hinj := injOn_dom_of_isCycSet ((mem_image_tupleSet_iff hA).mp hS)
    exact List.Nodup.map_on (fun e he e' he' h => hinj (Finset.mem_toList.mp he)
      (Finset.mem_toList.mp he') h) S.nodup_toList
  · intro S _ S' _ h
    rw [FVal.exp_prodList_leaf, FVal.exp_prodList_leaf, Finset.toList_toFinset,
      Finset.toList_toFinset, Finset.disjoint_singleton]
    exact h

lemma size_listVal_le {A : Finset (V × V)} (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) :
    (listVal dom A).size ≤ (2 * k + 2) * (cycles dom A).card + 1 := by
  unfold listVal
  have hS : ∀ S ∈ (cycles dom A).image tupleSet,
      (FVal.prodList (S.toList.map FVal.leaf)).size ≤ 2 * k + 1 := by
    intro S hS
    have hinj := injOn_dom_of_isCycSet ((mem_image_tupleSet_iff hA).mp hS)
    have hk : S.card ≤ k := by
      calc S.card ≤ (Finset.univ : Finset (ZMod k)).card :=
            Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_univ _) hinj
        _ = k := by rw [Finset.card_univ, ZMod.card]
    calc (FVal.prodList (S.toList.map FVal.leaf)).size ≤ 2 * S.toList.length + 1 :=
          FVal.size_prodList_leaf_le _
      _ ≤ 2 * k + 1 := by rw [Finset.length_toList]; omega
  have himg : ((cycles dom A).image tupleSet).card ≤ (cycles dom A).card := Finset.card_image_le
  calc (FVal.sumOver ((cycles dom A).image tupleSet)
        (fun S => FVal.prodList (S.toList.map FVal.leaf))).size
      ≤ ((cycles dom A).image tupleSet).card + 1 +
          ∑ S ∈ (cycles dom A).image tupleSet, (FVal.prodList (S.toList.map FVal.leaf)).size :=
        FVal.size_sumOver_le _ _
    _ ≤ ((cycles dom A).image tupleSet).card + 1 +
          ∑ _S ∈ (cycles dom A).image tupleSet, (2 * k + 1) := by
        have := Finset.sum_le_sum hS
        omega
    _ ≤ (2 * k + 2) * (cycles dom A).card + 1 := by
        rw [Finset.sum_const, smul_eq_mul]
        have := Nat.mul_le_mul_right (2 * k + 1) himg
        nlinarith

/-- Over two positions a cycle is its two tuples' first values, so the cycles number at most the
tuples. -/
lemma card_cycles_two_le {dom2 : V → ZMod 2} (A : Finset (V × V)) :
    (cycles dom2 A).card ≤ A.card := by
  apply Finset.card_le_card_of_injOn (fun x => (x 0, x 1))
  · intro x hx
    have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2.2 0
    exact Finset.mem_coe.mpr (by simpa using hx')
  · intro x _ y _ hxy
    have h0 : x 0 = y 0 := (Prod.mk.inj hxy).1
    have h1 : x 1 = y 1 := (Prod.mk.inj hxy).2
    funext i
    fin_cases i
    · exact h0
    · exact h1

end Listing

section Classes

variable {V : Type*} [LinearOrder V] [Fintype V] {k w : ℕ} [NeZero k]
variable (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)

/-- A tuple entering a heavy value thin at its first value and fat at its second. -/
def Entry (e : V × V) : Prop := 4 * w ≤ G.deg e.2 ∧ ¬ G.FatOut e ∧ G.FatIn e

/-- A tuple leaving a heavy value fat there and thin at its second. -/
def Exit (e : V × V) : Prop := 4 * w ≤ G.deg e.1 ∧ G.FatOut e ∧ ¬ G.FatIn e

open Classical in
/-- The tuples matching the event pattern `ε`: an entry exactly where `ε` marks one at the second
value's position, and an exit exactly where it marks one at the first's. -/
noncomputable def classSet (ε : ZMod k → Bool × Bool) : Finset (V × V) :=
  G.E.filter (fun e => (Entry G e ↔ (ε (dom e.1 + 1)).1 = true) ∧
    (Exit G e ↔ (ε (dom e.1)).2 = true))

open Classical in
/-- A cycle's events: at each position whether its tuple in is an entry and its tuple out an
exit. -/
noncomputable def events (x : ZMod k → V) : ZMod k → Bool × Bool :=
  fun i => (decide (Entry G (x (i - 1), x i)), decide (Exit G (x i, x (i + 1))))

variable {G dom}

omit [Fintype V] [NeZero k] in
lemma classSet_subset (ε : ZMod k → Bool × Bool) : classSet G dom ε ⊆ G.E := by
  classical
  unfold classSet
  exact Finset.filter_subset _ _

/-- A cycle of `G` is a cycle of the class of its own events, and of no other. -/
lemma mem_cycles_classSet_iff (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) {x : ZMod k → V}
    (hx : x ∈ cycles dom G.E) (ε : ZMod k → Bool × Bool) :
    x ∈ cycles dom (classSet G dom ε) ↔ ε = events G x := by
  classical
  have hd := dom_of_mem_cycles hdom hx
  have hxE := (Finset.mem_filter.mp hx).2
  constructor
  · intro hxc
    have hxc' := (Finset.mem_filter.mp hxc).2.2
    funext i
    have hi := hxc' i
    have hi' := hxc' (i - 1)
    unfold classSet at hi hi'
    rw [Finset.mem_filter] at hi hi'
    rw [hd i] at hi
    rw [hd (i - 1), sub_add_cancel] at hi'
    unfold events
    apply Prod.ext
    · simp only
      by_cases h : Entry G (x (i - 1), x i)
      · rw [decide_eq_true h]
        exact hi'.2.1.mp h
      · rw [decide_eq_false h]
        cases hε : (ε i).1
        · rfl
        · exact absurd (hi'.2.1.mpr hε) h
    · simp only
      by_cases h : Exit G (x i, x (i + 1))
      · rw [decide_eq_true h]
        exact hi.2.2.mp h
      · rw [decide_eq_false h]
        cases hε : (ε i).2
        · rfl
        · exact absurd (hi.2.2.mpr hε) h
  · rintro rfl
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxE.1, fun i => ?_⟩
    unfold classSet
    rw [Finset.mem_filter]
    refine ⟨hxE.2 i, ?_, ?_⟩
    · simp only [events, hd i, add_sub_cancel_right, decide_eq_true_eq]
    · simp only [events, hd i, decide_eq_true_eq]

/-- The cycles of `G`, as tuple sets, are the disjoint union over event patterns of the classes'
cycles. -/
lemma image_cycles_eq_biUnion (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) :
    (cycles dom G.E).image tupleSet =
      Finset.univ.biUnion (fun ε => (cycles dom (classSet G dom ε)).image tupleSet) := by
  classical
  ext S
  rw [Finset.mem_image, Finset.mem_biUnion]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨events G x, Finset.mem_univ _, Finset.mem_image.mpr
      ⟨x, (mem_cycles_classSet_iff hdom hx _).mpr rfl, rfl⟩⟩
  · rintro ⟨ε, _, hS⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hS
    have hxc := (Finset.mem_filter.mp hx).2
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxc.1,
      fun i => classSet_subset ε (hxc.2 i)⟩, rfl⟩

/-- Distinct event patterns have disjoint classes of cycles. -/
lemma disjoint_classes (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) {ε ε' : ZMod k → Bool × Bool}
    (h : ε ≠ ε') : Disjoint ((cycles dom (classSet G dom ε)).image tupleSet)
      ((cycles dom (classSet G dom ε')).image tupleSet) := by
  classical
  rw [Finset.disjoint_left]
  intro S hS hS'
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hS
  obtain ⟨x', hx', hxx⟩ := Finset.mem_image.mp hS'
  have hsub : ∀ ε, cycles dom (classSet G dom ε) ⊆ cycles dom G.E := by
    intro ε y hy
    have hyc := (Finset.mem_filter.mp hy).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyc.1, fun i => classSet_subset ε (hyc.2 i)⟩
  have hxE := hsub ε hx
  have hx'E := hsub ε' hx'
  have heq : x' = x := tupleSet_injOn hdom hx'E hxE hxx
  rw [heq] at hx'
  exact h (((mem_cycles_classSet_iff hdom hxE ε).mp hx).trans
    ((mem_cycles_classSet_iff hdom hxE ε').mp hx').symm)

end Classes

section Cut

variable {V : Type*} [DecidableEq V] [Fintype V] {k : ℕ} [NeZero k] {dom : V → ZMod k}
variable {m : ℕ} [NeZero m] (P : CutPlan k m) {A : Finset (V × V)}

/-- A tuple set cut by a plan: any value of its center cycles, with each pair's fiber substituted,
stands for its cycles, at size at most twice the center value's plus `2 k + 2` per arc set over the
windows. -/
theorem exists_cut_value (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) {t' : FVal (V × V)}
    (ht' : t'.Valid (fun b : V × V => cdom dom P b.1))
    (hexp : t'.exp = (cycles (cdom dom P) (centerE dom P A)).image tupleSet) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom A).image tupleSet ∧
      t.size ≤ 2 * t'.size + (2 * k + 2) * ∑ s, (arcsOver dom P A s).card :=
  ⟨FVal.subst (fiber dom P A) t', valid_subst_fiber ht', exp_subst_fiber hA ht' hexp,
    (size_subst_fiber_le t').trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ sum_card_arcSets_le) _)⟩

omit [DecidableEq V] [NeZero k] in
/-- The center pairs number at most the arc sets over the windows. -/
lemma card_centerE_le (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) :
    (centerE dom P A).card ≤ ∑ s, (arcsOver dom P A s).card := by
  calc (centerE dom P A).card = ∑ _b ∈ centerE dom P A, 1 := by rw [Finset.card_eq_sum_ones]
    _ ≤ ∑ b ∈ centerE dom P A, (arcSets dom P A (cdom dom P b.1) b.1 b.2).card := by
        apply Finset.sum_le_sum
        intro b hb
        obtain ⟨t, X, hX⟩ := mem_centerE.mp hb
        have ht : cdom dom P b.1 = t := cdom_eq (dom_of_isArcFrom hA (mem_arcSets.mp hX)).1.symm
        rw [ht]
        exact Finset.card_pos.mpr ⟨X, hX⟩
    _ ≤ ∑ b : V × V, (arcSets dom P A (cdom dom P b.1) b.1 b.2).card :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ ∑ s, (arcsOver dom P A s).card := sum_card_arcSets_le

omit [DecidableEq V] [Fintype V] [NeZero k] [NeZero m] in
lemma arcsOver_eq (s : ZMod m) : arcsOver dom P A s = arcsFrom dom A (P.c s) (P.len s) := rfl

end Cut

section Bounds

variable {V : Type*} [LinearOrder V] [Fintype V] {k w : ℕ} [NeZero k]
variable {G : ChainGraph V (ZMod k) w} {dom : V → ZMod k} {m : ℕ} (P : CutPlan k m)
variable {A : Finset (V × V)}

omit [Fintype V] in
/-- With no exit among its tuples, a tuple set's arc sets over a window number at most
`(4 w)^(len - 1) |A|`, counted from their first tuple. -/
lemma card_arcsOver_le_fwd (hAE : A ⊆ G.E) (hno : ∀ e ∈ A, ¬ Exit G e) (s : ZMod m) :
    (arcsOver dom P A s).card ≤ (4 * w) ^ (P.len s - 1) * A.card := by
  rw [arcsOver_eq]
  apply card_arcsFrom_le_fwd A (P.c s) (P.len s) (P.len_pos s) (P.len_le s)
  intro j _ _ v
  have h := G.card_out_cheap4_le (A.filter (fun e => dom e.1 = P.c s + (j : ZMod k)))
    ((Finset.filter_subset _ _).trans hAE)
    (fun e he => hno e (Finset.mem_filter.mp he).1) v
  rwa [Finset.filter_filter] at h

omit [Fintype V] in
/-- When every entry of a tuple set enters a cut, its arc sets over a window number at most
`(4 w)^(len - 1) |A|`, counted from their last tuple: every earlier tuple enters a position
strictly inside the window, which is no cut. -/
lemma card_arcsOver_le_bwd (hAE : A ⊆ G.E) (hent : ∀ e ∈ A, Entry G e → ∃ t, dom e.1 + 1 = P.c t)
    (s : ZMod m) : (arcsOver dom P A s).card ≤ (4 * w) ^ (P.len s - 1) * A.card := by
  rw [arcsOver_eq]
  apply card_arcsFrom_le A (P.len s) (P.c s) (P.len_pos s) (P.len_le s)
  intro j hj v
  have hcheap : ∀ e ∈ A.filter (fun e => dom e.1 = P.c s + (j : ZMod k)),
      ¬ (4 * w ≤ G.deg e.2 ∧ ¬ G.FatOut e ∧ G.FatIn e) := by
    intro e he hE
    obtain ⟨heA, hpos⟩ := Finset.mem_filter.mp he
    obtain ⟨t, ht⟩ := hent e heA hE
    apply P.not_cut_of_lt (t := s) (t' := t) (r := j + 1) (by omega) hj
    rw [Nat.cast_succ, ← add_assoc, ← hpos, ht]
  have h := G.card_into_cheap_le (A.filter (fun e => dom e.1 = P.c s + (j : ZMod k)))
    ((Finset.filter_subset _ _).trans hAE) hcheap v
  rwa [Finset.filter_filter] at h

end Bounds

section TwoCuts

variable {V : Type*} [DecidableEq V] [Fintype V] {k : ℕ} [NeZero k] {dom : V → ZMod k}
variable {A : Finset (V × V)}

/-- Cut into two windows, a tuple set's cycles have a value of size at most `2 k + 14` per arc set
over the windows, plus two: the center cycles, over two positions, are listed. -/
theorem exists_two_cut_value (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) {m : ℕ} [NeZero m]
    (hm : m = 2) (P : CutPlan k m) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom A).image tupleSet ∧
      t.size ≤ (2 * k + 14) * ∑ s, (arcsOver dom P A s).card + 2 := by
  subst hm
  have hdom' : ∀ b ∈ centerE dom P A, cdom dom P b.2 = cdom dom P b.1 + 1 :=
    fun b hb => cdom_centerE hA hb
  obtain ⟨t, hv, he, hs⟩ := exists_cut_value P hA (valid_listVal hdom') (exp_listVal _)
  refine ⟨t, hv, he, hs.trans ?_⟩
  have h1 := size_listVal_le hdom'
  have h2 := card_cycles_two_le (dom2 := cdom dom P) (centerE dom P A)
  have h3 := card_centerE_le P hA
  set S := ∑ s, (arcsOver dom P A s).card
  have h4 : (listVal (cdom dom P) (centerE dom P A)).size ≤ 6 * S + 1 := by
    calc _ ≤ (2 * 2 + 2) * (cycles (cdom dom P) (centerE dom P A)).card + 1 := h1
      _ ≤ 6 * S + 1 := by omega
  nlinarith

/-- Cut into `m` windows, given a value of the center cycles of size at most `C` per center pair
plus `C`, a tuple set's cycles have a value of size at most `2 C + 2 k + 2` per arc set over the
windows, plus `2 C`. -/
theorem exists_cut_value_of {m : ℕ} [NeZero m] (P : CutPlan k m)
    (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) {C : ℕ} {t' : FVal (V × V)}
    (ht' : t'.Valid (fun b : V × V => cdom dom P b.1))
    (hexp : t'.exp = (cycles (cdom dom P) (centerE dom P A)).image tupleSet)
    (hsize : t'.size ≤ C * ((centerE dom P A).card + 1)) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom A).image tupleSet ∧
      t.size ≤ (2 * C + 2 * k + 2) * ∑ s, (arcsOver dom P A s).card + 2 * C := by
  obtain ⟨t, hv, he, hs⟩ := exists_cut_value P hA ht' hexp
  refine ⟨t, hv, he, hs.trans ?_⟩
  have h3 := card_centerE_le P hA
  set S := ∑ s, (arcsOver dom P A s).card
  have h4 : t'.size ≤ C * (S + 1) := hsize.trans (Nat.mul_le_mul_left _ (by omega))
  nlinarith

end TwoCuts

section Main

/-- The size constant of one class, given the constant `Cm` of the shorter center cycles. -/
def classConst (k w Cm : ℕ) : ℕ := (2 * Cm + 2 * k + 14) * (k * (4 * w + 1) ^ k) + 2 * Cm + 2

/-- A bound `a S + b` with `a ≤ 2 Cm + 2 k + 14`, `b ≤ 2 Cm + 2` and `S ≤ k (4 w + 1)^k N` is at
most `classConst k w Cm (N + 1)`. -/
lemma le_classConst_mul {k w Cm S N a b : ℕ} (ha : a ≤ 2 * Cm + 2 * k + 14)
    (hb : b ≤ 2 * Cm + 2) (hS : S ≤ k * (4 * w + 1) ^ k * N) :
    a * S + b ≤ classConst k w Cm * (N + 1) := by
  unfold classConst
  generalize k * (4 * w + 1) ^ k = K at hS ⊢
  have h1 : a * S ≤ (2 * Cm + 2 * k + 14) * (K * N) := Nat.mul_le_mul ha hS
  have e : ((2 * Cm + 2 * k + 14) * K + 2 * Cm + 2) * (N + 1) =
      (2 * Cm + 2 * k + 14) * (K * N) + (2 * Cm + 2) * N + (2 * Cm + 2 * k + 14) * K +
        (2 * Cm + 2) := by ring
  rw [e]
  omega

variable {V : Type} [LinearOrder V] [Fintype V] {k w : ℕ} [NeZero k]

omit [LinearOrder V] [Fintype V] in
/-- The arc sets over a plan's windows, each at most `(4 w)^(len - 1) |A|`, number at most
`k (4 w + 1)^k |A|`. -/
lemma sum_arcsOver_le {dom : V → ZMod k} {A : Finset (V × V)} {m : ℕ} [NeZero m]
    (P : CutPlan k m) (hb : ∀ s, (arcsOver dom P A s).card ≤ (4 * w) ^ (P.len s - 1) * A.card) :
    ∑ s, (arcsOver dom P A s).card ≤ k * (4 * w + 1) ^ k * A.card := by
  have hm : m ≤ k := by
    have h := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (ZMod m)))
      (t := (Finset.univ : Finset (ZMod k))) P.c (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ hab => P.c_injective hab)
    simpa [ZMod.card] using h
  calc ∑ s, (arcsOver dom P A s).card ≤ ∑ _s : ZMod m, (4 * w + 1) ^ k * A.card := by
        apply Finset.sum_le_sum
        intro s _
        refine (hb s).trans (Nat.mul_le_mul_right _ ?_)
        calc (4 * w) ^ (P.len s - 1) ≤ (4 * w + 1) ^ (P.len s - 1) :=
              Nat.pow_le_pow_left (by omega) _
          _ ≤ (4 * w + 1) ^ k := Nat.pow_le_pow_right (by omega) (by have := P.len_le s; omega)
    _ = m * ((4 * w + 1) ^ k * A.card) := by rw [Finset.sum_const, Finset.card_univ, ZMod.card,
          smul_eq_mul]
    _ ≤ k * (4 * w + 1) ^ k * A.card := by rw [mul_assoc]; exact Nat.mul_le_mul_right _ hm

/-- One class's value: its cycles cut at its entries, padded to two cuts, with the shorter center
cycles valued by `hIH`. -/
theorem exists_class_value (hk : 2 ≤ k) (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (ε : ZMod k → Bool × Bool) {Cm : ℕ}
    (hIH : ∀ m, 3 ≤ m → m < k → ∀ [NeZero m]
      (G' : ChainGraph V (ZMod m) (Fintype.card (Pat k w))) (dom' : V → ZMod m),
      (∀ e ∈ G'.E, dom' e.2 = dom' e.1 + 1) → (∀ e ∈ G'.E, G'.rel e = dom' e.1) →
      ∃ t' : FVal (V × V), t'.Valid (fun e : V × V => dom' e.1) ∧
        t'.exp = (cycles dom' G'.E).image tupleSet ∧ t'.size ≤ Cm * (G'.E.card + 1)) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (classSet G dom ε)).image tupleSet ∧
      t.size ≤ classConst k w Cm * (G.E.card + 1) := by
  classical
  set A := classSet G dom ε with hAdef
  have hAE : A ⊆ G.E := classSet_subset ε
  have hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1 := fun e he => hdom e (hAE he)
  have hAc : A.card ≤ G.E.card := Finset.card_le_card hAE
  have hmemA : ∀ e ∈ A, (Entry G e ↔ (ε (dom e.1 + 1)).1 = true) ∧
      (Exit G e ↔ (ε (dom e.1)).2 = true) := fun e he => (Finset.mem_filter.mp he).2
  have hC2 : 2 ≤ classConst k w Cm := by unfold classConst; omega
  have hhalf : ((k / 2 : ℕ) : ZMod k) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  have hpair : ∀ s : ZMod k, s ≠ s + ((k / 2 : ℕ) : ZMod k) := by
    intro s h
    apply hhalf
    have := congrArg (· - s) h
    simpa using this.symm
  have htwo : ∀ C : Finset (ZMod k), C.card = 2 → (∀ (P : CutPlan k C.card) (s : ZMod C.card),
      (∀ i, i ∈ C ↔ ∃ t, P.c t = i) →
        (arcsOver dom P A s).card ≤ (4 * w) ^ (P.len s - 1) * A.card) →
      ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
        t.exp = (cycles dom A).image tupleSet ∧ t.size ≤ classConst k w Cm * (G.E.card + 1) := by
    intro C hC hb
    have : NeZero C.card := ⟨by omega⟩
    obtain ⟨P, hP⟩ := exists_cutPlan C
    obtain ⟨t, hv, he, hs⟩ := exists_two_cut_value hA hC P
    refine ⟨t, hv, he, hs.trans ?_⟩
    have h1 := sum_arcsOver_le P (fun s => hb P s hP)
    have h2 : k * (4 * w + 1) ^ k * A.card ≤ k * (4 * w + 1) ^ k * G.E.card :=
      Nat.mul_le_mul_left _ hAc
    exact le_classConst_mul (by omega) (by omega) (h1.trans h2)
  by_cases hempty : cycles dom A = ∅
  · refine ⟨FVal.zero, trivial, by rw [hempty]; rfl, ?_⟩
    rw [FVal.size_zero]
    nlinarith
  by_cases hnoexit : ∀ i, (ε i).2 = false
  · apply htwo {0, ((k / 2 : ℕ) : ZMod k)} (Finset.card_pair (by simpa using hpair 0))
    intro P s _
    exact card_arcsOver_le_fwd P hAE (fun e he hE => by
      have := (hmemA e he).2.mp hE
      rw [hnoexit] at this
      exact Bool.false_ne_true this) s
  set entries := (Finset.univ : Finset (ZMod k)).filter (fun i => (ε i).1 = true) with hent
  have hcut : ∀ C : Finset (ZMod k), entries ⊆ C → ∀ {m : ℕ} (P : CutPlan k m),
      (∀ i, i ∈ C ↔ ∃ t, P.c t = i) → ∀ e ∈ A, Entry G e → ∃ t, dom e.1 + 1 = P.c t := by
    intro C hEC m P hP e he hE
    have hin : dom e.1 + 1 ∈ entries :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmemA e he).1.mp hE⟩
    obtain ⟨t, ht⟩ := (hP _).mp (hEC hin)
    exact ⟨t, ht.symm⟩
  by_cases h2 : 2 ≤ entries.card
  · by_cases h3 : entries.card = 2
    · apply htwo entries h3
      intro P s hP
      exact card_arcsOver_le_bwd P hAE (hcut entries (Finset.Subset.refl _) P hP) s
    · have h3' : 3 ≤ entries.card := by omega
      have hlt : entries.card < k := by
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
        have hxE : x ∈ cycles dom G.E := by
          have hxc := (Finset.mem_filter.mp hx).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxc.1, fun i => hAE (hxc.2 i)⟩
        have hev := (mem_cycles_classSet_iff hdom hxE ε).mp hx
        push Not at hnoexit
        obtain ⟨j, hj⟩ := hnoexit
        have hjt : (ε j).2 = true := by simpa using hj
        have hnot : j + 1 ∉ entries := by
          intro hin
          have h1 := (Finset.mem_filter.mp hin).2
          rw [hev] at h1 hjt
          simp only [events, add_sub_cancel_right, decide_eq_true_eq] at h1 hjt
          exact h1.2.1 hjt.2.1
        have hss : entries ⊂ Finset.univ :=
          Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h => hnot (h ▸
            Finset.mem_univ _)⟩
        have := Finset.card_lt_card hss
        rwa [Finset.card_univ, ZMod.card] at this
      have : NeZero entries.card := ⟨by omega⟩
      obtain ⟨P, hP⟩ := exists_cutPlan entries
      have hcheap : ∀ e ∈ A, (∀ t, dom e.1 + 1 ≠ P.c t) →
          ¬ (4 * w ≤ G.deg e.2 ∧ ¬ G.FatOut e ∧ G.FatIn e) := by
        intro e he hnc hE
        obtain ⟨t, ht⟩ := hcut entries (Finset.Subset.refl _) P hP e he hE
        exact hnc t ht
      obtain ⟨t', hv', he', hs'⟩ := hIH entries.card h3' hlt
        (centerGraph (G := G) hA hrel hAE hcheap) (cdom dom P)
        (fun e he => cdom_centerE hA he) (fun e _ => rfl)
      obtain ⟨t, hv, he, hs⟩ := exists_cut_value_of P hA hv' he' hs'
      refine ⟨t, hv, he, hs.trans ?_⟩
      have h1 := sum_arcsOver_le P (fun s => card_arcsOver_le_bwd P hAE
        (hcut entries (Finset.Subset.refl _) P hP) s)
      have h2' : k * (4 * w + 1) ^ k * A.card ≤ k * (4 * w + 1) ^ k * G.E.card :=
        Nat.mul_le_mul_left _ hAc
      exact le_classConst_mul (by omega) (by omega) (h1.trans h2')
  · set s0 : ZMod k := if h : entries.Nonempty then h.choose else 0 with hs0
    have hsub : entries ⊆ {s0, s0 + ((k / 2 : ℕ) : ZMod k)} := by
      intro i hi
      have hne : entries.Nonempty := ⟨i, hi⟩
      have hs0e : s0 = hne.choose := by rw [hs0, dite_eq_left hne]
      have hle : entries.card ≤ 1 := by omega
      have := Finset.card_le_one.mp hle i hi hne.choose hne.choose_spec
      rw [Finset.mem_insert]
      exact Or.inl (this.trans hs0e.symm)
    apply htwo {s0, s0 + ((k / 2 : ℕ) : ZMod k)} (Finset.card_pair (hpair s0))
    intro P s hP
    exact card_arcsOver_le_bwd P hAE (hcut _ hsub P hP) s

end Main

section Linear

/-- The `k`-cycles of every width-`w` chain graph over positions `ZMod k` have a factorized value
of size at most `C (N + 1)`, `N` the number of tuples. -/
def LinBound (k w C : ℕ) [NeZero k] : Prop :=
  ∀ (V : Type) [LinearOrder V] [Fintype V] (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k),
    (∀ e ∈ G.E, dom e.2 = dom e.1 + 1) → (∀ e ∈ G.E, G.rel e = dom e.1) →
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom G.E).image tupleSet ∧ t.size ≤ C * (G.E.card + 1)

/-- Factorized `k`-cycle values are linear in the number of tuples at every fixed width: for
every `k ≥ 2` and width `w` some `C` bounds them by `C (N + 1)`. By strong induction on `k`, each
event class is valued by `exists_class_value`, with the shorter center cycles valued at width
`card (Pat k w)`, and the `4^k` classes are summed. -/
theorem exists_linBound (k : ℕ) : ∀ [NeZero k], 2 ≤ k → ∀ w : ℕ, ∃ C : ℕ, LinBound k w C := by
  induction k using Nat.strong_induction_on with
  | _ k IH =>
  intro _ hk w
  classical
  have hc : ∀ m, ∃ c : ℕ, 3 ≤ m → m < k → ∀ [NeZero m],
      LinBound m (Fintype.card (Pat k w)) c := by
    intro m
    by_cases hm : 3 ≤ m ∧ m < k
    · have : NeZero m := ⟨by omega⟩
      obtain ⟨c, hc⟩ := IH m hm.2 (by omega) (Fintype.card (Pat k w))
      exact ⟨c, fun _ _ => hc⟩
    · exact ⟨0, fun h3 hlt => absurd ⟨h3, hlt⟩ hm⟩
  choose c hc using hc
  set Cm := ∑ m ∈ Finset.range k, c m with hCm
  refine ⟨4 ^ k + 1 + 4 ^ k * classConst k w Cm, ?_⟩
  intro V _ _ G dom hdom hrel
  have hIH : ∀ m, 3 ≤ m → m < k → ∀ [NeZero m]
      (G' : ChainGraph V (ZMod m) (Fintype.card (Pat k w))) (dom' : V → ZMod m),
      (∀ e ∈ G'.E, dom' e.2 = dom' e.1 + 1) → (∀ e ∈ G'.E, G'.rel e = dom' e.1) →
      ∃ t' : FVal (V × V), t'.Valid (fun e : V × V => dom' e.1) ∧
        t'.exp = (cycles dom' G'.E).image tupleSet ∧ t'.size ≤ Cm * (G'.E.card + 1) := by
    intro m h3 hlt _ G' dom' h1 h2
    obtain ⟨t', hv, he, hs⟩ := hc m h3 hlt V G' dom' h1 h2
    refine ⟨t', hv, he, hs.trans (Nat.mul_le_mul_right _ ?_)⟩
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hlt)
  choose f hfv hfe hfs using fun ε => exists_class_value hk G dom hdom hrel ε hIH
  have hcard : (Finset.univ : Finset (ZMod k → Bool × Bool)).card = 4 ^ k := by
    simp [ZMod.card]
  refine ⟨FVal.sumOver Finset.univ f, ?_, ?_, (FVal.size_sumOver_le _ _).trans ?_⟩
  · refine FVal.valid_sumOver (fun ε _ => hfv ε) (fun ε _ ε' _ h => ?_)
    rw [hfe ε, hfe ε']
    exact disjoint_classes hdom h
  · rw [image_cycles_eq_biUnion hdom]
    ext S
    rw [FVal.mem_exp_sumOver, Finset.mem_biUnion]
    simp only [hfe, Finset.mem_univ, true_and]
  · have hsum : ∑ ε, (f ε).size ≤ 4 ^ k * (classConst k w Cm * (G.E.card + 1)) := by
      calc ∑ ε, (f ε).size ≤ ∑ _ε : ZMod k → Bool × Bool, classConst k w Cm * (G.E.card + 1) :=
            Finset.sum_le_sum (fun ε _ => hfs ε)
        _ = 4 ^ k * (classConst k w Cm * (G.E.card + 1)) := by
            rw [Finset.sum_const, hcard, smul_eq_mul]
    rw [hcard]
    generalize ∑ ε, (f ε).size = s at hsum ⊢
    generalize classConst k w Cm = Q at hsum ⊢
    generalize G.E.card = N at hsum ⊢
    generalize 4 ^ k = X at hsum ⊢
    have e : (X + 1 + X * Q) * (N + 1) = X + 1 + X * (Q * (N + 1)) + (X + 1) * N := by ring
    rw [e]
    omega

end Linear

end CutValue

end BaseMonoidLattice
