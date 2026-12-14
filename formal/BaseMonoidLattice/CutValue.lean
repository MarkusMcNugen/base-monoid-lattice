/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.FVal

/-!
# Cycles cut into arcs

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values. A `k`-cycle of
a tuple set `A` is a value per position `ZMod k`, the first in domain 0, each joined to the next by
a tuple of `A` (`cycles`). Read as a set of tuples (`tupleSet`) it is a cycle set
(`IsCycSet`): tuples of `A`, exactly one at each position, each starting where the one at the
position before ends; and every cycle set is the tuple set of exactly one cycle
(`mem_image_tupleSet_iff`, `tupleSet_injOn`). Positions are read off a tuple's first value, and
each tuple of `A` steps one position forward.

A cut plan (`CutPlan`) splits the positions into `m` windows, each a run of consecutive positions
starting at a cut. An arc set over a window holds exactly one tuple of `A` at each of its positions
and none elsewhere, each starting where the one before ends (`IsArcSet`); its start and end are
the values at the window's two cuts. A cycle set cut at the windows gives one arc set per window
(`isArcSet_restrict`), and arc sets whose ends meet at the cuts glue into a cycle set
(`isCycSet_biUnion`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

variable {V : Type*} {k : ℕ} (dom : V → ZMod k)

/-- The cycles of `A`: a value per position, the first in domain 0, each joined to the next by a
tuple of `A`. -/
def cycles [DecidableEq V] [NeZero k] [Fintype V] (A : Finset (V × V)) : Finset (ZMod k → V) :=
  Finset.univ.filter (fun x => dom (x 0) = 0 ∧ ∀ i, (x i, x (i + 1)) ∈ A)

/-- The tuples of a cycle. -/
def tupleSet [DecidableEq V] [NeZero k] (x : ZMod k → V) : Finset (V × V) :=
  Finset.univ.image (fun i => (x i, x (i + 1)))

/-- A cycle set of `A`: tuples of `A`, exactly one at each position, each starting where the one at
the position before ends. -/
def IsCycSet (A X : Finset (V × V)) : Prop :=
  X ⊆ A ∧ (∀ i : ZMod k, ∃! e, e ∈ X ∧ dom e.1 = i) ∧
    ∀ e ∈ X, ∀ e' ∈ X, dom e'.1 = dom e.1 + 1 → e'.1 = e.2

/-- An arc set over the positions `W`: tuples of `A`, exactly one at each position of `W` and none
elsewhere, each starting where the one at the position before ends. -/
def IsArcSet (A : Finset (V × V)) (W : Finset (ZMod k)) (X : Finset (V × V)) : Prop :=
  X ⊆ A ∧ (∀ i ∈ W, ∃! e, e ∈ X ∧ dom e.1 = i) ∧ (∀ e ∈ X, dom e.1 ∈ W) ∧
    ∀ e ∈ X, ∀ e' ∈ X, dom e'.1 = dom e.1 + 1 → e'.1 = e.2

variable {dom}

section Cycles

variable [DecidableEq V] [NeZero k]

/-- The values of a cycle of `A` lie in their positions' domains. -/
lemma dom_of_mem_cycles [Fintype V] {A : Finset (V × V)} (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1)
    {x : ZMod k → V} (hx : x ∈ cycles dom A) (i : ZMod k) : dom (x i) = i := by
  have hx' := (Finset.mem_filter.mp hx).2
  have hn : ∀ n : ℕ, dom (x n) = n := by
    intro n
    induction n with
    | zero => simpa using hx'.1
    | succ n ih =>
        have h := hA _ (hx'.2 n)
        rw [Nat.cast_succ, h, ih]
  have := hn i.val
  rwa [ZMod.natCast_zmod_val] at this

/-- A cycle's tuple set is a cycle set. -/
lemma isCycSet_tupleSet [Fintype V] {A : Finset (V × V)} (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1)
    {x : ZMod k → V} (hx : x ∈ cycles dom A) : IsCycSet dom A (tupleSet x) := by
  have hx' := (Finset.mem_filter.mp hx).2
  have hd := dom_of_mem_cycles hA hx
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    exact hx'.2 i
  · intro i
    refine ⟨(x i, x (i + 1)), ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hd i⟩, ?_⟩
    rintro e ⟨he, hei⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
    simp only at hei
    rw [hd j] at hei
    rw [hei]
  · intro e he e' he' hee
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he'
    simp only at hee ⊢
    rw [hd i, hd j] at hee
    rw [hee]

/-- A cycle set is the tuple set of a cycle: the cycle reads, at each position, the first value of
the set's tuple there. -/
lemma exists_of_isCycSet [Fintype V] {A X : Finset (V × V)} (hX : IsCycSet dom A X) :
    ∃ x ∈ cycles dom A, tupleSet x = X := by
  classical
  obtain ⟨hXA, huniq, hlink⟩ := hX
  choose g hg hguniq using huniq
  set x : ZMod k → V := fun i => (g i).1 with hxdef
  have hgx : ∀ i, (g i) = (x i, x (i + 1)) := by
    intro i
    have hstep : (g (i + 1)).1 = (g i).2 :=
      hlink (g i) (hg i).1 (g (i + 1)) (hg (i + 1)).1 (by rw [(hg i).2, (hg (i + 1)).2])
    exact Prod.ext rfl hstep.symm
  have hmem : ∀ i, (x i, x (i + 1)) ∈ X := fun i => hgx i ▸ (hg i).1
  refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun i => hXA (hmem i)⟩, ?_⟩
  · exact (hg 0).2
  · ext e
    constructor
    · intro he
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
      exact hmem i
    · intro he
      have hi := hguniq (dom e.1) e ⟨he, rfl⟩
      exact Finset.mem_image.mpr ⟨dom e.1, Finset.mem_univ _, (hgx (dom e.1)).symm.trans hi.symm⟩

/-- Read as tuple sets, the cycles of `A` are exactly its cycle sets. -/
lemma mem_image_tupleSet_iff [Fintype V] {A : Finset (V × V)}
    (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) {X : Finset (V × V)} :
    X ∈ (cycles dom A).image tupleSet ↔ IsCycSet dom A X := by
  constructor
  · intro hX
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hX
    exact isCycSet_tupleSet hA hx
  · intro hX
    obtain ⟨x, hx, hxX⟩ := exists_of_isCycSet hX
    exact Finset.mem_image.mpr ⟨x, hx, hxX⟩

/-- Distinct cycles have distinct tuple sets. -/
lemma tupleSet_injOn [Fintype V] {A : Finset (V × V)} (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) :
    Set.InjOn tupleSet (cycles dom A : Set (ZMod k → V)) := by
  intro x hx y hy hxy
  have hdx := dom_of_mem_cycles hA (Finset.mem_coe.mp hx)
  have hdy := dom_of_mem_cycles hA (Finset.mem_coe.mp hy)
  funext i
  have hmem : (x i, x (i + 1)) ∈ tupleSet y :=
    hxy ▸ Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
  have hji : j = i := by
    have := congrArg (fun e => dom e.1) hj
    simp only at this
    rw [hdy j, hdx i] at this
    exact this
  rw [hji] at hj
  exact (Prod.mk.inj hj).1.symm

end Cycles

/-- A cyclic plan of `m` windows: window `t` starts at the cut `c t` and runs for `len t ≥ 1`
positions up to the next cut, and every position lies in exactly one window at exactly one offset.
-/
structure CutPlan (k m : ℕ) where
  c : ZMod m → ZMod k
  len : ZMod m → ℕ
  len_pos : ∀ t, 0 < len t
  next : ∀ t, c t + (len t : ZMod k) = c (t + 1)
  part : ∀ i : ZMod k, ∃! p : ZMod m × ℕ, p.2 < len p.1 ∧ c p.1 + (p.2 : ZMod k) = i

namespace CutPlan

variable {m : ℕ} (P : CutPlan k m)

/-- The positions of window `t`. -/
def window (t : ZMod m) : Finset (ZMod k) :=
  (Finset.range (P.len t)).image (fun r : ℕ => P.c t + (r : ZMod k))

lemma mem_window {t : ZMod m} {i : ZMod k} :
    i ∈ P.window t ↔ ∃ r < P.len t, P.c t + (r : ZMod k) = i := by
  unfold window
  simp only [Finset.mem_image, Finset.mem_range]

lemma cut_mem_window (t : ZMod m) : P.c t ∈ P.window t :=
  P.mem_window.mpr ⟨0, P.len_pos t, by simp⟩

/-- Distinct windows share no position. -/
lemma window_disjoint {t t' : ZMod m} (h : t ≠ t') : Disjoint (P.window t) (P.window t') := by
  rw [Finset.disjoint_left]
  intro i hi hi'
  obtain ⟨r, hr, hri⟩ := P.mem_window.mp hi
  obtain ⟨r', hr', hri'⟩ := P.mem_window.mp hi'
  obtain ⟨p, _, hp⟩ := P.part i
  have h1 := hp (t, r) ⟨hr, hri⟩
  have h2 := hp (t', r') ⟨hr', hri'⟩
  exact h (congrArg Prod.fst (h1.trans h2.symm))

/-- Every position lies in some window. -/
lemma exists_window (i : ZMod k) : ∃ t, i ∈ P.window t := by
  obtain ⟨p, ⟨hp1, hp2⟩, _⟩ := P.part i
  exact ⟨p.1, P.mem_window.mpr ⟨p.2, hp1, hp2⟩⟩

/-- The cuts are distinct. -/
lemma c_injective : Function.Injective P.c := by
  intro t t' h
  by_contra hne
  exact Finset.disjoint_left.mp (P.window_disjoint hne) (P.cut_mem_window t)
    (h ▸ P.cut_mem_window t')

/-- The position before the next cut is the last of window `t`. -/
lemma pred_cut_mem_window (t : ZMod m) : P.c (t + 1) - 1 ∈ P.window t := by
  refine P.mem_window.mpr ⟨P.len t - 1, by have := P.len_pos t; omega, ?_⟩
  rw [← P.next t]
  have h1 : 1 ≤ P.len t := P.len_pos t
  rw [Nat.cast_sub h1, Nat.cast_one]
  ring

/-- Leaving a window, a position steps to the next window's cut. -/
lemma cross {t t' : ZMod m} {i : ZMod k} (hi : i ∈ P.window t) (hi' : i + 1 ∈ P.window t')
    (h : t ≠ t') : t' = t + 1 ∧ i + 1 = P.c (t + 1) := by
  obtain ⟨r, hr, rfl⟩ := P.mem_window.mp hi
  by_cases hr1 : r + 1 < P.len t
  · have hin : P.c t + (r : ZMod k) + 1 ∈ P.window t :=
      P.mem_window.mpr ⟨r + 1, hr1, by rw [Nat.cast_succ, add_assoc]⟩
    exact absurd hi' (Finset.disjoint_left.mp (P.window_disjoint h) hin)
  · have hrl : r + 1 = P.len t := by omega
    have hcut : P.c t + (r : ZMod k) + 1 = P.c (t + 1) := by
      rw [← P.next t, ← hrl, Nat.cast_succ, add_assoc]
    refine ⟨?_, hcut⟩
    by_contra hne
    have hin : P.c t + (r : ZMod k) + 1 ∈ P.window (t + 1) := hcut ▸ P.cut_mem_window (t + 1)
    exact Finset.disjoint_left.mp (P.window_disjoint (Ne.symm hne)) hin hi'

end CutPlan

/-- A cycle set's tuples in a window form an arc set over it. -/
lemma isArcSet_restrict {A X : Finset (V × V)} (hX : IsCycSet dom A X) (W : Finset (ZMod k)) :
    IsArcSet dom A W (X.filter (fun e => dom e.1 ∈ W)) := by
  obtain ⟨hXA, huniq, hlink⟩ := hX
  refine ⟨(Finset.filter_subset _ _).trans hXA, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨e, ⟨he, hei⟩, heu⟩ := huniq i
    refine ⟨e, ⟨Finset.mem_filter.mpr ⟨he, hei ▸ hi⟩, hei⟩, ?_⟩
    rintro e' ⟨he', he'i⟩
    exact heu e' ⟨(Finset.mem_filter.mp he').1, he'i⟩
  · intro e he
    exact (Finset.mem_filter.mp he).2
  · intro e he e' he' h
    exact hlink e (Finset.mem_filter.mp he).1 e' (Finset.mem_filter.mp he').1 h

/-- Arc sets over the windows of a plan, linked wherever one position follows another, glue into a
cycle set. -/
lemma isCycSet_biUnion [DecidableEq V] {m : ℕ} [NeZero m] (P : CutPlan k m) {A : Finset (V × V)}
    (Y : ZMod m → Finset (V × V))
    (hY : ∀ t, IsArcSet dom A (P.window t) (Y t))
    (hlink : ∀ t t', ∀ e ∈ Y t, ∀ e' ∈ Y t', dom e'.1 = dom e.1 + 1 → e'.1 = e.2) :
    IsCycSet dom A (Finset.univ.biUnion Y) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    obtain ⟨t, _, het⟩ := Finset.mem_biUnion.mp he
    exact (hY t).1 het
  · intro i
    obtain ⟨t, hit⟩ := P.exists_window i
    obtain ⟨e, ⟨he, hei⟩, heu⟩ := (hY t).2.1 i hit
    refine ⟨e, ⟨Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, he⟩, hei⟩, ?_⟩
    rintro e' ⟨he', he'i⟩
    obtain ⟨t', _, he't⟩ := Finset.mem_biUnion.mp he'
    have hw : dom e'.1 ∈ P.window t' := (hY t').2.2.1 e' he't
    have htt : t' = t := by
      by_contra hne
      exact Finset.disjoint_left.mp (P.window_disjoint hne) hw (he'i ▸ hit)
    rw [htt] at he't
    exact heu e' ⟨he't, he'i⟩
  · intro e he e' he' h
    obtain ⟨t, _, het⟩ := Finset.mem_biUnion.mp he
    obtain ⟨t', _, he't⟩ := Finset.mem_biUnion.mp he'
    exact hlink t t' e het e' he't h

section Center

variable (dom) {m : ℕ} (P : CutPlan k m) (A : Finset (V × V))

/-- `X` is an arc set over window `t` from `u` at its cut to `u'` at the next cut. -/
def IsArcFrom (t : ZMod m) (u u' : V) (X : Finset (V × V)) : Prop :=
  IsArcSet dom A (P.window t) X ∧ (∃ e ∈ X, dom e.1 = P.c t ∧ e.1 = u) ∧
    ∃ e ∈ X, dom e.1 + 1 = P.c (t + 1) ∧ e.2 = u'

open Classical in
/-- The arc sets over window `t` from `u` to `u'`. -/
noncomputable def arcSets (t : ZMod m) (u u' : V) : Finset (Finset (V × V)) :=
  A.powerset.filter (fun X => IsArcFrom dom P A t u u' X)

open Classical in
/-- The window whose cut is a value's position (0 off the cuts). -/
noncomputable def cdom (u : V) : ZMod m :=
  if h : ∃ t, P.c t = dom u then h.choose else 0

open Classical in
/-- The center pairs: the two ends of an arc set over some window. -/
noncomputable def centerE [Fintype V] : Finset (V × V) :=
  Finset.univ.filter (fun b => ∃ t, (arcSets dom P A t b.1 b.2).Nonempty)

/-- The node of the arc sets from `b.1` to `b.2` over the window of `b.1`. -/
noncomputable def fiber [DecidableEq V] (b : V × V) : FVal (V × V) :=
  FVal.sumOver (arcSets dom P A (cdom dom P b.1) b.1 b.2)
    (fun X => FVal.prodList (X.toList.map FVal.leaf))

open Classical in
/-- The arc sets over window `t`, from any start to any end. -/
noncomputable def arcsOver (t : ZMod m) : Finset (Finset (V × V)) :=
  A.powerset.filter (fun X => IsArcSet dom A (P.window t) X)

variable {dom P A}

lemma mem_arcSets {t : ZMod m} {u u' : V} {X : Finset (V × V)} :
    X ∈ arcSets dom P A t u u' ↔ IsArcFrom dom P A t u u' X := by
  classical
  unfold arcSets
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.1.1, h⟩⟩

lemma cdom_eq {t : ZMod m} {u : V} (h : P.c t = dom u) : cdom dom P u = t := by
  classical
  have hex : ∃ t, P.c t = dom u := ⟨t, h⟩
  have key : ∀ h' : ∃ t, P.c t = dom u, h'.choose = t :=
    fun h' => P.c_injective (h'.choose_spec.trans h.symm)
  unfold cdom
  split_ifs
  exact key _

/-- An arc set from `u` to `u'` over window `t` starts in `t`'s cut and ends in the next. -/
lemma dom_of_isArcFrom (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) {t : ZMod m} {u u' : V}
    {X : Finset (V × V)} (hX : IsArcFrom dom P A t u u' X) :
    dom u = P.c t ∧ dom u' = P.c (t + 1) := by
  obtain ⟨hXA, _⟩ := hX.1
  obtain ⟨e, he, hed, rfl⟩ := hX.2.1
  obtain ⟨e', he', he'd, rfl⟩ := hX.2.2
  exact ⟨hed, (hA e' (hXA he')).trans he'd⟩

/-- An arc set over a window is nonempty. -/
lemma nonempty_of_isArcSet {t : ZMod m} {X : Finset (V × V)}
    (hX : IsArcSet dom A (P.window t) X) : X.Nonempty := by
  obtain ⟨e, ⟨he, _⟩, _⟩ := hX.2.1 (P.c t) (P.cut_mem_window t)
  exact ⟨e, he⟩

/-- The tuples of an arc set sit at distinct positions. -/
lemma injOn_dom_of_isArcSet {W : Finset (ZMod k)} {X : Finset (V × V)}
    (hX : IsArcSet dom A W X) : Set.InjOn (fun e : V × V => dom e.1) X := by
  intro e he e' he' h
  obtain ⟨f, _, hfu⟩ := hX.2.1 (dom e.1) (hX.2.2.1 e he)
  exact (hfu e ⟨he, rfl⟩).trans (hfu e' ⟨he', h.symm⟩).symm

/-- An arc set over one window has one start and one end. -/
lemma eq_of_isArcFrom {t : ZMod m} {u u' v v' : V} {X : Finset (V × V)}
    (hX : IsArcFrom dom P A t u u' X) (hY : IsArcFrom dom P A t v v' X) : u = v ∧ u' = v' := by
  obtain ⟨e, he, hed, he1⟩ := hX.2.1
  obtain ⟨f, hf, hfd, hf1⟩ := hY.2.1
  obtain ⟨e', he', he'd, he'2⟩ := hX.2.2
  obtain ⟨f', hf', hf'd, hf'2⟩ := hY.2.2
  have hinj := injOn_dom_of_isArcSet hX.1
  have h1 : e = f := hinj he hf (hed.trans hfd.symm)
  have h2 : e' = f' := hinj he' hf' (add_right_cancel (he'd.trans hf'd.symm))
  exact ⟨he1.symm.trans (h1 ▸ hf1), he'2.symm.trans (h2 ▸ hf'2)⟩

/-- An arc set lies over one window. -/
lemma eq_window_of_isArcSet {t t' : ZMod m} {X : Finset (V × V)}
    (hX : IsArcSet dom A (P.window t) X) (hY : IsArcSet dom A (P.window t') X) : t = t' := by
  by_contra hne
  obtain ⟨e, he⟩ := nonempty_of_isArcSet hX
  exact Finset.disjoint_left.mp (P.window_disjoint hne) (hX.2.2.1 e he) (hY.2.2.1 e he)

/-- The fiber of a pair stands for its arc sets. -/
lemma exp_fiber [DecidableEq V] (b : V × V) :
    (fiber dom P A b).exp = arcSets dom P A (cdom dom P b.1) b.1 b.2 := by
  ext X
  unfold fiber
  rw [FVal.mem_exp_sumOver]
  constructor
  · rintro ⟨Y, hY, hX⟩
    rw [FVal.exp_prodList_leaf, Finset.toList_toFinset, Finset.mem_singleton] at hX
    rw [hX]
    exact hY
  · intro hX
    refine ⟨X, hX, ?_⟩
    rw [FVal.exp_prodList_leaf, Finset.toList_toFinset, Finset.mem_singleton]

/-- A fiber is valid for the positions of its tuples. -/
lemma valid_fiber [DecidableEq V] (b : V × V) :
    (fiber dom P A b).Valid (fun e : V × V => dom e.1) := by
  unfold fiber
  apply FVal.valid_sumOver
  · intro X hX
    apply FVal.valid_prodList_leaf
    have hinj := injOn_dom_of_isArcSet (mem_arcSets.mp hX).1
    exact List.Nodup.map_on (fun e he e' he' h => hinj (Finset.mem_toList.mp he)
      (Finset.mem_toList.mp he') h) X.nodup_toList
  · intro X _ Y _ hXY
    rw [FVal.exp_prodList_leaf, FVal.exp_prodList_leaf, Finset.toList_toFinset,
      Finset.toList_toFinset, Finset.disjoint_singleton]
    exact hXY

lemma mem_centerE [Fintype V] {b : V × V} :
    b ∈ centerE dom P A ↔ ∃ t, (arcSets dom P A t b.1 b.2).Nonempty := by
  classical
  unfold centerE
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- A center pair steps from one cut's window to the next. -/
lemma cdom_centerE [Fintype V] (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) {b : V × V}
    (hb : b ∈ centerE dom P A) : cdom dom P b.2 = cdom dom P b.1 + 1 := by
  obtain ⟨t, X, hX⟩ := mem_centerE.mp hb
  obtain ⟨h1, h2⟩ := dom_of_isArcFrom hA (mem_arcSets.mp hX)
  rw [cdom_eq h1.symm, cdom_eq h2.symm]

/-- Each center pair's fiber is valid, its sets keep their positions in the window of the pair's
first value, and a set of two pairs' fibers with one window names one pair. -/
lemma valid_subst_fiber [DecidableEq V] {t' : FVal (V × V)}
    (ht' : t'.Valid (fun b : V × V => cdom dom P b.1)) :
    (FVal.subst (fiber dom P A) t').Valid (fun e : V × V => dom e.1) := by
  apply FVal.valid_subst P.window (fun b => valid_fiber b)
  · intro b X hX
    rw [exp_fiber, mem_arcSets] at hX
    intro i hi
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hi
    exact hX.1.2.2.1 e he
  · intro i j hij
    exact P.window_disjoint hij
  · intro b b' hbb X hX hX'
    rw [exp_fiber, mem_arcSets] at hX hX'
    rw [hbb] at hX
    obtain ⟨h1, h2⟩ := eq_of_isArcFrom hX hX'
    exact Prod.ext h1 h2
  · intro b X hX
    rw [exp_fiber, mem_arcSets] at hX
    exact nonempty_of_isArcSet hX.1
  · exact ht'

/-- Gluing the arc sets of a center cycle's pairs gives a cycle set, and every cycle set is so
glued: with a value standing for the center cycles, the fibers substituted stand for the cycles. -/
theorem exp_subst_fiber [DecidableEq V] [Fintype V] [NeZero k] [NeZero m]
    (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) {t' : FVal (V × V)}
    (ht' : t'.Valid (fun b : V × V => cdom dom P b.1))
    (hexp : t'.exp = (cycles (cdom dom P) (centerE dom P A)).image tupleSet) :
    (FVal.subst (fiber dom P A) t').exp = (cycles dom A).image tupleSet := by
  have hdom' : ∀ b ∈ centerE dom P A, cdom dom P b.2 = cdom dom P b.1 + 1 :=
    fun b hb => cdom_centerE hA hb
  ext X
  rw [FVal.mem_exp_subst _ ht', mem_image_tupleSet_iff hA]
  constructor
  · rintro ⟨S, hS, c, hc, rfl⟩
    rw [hexp] at hS
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hS
    have hyd := dom_of_mem_cycles hdom' hy
    set Y : ZMod m → Finset (V × V) := fun t => c (y t, y (t + 1)) with hYdef
    have hYa : ∀ t, IsArcFrom dom P A t (y t) (y (t + 1)) (Y t) := by
      intro t
      have h := hc (y t, y (t + 1)) (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)
      rw [exp_fiber, mem_arcSets] at h
      simp only at h
      rw [hyd t] at h
      exact h
    have hU : (tupleSet y).biUnion c = Finset.univ.biUnion Y := by
      unfold tupleSet
      rw [Finset.image_biUnion]
    rw [hU]
    apply isCycSet_biUnion P Y (fun t => (hYa t).1)
    intro t t' e he e' he' hee
    by_cases htt : t = t'
    · subst htt
      exact (hYa t).1.2.2.2 e he e' he' hee
    · have hw : dom e.1 ∈ P.window t := (hYa t).1.2.2.1 e he
      have hw' : dom e.1 + 1 ∈ P.window t' := hee ▸ (hYa t').1.2.2.1 e' he'
      obtain ⟨rfl, hcut⟩ := P.cross hw hw' htt
      obtain ⟨e₀, he₀, he₀d, he₀2⟩ := (hYa t).2.2
      obtain ⟨f₀, hf₀, hf₀d, hf₀1⟩ := (hYa (t + 1)).2.1
      have h1 : e = e₀ := injOn_dom_of_isArcSet (hYa t).1 he he₀
        (add_right_cancel (hcut.trans he₀d.symm))
      have h2 : e' = f₀ := injOn_dom_of_isArcSet (hYa (t + 1)).1 he' hf₀
        ((hee.trans hcut).trans hf₀d.symm)
      rw [h1, h2, he₀2, hf₀1]
  · intro hX
    obtain ⟨x, hx, rfl⟩ := exists_of_isCycSet hX
    have hxd := dom_of_mem_cycles hA hx
    have hxA := (Finset.mem_filter.mp hx).2.2
    set y : ZMod m → V := fun t => x (P.c t) with hydef
    have hcy : ∀ t, cdom dom P (y t) = t := fun t => cdom_eq (hxd (P.c t)).symm
    set Y : ZMod m → Finset (V × V) :=
      fun t => (tupleSet x).filter (fun e => dom e.1 ∈ P.window t) with hYdef
    have hYa : ∀ t, IsArcFrom dom P A t (y t) (y (t + 1)) (Y t) := by
      intro t
      refine ⟨isArcSet_restrict (isCycSet_tupleSet hA hx) _, ?_, ?_⟩
      · refine ⟨(x (P.c t), x (P.c t + 1)), Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨P.c t, Finset.mem_univ _, rfl⟩, ?_⟩, hxd _, rfl⟩
        rw [hxd]
        exact P.cut_mem_window t
      · refine ⟨(x (P.c (t + 1) - 1), x (P.c (t + 1) - 1 + 1)), Finset.mem_filter.mpr
          ⟨Finset.mem_image.mpr ⟨P.c (t + 1) - 1, Finset.mem_univ _, rfl⟩, ?_⟩, ?_, ?_⟩
        · rw [hxd]
          exact P.pred_cut_mem_window t
        · simp only
          rw [hxd]
          ring
        · change x (P.c (t + 1) - 1 + 1) = x (P.c (t + 1))
          rw [sub_add_cancel]
    have hy : y ∈ cycles (cdom dom P) (centerE dom P A) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcy 0, fun t => ?_⟩
      exact mem_centerE.mpr ⟨t, Y t, mem_arcSets.mpr (hYa t)⟩
    refine ⟨tupleSet y, by rw [hexp]; exact Finset.mem_image.mpr ⟨y, hy, rfl⟩,
      fun b => (tupleSet x).filter (fun e => dom e.1 ∈ P.window (cdom dom P b.1)), ?_, ?_⟩
    · intro b hb
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hb
      rw [exp_fiber, mem_arcSets]
      simp only
      rw [hcy t]
      exact hYa t
    · unfold tupleSet
      rw [Finset.image_biUnion]
      ext e
      rw [Finset.mem_biUnion]
      constructor
      · intro he
        obtain ⟨t, ht⟩ := P.exists_window (dom e.1)
        refine ⟨t, Finset.mem_univ _, Finset.mem_filter.mpr ⟨he, ?_⟩⟩
        simp only
        rw [hcy t]
        exact ht
      · rintro ⟨t, _, he⟩
        exact (Finset.mem_filter.mp he).1

/-- An arc set has at most `k` tuples, one per position. -/
lemma card_le_of_isArcSet [NeZero k] {W : Finset (ZMod k)} {X : Finset (V × V)}
    (hX : IsArcSet dom A W X) : X.card ≤ k := by
  calc X.card ≤ (Finset.univ : Finset (ZMod k)).card :=
        Finset.card_le_card_of_injOn (fun e : V × V => dom e.1) (fun _ _ => Finset.mem_univ _)
          (injOn_dom_of_isArcSet hX)
    _ = k := by rw [Finset.card_univ, ZMod.card]

/-- A fiber has size at most `2 k + 2` per arc set, plus one. -/
lemma size_fiber_le [DecidableEq V] [NeZero k] (b : V × V) :
    (fiber dom P A b).size ≤
      (2 * k + 2) * (arcSets dom P A (cdom dom P b.1) b.1 b.2).card + 1 := by
  unfold fiber
  set S := arcSets dom P A (cdom dom P b.1) b.1 b.2 with hS
  have hX : ∀ X ∈ S, (FVal.prodList (X.toList.map FVal.leaf)).size ≤ 2 * k + 1 := by
    intro X hX
    have hk := card_le_of_isArcSet (mem_arcSets.mp hX).1
    calc (FVal.prodList (X.toList.map FVal.leaf)).size ≤ 2 * X.toList.length + 1 :=
          FVal.size_prodList_leaf_le _
      _ ≤ 2 * k + 1 := by rw [Finset.length_toList]; omega
  calc (FVal.sumOver S (fun X => FVal.prodList (X.toList.map FVal.leaf))).size
      ≤ S.card + 1 + ∑ X ∈ S, (FVal.prodList (X.toList.map FVal.leaf)).size :=
        FVal.size_sumOver_le _ _
    _ ≤ S.card + 1 + ∑ _X ∈ S, (2 * k + 1) := by
        have := Finset.sum_le_sum hX
        omega
    _ = (2 * k + 2) * S.card + 1 := by
        rw [Finset.sum_const, smul_eq_mul]
        ring

/-- The fibers substituted into a value cost at most twice its size plus `2 k + 2` per arc set over
the pairs. -/
theorem size_subst_fiber_le [DecidableEq V] [Fintype V] [NeZero k] (t' : FVal (V × V)) :
    (FVal.subst (fiber dom P A) t').size ≤
      2 * t'.size + (2 * k + 2) * ∑ b : V × V, (arcSets dom P A (cdom dom P b.1) b.1 b.2).card := by
  calc (FVal.subst (fiber dom P A) t').size
      ≤ t'.size + ∑ b ∈ t'.leaves, (fiber dom P A b).size := FVal.size_subst_le _ _
    _ ≤ t'.size + ∑ b ∈ t'.leaves,
          ((2 * k + 2) * (arcSets dom P A (cdom dom P b.1) b.1 b.2).card + 1) :=
        Nat.add_le_add_left (Finset.sum_le_sum (fun b _ => size_fiber_le b)) _
    _ = t'.size + ((2 * k + 2) * ∑ b ∈ t'.leaves, (arcSets dom P A (cdom dom P b.1) b.1 b.2).card
          + t'.leaves.card) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ t'.size + ((2 * k + 2) * ∑ b : V × V, (arcSets dom P A (cdom dom P b.1) b.1 b.2).card
          + t'.size) := by
        have h4 : ∑ b ∈ t'.leaves, (arcSets dom P A (cdom dom P b.1) b.1 b.2).card ≤
            ∑ b : V × V, (arcSets dom P A (cdom dom P b.1) b.1 b.2).card :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ t'.leaves)
        exact Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul_left (2 * k + 2) h4)
          (FVal.card_leaves_le_size t')) _
    _ = 2 * t'.size + (2 * k + 2) * ∑ b : V × V, (arcSets dom P A (cdom dom P b.1) b.1 b.2).card :=
        by ring

/-- Over all pairs, the arc sets number at most those over all windows. -/
lemma sum_card_arcSets_le [Fintype V] [NeZero m] :
    ∑ b : V × V, (arcSets dom P A (cdom dom P b.1) b.1 b.2).card ≤
      ∑ t, (arcsOver dom P A t).card := by
  classical
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (V × V)) : Set (V × V))
      (fun b => arcSets dom P A (cdom dom P b.1) b.1 b.2) := by
    intro b _ b' _ hbb
    rw [Function.onFun, Finset.disjoint_left]
    intro X hX hX'
    have hXa := mem_arcSets.mp hX
    have hXa' := mem_arcSets.mp hX'
    have ht := eq_window_of_isArcSet hXa.1 hXa'.1
    rw [ht] at hXa
    obtain ⟨h1, h2⟩ := eq_of_isArcFrom hXa hXa'
    exact hbb (Prod.ext h1 h2)
  rw [← Finset.card_biUnion hdisj]
  calc (Finset.univ.biUnion (fun b : V × V => arcSets dom P A (cdom dom P b.1) b.1 b.2)).card
      ≤ (Finset.univ.biUnion (fun t => arcsOver dom P A t)).card := by
        apply Finset.card_le_card
        intro X hX
        obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp hX
        have hXa := mem_arcSets.mp hb
        refine Finset.mem_biUnion.mpr ⟨cdom dom P b.1, Finset.mem_univ _, ?_⟩
        unfold arcsOver
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨hXa.1.1, hXa.1⟩
    _ ≤ ∑ t, (arcsOver dom P A t).card := Finset.card_biUnion_le

end Center

end CutValue

end BaseMonoidLattice
