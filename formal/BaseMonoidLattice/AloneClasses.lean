/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.TwoValleyPeel
public import BaseMonoidLattice.OneValleyClasses

/-!
# Event classes of tuples fat at one end alone

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`. A tuple is fat at its second value alone when it is fat there and thin at its
first (`FatInAlone`), and fat at its first value alone in the mirror case (`FatOutAlone`): an entry
is the first kind and an exit the second, with no condition on degrees (`fatInAlone_of_entry`,
`fatOutAlone_of_exit`). A cycle's alone events record, at each position, whether its tuple in is
fat there alone and its tuple out fat there alone (`aloneEvents`). The tuples matching a pattern
form a set (`aloneSet`), and the cycles of `G` are the disjoint union, over the patterns, of these
sets' cycles (`mem_cycles_aloneSet_iff`, `image_cycles_eq_biUnion_alone`,
`disjoint_alone_classes`). A pattern marking a tuple both ways has no cycles
(`cycles_aloneSet_eq_empty`).

Read from some `q`, a pattern with no tuple fat at its second value alone before one fat at its
first value alone has at most one valley, and its class a value of size at most
`(2 k + 14) 2 (4 w)^((k-1)/2)` times its tuples, plus two (`exists_oneValley_alone_value`). A
pattern with two valleys is cut at `q` and `q + d` into windows at least two long, neither holding
such a pair (`TwoValleys`). With both windows at most `floor((k-1)/2) + 1` long the cut values it
(`exists_twoCut_alone_value`). Otherwise the short window splits at its last tuple fat at its first
value alone, so no tuple before the split is fat at its second value alone and none after it at its
first, the long window splits at its first tuple fat at its second value alone, and the peel of
`TwoValleyPeel.lean` values it (`exists_peel_alone_value`). Either way the class has a value of size
at most `(8 k + 60) 4^k (4 w)^((k-1)/2)` times its tuples, plus two
(`exists_twoValleys_alone_value`), and summing the classes with at most two valleys gives one value
of all their cycles (`exists_atMostTwo_cycles_value`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

variable {V : Type*} [LinearOrder V] [Fintype V] {k w : ℕ} [NeZero k]

section Classes

variable (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)

/-- A tuple fat at its second value and thin at its first. -/
def FatInAlone (e : V × V) : Prop := G.FatIn e ∧ ¬ G.FatOut e

/-- A tuple fat at its first value and thin at its second. -/
def FatOutAlone (e : V × V) : Prop := G.FatOut e ∧ ¬ G.FatIn e

open Classical in
/-- The tuples matching the pattern `ε`: fat at the second value alone exactly where `ε` marks it at
the second value's position, and fat at the first value alone exactly where it marks it at the
first's. -/
noncomputable def aloneSet (ε : ZMod k → Bool × Bool) : Finset (V × V) :=
  G.E.filter (fun e => (FatInAlone G e ↔ (ε (dom e.1 + 1)).1 = true) ∧
    (FatOutAlone G e ↔ (ε (dom e.1)).2 = true))

open Classical in
/-- A cycle's alone events: at each position whether its tuple in is fat there alone and its tuple
out fat there alone. -/
noncomputable def aloneEvents (x : ZMod k → V) : ZMod k → Bool × Bool :=
  fun i => (decide (FatInAlone G (x (i - 1), x i)), decide (FatOutAlone G (x i, x (i + 1))))

variable {G dom}

omit [Fintype V] [NeZero k] in
/-- An entry is fat at its second value alone. -/
lemma fatInAlone_of_entry {e : V × V} (h : Entry G e) : FatInAlone G e := ⟨h.2.2, h.2.1⟩

omit [Fintype V] [NeZero k] in
/-- An exit is fat at its first value alone. -/
lemma fatOutAlone_of_exit {e : V × V} (h : Exit G e) : FatOutAlone G e := ⟨h.2.1, h.2.2⟩

omit [Fintype V] [NeZero k] in
lemma aloneSet_subset (ε : ZMod k → Bool × Bool) : aloneSet G dom ε ⊆ G.E := by
  classical
  unfold aloneSet
  exact Finset.filter_subset _ _

omit [Fintype V] [NeZero k] in
lemma mem_aloneSet {ε : ZMod k → Bool × Bool} {e : V × V} (he : e ∈ aloneSet G dom ε) :
    (FatInAlone G e ↔ (ε (dom e.1 + 1)).1 = true) ∧ (FatOutAlone G e ↔ (ε (dom e.1)).2 = true) := by
  classical
  exact (Finset.mem_filter.mp he).2

/-- A cycle of `G` is a cycle of the class of its own alone events, and of no other. -/
lemma mem_cycles_aloneSet_iff (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) {x : ZMod k → V}
    (hx : x ∈ cycles dom G.E) (ε : ZMod k → Bool × Bool) :
    x ∈ cycles dom (aloneSet G dom ε) ↔ ε = aloneEvents G x := by
  classical
  have hd := dom_of_mem_cycles hdom hx
  have hxE := (Finset.mem_filter.mp hx).2
  constructor
  · intro hxc
    have hxc' := (Finset.mem_filter.mp hxc).2.2
    funext i
    have hi := hxc' i
    have hi' := hxc' (i - 1)
    unfold aloneSet at hi hi'
    rw [Finset.mem_filter] at hi hi'
    rw [hd i] at hi
    rw [hd (i - 1), sub_add_cancel] at hi'
    unfold aloneEvents
    apply Prod.ext
    · simp only
      by_cases h : FatInAlone G (x (i - 1), x i)
      · rw [decide_eq_true h]
        exact hi'.2.1.mp h
      · rw [decide_eq_false h]
        cases hε : (ε i).1
        · rfl
        · exact absurd (hi'.2.1.mpr hε) h
    · simp only
      by_cases h : FatOutAlone G (x i, x (i + 1))
      · rw [decide_eq_true h]
        exact hi.2.2.mp h
      · rw [decide_eq_false h]
        cases hε : (ε i).2
        · rfl
        · exact absurd (hi.2.2.mpr hε) h
  · rintro rfl
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxE.1, fun i => ?_⟩
    unfold aloneSet
    rw [Finset.mem_filter]
    refine ⟨hxE.2 i, ?_, ?_⟩
    · simp only [aloneEvents, hd i, add_sub_cancel_right, decide_eq_true_eq]
    · simp only [aloneEvents, hd i, decide_eq_true_eq]

/-- The cycles of `G`, as tuple sets, are the disjoint union over alone patterns of the classes'
cycles. -/
lemma image_cycles_eq_biUnion_alone (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) :
    (cycles dom G.E).image tupleSet =
      Finset.univ.biUnion (fun ε => (cycles dom (aloneSet G dom ε)).image tupleSet) := by
  classical
  ext S
  rw [Finset.mem_image, Finset.mem_biUnion]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨aloneEvents G x, Finset.mem_univ _, Finset.mem_image.mpr
      ⟨x, (mem_cycles_aloneSet_iff hdom hx _).mpr rfl, rfl⟩⟩
  · rintro ⟨ε, _, hS⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hS
    have hxc := (Finset.mem_filter.mp hx).2
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxc.1,
      fun i => aloneSet_subset ε (hxc.2 i)⟩, rfl⟩

/-- Distinct alone patterns have disjoint classes of cycles. -/
lemma disjoint_alone_classes (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    {ε ε' : ZMod k → Bool × Bool} (h : ε ≠ ε') :
    Disjoint ((cycles dom (aloneSet G dom ε)).image tupleSet)
      ((cycles dom (aloneSet G dom ε')).image tupleSet) := by
  classical
  rw [Finset.disjoint_left]
  intro S hS hS'
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hS
  obtain ⟨x', hx', hxx⟩ := Finset.mem_image.mp hS'
  have hsub : ∀ ε, cycles dom (aloneSet G dom ε) ⊆ cycles dom G.E := by
    intro ε y hy
    have hyc := (Finset.mem_filter.mp hy).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyc.1, fun i => aloneSet_subset ε (hyc.2 i)⟩
  have hxE := hsub ε hx
  have hx'E := hsub ε' hx'
  have heq : x' = x := tupleSet_injOn hdom hx'E hxE hxx
  rw [heq] at hx'
  exact h (((mem_cycles_aloneSet_iff hdom hxE ε).mp hx).trans
    ((mem_cycles_aloneSet_iff hdom hxE ε').mp hx').symm)

/-- A pattern marking one position's tuple both fat at its first value alone and fat at its second
value alone has no tuple there, since no tuple is both, so its class has no cycles. -/
lemma cycles_aloneSet_eq_empty (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (ε : ZMod k → Bool × Bool) {p : ZMod k} (hp : (ε p).2 = true ∧ (ε (p + 1)).1 = true) :
    cycles dom (aloneSet G dom ε) = ∅ := by
  classical
  by_contra hne
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have hA : ∀ e ∈ aloneSet G dom ε, dom e.2 = dom e.1 + 1 :=
    fun e he => hdom e (aloneSet_subset ε he)
  have hd := dom_of_mem_cycles hA hx
  have hm := mem_aloneSet ((Finset.mem_filter.mp hx).2.2 p)
  have hout : FatOutAlone G (x p, x (p + 1)) := hm.2.mpr (by simp only; rw [hd p]; exact hp.1)
  have hin : FatInAlone G (x p, x (p + 1)) := hm.1.mpr (by simp only; rw [hd p]; exact hp.2)
  exact hout.2 hin.1

end Classes

/-- A class marking, read from `q`, no tuple fat at its second value alone before one fat at its
first value alone has a value of its cycles of size at most `(2 k + 14) 2 (4 w)^((k-1)/2)` times
its tuples, plus two. -/
theorem exists_oneValley_alone_value (hk : 2 ≤ k) (G : ChainGraph V (ZMod k) w)
    (dom : V → ZMod k) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (ε : ZMod k → Bool × Bool)
    (q : ZMod k) (hq : ∀ a b : ℕ, a < b → b < k →
      ¬ ((ε (q + (a : ZMod k) + 1)).1 = true ∧ (ε (q + (b : ZMod k))).2 = true)) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ (2 * k + 14) * (2 * ((4 * w) ^ ((k - 1) / 2) * (aloneSet G dom ε).card)) + 2 := by
  have hAE : aloneSet G dom ε ⊆ G.E := aloneSet_subset ε
  refine exists_oneValley_value hk (fun e he => hdom e (hAE he)) hAE q ?_
  intro a b hab hbk e he e' he' hpos hpos' hE hX
  apply hq a b hab hbk
  refine ⟨?_, ?_⟩
  · have := (mem_aloneSet he).1.mp (fatInAlone_of_entry hE)
    rwa [hpos] at this
  · have := (mem_aloneSet he').2.mp (fatOutAlone_of_exit hX)
    rwa [hpos'] at this

/-- A class marking, inside each window of the cuts `q` and `q + d`, no tuple fat at its second
value alone before one fat at its first value alone has a value of its cycles of size at most
`(2 k + 14) 2 (4 w)^(max d (k - d) - 1)` times its tuples, plus two. -/
theorem exists_twoCut_alone_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (ε : ZMod k → Bool × Bool) (q : ZMod k) {d : ℕ}
    (hd0 : 0 < d) (hdk : d < k)
    (hq : ∀ a b : ℕ, a < b → b < k → (b < d ∨ d ≤ a) →
      ¬ ((ε (q + (a : ZMod k) + 1)).1 = true ∧ (ε (q + (b : ZMod k))).2 = true)) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ (2 * k + 14) * (2 * ((4 * w) ^ (max d (k - d) - 1) *
        (aloneSet G dom ε).card)) + 2 := by
  have hAE : aloneSet G dom ε ⊆ G.E := aloneSet_subset ε
  refine exists_twoCut_value (fun e he => hdom e (hAE he)) hAE q hd0 hdk ?_
  intro a b hab hbk hwin e he e' he' hpos hpos' hE hX
  apply hq a b hab hbk hwin
  refine ⟨?_, ?_⟩
  · have := (mem_aloneSet he).1.mp (fatInAlone_of_entry hE)
    rwa [hpos] at this
  · have := (mem_aloneSet he').2.mp (fatOutAlone_of_exit hX)
    rwa [hpos'] at this

/-- A class cut at `q` and `q + d`, `2 ≤ d`, neither window holding a tuple fat at its second value
alone before one fat at its first value alone, and the window from `q + d` more than
`k - floor(k/2)` long: the short window splits at its last tuple fat at its first value alone and
the long window at its first tuple fat at its second value alone, so the peel values its cycles at
size at most `(8 k + 60) 4^d (4 w)^((k-1)/2)` times its tuples, plus two. -/
theorem exists_peel_alone_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (ε : ZMod k → Bool × Bool) (q : ZMod k) {d : ℕ} (hd2 : 2 ≤ d)
    (hq : ∀ a b : ℕ, a < b → b < k → (b < d ∨ d ≤ a) →
      ¬ ((ε (q + (a : ZMod k) + 1)).1 = true ∧ (ε (q + (b : ZMod k))).2 = true))
    (hun : (k - 1) / 2 + 2 ≤ k - d) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ (8 * k + 60) * (4 ^ d * ((4 * w) ^ ((k - 1) / 2) * (aloneSet G dom ε).card)) +
        2 := by
  classical
  have hAE : aloneSet G dom ε ⊆ G.E := aloneSet_subset ε
  have hA : ∀ e ∈ aloneSet G dom ε, dom e.2 = dom e.1 + 1 := fun e he => hdom e (hAE he)
  set So := (Finset.range d).filter (fun r : ℕ => (ε (q + (r : ZMod k))).2 = true) with hSo
  set s := if h : So.Nonempty then So.max' h else 0 with hsdef
  have hs : s < d := by
    by_cases h : So.Nonempty
    · simp only [hsdef, h, ↓reduceDIte]
      exact Finset.mem_range.mp (Finset.mem_filter.mp (So.max'_mem h)).1
    · simp only [hsdef, h, ↓reduceDIte]
      omega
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
  · intro e he r hr hpos hin
    have hne : So.Nonempty := by
      by_contra hne
      simp only [hsdef, hne, ↓reduceDIte] at hr
      omega
    have hm := Finset.mem_filter.mp (So.max'_mem hne)
    have hmd := Finset.mem_range.mp hm.1
    simp only [hsdef, hne, ↓reduceDIte] at hr
    apply hq r (So.max' hne) hr (by omega) (Or.inl hmd)
    refine ⟨?_, hm.2⟩
    have := (mem_aloneSet he).1.mp hin
    rwa [hpos] at this
  · intro e he r hr1 hr2 hpos hout
    have hmem : r ∈ So := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr2, by
      have := (mem_aloneSet he).2.mp hout
      rwa [hpos] at this⟩
    have hne : So.Nonempty := ⟨r, hmem⟩
    have hle := So.le_max' r hmem
    simp only [hsdef, hne, ↓reduceDIte] at hr1
    omega
  · intro e he r hr hrk hpos hEnt
    have hr' : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrk, by
      have := (mem_aloneSet he).1.mp (fatInAlone_of_entry hEnt)
      rwa [hpos] at this⟩
    have hne : S.Nonempty := ⟨r, hr'⟩
    have hle := S.min'_le r hr'
    simp only [hjdef, hne, ↓reduceDIte] at hr
    omega
  · intro e he r hr hrk hpos hExit
    by_cases hne : S.Nonempty
    · have hm := Finset.mem_filter.mp (S.min'_mem hne)
      simp only [hjdef, hne, ↓reduceDIte] at hr
      apply hq (d + S.min' hne) (d + r) (by omega) (by omega) (Or.inr (by omega))
      refine ⟨?_, ?_⟩
      · have := hm.2
        rwa [show q + ((d + S.min' hne : ℕ) : ZMod k) + 1 =
          q + (d : ZMod k) + ((S.min' hne : ℕ) : ZMod k) + 1 by push_cast; ring]
      · have := (mem_aloneSet he).2.mp (fatOutAlone_of_exit hExit)
        rwa [hpos, show q + (d : ZMod k) + (r : ZMod k) = q + ((d + r : ℕ) : ZMod k) by
          push_cast; ring] at this
    · simp only [hjdef, hne, ↓reduceDIte] at hr
      omega

/-- A pattern with two valleys: cut at `q` and `q + d` into windows at least two long, neither
window holds a tuple fat at its second value alone before one fat at its first value alone. -/
def TwoValleys (ε : ZMod k → Bool × Bool) : Prop :=
  ∃ q : ZMod k, ∃ d : ℕ, 2 ≤ d ∧ 2 ≤ k - d ∧ ∀ a b : ℕ, a < b → b < k → (b < d ∨ d ≤ a) →
    ¬ ((ε (q + (a : ZMod k) + 1)).1 = true ∧ (ε (q + (b : ZMod k))).2 = true)

/-- A class with two valleys has a value of its cycles of size at most
`(8 k + 60) 4^k (4 w)^((k-1)/2)` times its tuples, plus two: by the cut when both windows are at
most `floor((k-1)/2) + 1` long, and otherwise by the peel from the short window. -/
theorem exists_twoValleys_alone_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (ε : ZMod k → Bool × Bool) (h2 : TwoValleys ε) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ (8 * k + 60) * (4 ^ k * ((4 * w) ^ ((k - 1) / 2) * (aloneSet G dom ε).card)) +
        2 := by
  obtain ⟨q, d, hd2, hkd2, hq⟩ := h2
  have hT : ∀ x : ℕ, x ≤ k → 4 ^ x * ((4 * w) ^ ((k - 1) / 2) * (aloneSet G dom ε).card) ≤
      4 ^ k * ((4 * w) ^ ((k - 1) / 2) * (aloneSet G dom ε).card) :=
    fun x hx => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hx)
  by_cases hbal : max d (k - d) - 1 ≤ (k - 1) / 2
  · obtain ⟨t, hv, hex, hsz⟩ := exists_twoCut_alone_value G dom hdom ε q (by omega) (by omega) hq
    refine ⟨t, hv, hex, hsz.trans (Nat.add_le_add_right ?_ 2)⟩
    have hpow : (4 * w) ^ (max d (k - d) - 1) * (aloneSet G dom ε).card ≤
        (4 * w) ^ ((k - 1) / 2) * (aloneSet G dom ε).card := by
      rcases Nat.eq_zero_or_pos (aloneSet G dom ε).card with h0 | hpos
      · simp [h0]
      · obtain ⟨e0, _⟩ := Finset.card_pos.mp hpos
        have hw : 1 ≤ 4 * w := by
          have := (G.chainOf e0).pos
          omega
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hw hbal)
    have h1 := hT 0 (Nat.zero_le _)
    rw [pow_zero, one_mul] at h1
    calc (2 * k + 14) * (2 * ((4 * w) ^ (max d (k - d) - 1) * (aloneSet G dom ε).card))
        ≤ (2 * k + 14) * (2 * ((4 * w) ^ ((k - 1) / 2) * (aloneSet G dom ε).card)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hpow)
      _ = (4 * k + 28) * ((4 * w) ^ ((k - 1) / 2) * (aloneSet G dom ε).card) := by ring
      _ ≤ (8 * k + 60) * ((4 * w) ^ ((k - 1) / 2) * (aloneSet G dom ε).card) :=
          Nat.mul_le_mul_right _ (by omega)
      _ ≤ (8 * k + 60) * (4 ^ k * ((4 * w) ^ ((k - 1) / 2) * (aloneSet G dom ε).card)) :=
          Nat.mul_le_mul_left _ h1
  · by_cases hdl : d ≤ k - d
    · obtain ⟨t, hv, hex, hsz⟩ :=
        exists_peel_alone_value G dom hdom hrel ε q hd2 hq (by omega)
      exact ⟨t, hv, hex,
        hsz.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hT d (by omega))) 2)⟩
    · have hq' : ∀ a b : ℕ, a < b → b < k → (b < k - d ∨ k - d ≤ a) →
          ¬ ((ε (q + (d : ZMod k) + (a : ZMod k) + 1)).1 = true ∧
            (ε (q + (d : ZMod k) + (b : ZMod k))).2 = true) := by
        intro a b hab hbk hwin ⟨hin, hout⟩
        rcases hwin with hb | ha
        · apply hq (d + a) (d + b) (by omega) (by omega) (Or.inr (by omega))
          refine ⟨?_, ?_⟩
          · rwa [show q + ((d + a : ℕ) : ZMod k) + 1 = q + (d : ZMod k) + (a : ZMod k) + 1 by
              push_cast; ring]
          · rwa [show q + ((d + b : ℕ) : ZMod k) = q + (d : ZMod k) + (b : ZMod k) by
              push_cast; ring]
        · have hca : ((a + d - k : ℕ) : ZMod k) = (d : ZMod k) + (a : ZMod k) := by
            rw [Nat.cast_sub (by omega), ZMod.natCast_self, sub_zero]
            push_cast
            ring
          have hcb : ((b + d - k : ℕ) : ZMod k) = (d : ZMod k) + (b : ZMod k) := by
            rw [Nat.cast_sub (by omega), ZMod.natCast_self, sub_zero]
            push_cast
            ring
          apply hq (a + d - k) (b + d - k) (by omega) (by omega) (Or.inl (by omega))
          refine ⟨?_, ?_⟩
          · rw [hca, ← add_assoc]
            exact hin
          · rw [hcb, ← add_assoc]
            exact hout
      obtain ⟨t, hv, hex, hsz⟩ :=
        exists_peel_alone_value G dom hdom hrel ε (q + (d : ZMod k)) hkd2 hq' (by omega)
      exact ⟨t, hv, hex,
        hsz.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hT (k - d) (by omega))) 2)⟩

open Classical in
/-- The cycles of all classes with at most two valleys of tuples fat at one end alone have a value
of size at most `4^k + 1` plus `(8 k + 60) 4^k (4 w)^((k-1)/2) |E| + 2` per class. -/
theorem exists_atMostTwo_cycles_value (hk : 2 ≤ k) (G : ChainGraph V (ZMod k) w)
    (dom : V → ZMod k) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (hrel : ∀ e ∈ G.E, G.rel e = dom e.1) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (Finset.univ.filter
        (fun ε : ZMod k → Bool × Bool => OneValley ε ∨ TwoValleys ε)).biUnion
          (fun ε => (cycles dom (aloneSet G dom ε)).image tupleSet) ∧
      t.size ≤ 4 ^ k + 1 +
        4 ^ k * ((8 * k + 60) * (4 ^ k * ((4 * w) ^ ((k - 1) / 2) * G.E.card)) + 2) := by
  classical
  have hval : ∀ ε, ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      (OneValley ε ∨ TwoValleys ε → t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet) ∧
      t.size ≤ (8 * k + 60) * (4 ^ k * ((4 * w) ^ ((k - 1) / 2) * G.E.card)) + 2 := by
    intro ε
    have hcard : (aloneSet G dom ε).card ≤ G.E.card := Finset.card_le_card (aloneSet_subset ε)
    have hmono : (4 * w) ^ ((k - 1) / 2) * (aloneSet G dom ε).card ≤
        (4 * w) ^ ((k - 1) / 2) * G.E.card := Nat.mul_le_mul_left _ hcard
    by_cases h2 : TwoValleys ε
    · obtain ⟨t, hv, he, hs⟩ := exists_twoValleys_alone_value G dom hdom hrel ε h2
      refine ⟨t, hv, fun _ => he, hs.trans ?_⟩
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hmono)) _
    · by_cases h1 : OneValley ε
      · obtain ⟨q, hq⟩ := h1
        obtain ⟨t, hv, he, hs⟩ := exists_oneValley_alone_value hk G dom hdom ε q hq
        refine ⟨t, hv, fun _ => he, hs.trans (Nat.add_le_add_right ?_ _)⟩
        have h4 : 1 ≤ 4 ^ k := Nat.one_le_pow _ _ (by norm_num)
        calc (2 * k + 14) * (2 * ((4 * w) ^ ((k - 1) / 2) * (aloneSet G dom ε).card))
            ≤ (2 * k + 14) * (2 * ((4 * w) ^ ((k - 1) / 2) * G.E.card)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hmono)
          _ = (4 * k + 28) * ((4 * w) ^ ((k - 1) / 2) * G.E.card) := by ring
          _ ≤ (8 * k + 60) * ((4 * w) ^ ((k - 1) / 2) * G.E.card) :=
              Nat.mul_le_mul_right _ (by omega)
          _ ≤ (8 * k + 60) * (4 ^ k * ((4 * w) ^ ((k - 1) / 2) * G.E.card)) :=
              Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ h4)
      · exact ⟨FVal.zero, trivial, fun h' => (h'.elim h1 h2).elim,
          by rw [FVal.size_zero]; omega⟩
  choose f hfv hfe hfs using hval
  set S := Finset.univ.filter (fun ε : ZMod k → Bool × Bool => OneValley ε ∨ TwoValleys ε)
    with hS
  refine ⟨FVal.sumOver S f, ?_, ?_, (FVal.size_sumOver_le _ _).trans ?_⟩
  · refine FVal.valid_sumOver (fun ε _ => hfv ε) (fun ε hε ε' hε' h => ?_)
    rw [hfe ε (Finset.mem_filter.mp hε).2, hfe ε' (Finset.mem_filter.mp hε').2]
    exact disjoint_alone_classes hdom h
  · ext X
    rw [FVal.mem_exp_sumOver, Finset.mem_biUnion]
    constructor
    · rintro ⟨ε, hε, hX⟩
      exact ⟨ε, hε, by rwa [hfe ε (Finset.mem_filter.mp hε).2] at hX⟩
    · rintro ⟨ε, hε, hX⟩
      exact ⟨ε, hε, by rwa [hfe ε (Finset.mem_filter.mp hε).2]⟩
  · have hcard : S.card ≤ 4 ^ k := by
      calc S.card ≤ (Finset.univ : Finset (ZMod k → Bool × Bool)).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = 4 ^ k := by simp [ZMod.card]
    have hsum : ∑ ε ∈ S, (f ε).size ≤
        4 ^ k * ((8 * k + 60) * (4 ^ k * ((4 * w) ^ ((k - 1) / 2) * G.E.card)) + 2) := by
      calc ∑ ε ∈ S, (f ε).size
          ≤ ∑ _ε ∈ S, ((8 * k + 60) * (4 ^ k * ((4 * w) ^ ((k - 1) / 2) * G.E.card)) + 2) :=
            Finset.sum_le_sum (fun ε _ => hfs ε)
        _ = S.card * ((8 * k + 60) * (4 ^ k * ((4 * w) ^ ((k - 1) / 2) * G.E.card)) + 2) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 4 ^ k * ((8 * k + 60) * (4 ^ k * ((4 * w) ^ ((k - 1) / 2) * G.E.card)) + 2) :=
            Nat.mul_le_mul_right _ hcard
    omega

end CutValue

end BaseMonoidLattice
