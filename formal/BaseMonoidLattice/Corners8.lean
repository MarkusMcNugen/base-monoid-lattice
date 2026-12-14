/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.EightCycles
public import BaseMonoidLattice.DiagAloneMixed

/-!
# The 8-cycles up to the corners' residues

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`. Values of the cycles two predicates keep, between them keeping each cycle a
third keeps exactly once, sum to a value of the cycles the third keeps (`exists_filter_split`).

Over eight positions a three-valley class read from one of its valleys `p` has windows two, three
and three long (`Shape233`) or two, two and four long (`Shape224`). A top whose diagonal half meets
a corner, the middle tuple of the window opposite it fat at the end that would make the half too
long, has that half charged at its far end instead: the top at `p` of a `Shape233` class, the
tuple at offset `3` fat at its first value alone, keeps its cycles whose value at `p + 2` ranks
below the one at `p + 4` (`exists_top8_two_far`); the top at `p + 2`, the tuple at offset `6` fat
at its second value alone, those whose value at `p` ranks below the one at `p + 6`
(`exists_top8_three_far`); the top at `p + 2` of a `Shape224` class those whose value at `p + 6`
ranks above the ones its failing halves name (`exists_top8_four_far`). Each value is at most the
per-top bound `topBound8`. The cycles left are the corners' residues (`res233a`, `res233b`,
`res224`).

A three-valley class has a value of its cycles whenever each shape it takes has one
(`exists_threeValley8_value_of_shapes`). Given values of the residues, every three-valley class has
a value of its cycles (`exists_shape233_res_value`, `exists_shape224_res_value`,
`exists_threeValley8_res_value`), and the 8-cycles of every width-`w` chain graph have a value of
size `O(w^3 N)` plus `4^8` times the residues' bound (`exists_eight_cycles_value_of_residues`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

variable {k : ℕ}

/-- A choice between two bounds is at most a common bound of both. -/
lemma cond_le {b : Bool} {x y z : ℕ} (hx : x ≤ z) (hy : y ≤ z) : cond b x y ≤ z := by
  cases b
  · exact hy
  · exact hx

/-- A free window read from a base at or before its start. -/
lemma freeOn_shift_by {ε : ZMod k → Bool × Bool} {q : ZMod k} {s e t : ℕ} (h : FreeOn ε q s e)
    (hts : t ≤ s) : FreeOn ε (q + (t : ZMod k)) (s - t) (e - t) := by
  intro a b hsa hab hbe ⟨hin, hout⟩
  rw [inAt_shift] at hin
  rw [outAt_shift] at hout
  exact h (t + a) (t + b) (by omega) (by omega) (by omega) ⟨hin, hout⟩

/-- A class over eight positions read from a valley `p` with free windows two, three and three
long: valley exits at offsets `0`, `2` and `5`, the tuples just before them not fat at their first
value alone. -/
def Shape233 (ε : ZMod k → Bool × Bool) (p : ZMod k) : Prop :=
  FreeOn ε p 0 2 ∧ FreeOn ε p 2 5 ∧ FreeOn ε p 5 8 ∧ outAt ε p 0 ∧ outAt ε p 2 ∧
    outAt ε p 5 ∧ ¬ outAt ε p 1 ∧ ¬ outAt ε p 4 ∧ ¬ outAt ε p 7

/-- A class over eight positions read from a valley `p` with free windows two, two and four long:
valley exits at offsets `0`, `2` and `4`, the tuples just before them not fat at their first value
alone. -/
def Shape224 (ε : ZMod k → Bool × Bool) (p : ZMod k) : Prop :=
  FreeOn ε p 0 2 ∧ FreeOn ε p 2 4 ∧ FreeOn ε p 4 8 ∧ outAt ε p 0 ∧ outAt ε p 2 ∧
    outAt ε p 4 ∧ ¬ outAt ε p 1 ∧ ¬ outAt ε p 3 ∧ ¬ outAt ε p 7

section Residues

variable {V : Type*} [LinearOrder V]

/-- The cycles of a `Shape233` class with their top at the valley `p` whose value at `p + 4` ranks
below the one at the valley `p + 2`. -/
def res233a (deg : V → ℕ) (p : ZMod k) (x : ZMod k → V) : Prop :=
  Below deg (x (p + ((2 : ℕ) : ZMod k))) (x p) ∧ Below deg (x (p + ((5 : ℕ) : ZMod k))) (x p) ∧
    Below deg (x (p + ((4 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k)))

instance (deg : V → ℕ) (p : ZMod k) : DecidablePred (res233a deg p) := fun x => by
  unfold res233a
  infer_instance

/-- The cycles of a `Shape233` class with their top at the valley `p + 2` whose value at `p + 6`
ranks below the one at the valley `p`. -/
def res233b (deg : V → ℕ) (p : ZMod k) (x : ZMod k → V) : Prop :=
  Below deg (x (p + ((5 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
    Below deg (x p) (x (p + ((2 : ℕ) : ZMod k))) ∧
    Below deg (x (p + ((6 : ℕ) : ZMod k))) (x p)

instance (deg : V → ℕ) (p : ZMod k) : DecidablePred (res233b deg p) := fun x => by
  unfold res233b
  infer_instance

/-- The cycles of a `Shape224` class with their top among the even offsets at `p + 2` whose value
at `p + 6` ranks below the one at `p + 4` while the tuple at offset `5` is fat at its first value
alone, or below the one at `p` while the tuple at offset `6` is fat at its second value alone. -/
def res224 (deg : V → ℕ) (ε : ZMod k → Bool × Bool) (p : ZMod k) (x : ZMod k → V) : Prop :=
  Below deg (x (p + ((4 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
    Below deg (x (p + ((6 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
    Below deg (x p) (x (p + ((2 : ℕ) : ZMod k))) ∧
    ((outAt ε p 5 ∧ Below deg (x (p + ((6 : ℕ) : ZMod k))) (x (p + ((4 : ℕ) : ZMod k)))) ∨
      (inAt ε p 6 ∧ Below deg (x (p + ((6 : ℕ) : ZMod k))) (x p)))

instance (deg : V → ℕ) (ε : ZMod k → Bool × Bool) (p : ZMod k) :
    DecidablePred (res224 deg ε p) := fun x => by
  unfold res224
  infer_instance

end Residues

variable {V : Type*} [LinearOrder V] [Fintype V] {w : ℕ} [NeZero k]

/-- Values of the cycles two predicates keep, between them keeping each cycle a third keeps exactly
once and nothing else, sum to a value of the cycles the third keeps. -/
theorem exists_filter_split {dom : V → ZMod k} {A : Finset (V × V)}
    (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) (P R S : (ZMod k → V) → Prop) [DecidablePred P]
    [DecidablePred R] [DecidablePred S] (hRP : ∀ x, R x → P x) (hSP : ∀ x, S x → P x)
    (hcov : ∀ x ∈ cycles dom A, P x → R x ∨ S x) (hdis : ∀ x ∈ cycles dom A, R x → ¬ S x)
    {s t : FVal (V × V)} (hvs : s.Valid (fun e : V × V => dom e.1))
    (hvt : t.Valid (fun e : V × V => dom e.1))
    (hes : s.exp = ((cycles dom A).filter R).image tupleSet)
    (het : t.exp = ((cycles dom A).filter S).image tupleSet) :
    ∃ u : FVal (V × V), u.Valid (fun e : V × V => dom e.1) ∧
      u.exp = ((cycles dom A).filter P).image tupleSet ∧ u.size ≤ s.size + t.size + 1 := by
  classical
  refine ⟨FVal.add s t, FVal.valid_add.mpr ⟨hvs, hvt, ?_⟩, ?_, ?_⟩
  · rw [hes, het, Finset.disjoint_left]
    intro X hX hX'
    obtain ⟨x, hxR, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨x', hx'S, hxx⟩ := Finset.mem_image.mp hX'
    obtain ⟨hx, hR⟩ := Finset.mem_filter.mp hxR
    obtain ⟨hx', hS⟩ := Finset.mem_filter.mp hx'S
    have heq : x' = x := tupleSet_injOn hA hx' hx hxx
    rw [heq] at hS
    exact hdis x hx hR hS
  · rw [FVal.exp_add, hes, het]
    ext X
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro (⟨x, ⟨hx, hR⟩, rfl⟩ | ⟨x, ⟨hx, hS⟩, rfl⟩)
      · exact ⟨x, ⟨hx, hRP x hR⟩, rfl⟩
      · exact ⟨x, ⟨hx, hSP x hS⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hP⟩, rfl⟩
      rcases hcov x hx hP with hR | hS
      · exact Or.inl ⟨x, ⟨hx, hR⟩, rfl⟩
      · exact Or.inr ⟨x, ⟨hx, hS⟩, rfl⟩
  · have := FVal.size_add_le s t
    omega

/-- Over eight positions, an alone class read from `q` with free windows `[0, 2)`, `[2, 4)` and
`[5, 8)`, its tuple at offset `0` not fat at its second value alone: the cycles whose values at
offsets `2` and `5` rank below their value at `q` and whose value at `2` ranks below their value at
`4` have a value of size at most `topBound8`, the first half charged at its far end. -/
theorem exists_top8_two_far (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk8 : k = 8) (ε : ZMod k → Bool × Bool) (q : ZMod k) (hf0 : FreeOn ε q 0 2)
    (hf1 : FreeOn ε q 2 4) (hf2 : FreeOn ε q 5 8) (h0 : ¬ inAt ε q 0) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        Below G.deg (x (q + ((2 : ℕ) : ZMod k))) (x q) ∧
        Below G.deg (x (q + ((5 : ℕ) : ZMod k))) (x q) ∧
        Below G.deg (x (q + ((2 : ℕ) : ZMod k))) (x (q + ((4 : ℕ) : ZMod k))))).image tupleSet ∧
      t.size ≤ topBound8 k w (aloneSet G dom ε).card G.E.card := by
  classical
  obtain ⟨j0, -, hj0, hin0, hout0⟩ := exists_mark_split (by norm_num) hf0
  obtain ⟨j1, hj1lo, hj1, hin1, hout1⟩ := exists_mark_split (by norm_num) hf1
  obtain ⟨j3, hj3lo, hj3, hin3, hout3⟩ := exists_mark_split (by norm_num) hf2
  have hL : ∀ j : ℕ, j + 1 < 2 → ¬ inAt ε q j := by
    intro j hj
    obtain rfl : j = 0 := by omega
    exact h0
  have hR : ∀ j : ℕ, j + 1 < 1 → ¬ inAt ε q (2 + 2 + j) := fun j hj => absurd hj (by omega)
  obtain ⟨t, hv, hex, hsz⟩ := exists_diagAloneMixed_value G dom hdom hrel ε q (a := 2) (b := 2)
    (c := 1) (by norm_num) (by norm_num) (by norm_num) (by omega) (fun _ => True) (M := 2)
    (by norm_num) (by norm_num) (by norm_num) (by omega)
    (j0 := j0) hj0 (fun r hr => hin0 r (by omega) hr) hout0
    (j1 := j1 - 2) (by omega) (fun r hr => hin1 (2 + r) (by omega) (by omega))
    (fun r hr1 hr2 => hout1 (2 + r) (by omega) (by omega))
    (j2 := 0) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero _))
    (fun r hr1 hr2 => absurd hr2 (by omega))
    (j3 := j3 - 5) (by omega) (fun r hr => hin3 (2 + 2 + 1 + r) (by omega) (by omega))
    (fun r hr1 hr2 => hout3 (2 + 2 + 1 + r) (by omega) (by omega))
    true false hL hR
  refine ⟨t, hv, ?_, hsz.trans ?_⟩
  · rw [hex]
    congr 1
    apply Finset.filter_congr
    intro x _
    constructor
    · rintro ⟨h1, h2, h3, -, -⟩
      exact ⟨h1, h2, h3 rfl⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun _ => h3, fun h => absurd h (by decide), trivial⟩
  · unfold topBound8
    have e1 := pow_mix_le (w := w) (N := G.E.card) (c := 2 - 1) (d := 2) (by norm_num)
      (by norm_num)
    have e2 := pow_mix_le (w := w) (N := G.E.card) (c := 1 - 1) (d := k - (2 + 2 + 1))
      (by omega) (by omega)
    have e3 := pow_mix_le (w := w) (N := G.E.card) (c := k - (2 + 2 + 1) - 1) (d := 1)
      (by omega) (by norm_num)
    have hB0 := cond_le (b := true) e1 e1
    have hB2 := cond_le (b := false) e3 e2
    omega

/-- Over eight positions, an alone class read from `q` with free windows `[0, 3)`, `[4, 6)` and
`[6, 8)`, its tuple at offset `7` not fat at its first value alone: the cycles whose values at
offsets `3` and `6` rank below their value at `q` and whose value at `6` ranks below their value at
`4` have a value of size at most `topBound8`, the second half charged at its far end. -/
theorem exists_top8_three_far (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk8 : k = 8) (ε : ZMod k → Bool × Bool) (q : ZMod k) (hf0 : FreeOn ε q 0 3)
    (hf2 : FreeOn ε q 4 6) (hf3 : FreeOn ε q 6 8) (h7 : ¬ outAt ε q 7) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        Below G.deg (x (q + ((3 : ℕ) : ZMod k))) (x q) ∧
        Below G.deg (x (q + ((6 : ℕ) : ZMod k))) (x q) ∧
        Below G.deg (x (q + ((6 : ℕ) : ZMod k))) (x (q + ((4 : ℕ) : ZMod k))))).image tupleSet ∧
      t.size ≤ topBound8 k w (aloneSet G dom ε).card G.E.card := by
  classical
  obtain ⟨j0, -, hj0, hin0, hout0⟩ := exists_mark_split (by norm_num) hf0
  obtain ⟨j2, hj2lo, hj2, hin2, hout2⟩ := exists_mark_split (by norm_num) hf2
  obtain ⟨j3, hj3lo, hj3, hin3, hout3⟩ := exists_mark_split (by norm_num) hf3
  have hL : ∀ j : ℕ, 1 ≤ j → j < 1 → ¬ outAt ε q (3 + j) := fun j hj1 hj => absurd hj (by omega)
  have hR : ∀ j : ℕ, 1 ≤ j → j < k - (3 + 1 + 2) → ¬ outAt ε q (3 + 1 + 2 + j) := by
    intro j hj1 hj
    obtain rfl : j = 1 := by omega
    exact h7
  obtain ⟨t, hv, hex, hsz⟩ := exists_diagAloneMixed_value G dom hdom hrel ε q (a := 3) (b := 1)
    (c := 2) (by norm_num) (by norm_num) (by norm_num) (by omega) (fun _ => True) (M := 2)
    (by norm_num) (by norm_num) (by norm_num) (by omega)
    (j0 := j0) hj0 (fun r hr => hin0 r (by omega) hr) hout0
    (j1 := 0) (by norm_num) (fun r hr => absurd hr (Nat.not_lt_zero _))
    (fun r hr1 hr2 => absurd hr2 (by omega))
    (j2 := j2 - 4) (by omega) (fun r hr => hin2 (3 + 1 + r) (by omega) (by omega))
    (fun r hr1 hr2 => hout2 (3 + 1 + r) (by omega) (by omega))
    (j3 := j3 - 6) (by omega) (fun r hr => hin3 (3 + 1 + 2 + r) (by omega) (by omega))
    (fun r hr1 hr2 => hout3 (3 + 1 + 2 + r) (by omega) (by omega))
    false true hL hR
  refine ⟨t, hv, ?_, hsz.trans ?_⟩
  · rw [hex]
    congr 1
    apply Finset.filter_congr
    intro x _
    constructor
    · rintro ⟨h1, h2, -, h4, -⟩
      exact ⟨h1, h2, h4 rfl⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fun h => absurd h (by decide), fun _ => h3, trivial⟩
  · unfold topBound8
    have e1 := pow_mix_le (w := w) (N := G.E.card) (c := 3 - 1) (d := 1) (by norm_num)
      (by norm_num)
    have e2 := pow_mix_le (w := w) (N := G.E.card) (c := 1 - 1) (d := 3) (by norm_num)
      (by norm_num)
    have e3 := pow_mix_le (w := w) (N := G.E.card) (c := k - (3 + 1 + 2) - 1) (d := 2)
      (by omega) (by norm_num)
    have e4 := pow_mix_le (w := w) (N := G.E.card) (c := 2 - 1) (d := k - (3 + 1 + 2))
      (by omega) (by omega)
    have hB0 := cond_le (b := false) e1 e2
    have hB2 := cond_le (b := true) e3 e4
    omega

/-- Over eight positions, an alone class read from `q` with free windows `[0, 2)`, `[2, 4)`,
`[4, 6)` and `[6, 8)`: its first half charged at the far end if `l2`, the tuple at offset `0` not
fat at its second value alone, or at the top otherwise, the one at `3` not fat at its first value
alone; its second half at the far end if `r2`, the tuple at `7` not fat at its first value alone,
or at the top otherwise, the one at `4` not fat at its second value alone. The cycles whose top
among the values at offsets `0`, `2`, `4` and `6` is the one at `q`, with their value at `2` below
the one at `4` if `l2` and their value at `6` below it if `r2`, have a value of size at most
`topBound8`. -/
theorem exists_top8_four_far (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk8 : k = 8) (ε : ZMod k → Bool × Bool) (q : ZMod k) (hf0 : FreeOn ε q 0 2)
    (hf1 : FreeOn ε q 2 4) (hf2 : FreeOn ε q 4 6) (hf3 : FreeOn ε q 6 8) (l2 r2 : Bool)
    (hL : cond l2 (¬ inAt ε q 0) (¬ outAt ε q 3))
    (hR : cond r2 (¬ outAt ε q 7) (¬ inAt ε q 4)) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        Below G.deg (x (q + ((2 : ℕ) : ZMod k))) (x q) ∧
        Below G.deg (x (q + ((4 : ℕ) : ZMod k))) (x q) ∧
        Below G.deg (x (q + ((6 : ℕ) : ZMod k))) (x q) ∧
        (l2 = true → Below G.deg (x (q + ((2 : ℕ) : ZMod k))) (x (q + ((4 : ℕ) : ZMod k)))) ∧
        (r2 = true → Below G.deg (x (q + ((6 : ℕ) : ZMod k)))
          (x (q + ((4 : ℕ) : ZMod k)))))).image tupleSet ∧
      t.size ≤ topBound8 k w (aloneSet G dom ε).card G.E.card := by
  classical
  obtain ⟨j0, -, hj0, hin0, hout0⟩ := exists_mark_split (by norm_num) hf0
  obtain ⟨j1, hj1lo, hj1, hin1, hout1⟩ := exists_mark_split (by norm_num) hf1
  obtain ⟨j2, hj2lo, hj2, hin2, hout2⟩ := exists_mark_split (by norm_num) hf2
  obtain ⟨j3, hj3lo, hj3, hin3, hout3⟩ := exists_mark_split (by norm_num) hf3
  have hL' : cond l2 (∀ j : ℕ, j + 1 < 2 → ¬ inAt ε q j)
      (∀ j : ℕ, 1 ≤ j → j < 2 → ¬ outAt ε q (2 + j)) := by
    cases l2 with
    | false =>
      change ∀ j : ℕ, 1 ≤ j → j < 2 → ¬ outAt ε q (2 + j)
      intro j hj1 hj
      obtain rfl : j = 1 := by omega
      exact hL
    | true =>
      change ∀ j : ℕ, j + 1 < 2 → ¬ inAt ε q j
      intro j hj
      obtain rfl : j = 0 := by omega
      exact hL
  have hR' : cond r2 (∀ j : ℕ, 1 ≤ j → j < k - (2 + 2 + 2) → ¬ outAt ε q (2 + 2 + 2 + j))
      (∀ j : ℕ, j + 1 < 2 → ¬ inAt ε q (2 + 2 + j)) := by
    cases r2 with
    | false =>
      change ∀ j : ℕ, j + 1 < 2 → ¬ inAt ε q (2 + 2 + j)
      intro j hj
      obtain rfl : j = 0 := by omega
      exact hR
    | true =>
      change ∀ j : ℕ, 1 ≤ j → j < k - (2 + 2 + 2) → ¬ outAt ε q (2 + 2 + 2 + j)
      intro j hj1 hj
      obtain rfl : j = 1 := by omega
      exact hR
  obtain ⟨t, hv, hex, hsz⟩ := exists_diagAloneMixed_value G dom hdom hrel ε q (a := 2) (b := 2)
    (c := 2) (by norm_num) (by norm_num) (by norm_num) (by omega)
    (fun vu => Below G.deg vu.2 vu.1) (M := 2) (by norm_num) (by norm_num) (by norm_num)
    (by omega) (j0 := j0) hj0 (fun r hr => hin0 r (by omega) hr) hout0
    (j1 := j1 - 2) (by omega) (fun r hr => hin1 (2 + r) (by omega) (by omega))
    (fun r hr1 hr2 => hout1 (2 + r) (by omega) (by omega))
    (j2 := j2 - 4) (by omega) (fun r hr => hin2 (2 + 2 + r) (by omega) (by omega))
    (fun r hr1 hr2 => hout2 (2 + 2 + r) (by omega) (by omega))
    (j3 := j3 - 6) (by omega) (fun r hr => hin3 (2 + 2 + 2 + r) (by omega) (by omega))
    (fun r hr1 hr2 => hout3 (2 + 2 + 2 + r) (by omega) (by omega))
    l2 r2 hL' hR'
  refine ⟨t, hv, ?_, hsz.trans ?_⟩
  · rw [hex]
    congr 1
    apply Finset.filter_congr
    intro x _
    constructor
    · rintro ⟨h1, h3, hl, hr, h2⟩
      exact ⟨h1, h2, h3, hl, hr⟩
    · rintro ⟨h1, h2, h3, hl, hr⟩
      exact ⟨h1, h3, hl, hr, h2⟩
  · unfold topBound8
    have e1 := pow_mix_le (w := w) (N := G.E.card) (c := 2 - 1) (d := 2) (by norm_num)
      (by norm_num)
    have e3 := pow_mix_le (w := w) (N := G.E.card) (c := k - (2 + 2 + 2) - 1) (d := 2)
      (by omega) (by norm_num)
    have e4 := pow_mix_le (w := w) (N := G.E.card) (c := 2 - 1) (d := k - (2 + 2 + 2))
      (by omega) (by omega)
    have hB0 := cond_le (b := l2) e1 e1
    have hB2 := cond_le (b := r2) e3 e4
    omega

/-- A `Shape233` class over eight positions, given values of size at most `B` of its residues at the
corners it meets, has a value of its cycles of size at most three per-top bounds plus `B + 1` each,
plus two: each top's value is the diagonal, or at a corner the far-end diagonal plus the residue. -/
theorem exists_shape233_res_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk8 : k = 8) (ε : ZMod k → Bool × Bool) (hc : Consistent ε) (p : ZMod k)
    (hs : Shape233 ε p) {B : ℕ}
    (hra : outAt ε p 3 → ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (res233a G.deg p)).image tupleSet ∧
      t.size ≤ B)
    (hrb : inAt ε p 6 → ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (res233b G.deg p)).image tupleSet ∧
      t.size ≤ B) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ 3 * (topBound8 k w (aloneSet G dom ε).card G.E.card + B + 1) + 2 := by
  classical
  obtain ⟨hf0, hf1, hf2, o0, -, -, n1, -, -⟩ := hs
  have hA : ∀ e ∈ aloneSet G dom ε, dom e.2 = dom e.1 + 1 :=
    fun e he => hdom e (aloneSet_subset ε he)
  have hdist : ∀ x ∈ cycles dom (aloneSet G dom ε), ∀ i j : ZMod k, i ≠ j → x i ≠ x j := by
    intro x hx i j hij h
    have hd := dom_of_mem_cycles hA hx
    exact hij ((hd i).symm.trans (by rw [h, hd j]))
  set T := topBound8 k w (aloneSet G dom ε).card G.E.card with hT
  -- the top at `p`
  obtain ⟨t0, hv0, he0, hs0⟩ : ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        Below G.deg (x (p + ((2 : ℕ) : ZMod k))) (x p) ∧
        Below G.deg (x (p + ((5 : ℕ) : ZMod k))) (x p))).image tupleSet ∧
      t.size ≤ T + B + 1 := by
    by_cases h3 : outAt ε p 3
    · obtain ⟨tc, hvc, hec, hsc⟩ := exists_top8_two_far G dom hdom hrel hk8 ε p hf0
        (hf1.mono (le_refl _) (by norm_num)) hf2
        (fun h => not_in_out_of_consistent hc p 0 ⟨h, o0⟩)
      obtain ⟨tr, hvr, her, hsr⟩ := hra h3
      have h24 : p + ((2 : ℕ) : ZMod k) ≠ p + ((4 : ℕ) : ZMod k) :=
        natCast_ne_of_lt (by omega) (by omega) (by omega) p
      obtain ⟨u, hvu, heu, hsu⟩ := exists_filter_split hA
        (fun x => Below G.deg (x (p + ((2 : ℕ) : ZMod k))) (x p) ∧
          Below G.deg (x (p + ((5 : ℕ) : ZMod k))) (x p))
        (fun x => Below G.deg (x (p + ((2 : ℕ) : ZMod k))) (x p) ∧
          Below G.deg (x (p + ((5 : ℕ) : ZMod k))) (x p) ∧
          Below G.deg (x (p + ((2 : ℕ) : ZMod k))) (x (p + ((4 : ℕ) : ZMod k))))
        (res233a G.deg p)
        (fun x h => ⟨h.1, h.2.1⟩)
        (fun x h => by
          obtain ⟨h1, h2, -⟩ := h
          exact ⟨h1, h2⟩)
        (fun x hx h => by
          rcases below_total G.deg (hdist x hx _ _ h24) with h' | h'
          · exact Or.inl ⟨h.1, h.2, h'⟩
          · right
            unfold res233a
            exact ⟨h.1, h.2, h'⟩)
        (fun x _ hR hS => by
          obtain ⟨-, -, h'⟩ := hS
          exact below_asymm hR.2.2 h')
        hvc hvr hec her
      exact ⟨u, hvu, heu, by omega⟩
    · obtain ⟨t, hv, he, hs⟩ := exists_top8_two G dom hdom hrel hk8 ε p hf0 hf2 h3
      exact ⟨t, hv, he, by omega⟩
  -- the top at `p + 2`
  obtain ⟨t1, hv1, he1, hs1⟩ : ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        Below G.deg (x (p + ((5 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
        Below G.deg (x p) (x (p + ((2 : ℕ) : ZMod k))))).image tupleSet ∧
      t.size ≤ T + B + 1 := by
    have hf0b : FreeOn ε (p + ((2 : ℕ) : ZMod k)) 0 3 := freeOn_shift hf1
    by_cases h6 : inAt ε p 6
    · have hf2b : FreeOn ε (p + ((2 : ℕ) : ZMod k)) 4 6 := by
        have := freeOn_shift_by hf2 (t := 2) (by norm_num)
        exact this.mono (by norm_num) (by norm_num)
      have hf3b : FreeOn ε (p + ((2 : ℕ) : ZMod k)) 6 8 := by
        have := freeOn_wrap hf0 (t := 2) (by omega)
        rwa [show 0 + (k - 2) = 6 by omega, show 2 + (k - 2) = 8 by omega] at this
      obtain ⟨tc, hvc, hec, hsc⟩ := exists_top8_three_far G dom hdom hrel hk8 ε
        (p + ((2 : ℕ) : ZMod k)) hf0b hf2b hf3b
        (fun h => n1 ((outAt_shift_wrap (by omega)).mp h))
      rw [natCast_add_pos (s := 2) (t := 3) (u := 5) (by omega),
        natCast_add_pos (s := 2) (t := 6) (u := 0) (by omega),
        natCast_add_pos (s := 2) (t := 4) (u := 6) (by omega), Nat.cast_zero, add_zero] at hec
      obtain ⟨tr, hvr, her, hsr⟩ := hrb h6
      have h06 : p ≠ p + ((6 : ℕ) : ZMod k) := by
        have := natCast_ne_of_lt (k := k) (a := 0) (b := 6) (by omega) (by omega) (by omega) p
        simpa using this
      obtain ⟨u, hvu, heu, hsu⟩ := exists_filter_split hA
        (fun x => Below G.deg (x (p + ((5 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
          Below G.deg (x p) (x (p + ((2 : ℕ) : ZMod k))))
        (fun x => Below G.deg (x (p + ((5 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
          Below G.deg (x p) (x (p + ((2 : ℕ) : ZMod k))) ∧
          Below G.deg (x p) (x (p + ((6 : ℕ) : ZMod k))))
        (res233b G.deg p)
        (fun x h => ⟨h.1, h.2.1⟩)
        (fun x h => by
          obtain ⟨h1, h2, -⟩ := h
          exact ⟨h1, h2⟩)
        (fun x hx h => by
          rcases below_total G.deg (hdist x hx _ _ h06) with h' | h'
          · exact Or.inl ⟨h.1, h.2, h'⟩
          · right
            unfold res233b
            exact ⟨h.1, h.2, h'⟩)
        (fun x _ hR hS => by
          obtain ⟨-, -, h'⟩ := hS
          exact below_asymm hR.2.2 h')
        hvc hvr hec her
      exact ⟨u, hvu, heu, by omega⟩
    · have hf2b : FreeOn ε (p + ((2 : ℕ) : ZMod k)) (3 + 3) 8 := by
        have := freeOn_wrap hf0 (t := 2) (by omega)
        rwa [show 0 + (k - 2) = 3 + 3 by omega, show 2 + (k - 2) = 8 by omega] at this
      obtain ⟨t, hv, he, hs⟩ := exists_top8_three G dom hdom hrel hk8 ε
        (p + ((2 : ℕ) : ZMod k)) (l1 := 3) (by norm_num) (by norm_num) hf0b hf2b
        (fun _ h => h6 (by rwa [inAt_shift] at h))
      rw [natCast_add_pos (s := 2) (t := 3) (u := 5) (by omega),
        natCast_add_pos (s := 2) (t := 3 + 3) (u := 0) (by omega), Nat.cast_zero,
        add_zero] at he
      exact ⟨t, hv, he, by omega⟩
  -- the top at `p + 5`
  have hf0c : FreeOn ε (p + ((5 : ℕ) : ZMod k)) 0 3 := freeOn_shift hf2
  have hf2c : FreeOn ε (p + ((5 : ℕ) : ZMod k)) (3 + 2) 8 := by
    have := freeOn_wrap hf1 (t := 5) (by omega)
    rwa [show 2 + (k - 5) = 3 + 2 by omega, show 5 + (k - 5) = 8 by omega] at this
  obtain ⟨t2, hv2, he2, hs2⟩ := exists_top8_three G dom hdom hrel hk8 ε
    (p + ((5 : ℕ) : ZMod k)) (l1 := 2) (by norm_num) (by norm_num) hf0c hf2c
    (fun h => absurd h (by norm_num))
  rw [natCast_add_pos (s := 5) (t := 3) (u := 0) (by omega),
    natCast_add_pos (s := 5) (t := 3 + 2) (u := 2) (by omega), Nat.cast_zero, add_zero] at he2
  have hne01 : p ≠ p + ((2 : ℕ) : ZMod k) := by
    have := natCast_ne_of_lt (k := k) (a := 0) (b := 2) (by omega) (by omega) (by omega) p
    simpa using this
  have hne12 : p + ((2 : ℕ) : ZMod k) ≠ p + ((5 : ℕ) : ZMod k) :=
    natCast_ne_of_lt (by omega) (by omega) (by omega) p
  have hne20 : p + ((5 : ℕ) : ZMod k) ≠ p := by
    have := natCast_ne_of_lt (k := k) (a := 5) (b := 0) (by omega) (by omega) (by omega) p
    simpa using this
  obtain ⟨t, hv, hex, hs⟩ := exists_sum_tops hA G.deg hne01 hne12 hne20 hv0 hv1 hv2 he0 he1 he2
  exact ⟨t, hv, hex, by omega⟩

/-- A `Shape224` class over eight positions, given a value of size at most `B` of its residue when
it meets a corner, has a value of its cycles of size at most four per-top bounds plus `B + 1` each,
plus three: the top at `p + 2` is the diagonal, or at a corner the far-end diagonal plus the
residue, and the other three tops are the diagonal. -/
theorem exists_shape224_res_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk8 : k = 8) (ε : ZMod k → Bool × Bool) (hc : Consistent ε) (p : ZMod k)
    (hs : Shape224 ε p) {B : ℕ}
    (hr : outAt ε p 5 ∨ inAt ε p 6 → ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (res224 G.deg ε p)).image tupleSet ∧
      t.size ≤ B) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ 4 * (topBound8 k w (aloneSet G dom ε).card G.E.card + B + 1) + 3 := by
  classical
  obtain ⟨hf0, hf1, hf2, o0, o2, o4, n1, n3, n7⟩ := hs
  have hA : ∀ e ∈ aloneSet G dom ε, dom e.2 = dom e.1 + 1 :=
    fun e he => hdom e (aloneSet_subset ε he)
  have hdist : ∀ x ∈ cycles dom (aloneSet G dom ε), ∀ i j : ZMod k, i ≠ j → x i ≠ x j := by
    intro x hx i j hij h
    have hd := dom_of_mem_cycles hA hx
    exact hij ((hd i).symm.trans (by rw [h, hd j]))
  have hnin : ∀ a : ℕ, outAt ε p a → ¬ inAt ε p a := fun a ho hi =>
    not_in_out_of_consistent hc p a ⟨hi, ho⟩
  have hso : ∀ s a : ℕ, ¬ outAt ε p (s + a) → ¬ outAt ε (p + (s : ZMod k)) a := by
    intro s a h h'
    rw [outAt_shift] at h'
    exact h h'
  have hsi : ∀ s a : ℕ, ¬ inAt ε p (s + a) → ¬ inAt ε (p + (s : ZMod k)) a := by
    intro s a h h'
    rw [inAt_shift] at h'
    exact h h'
  have hwo : ∀ a : ℕ, ¬ outAt ε p a → ¬ outAt ε p (a + k) := fun a h h' =>
    h ((outAt_add_k ε p a).mp h')
  have hwi : ∀ a : ℕ, ¬ inAt ε p a → ¬ inAt ε p (a + k) := fun a h h' =>
    h ((inAt_add_k ε p a).mp h')
  set T := topBound8 k w (aloneSet G dom ε).card G.E.card with hT
  -- the free windows read from each of the four cuts
  have f03 : FreeOn ε p 6 8 := hf2.mono (by norm_num) (le_refl _)
  have f20 : FreeOn ε (p + ((2 : ℕ) : ZMod k)) 0 2 := freeOn_shift hf1
  have f23 : FreeOn ε (p + ((2 : ℕ) : ZMod k)) 6 8 := by
    have := freeOn_wrap hf0 (t := 2) (by omega)
    rwa [show 0 + (k - 2) = 6 by omega, show 2 + (k - 2) = 8 by omega] at this
  have f40 : FreeOn ε (p + ((4 : ℕ) : ZMod k)) 0 2 := by
    have := freeOn_shift hf2
    exact this.mono (le_refl _) (by omega)
  have f43 : FreeOn ε (p + ((4 : ℕ) : ZMod k)) 6 8 := by
    have := freeOn_wrap hf1 (t := 4) (by omega)
    rwa [show 2 + (k - 4) = 6 by omega, show 4 + (k - 4) = 8 by omega] at this
  have f60 : FreeOn ε (p + ((6 : ℕ) : ZMod k)) 0 2 := by
    have := freeOn_shift f03
    exact this.mono (le_refl _) (by omega)
  have f63 : FreeOn ε (p + ((6 : ℕ) : ZMod k)) 6 8 := by
    have := freeOn_wrap (hf2.mono (le_refl _) (by norm_num) : FreeOn ε p 4 6) (t := 6) (by omega)
    rwa [show 4 + (k - 6) = 6 by omega, show 6 + (k - 6) = 8 by omega] at this
  -- the tops at `p`, `p + 4` and `p + 6`
  obtain ⟨t0, hv0, he0, hs0⟩ := exists_top8_four G dom hdom hrel hk8 ε p hf0 f03 n3 (hnin 4 o4)
  obtain ⟨t2, hv2, he2, hs2⟩ := exists_top8_four G dom hdom hrel hk8 ε (p + ((4 : ℕ) : ZMod k))
    f40 f43 (hso 4 3 n7) (hsi 4 4 (by rw [show 4 + 4 = 0 + k by omega]; exact hwi 0 (hnin 0 o0)))
  obtain ⟨t3, hv3, he3, hs3⟩ := exists_top8_four G dom hdom hrel hk8 ε (p + ((6 : ℕ) : ZMod k))
    f60 f63 (hso 6 3 (by rw [show 6 + 3 = 1 + k by omega]; exact hwo 1 n1))
    (hsi 6 4 (by rw [show 6 + 4 = 2 + k by omega]; exact hwi 2 (hnin 2 o2)))
  rw [natCast_add_pos (s := 4) (t := 2) (u := 6) (by omega),
    natCast_add_pos (s := 4) (t := 4) (u := 0) (by omega),
    natCast_add_pos (s := 4) (t := 6) (u := 2) (by omega), Nat.cast_zero, add_zero] at he2
  rw [natCast_add_pos (s := 6) (t := 2) (u := 0) (by omega),
    natCast_add_pos (s := 6) (t := 4) (u := 2) (by omega),
    natCast_add_pos (s := 6) (t := 6) (u := 4) (by omega), Nat.cast_zero, add_zero] at he3
  -- the top at `p + 2`
  obtain ⟨t1, hv1, he1, hs1⟩ : ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        Below G.deg (x (p + ((4 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
        Below G.deg (x (p + ((6 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
        Below G.deg (x p) (x (p + ((2 : ℕ) : ZMod k))))).image tupleSet ∧
      t.size ≤ T + B + 1 := by
    by_cases hcor : outAt ε p 5 ∨ inAt ε p 6
    · obtain ⟨tr, hvr, her, hsr⟩ := hr hcor
      have f21 : FreeOn ε (p + ((2 : ℕ) : ZMod k)) 2 4 := by
        have := freeOn_shift_by hf2 (t := 2) (by norm_num)
        exact this.mono (by norm_num) (by norm_num)
      have f22 : FreeOn ε (p + ((2 : ℕ) : ZMod k)) 4 6 := by
        have := freeOn_shift_by hf2 (t := 2) (by norm_num)
        exact this.mono (by norm_num) (by norm_num)
      have hL : cond (decide (outAt ε p 5)) (¬ inAt ε (p + ((2 : ℕ) : ZMod k)) 0)
          (¬ outAt ε (p + ((2 : ℕ) : ZMod k)) 3) := by
        by_cases h5 : outAt ε p 5
        · rw [decide_eq_true h5]
          exact hsi 2 0 (hnin 2 o2)
        · rw [decide_eq_false h5]
          exact hso 2 3 h5
      have hR : cond (decide (inAt ε p 6)) (¬ outAt ε (p + ((2 : ℕ) : ZMod k)) 7)
          (¬ inAt ε (p + ((2 : ℕ) : ZMod k)) 4) := by
        by_cases h6 : inAt ε p 6
        · rw [decide_eq_true h6]
          exact hso 2 7 (by rw [show 2 + 7 = 1 + k by omega]; exact hwo 1 n1)
        · rw [decide_eq_false h6]
          exact hsi 2 4 h6
      obtain ⟨tc, hvc, hec, hsc⟩ := exists_top8_four_far G dom hdom hrel hk8 ε
        (p + ((2 : ℕ) : ZMod k)) f20 f21 f22 f23 _ _ hL hR
      rw [natCast_add_pos (s := 2) (t := 2) (u := 4) (by omega),
        natCast_add_pos (s := 2) (t := 4) (u := 6) (by omega),
        natCast_add_pos (s := 2) (t := 6) (u := 0) (by omega), Nat.cast_zero, add_zero] at hec
      have h46 : p + ((4 : ℕ) : ZMod k) ≠ p + ((6 : ℕ) : ZMod k) :=
        natCast_ne_of_lt (by omega) (by omega) (by omega) p
      have h06 : p ≠ p + ((6 : ℕ) : ZMod k) := by
        have := natCast_ne_of_lt (k := k) (a := 0) (b := 6) (by omega) (by omega) (by omega) p
        simpa using this
      obtain ⟨u, hvu, heu, hsu⟩ := exists_filter_split hA
        (fun x => Below G.deg (x (p + ((4 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
          Below G.deg (x (p + ((6 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
          Below G.deg (x p) (x (p + ((2 : ℕ) : ZMod k))))
        (fun x => Below G.deg (x (p + ((4 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
          Below G.deg (x (p + ((6 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
          Below G.deg (x p) (x (p + ((2 : ℕ) : ZMod k))) ∧
          (decide (outAt ε p 5) = true →
            Below G.deg (x (p + ((4 : ℕ) : ZMod k))) (x (p + ((6 : ℕ) : ZMod k)))) ∧
          (decide (inAt ε p 6) = true → Below G.deg (x p) (x (p + ((6 : ℕ) : ZMod k)))))
        (res224 G.deg ε p)
        (fun x h => ⟨h.1, h.2.1, h.2.2.1⟩)
        (fun x h => by
          obtain ⟨h1, h2, h3, -⟩ := h
          exact ⟨h1, h2, h3⟩)
        (fun x hx h => by
          by_cases c5 : outAt ε p 5 → Below G.deg (x (p + ((4 : ℕ) : ZMod k)))
              (x (p + ((6 : ℕ) : ZMod k)))
          · by_cases c6 : inAt ε p 6 → Below G.deg (x p) (x (p + ((6 : ℕ) : ZMod k)))
            · exact Or.inl ⟨h.1, h.2.1, h.2.2, fun d => c5 (of_decide_eq_true d),
                fun d => c6 (of_decide_eq_true d)⟩
            · right
              push Not at c6
              unfold res224
              exact ⟨h.1, h.2.1, h.2.2, Or.inr ⟨c6.1,
                (below_total G.deg (hdist x hx _ _ h06)).resolve_left c6.2⟩⟩
          · right
            push Not at c5
            unfold res224
            exact ⟨h.1, h.2.1, h.2.2, Or.inl ⟨c5.1,
              (below_total G.deg (hdist x hx _ _ h46)).resolve_left c5.2⟩⟩)
        (fun x _ hR hS => by
          unfold res224 at hS
          obtain ⟨-, -, -, hS'⟩ := hS
          obtain ⟨-, -, -, r5, r6⟩ := hR
          rcases hS' with ⟨h5, hb⟩ | ⟨h6, hb⟩
          · exact below_asymm (r5 (decide_eq_true h5)) hb
          · exact below_asymm (r6 (decide_eq_true h6)) hb)
        hvc hvr hec her
      exact ⟨u, hvu, heu, by omega⟩
    · push Not at hcor
      obtain ⟨t, hv, he, hs⟩ := exists_top8_four G dom hdom hrel hk8 ε (p + ((2 : ℕ) : ZMod k))
        f20 f23 (hso 2 3 hcor.1) (hsi 2 4 hcor.2)
      rw [natCast_add_pos (s := 2) (t := 2) (u := 4) (by omega),
        natCast_add_pos (s := 2) (t := 4) (u := 6) (by omega),
        natCast_add_pos (s := 2) (t := 6) (u := 0) (by omega), Nat.cast_zero, add_zero] at he
      exact ⟨t, hv, he, by omega⟩
  have hne0 : ∀ b : ℕ, 0 < b → b < k → p ≠ p + (b : ZMod k) := by
    intro b hb0 hbk
    have := natCast_ne_of_lt (k := k) (a := 0) (b := b) (by omega) hbk (by omega) p
    rwa [Nat.cast_zero, add_zero] at this
  have hne : ∀ a b : ℕ, a < k → b < k → a ≠ b → p + (a : ZMod k) ≠ p + (b : ZMod k) :=
    fun a b ha hb hab => natCast_ne_of_lt ha hb hab p
  obtain ⟨t, hv, hex, hs⟩ := exists_sum_tops4 hA G.deg
    (hne0 2 (by norm_num) (by omega)) (hne0 4 (by norm_num) (by omega))
    (hne0 6 (by norm_num) (by omega)) (hne 2 4 (by omega) (by omega) (by omega))
    (hne 2 6 (by omega) (by omega) (by omega)) (hne 4 6 (by omega) (by omega) (by omega))
    hv0 hv1 hv2 hv3 he0 he1 he2 he3
  exact ⟨t, hv, hex, by omega⟩

/-- Over eight positions, a consistent alone class read from a wrap valley with exactly two further
valley exits `b1 < b2`, given values of size at most `X` of its cycles whenever it is a `Shape233`
or a `Shape224` class read from some valley, has a value of its cycles of size at most `X`: rebased
at the valley where its shape starts it is one of the two. -/
theorem exists_threeValley8_value_of_shapes (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hk8 : k = 8) (ε : ZMod k → Bool × Bool) (hc : Consistent ε) {q : ZMod k}
    (hw : WrapValley ε q) {b1 b2 : ℕ} (hb1 : 0 < b1) (hb12 : b1 < b2) (hb2 : b2 < k)
    (hv1 : ValleyAt ε q b1) (hv2 : ValleyAt ε q b2)
    (hno : ∀ b : ℕ, 0 < b → b < k → b ≠ b1 → b ≠ b2 → ¬ ValleyAt ε q b) {X : ℕ}
    (h233 : ∀ p : ZMod k, Shape233 ε p → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧ t.size ≤ X)
    (h224 : ∀ p : ZMod k, Shape224 ε p → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧ t.size ≤ X) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧ t.size ≤ X := by
  classical
  obtain ⟨hb1lo, -⟩ := valley_bounds hc hw hb1 (by omega) hv1
  obtain ⟨-, hb2hi⟩ := valley_bounds hc hw (by omega) hb2 hv2
  have hsep : b1 + 2 ≤ b2 := (valley_sep hc hv1 hv2 (by omega)).resolve_right (by omega)
  have hF0 : FreeOn ε q 0 b1 :=
    freeOn_of_no_valley (fun b h0 hb hv => hno b h0 (by omega) (by omega) (by omega) hv)
  have hF1 : FreeOn ε q b1 b2 :=
    freeOn_of_no_valley (fun b h0 hb hv => hno b (by omega) (by omega) (by omega) (by omega) hv)
  have hF2 : FreeOn ε q b2 k :=
    freeOn_of_no_valley (fun b h0 hb hv => hno b (by omega) hb (by omega) (by omega) hv)
  have nb1 := not_outAt_before_valley hc hv1
  have nb2 := not_outAt_before_valley hc hv2
  have nw := not_outAt_before_wrap hc hw
  have o0 : outAt ε q 0 := hw.1
  have o1 : outAt ε q b1 := hv1.1
  have o2 : outAt ε q b2 := hv2.1
  have hcases : (b1 = 2 ∧ b2 = 4) ∨ (b1 = 2 ∧ b2 = 5) ∨ (b1 = 2 ∧ b2 = 6) ∨
      (b1 = 3 ∧ b2 = 5) ∨ (b1 = 3 ∧ b2 = 6) ∨ (b1 = 4 ∧ b2 = 6) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
  · -- windows two, two and four from `q`
    exact h224 q ⟨hF0, hF1, by rw [show (8 : ℕ) = k by omega]; exact hF2, o0, o1, o2, nb1, nb2,
      by rw [show (7 : ℕ) = k - 1 by omega]; exact nw⟩
  · -- windows two, three and three from `q`
    exact h233 q ⟨hF0, hF1, by rw [show (8 : ℕ) = k by omega]; exact hF2, o0, o1, o2, nb1, nb2,
      by rw [show (7 : ℕ) = k - 1 by omega]; exact nw⟩
  · -- windows two, four and two: the shape starts at `q + 6`
    have f0 : FreeOn ε (q + ((6 : ℕ) : ZMod k)) 0 2 := by
      have := freeOn_shift hF2
      rwa [show k - 6 = 2 by omega] at this
    have f1 : FreeOn ε (q + ((6 : ℕ) : ZMod k)) 2 4 := by
      have := freeOn_wrap hF0 (t := 6) (by omega)
      rwa [show 0 + (k - 6) = 2 by omega, show 2 + (k - 6) = 4 by omega] at this
    have f2 : FreeOn ε (q + ((6 : ℕ) : ZMod k)) 4 8 := by
      have := freeOn_wrap hF1 (t := 6) (by omega)
      rwa [show 2 + (k - 6) = 4 by omega, show 6 + (k - 6) = 8 by omega] at this
    exact h224 (q + ((6 : ℕ) : ZMod k)) ⟨f0, f1, f2,
      (outAt_shift_wrap (by omega)).mpr o2, (outAt_shift_wrap (by omega)).mpr o0,
      (outAt_shift_wrap (by omega)).mpr o1,
      fun h => nw (by rw [show k - 1 = 7 by omega]; exact (outAt_shift_wrap (by omega)).mp h),
      fun h => nb1 ((outAt_shift_wrap (by omega)).mp h),
      fun h => nb2 ((outAt_shift_wrap (by omega)).mp h)⟩
  · -- windows three, two and three: the shape starts at `q + 3`
    have f0 : FreeOn ε (q + ((3 : ℕ) : ZMod k)) 0 2 := freeOn_shift hF1
    have f1 : FreeOn ε (q + ((3 : ℕ) : ZMod k)) 2 5 := by
      have h' : FreeOn ε (q + ((3 : ℕ) : ZMod k)) (5 - 3) (k - 3) := by
        intro a b hsa hab hbe ⟨hin, hout⟩
        rw [inAt_shift] at hin
        rw [outAt_shift] at hout
        exact hF2 (3 + a) (3 + b) (by omega) (by omega) (by omega) ⟨hin, hout⟩
      rwa [show 5 - 3 = 2 by omega, show k - 3 = 5 by omega] at h'
    have f2 : FreeOn ε (q + ((3 : ℕ) : ZMod k)) 5 8 := by
      have := freeOn_wrap hF0 (t := 3) (by omega)
      rwa [show 0 + (k - 3) = 5 by omega, show 3 + (k - 3) = 8 by omega] at this
    exact h233 (q + ((3 : ℕ) : ZMod k)) ⟨f0, f1, f2,
      (outAt_shift_wrap (by omega)).mpr o1, (outAt_shift_wrap (by omega)).mpr o2,
      (outAt_shift_wrap (by omega)).mpr o0,
      fun h => nb2 ((outAt_shift_wrap (by omega)).mp h),
      fun h => nw (by rw [show k - 1 = 7 by omega]; exact (outAt_shift_wrap (by omega)).mp h),
      fun h => nb1 ((outAt_shift_wrap (by omega)).mp h)⟩
  · -- windows three, three and two: the shape starts at `q + 6`
    have f0 : FreeOn ε (q + ((6 : ℕ) : ZMod k)) 0 2 := by
      have := freeOn_shift hF2
      rwa [show k - 6 = 2 by omega] at this
    have f1 : FreeOn ε (q + ((6 : ℕ) : ZMod k)) 2 5 := by
      have := freeOn_wrap hF0 (t := 6) (by omega)
      rwa [show 0 + (k - 6) = 2 by omega, show 3 + (k - 6) = 5 by omega] at this
    have f2 : FreeOn ε (q + ((6 : ℕ) : ZMod k)) 5 8 := by
      have := freeOn_wrap hF1 (t := 6) (by omega)
      rwa [show 3 + (k - 6) = 5 by omega, show 6 + (k - 6) = 8 by omega] at this
    exact h233 (q + ((6 : ℕ) : ZMod k)) ⟨f0, f1, f2,
      (outAt_shift_wrap (by omega)).mpr o2, (outAt_shift_wrap (by omega)).mpr o0,
      (outAt_shift_wrap (by omega)).mpr o1,
      fun h => nw (by rw [show k - 1 = 7 by omega]; exact (outAt_shift_wrap (by omega)).mp h),
      fun h => nb1 ((outAt_shift_wrap (by omega)).mp h),
      fun h => nb2 ((outAt_shift_wrap (by omega)).mp h)⟩
  · -- windows four, two and two: the shape starts at `q + 4`
    have f0 : FreeOn ε (q + ((4 : ℕ) : ZMod k)) 0 2 := freeOn_shift hF1
    have f1 : FreeOn ε (q + ((4 : ℕ) : ZMod k)) 2 4 := by
      have h' : FreeOn ε (q + ((4 : ℕ) : ZMod k)) (6 - 4) (k - 4) := by
        intro a b hsa hab hbe ⟨hin, hout⟩
        rw [inAt_shift] at hin
        rw [outAt_shift] at hout
        exact hF2 (4 + a) (4 + b) (by omega) (by omega) (by omega) ⟨hin, hout⟩
      rwa [show 6 - 4 = 2 by omega, show k - 4 = 4 by omega] at h'
    have f2 : FreeOn ε (q + ((4 : ℕ) : ZMod k)) 4 8 := by
      have := freeOn_wrap hF0 (t := 4) (by omega)
      rwa [show 0 + (k - 4) = 4 by omega, show 4 + (k - 4) = 8 by omega] at this
    exact h224 (q + ((4 : ℕ) : ZMod k)) ⟨f0, f1, f2,
      (outAt_shift_wrap (by omega)).mpr o1, (outAt_shift_wrap (by omega)).mpr o2,
      (outAt_shift_wrap (by omega)).mpr o0,
      fun h => nb2 ((outAt_shift_wrap (by omega)).mp h),
      fun h => nw (by rw [show k - 1 = 7 by omega]; exact (outAt_shift_wrap (by omega)).mp h),
      fun h => nb1 ((outAt_shift_wrap (by omega)).mp h)⟩

/-- Over eight positions, a consistent alone class read from a wrap valley with exactly two further
valley exits `b1 < b2`, given values of size at most `B` of the residues at its corners, has a value
of its cycles of size at most four per-top bounds plus `B + 1` each, plus three: rebased at the
valley where its shape starts it is a `Shape233` or a `Shape224` class. -/
theorem exists_threeValley8_res_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk8 : k = 8) (ε : ZMod k → Bool × Bool) (hc : Consistent ε) {q : ZMod k}
    (hw : WrapValley ε q) {b1 b2 : ℕ} (hb1 : 0 < b1) (hb12 : b1 < b2) (hb2 : b2 < k)
    (hv1 : ValleyAt ε q b1) (hv2 : ValleyAt ε q b2)
    (hno : ∀ b : ℕ, 0 < b → b < k → b ≠ b1 → b ≠ b2 → ¬ ValleyAt ε q b) {B : ℕ}
    (hra : ∀ p : ZMod k, Shape233 ε p → outAt ε p 3 → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (res233a G.deg p)).image tupleSet ∧
      t.size ≤ B)
    (hrb : ∀ p : ZMod k, Shape233 ε p → inAt ε p 6 → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (res233b G.deg p)).image tupleSet ∧
      t.size ≤ B)
    (hrc : ∀ p : ZMod k, Shape224 ε p → outAt ε p 5 ∨ inAt ε p 6 → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (res224 G.deg ε p)).image tupleSet ∧
      t.size ≤ B) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ 4 * (topBound8 k w (aloneSet G dom ε).card G.E.card + B + 1) + 3 := by
  refine exists_threeValley8_value_of_shapes G dom hk8 ε hc hw hb1 hb12 hb2 hv1 hv2 hno
    (fun p hs => ?_)
    (fun p hs => exists_shape224_res_value G dom hdom hrel hk8 ε hc p hs (hrc p hs))
  obtain ⟨t, hv, he, hsz⟩ := exists_shape233_res_value G dom hdom hrel hk8 ε hc p hs
    (hra p hs) (hrb p hs)
  exact ⟨t, hv, he, by omega⟩

/-- The 8-cycles of every width-`w` chain graph have a value of size at most `4^8 + 1` plus `4^8`
per-class bounds, each `O(w^3 N)`, plus `4^8` times `4 B` and `O(w^3 N)`, given values of size at
most `B` for the residues of the three-valley classes at their corners. -/
theorem exists_eight_cycles_value_of_residues (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk8 : k = 8) {B : ℕ}
    (hra : ∀ ε : ZMod k → Bool × Bool, Consistent ε → ∀ p : ZMod k, Shape233 ε p →
      outAt ε p 3 → ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
        t.exp = ((cycles dom (aloneSet G dom ε)).filter (res233a G.deg p)).image tupleSet ∧
        t.size ≤ B)
    (hrb : ∀ ε : ZMod k → Bool × Bool, Consistent ε → ∀ p : ZMod k, Shape233 ε p →
      inAt ε p 6 → ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
        t.exp = ((cycles dom (aloneSet G dom ε)).filter (res233b G.deg p)).image tupleSet ∧
        t.size ≤ B)
    (hrc : ∀ ε : ZMod k → Bool × Bool, Consistent ε → ∀ p : ZMod k, Shape224 ε p →
      outAt ε p 5 ∨ inAt ε p 6 → ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
        t.exp = ((cycles dom (aloneSet G dom ε)).filter (res224 G.deg ε p)).image tupleSet ∧
        t.size ≤ B) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom G.E).image tupleSet ∧
      t.size ≤ 4 ^ k + 1 + 4 ^ k * (classBound8 k w G.E.card +
        (4 * (topBound8 k w G.E.card G.E.card + B + 1) + 3)) := by
  refine exists_eight_cycles_value_of_corners G dom hdom hrel hk8
    (fun ε hc q b1 b2 hw hb1 hb12 hb2 hv1 hv2 hno _ => ?_)
  obtain ⟨t, hv, he, hs⟩ := exists_threeValley8_res_value G dom hdom hrel hk8 ε hc hw hb1 hb12
    hb2 hv1 hv2 hno (hra ε hc) (hrb ε hc) (hrc ε hc)
  refine ⟨t, hv, he, hs.trans ?_⟩
  have hcard : (aloneSet G dom ε).card ≤ G.E.card := Finset.card_le_card (aloneSet_subset ε)
  have htop : topBound8 k w (aloneSet G dom ε).card G.E.card ≤
      topBound8 k w G.E.card G.E.card := by
    unfold topBound8
    gcongr
  omega

end CutValue

end BaseMonoidLattice
