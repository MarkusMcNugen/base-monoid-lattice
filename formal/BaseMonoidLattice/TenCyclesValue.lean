/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.RunValleys10

/-!
# The 10-cycles given their cores

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`, here `N w^4`. Over ten positions a consistent pattern with neither one nor two
valleys has, read from a wrap valley, two, three or four further valley exits (`exists_valleys10`).
Its three-valley classes have windows two, two and six, two, three and five, two, five and three,
two, four and four, or three, three and four long in some rotation, each valued given a value of
every reading of its shape (`exists_threeValley10_any_value_of_shapes`), and so given values of
what its tops leave (`exists_threeValley10_any_value`). Its four-valley classes have windows two,
three, two and three, two, two, three and three, or two, two, two and four long; the first two are
valued by their shapes, and the last, where no top has a balanced diagonal, is given (`Valleys2224`,
`exists_fourValley10_any_value_of_shapes`, `exists_fourValley10_any_value`), as is the five-valley
class (`Valleys22222`). Summed over every alone pattern, the 10-cycles of every width-`w` chain
graph have a value of size `O(w^4 N)` plus given values of the three-, four- and five-valley classes
(`exists_ten_cycles_value_of_corners`), and so plus the given values of what their tops leave
(`exists_ten_cycles_value_of_cores`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

variable {k : ℕ}

/-- Read from a wrap valley, the pattern's three further valley exits lie two, two, two and four
apart in some rotation, and it has no other. -/
def Valleys2224 (ε : ZMod k → Bool × Bool) : Prop :=
  ∃ q : ZMod k, ∃ b1 b2 b3 : ℕ, WrapValley ε q ∧ ValleyAt ε q b1 ∧ ValleyAt ε q b2 ∧
    ValleyAt ε q b3 ∧ (∀ b : ℕ, 0 < b → b < k → b ≠ b1 → b ≠ b2 → b ≠ b3 → ¬ ValleyAt ε q b) ∧
    ((b1 = 2 ∧ b2 = 4 ∧ b3 = 6) ∨ (b1 = 2 ∧ b2 = 4 ∧ b3 = 8) ∨ (b1 = 2 ∧ b2 = 6 ∧ b3 = 8) ∨
      (b1 = 4 ∧ b2 = 6 ∧ b3 = 8))

/-- Read from a wrap valley, the pattern has valley exits at offsets `2`, `4`, `6` and `8`. -/
def Valleys22222 (ε : ZMod k → Bool × Bool) : Prop :=
  ∃ q : ZMod k, WrapValley ε q ∧ ValleyAt ε q 2 ∧ ValleyAt ε q 4 ∧ ValleyAt ε q 6 ∧
    ValleyAt ε q 8

/-- Two further valley exits over ten positions, each two from its neighbors and from the wrap
valley, sit at one of fifteen places, grouped by the shape of their windows. -/
lemma exits_three10 {b1 b2 : ℕ} (h1 : 2 ≤ b1) (h12 : b1 + 2 ≤ b2) (h2 : b2 ≤ 8) :
    ((b1 = 2 ∧ b2 = 4) ∨ (b1 = 2 ∧ b2 = 8) ∨ (b1 = 6 ∧ b2 = 8)) ∨
      ((b1 = 2 ∧ b2 = 5) ∨ (b1 = 3 ∧ b2 = 8) ∨ (b1 = 5 ∧ b2 = 7)) ∨
      ((b1 = 2 ∧ b2 = 7) ∨ (b1 = 5 ∧ b2 = 8) ∨ (b1 = 3 ∧ b2 = 5)) ∨
      ((b1 = 2 ∧ b2 = 6) ∨ (b1 = 4 ∧ b2 = 6) ∨ (b1 = 4 ∧ b2 = 8)) ∨
      ((b1 = 3 ∧ b2 = 6) ∨ (b1 = 3 ∧ b2 = 7) ∨ (b1 = 4 ∧ b2 = 7)) := by
  have hb1 : b1 ≤ 6 := by omega
  interval_cases b1 <;> interval_cases b2 <;> decide

variable {V : Type*} [LinearOrder V] [Fintype V] {w : ℕ} [NeZero k]

/-- The cycles of the alone class `ε` that a predicate keeps have a value of size at most `B`. -/
def HasClassValue (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k) (ε : ZMod k → Bool × Bool)
    (P : (ZMod k → V) → Prop) [DecidablePred P] (B : ℕ) : Prop :=
  ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
    t.exp = ((cycles dom (aloneSet G dom ε)).filter P).image tupleSet ∧ t.size ≤ B

/-- Over ten positions, a consistent alone class read from a wrap valley with exactly two further
valley exits, given a value of size at most `X` of the cycles of every `Shape2233`, `Shape235`,
`Shape253`, `Shape244` and `Shape334` reading, has a value of its cycles of size at most `X`: its
windows are two, two and six, two, three and five, two, five and three, two, four and four, or
three, three and four long in some rotation. -/
theorem exists_threeValley10_any_value_of_shapes (G : ChainGraph V (ZMod k) w)
    (dom : V → ZMod k) (hk10 : k = 10) (ε : ZMod k → Bool × Bool) (hc : Consistent ε)
    {q : ZMod k} (hw : WrapValley ε q) {b1 b2 : ℕ} (hb1 : 0 < b1) (hb12 : b1 < b2)
    (hb2 : b2 < k) (hv1 : ValleyAt ε q b1) (hv2 : ValleyAt ε q b2)
    (hno : ∀ b : ℕ, 0 < b → b < k → b ≠ b1 → b ≠ b2 → ¬ ValleyAt ε q b) {X : ℕ}
    (h2233 : ∀ p : ZMod k, Shape2233 ε p → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧ t.size ≤ X)
    (h235 : ∀ p : ZMod k, Shape235 ε p → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧ t.size ≤ X)
    (h253 : ∀ p : ZMod k, Shape253 ε p → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧ t.size ≤ X)
    (h244 : ∀ p : ZMod k, Shape244 ε p → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧ t.size ≤ X)
    (h334 : ∀ p : ZMod k, Shape334 ε p → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧ t.size ≤ X) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧ t.size ≤ X := by
  obtain ⟨hb1lo, -⟩ := valley_bounds hc hw hb1 (by omega) hv1
  obtain ⟨-, hb2hi⟩ := valley_bounds hc hw (by omega) hb2 hv2
  have hsep : b1 + 2 ≤ b2 := (valley_sep hc hv1 hv2 (by omega)).resolve_right (by omega)
  rcases exits_three10 hb1lo hsep (by omega) with h | h | h | h | h
  · exact exists_threeValley10_226_value_of_shapes G dom hk10 ε hc hw h hv1 hv2 hno h2233
  · exact exists_threeValley10_235_value_of_shapes G dom hk10 ε hc hw h hv1 hv2 hno h235
  · exact exists_threeValley10_253_value_of_shapes G dom hk10 ε hc hw h hv1 hv2 hno h253
  · exact exists_threeValley10_244_value_of_shapes G dom hk10 ε hc hw h hv1 hv2 hno h244
  · exact exists_threeValley10_334_value_of_shapes G dom hk10 ε hc hw h hv1 hv2 hno h334

/-- Over ten positions, a consistent alone class read from a wrap valley with exactly two further
valley exits, given values of size at most `B` of what its tops leave, has a value of its cycles
of size at most three three-valley per-top bounds plus `B + 1` each, plus two, plus four four-cut
per-top bounds plus `B + 1` each, plus three. -/
theorem exists_threeValley10_any_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk10 : k = 10) (ε : ZMod k → Bool × Bool) (hc : Consistent ε) {q : ZMod k}
    (hw : WrapValley ε q) {b1 b2 : ℕ} (hb1 : 0 < b1) (hb12 : b1 < b2) (hb2 : b2 < k)
    (hv1 : ValleyAt ε q b1) (hv2 : ValleyAt ε q b2)
    (hno : ∀ b : ℕ, 0 < b → b < k → b ≠ b1 → b ≠ b2 → ¬ ValleyAt ε q b) {B : ℕ}
    (hra244 : ∀ p : ZMod k, Shape244 ε p → outAt ε p 3 ∨ outAt ε p 4 →
      HasClassValue G dom ε (res244a G.deg p) B)
    (hrb244 : ∀ p : ZMod k, Shape244 ε p → inAt ε p 7 ∨ inAt ε p 8 →
      HasClassValue G dom ε (res244b G.deg p) B)
    (hra334 : ∀ p : ZMod k, Shape334 ε p → outAt ε p 4 →
      HasClassValue G dom ε (lo334a ε G.deg p) B)
    (hrb334 : ∀ p : ZMod k, Shape334 ε p → outAt ε p 7 ∨ inAt ε p 8 →
      HasClassValue G dom ε (lo334b ε G.deg p) B)
    (hrc334 : ∀ p : ZMod k, Shape334 ε p → inAt ε p 1 →
      HasClassValue G dom ε (lo334c ε G.deg p) B)
    (hra235 : ∀ p : ZMod k, Shape235 ε p → outAt ε p 3 →
      HasClassValue G dom ε (res235a G.deg p) B)
    (hrb235 : ∀ p : ZMod k, Shape235 ε p → outAt ε p 6 ∨ inAt ε p 7 ∨ inAt ε p 8 →
      HasClassValue G dom ε (lo235b ε G.deg p) B)
    (hrc235 : ∀ p : ZMod k, Shape235 ε p → outAt ε p 8 →
      HasClassValue G dom ε (res235c G.deg p) B)
    (hrd235 : ∀ p : ZMod k, Shape235 ε p → inAt ε p 3 →
      HasClassValue G dom ε (lo235d ε G.deg p) B)
    (hra253 : ∀ p : ZMod k, Shape253 ε p → outAt ε p 3 ∨ outAt ε p 4 ∨ inAt ε p 5 →
      HasClassValue G dom ε (lo253a ε G.deg p) B)
    (hrb253 : ∀ p : ZMod k, Shape253 ε p → inAt ε p 8 →
      HasClassValue G dom ε (res253b G.deg p) B)
    (hrc253 : ∀ p : ZMod k, Shape253 ε p → outAt ε p 8 →
      HasClassValue G dom ε (lo253c ε G.deg p) B)
    (hrd253 : ∀ p : ZMod k, Shape253 ε p → inAt ε p 3 →
      HasClassValue G dom ε (res253d G.deg p) B)
    (hra2233 : ∀ p : ZMod k, Shape2233 ε p → HasClassValue G dom ε (run2233a G.deg p) B)
    (hrb2233 : ∀ p : ZMod k, Shape2233 ε p →
      outAt ε p 5 ∨ outAt ε p 6 ∨ inAt ε p 7 ∨ inAt ε p 8 →
      HasClassValue G dom ε (lo2233b ε G.deg p) B)
    (hrc2233 : ∀ p : ZMod k, Shape2233 ε p → HasClassValue G dom ε (run2233c G.deg p) B) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ 3 * (topBound9v k w (aloneSet G dom ε).card G.E.card + B + 1) + 2 +
        (4 * (topBound9 k w (aloneSet G dom ε).card G.E.card + B + 1) + 3) := by
  refine exists_threeValley10_any_value_of_shapes G dom hk10 ε hc hw hb1 hb12 hb2 hv1 hv2 hno
    (fun p hs => ?_) (fun p hs => ?_) (fun p hs => ?_) (fun p hs => ?_) (fun p hs => ?_)
  · obtain ⟨t, hv, he, hsz⟩ := exists_shape2233_value G dom hdom hrel hk10 ε hc p hs
      (hra2233 p hs) (hrb2233 p hs) (hrc2233 p hs)
    exact ⟨t, hv, he, by omega⟩
  · obtain ⟨t, hv, he, hsz⟩ := exists_shape235_res_value G dom hdom hrel hk10 ε hc p hs
      (hra235 p hs) (hrb235 p hs) (hrc235 p hs) (hrd235 p hs)
    exact ⟨t, hv, he, by omega⟩
  · obtain ⟨t, hv, he, hsz⟩ := exists_shape253_res_value G dom hdom hrel hk10 ε hc p hs
      (hra253 p hs) (hrb253 p hs) (hrc253 p hs) (hrd253 p hs)
    exact ⟨t, hv, he, by omega⟩
  · obtain ⟨t, hv, he, hsz⟩ := exists_shape244_res_value G dom hdom hrel hk10 ε hc p hs
      (hra244 p hs) (hrb244 p hs)
    exact ⟨t, hv, he, by omega⟩
  · obtain ⟨t, hv, he, hsz⟩ := exists_shape334_res_value G dom hdom hrel hk10 ε hc p hs
      (hra334 p hs) (hrb334 p hs) (hrc334 p hs)
    exact ⟨t, hv, he, by omega⟩

/-- Over ten positions, a consistent alone class read from a wrap valley with exactly three
further valley exits, given a value of size at most `X` of the cycles of every `Shape2323` and
`Shape2233` reading and of its cycles when its exits lie two, two, two and four apart, has a value
of its cycles of size at most `X`. -/
theorem exists_fourValley10_any_value_of_shapes (G : ChainGraph V (ZMod k) w)
    (dom : V → ZMod k) (hk10 : k = 10) (ε : ZMod k → Bool × Bool) (hc : Consistent ε)
    {q : ZMod k} (hw : WrapValley ε q) {b1 b2 b3 : ℕ} (hb1 : 0 < b1) (hb12 : b1 < b2)
    (hb23 : b2 < b3) (hb3 : b3 < k) (hv1 : ValleyAt ε q b1) (hv2 : ValleyAt ε q b2)
    (hv3 : ValleyAt ε q b3)
    (hno : ∀ b : ℕ, 0 < b → b < k → b ≠ b1 → b ≠ b2 → b ≠ b3 → ¬ ValleyAt ε q b) {X : ℕ}
    (h2323 : ∀ p : ZMod k, Shape2323 ε p → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧ t.size ≤ X)
    (h2233 : ∀ p : ZMod k, Shape2233 ε p → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧ t.size ≤ X)
    (h2224 : Valleys2224 ε → ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧ t.size ≤ X) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧ t.size ≤ X := by
  obtain ⟨hb1lo, -⟩ := valley_bounds hc hw hb1 (by omega) hv1
  obtain ⟨-, hb3hi⟩ := valley_bounds hc hw (by omega) hb3 hv3
  have hs12 : b1 + 2 ≤ b2 := (valley_sep hc hv1 hv2 (by omega)).resolve_right (by omega)
  have hs23 : b2 + 2 ≤ b3 := (valley_sep hc hv2 hv3 (by omega)).resolve_right (by omega)
  have hcases : ((b1 = 2 ∧ b2 = 5 ∧ b3 = 7) ∨ (b1 = 3 ∧ b2 = 5 ∧ b3 = 8)) ∨
      ((b1 = 2 ∧ b2 = 4 ∧ b3 = 7) ∨ (b1 = 2 ∧ b2 = 5 ∧ b3 = 8) ∨
        (b1 = 3 ∧ b2 = 6 ∧ b3 = 8) ∨ (b1 = 3 ∧ b2 = 5 ∧ b3 = 7)) ∨
      ((b1 = 2 ∧ b2 = 4 ∧ b3 = 6) ∨ (b1 = 2 ∧ b2 = 4 ∧ b3 = 8) ∨
        (b1 = 2 ∧ b2 = 6 ∧ b3 = 8) ∨ (b1 = 4 ∧ b2 = 6 ∧ b3 = 8)) := by omega
  rcases hcases with h | h | h
  · exact exists_fourValley10_2323_value_of_shapes G dom hk10 ε hc hw h hv1 hv2 hv3 hno h2323
  · exact exists_fourValley10_2233_value_of_shapes G dom hk10 ε hc hw h hv1 hv2 hv3 hno h2233
  · exact h2224 ⟨q, b1, b2, b3, hw, hv1, hv2, hv3, hno, h⟩

/-- Over ten positions, a consistent alone class read from a wrap valley with exactly three
further valley exits, given values of size at most `B` of what its tops leave and of its cycles
when its exits lie two, two, two and four apart, has a value of its cycles of size at most four
four-cut per-top bounds plus `B + 1` each, plus three, plus `B`. -/
theorem exists_fourValley10_any_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk10 : k = 10) (ε : ZMod k → Bool × Bool) (hc : Consistent ε) {q : ZMod k}
    (hw : WrapValley ε q) {b1 b2 b3 : ℕ} (hb1 : 0 < b1) (hb12 : b1 < b2) (hb23 : b2 < b3)
    (hb3 : b3 < k) (hv1 : ValleyAt ε q b1) (hv2 : ValleyAt ε q b2) (hv3 : ValleyAt ε q b3)
    (hno : ∀ b : ℕ, 0 < b → b < k → b ≠ b1 → b ≠ b2 → b ≠ b3 → ¬ ValleyAt ε q b) {B : ℕ}
    (hra2323 : ∀ p : ZMod k, Shape2323 ε p → outAt ε p 3 →
      HasClassValue G dom ε (res2323a G.deg p) B)
    (hrb2323 : ∀ p : ZMod k, Shape2323 ε p → inAt ε p 3 →
      HasClassValue G dom ε (res2323b G.deg p) B)
    (hra2233 : ∀ p : ZMod k, Shape2233 ε p → HasClassValue G dom ε (run2233a G.deg p) B)
    (hrb2233 : ∀ p : ZMod k, Shape2233 ε p →
      outAt ε p 5 ∨ outAt ε p 6 ∨ inAt ε p 7 ∨ inAt ε p 8 →
      HasClassValue G dom ε (lo2233b ε G.deg p) B)
    (hrc2233 : ∀ p : ZMod k, Shape2233 ε p → HasClassValue G dom ε (run2233c G.deg p) B)
    (h2224 : Valleys2224 ε → ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧ t.size ≤ B) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ 4 * (topBound9 k w (aloneSet G dom ε).card G.E.card + B + 1) + 3 + B := by
  refine exists_fourValley10_any_value_of_shapes G dom hk10 ε hc hw hb1 hb12 hb23 hb3 hv1 hv2
    hv3 hno (fun p hs => ?_) (fun p hs => ?_) (fun h => ?_)
  · obtain ⟨t, hv, he, hsz⟩ := exists_shape2323_res_value G dom hdom hrel hk10 ε hc p hs hra2323
      hrb2323
    exact ⟨t, hv, he, by omega⟩
  · obtain ⟨t, hv, he, hsz⟩ := exists_shape2233_value G dom hdom hrel hk10 ε hc p hs
      (hra2233 p hs) (hrb2233 p hs) (hrc2233 p hs)
    exact ⟨t, hv, he, by omega⟩
  · obtain ⟨t, hv, he, hsz⟩ := h2224 h
    exact ⟨t, hv, he, by omega⟩

/-- The bound per alone class over `k` positions for `N` tuples, given bounds `B3`, `B4` and `B5`
on the three-, four- and five-valley classes: the one-valley and two-valley bounds plus those. -/
def classBound10c (k w N B3 B4 B5 : ℕ) : ℕ :=
  (2 * k + 14) * (2 * ((4 * w) ^ ((k - 1) / 2) * N)) + 2 +
    ((8 * k + 60) * (4 ^ k * ((4 * w) ^ ((k - 1) / 2) * N)) + 2) + B3 + B4 + B5

/-- The bound per alone class over `k` positions for `N` tuples and given values at most `B`: the
one-valley, two-valley, three-valley and four-valley bounds and the given class values together. -/
def classBound10 (k w N B : ℕ) : ℕ :=
  classBound10c k w N
    (3 * (topBound9v k w N N + B + 1) + 2 + (4 * (topBound9 k w N N + B + 1) + 3))
    (4 * (topBound9 k w N N + B + 1) + 3 + B) B

/-- The 10-cycles of every width-`w` chain graph have a value of size at most `4^10 + 1` plus
`4^10` per-class bounds, given values of size at most `B3`, `B4` and `B5` of the three-, four- and
five-valley classes read from a wrap valley: every alone class has one, two, three, four or five
valleys, a class marking a tuple both ways has no cycles, and the other classes have values of
their cycles. -/
theorem exists_ten_cycles_value_of_corners (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk10 : k = 10) {B3 B4 B5 : ℕ}
    (hc3 : ∀ ε : ZMod k → Bool × Bool, Consistent ε → ∀ (q : ZMod k) (b1 b2 : ℕ),
      WrapValley ε q → 0 < b1 → b1 < b2 → b2 < k → ValleyAt ε q b1 → ValleyAt ε q b2 →
      (∀ b : ℕ, 0 < b → b < k → b ≠ b1 → b ≠ b2 → ¬ ValleyAt ε q b) →
      ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
        t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧ t.size ≤ B3)
    (hc4 : ∀ ε : ZMod k → Bool × Bool, Consistent ε → ∀ (q : ZMod k) (b1 b2 b3 : ℕ),
      WrapValley ε q → 0 < b1 → b1 < b2 → b2 < b3 → b3 < k → ValleyAt ε q b1 →
      ValleyAt ε q b2 → ValleyAt ε q b3 →
      (∀ b : ℕ, 0 < b → b < k → b ≠ b1 → b ≠ b2 → b ≠ b3 → ¬ ValleyAt ε q b) →
      ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
        t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧ t.size ≤ B4)
    (hc5 : ∀ ε : ZMod k → Bool × Bool, Consistent ε → Valleys22222 ε →
      ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
        t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧ t.size ≤ B5) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom G.E).image tupleSet ∧
      t.size ≤ 4 ^ k + 1 + 4 ^ k * classBound10c k w G.E.card B3 B4 B5 := by
  classical
  have hval : ∀ ε : ZMod k → Bool × Bool, ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ classBound10c k w G.E.card B3 B4 B5 := by
    intro ε
    have hcard : (aloneSet G dom ε).card ≤ G.E.card := Finset.card_le_card (aloneSet_subset ε)
    unfold classBound10c
    by_cases hc : Consistent ε
    · by_cases h1 : OneValley ε
      · obtain ⟨q, hq⟩ := h1
        obtain ⟨t, hv, he, hs⟩ := exists_oneValley_alone_value (by omega) G dom hdom ε q hq
        refine ⟨t, hv, he, hs.trans ?_⟩
        have : (2 * k + 14) * (2 * ((4 * w) ^ ((k - 1) / 2) * (aloneSet G dom ε).card)) ≤
            (2 * k + 14) * (2 * ((4 * w) ^ ((k - 1) / 2) * G.E.card)) := by gcongr
        omega
      · by_cases h2 : TwoValleys ε
        · obtain ⟨t, hv, he, hs⟩ := exists_twoValleys_alone_value G dom hdom hrel ε h2
          refine ⟨t, hv, he, hs.trans ?_⟩
          have : (8 * k + 60) * (4 ^ k * ((4 * w) ^ ((k - 1) / 2) * (aloneSet G dom ε).card)) ≤
              (8 * k + 60) * (4 ^ k * ((4 * w) ^ ((k - 1) / 2) * G.E.card)) := by gcongr
          omega
        · obtain ⟨q, hw, ⟨b1, b2, hb1, hb12, hb2, hvb1, hvb2, hno⟩ |
              ⟨b1, b2, b3, hb1, hb12, hb23, hb3, hvb1, hvb2, hvb3, hno⟩ |
              ⟨hv2, hv4, hv6, hv8⟩⟩ := exists_valleys10 hk10 hc h1 h2
          · obtain ⟨t, hv, he, hs⟩ := hc3 ε hc q b1 b2 hw hb1 hb12 hb2 hvb1 hvb2 hno
            exact ⟨t, hv, he, by omega⟩
          · obtain ⟨t, hv, he, hs⟩ := hc4 ε hc q b1 b2 b3 hw hb1 hb12 hb23 hb3 hvb1 hvb2 hvb3 hno
            exact ⟨t, hv, he, by omega⟩
          · obtain ⟨t, hv, he, hs⟩ := hc5 ε hc ⟨q, hw, hv2, hv4, hv6, hv8⟩
            exact ⟨t, hv, he, by omega⟩
    · unfold Consistent at hc
      push Not at hc
      obtain ⟨p, hp1, hp2⟩ := hc
      refine ⟨FVal.zero, trivial, ?_, by rw [FVal.size_zero]; omega⟩
      rw [cycles_aloneSet_eq_empty hdom ε ⟨hp1, hp2⟩, Finset.image_empty]
      rfl
  choose f hfv hfe hfs using hval
  refine ⟨FVal.sumOver Finset.univ f, ?_, ?_, (FVal.size_sumOver_le _ _).trans ?_⟩
  · refine FVal.valid_sumOver (fun ε _ => hfv ε) (fun ε _ ε' _ h => ?_)
    rw [hfe ε, hfe ε']
    exact disjoint_alone_classes hdom h
  · ext X
    rw [FVal.mem_exp_sumOver, image_cycles_eq_biUnion_alone hdom, Finset.mem_biUnion]
    constructor
    · rintro ⟨ε, hε, hX⟩
      exact ⟨ε, hε, by rwa [hfe ε] at hX⟩
    · rintro ⟨ε, hε, hX⟩
      exact ⟨ε, hε, by rwa [hfe ε]⟩
  · have hcard : (Finset.univ : Finset (ZMod k → Bool × Bool)).card = 4 ^ k := by
      simp [ZMod.card]
    have hsum : ∑ ε ∈ (Finset.univ : Finset (ZMod k → Bool × Bool)), (f ε).size ≤
        4 ^ k * classBound10c k w G.E.card B3 B4 B5 := by
      calc ∑ ε ∈ (Finset.univ : Finset (ZMod k → Bool × Bool)), (f ε).size
          ≤ ∑ _ε ∈ (Finset.univ : Finset (ZMod k → Bool × Bool)),
              classBound10c k w G.E.card B3 B4 B5 := Finset.sum_le_sum (fun ε _ => hfs ε)
        _ = 4 ^ k * classBound10c k w G.E.card B3 B4 B5 := by
            rw [Finset.sum_const, smul_eq_mul, hcard]
    rw [hcard]
    omega

/-- The 10-cycles of every width-`w` chain graph have a value of size at most `4^10 + 1` plus
`4^10` per-class bounds, each `O(w^4 N)` plus the given values' bound `B`, given values of size at
most `B` of what the three- and four-valley classes' tops leave, of the four-valley classes whose
exits lie two, two, two and four apart, and of the five-valley classes: every alone class has one,
two, three, four or five valleys, a class marking a tuple both ways has no cycles, and the other
classes have values of their cycles. -/
theorem exists_ten_cycles_value_of_cores (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk10 : k = 10) {B : ℕ}
    (hra244 : ∀ ε : ZMod k → Bool × Bool, Consistent ε → ∀ p : ZMod k, Shape244 ε p →
      outAt ε p 3 ∨ outAt ε p 4 → HasClassValue G dom ε (res244a G.deg p) B)
    (hrb244 : ∀ ε : ZMod k → Bool × Bool, Consistent ε → ∀ p : ZMod k, Shape244 ε p →
      inAt ε p 7 ∨ inAt ε p 8 → HasClassValue G dom ε (res244b G.deg p) B)
    (hra334 : ∀ ε : ZMod k → Bool × Bool, Consistent ε → ∀ p : ZMod k, Shape334 ε p →
      outAt ε p 4 → HasClassValue G dom ε (lo334a ε G.deg p) B)
    (hrb334 : ∀ ε : ZMod k → Bool × Bool, Consistent ε → ∀ p : ZMod k, Shape334 ε p →
      outAt ε p 7 ∨ inAt ε p 8 → HasClassValue G dom ε (lo334b ε G.deg p) B)
    (hrc334 : ∀ ε : ZMod k → Bool × Bool, Consistent ε → ∀ p : ZMod k, Shape334 ε p →
      inAt ε p 1 → HasClassValue G dom ε (lo334c ε G.deg p) B)
    (hra235 : ∀ ε : ZMod k → Bool × Bool, Consistent ε → ∀ p : ZMod k, Shape235 ε p →
      outAt ε p 3 → HasClassValue G dom ε (res235a G.deg p) B)
    (hrb235 : ∀ ε : ZMod k → Bool × Bool, Consistent ε → ∀ p : ZMod k, Shape235 ε p →
      outAt ε p 6 ∨ inAt ε p 7 ∨ inAt ε p 8 → HasClassValue G dom ε (lo235b ε G.deg p) B)
    (hrc235 : ∀ ε : ZMod k → Bool × Bool, Consistent ε → ∀ p : ZMod k, Shape235 ε p →
      outAt ε p 8 → HasClassValue G dom ε (res235c G.deg p) B)
    (hrd235 : ∀ ε : ZMod k → Bool × Bool, Consistent ε → ∀ p : ZMod k, Shape235 ε p →
      inAt ε p 3 → HasClassValue G dom ε (lo235d ε G.deg p) B)
    (hra253 : ∀ ε : ZMod k → Bool × Bool, Consistent ε → ∀ p : ZMod k, Shape253 ε p →
      outAt ε p 3 ∨ outAt ε p 4 ∨ inAt ε p 5 → HasClassValue G dom ε (lo253a ε G.deg p) B)
    (hrb253 : ∀ ε : ZMod k → Bool × Bool, Consistent ε → ∀ p : ZMod k, Shape253 ε p →
      inAt ε p 8 → HasClassValue G dom ε (res253b G.deg p) B)
    (hrc253 : ∀ ε : ZMod k → Bool × Bool, Consistent ε → ∀ p : ZMod k, Shape253 ε p →
      outAt ε p 8 → HasClassValue G dom ε (lo253c ε G.deg p) B)
    (hrd253 : ∀ ε : ZMod k → Bool × Bool, Consistent ε → ∀ p : ZMod k, Shape253 ε p →
      inAt ε p 3 → HasClassValue G dom ε (res253d G.deg p) B)
    (hra2233 : ∀ ε : ZMod k → Bool × Bool, Consistent ε → ∀ p : ZMod k, Shape2233 ε p →
      HasClassValue G dom ε (run2233a G.deg p) B)
    (hrb2233 : ∀ ε : ZMod k → Bool × Bool, Consistent ε → ∀ p : ZMod k, Shape2233 ε p →
      outAt ε p 5 ∨ outAt ε p 6 ∨ inAt ε p 7 ∨ inAt ε p 8 →
      HasClassValue G dom ε (lo2233b ε G.deg p) B)
    (hrc2233 : ∀ ε : ZMod k → Bool × Bool, Consistent ε → ∀ p : ZMod k, Shape2233 ε p →
      HasClassValue G dom ε (run2233c G.deg p) B)
    (hra2323 : ∀ ε : ZMod k → Bool × Bool, Consistent ε → ∀ p : ZMod k, Shape2323 ε p →
      outAt ε p 3 → HasClassValue G dom ε (res2323a G.deg p) B)
    (hrb2323 : ∀ ε : ZMod k → Bool × Bool, Consistent ε → ∀ p : ZMod k, Shape2323 ε p →
      inAt ε p 3 → HasClassValue G dom ε (res2323b G.deg p) B)
    (h2224 : ∀ ε : ZMod k → Bool × Bool, Consistent ε → Valleys2224 ε →
      ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
        t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧ t.size ≤ B)
    (h22222 : ∀ ε : ZMod k → Bool × Bool, Consistent ε → Valleys22222 ε →
      ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
        t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧ t.size ≤ B) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom G.E).image tupleSet ∧
      t.size ≤ 4 ^ k + 1 + 4 ^ k * classBound10 k w G.E.card B := by
  have hmono : ∀ ε : ZMod k → Bool × Bool,
      topBound9 k w (aloneSet G dom ε).card G.E.card ≤ topBound9 k w G.E.card G.E.card ∧
      topBound9v k w (aloneSet G dom ε).card G.E.card ≤ topBound9v k w G.E.card G.E.card := by
    intro ε
    have hcard : (aloneSet G dom ε).card ≤ G.E.card := Finset.card_le_card (aloneSet_subset ε)
    refine ⟨?_, ?_⟩
    · unfold topBound9
      gcongr
    · unfold topBound9v
      gcongr
  unfold classBound10
  refine exists_ten_cycles_value_of_corners G dom hdom hrel hk10
    (fun ε hc q b1 b2 hw hb1 hb12 hb2 hv1 hv2 hno => ?_)
    (fun ε hc q b1 b2 b3 hw hb1 hb12 hb23 hb3 hv1 hv2 hv3 hno => ?_) h22222
  · have h := hmono ε
    obtain ⟨t, hv, he, hs⟩ := exists_threeValley10_any_value G dom hdom hrel hk10 ε hc hw
      hb1 hb12 hb2 hv1 hv2 hno (hra244 ε hc) (hrb244 ε hc) (hra334 ε hc)
      (hrb334 ε hc) (hrc334 ε hc) (hra235 ε hc) (hrb235 ε hc) (hrc235 ε hc)
      (hrd235 ε hc) (hra253 ε hc) (hrb253 ε hc) (hrc253 ε hc) (hrd253 ε hc)
      (hra2233 ε hc) (hrb2233 ε hc) (hrc2233 ε hc)
    exact ⟨t, hv, he, by omega⟩
  · have h := hmono ε
    obtain ⟨t, hv, he, hs⟩ := exists_fourValley10_any_value G dom hdom hrel hk10 ε hc hw
      hb1 hb12 hb23 hb3 hv1 hv2 hv3 hno (hra2323 ε hc) (hrb2323 ε hc)
      (hra2233 ε hc) (hrb2233 ε hc) (hrc2233 ε hc) (h2224 ε hc)
    exact ⟨t, hv, he, by omega⟩

end CutValue

end BaseMonoidLattice
