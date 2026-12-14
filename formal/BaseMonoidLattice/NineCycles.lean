/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.ThreeValleys9c

/-!
# The 9-cycles' valley shapes

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`, here `N w^4`. Over nine positions a consistent pattern with neither one nor two
valleys has, read from a wrap valley, exactly two or exactly three further valley exits: every exit
lies in `[2, 7]` and any two lie two apart (`exists_valleys9`). A three-valley class with every
window at most four long is valued by `exists_threeValley9_value_of_shapes`; with a window five long
its windows are two, two and five, and rebased at the valley after the two two-long windows' start
it is a `Shape225` class, so given values of the shapes every three-valley class has a value
(`exists_threeValley9_any_value_of_shapes`), and given values of their residues too
(`exists_threeValley9_any_res_value`). With the one-, two- and four-valley classes, the 9-cycles of
every width-`w` chain graph have a value given values of the three- and four-valley classes
(`classBound9c`, `exists_nine_cycles_value_of_corners`), or of their residues
(`exists_nine_cycles_value_of_residues`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

variable {k : ℕ}

/-- A consistent pattern over nine positions with neither one nor two valleys has, read from a wrap
valley, exactly two further valley exits or exactly three. -/
lemma exists_valleys9 {ε : ZMod k → Bool × Bool} [NeZero k] (hk9 : k = 9) (hc : Consistent ε)
    (h1 : ¬ OneValley ε) (h2 : ¬ TwoValleys ε) :
    ∃ q, WrapValley ε q ∧
      ((∃ b1 b2, 0 < b1 ∧ b1 < b2 ∧ b2 < k ∧ ValleyAt ε q b1 ∧ ValleyAt ε q b2 ∧
          ∀ b : ℕ, 0 < b → b < k → b ≠ b1 → b ≠ b2 → ¬ ValleyAt ε q b) ∨
        (∃ b1 b2 b3, 0 < b1 ∧ b1 < b2 ∧ b2 < b3 ∧ b3 < k ∧ ValleyAt ε q b1 ∧ ValleyAt ε q b2 ∧
          ValleyAt ε q b3 ∧ ∀ b : ℕ, 0 < b → b < k → b ≠ b1 → b ≠ b2 → b ≠ b3 →
            ¬ ValleyAt ε q b)) := by
  classical
  obtain ⟨q, hw⟩ := exists_wrapValley h1
  refine ⟨q, hw, ?_⟩
  set Vs := (Finset.Ioo 0 k).filter (fun b => ValleyAt ε q b) with hVs
  have hmem : ∀ b, b ∈ Vs ↔ 0 < b ∧ b < k ∧ ValleyAt ε q b := by
    intro b
    rw [hVs, Finset.mem_filter, Finset.mem_Ioo, and_assoc]
  have hfacts : ∀ b ∈ Vs, 2 ≤ b ∧ b + 2 ≤ k := by
    intro b hb
    obtain ⟨hb0, hbk, hvb⟩ := (hmem b).mp hb
    exact valley_bounds hc hw hb0 hbk hvb
  have hsep : ∀ a ∈ Vs, ∀ b ∈ Vs, a ≠ b → a + 2 ≤ b ∨ b + 2 ≤ a := by
    intro a ha b hb hab
    exact valley_sep hc ((hmem a).mp ha).2.2 ((hmem b).mp hb).2.2 hab
  have hnot4 : ¬ 3 < Vs.card := by
    intro h4
    obtain ⟨s, hsV, hs4⟩ := Finset.exists_subset_card_eq h4
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_four.mp hs4
    have ha : a ∈ Vs := hsV (by simp)
    have hb : b ∈ Vs := hsV (by simp)
    have hc' : c ∈ Vs := hsV (by simp)
    have hd : d ∈ Vs := hsV (by simp)
    have := hfacts a ha
    have := hfacts b hb
    have := hfacts c hc'
    have := hfacts d hd
    have := hsep a ha b hb hab
    have := hsep a ha c hc' hac
    have := hsep a ha d hd had
    have := hsep b hb c hc' hbc
    have := hsep b hb d hd hbd
    have := hsep c hc' d hd hcd
    omega
  have hge2 : 2 ≤ Vs.card := by
    rcases Nat.lt_or_ge Vs.card 2 with hlt | hge
    · exfalso
      interval_cases h : Vs.card
      · have hV0 : Vs = ∅ := Finset.card_eq_zero.mp h
        exact h1 (oneValley_of_wrap (fun b hb0 hbk hv => by
          have hbV := (hmem b).mpr ⟨hb0, hbk, hv⟩
          rw [hV0] at hbV
          simp at hbV))
      · obtain ⟨b1, hb1⟩ := Finset.card_eq_one.mp h
        have hb1mem := (hmem b1).mp (hb1 ▸ Finset.mem_singleton_self b1)
        exact h2 (twoValleys_of_wrap hc hw hb1mem.1 hb1mem.2.1 hb1mem.2.2
          (fun b hb0 hbk hne hv => hne (Finset.mem_singleton.mp
            (hb1 ▸ (hmem b).mpr ⟨hb0, hbk, hv⟩))))
    · exact hge
  rcases Nat.lt_or_ge Vs.card 3 with h3 | h3
  · left
    obtain ⟨x, y, hxy, hVxy⟩ := Finset.card_eq_two.mp (by omega : Vs.card = 2)
    have hx := (hmem x).mp (hVxy ▸ Finset.mem_insert_self x {y})
    have hy := (hmem y).mp (hVxy ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    have hother : ∀ b : ℕ, 0 < b → b < k → b ≠ x → b ≠ y → ¬ ValleyAt ε q b := by
      intro b hb0 hbk hbx hby hv
      have hbV := (hmem b).mpr ⟨hb0, hbk, hv⟩
      rw [hVxy, Finset.mem_insert, Finset.mem_singleton] at hbV
      rcases hbV with h | h
      · exact hbx h
      · exact hby h
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨x, y, hx.1, h, hy.2.1, hx.2.2, hy.2.2, hother⟩
    · exact ⟨y, x, hy.1, h, hx.2.1, hy.2.2, hx.2.2,
        fun b hb0 hbk hby hbx => hother b hb0 hbk hbx hby⟩
  · right
    obtain ⟨a, b, c, hab, hac, hbc, hVabc⟩ := Finset.card_eq_three.mp (by omega : Vs.card = 3)
    have ha : a ∈ Vs := by rw [hVabc]; simp
    have hb : b ∈ Vs := by rw [hVabc]; simp
    have hc' : c ∈ Vs := by rw [hVabc]; simp
    have := hfacts a ha
    have := hfacts b hb
    have := hfacts c hc'
    have := hsep a ha b hb hab
    have := hsep a ha c hc' hac
    have := hsep b hb c hc' hbc
    have hval : ∀ n, n ∈ Vs ↔ (n = a ∨ n = b ∨ n = c) := by
      intro n
      rw [hVabc]
      simp
    have hv : ∀ n : ℕ, (n = a ∨ n = b ∨ n = c) → ValleyAt ε q n := fun n hn =>
      ((hmem n).mp ((hval n).mpr hn)).2.2
    refine ⟨min a (min b c), a + b + c - min a (min b c) - max a (max b c), max a (max b c),
      by omega, by omega, by omega, by omega, hv _ (by omega), hv _ (by omega), hv _ (by omega),
      fun n hn0 hnk h1' h2' h3' hvn => ?_⟩
    have hnV := (hval n).mp ((hmem n).mpr ⟨hn0, hnk, hvn⟩)
    omega

variable {V : Type*} [LinearOrder V] [Fintype V] {w : ℕ} [NeZero k]

/-- Over nine positions, a consistent alone class read from a wrap valley with exactly two further
valley exits, given values of size at most `X` of its cycles whenever it is a `Shape234`, a
`Shape243` or a `Shape225` class read from some valley, `X` at least the three-three-three bound,
has a value of its cycles of size at most `X`. -/
theorem exists_threeValley9_any_value_of_shapes (G : ChainGraph V (ZMod k) w)
    (dom : V → ZMod k) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (hrel : ∀ e ∈ G.E, G.rel e = dom e.1) (hk9 : k = 9) (ε : ZMod k → Bool × Bool)
    (hc : Consistent ε) {q : ZMod k} (hw : WrapValley ε q) {b1 b2 : ℕ} (hb1 : 0 < b1)
    (hb12 : b1 < b2) (hb2 : b2 < k) (hv1 : ValleyAt ε q b1) (hv2 : ValleyAt ε q b2)
    (hno : ∀ b : ℕ, 0 < b → b < k → b ≠ b1 → b ≠ b2 → ¬ ValleyAt ε q b) {X : ℕ}
    (hX : 3 * topBound9v k w (aloneSet G dom ε).card G.E.card + 2 ≤ X)
    (h234 : ∀ p : ZMod k, Shape234 ε p → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧ t.size ≤ X)
    (h243 : ∀ p : ZMod k, Shape243 ε p → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧ t.size ≤ X)
    (h225 : ∀ p : ZMod k, Shape225 ε p → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧ t.size ≤ X) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧ t.size ≤ X := by
  classical
  obtain ⟨hb1lo, -⟩ := valley_bounds hc hw hb1 (by omega) hv1
  obtain ⟨-, hb2hi⟩ := valley_bounds hc hw (by omega) hb2 hv2
  have hsep : b1 + 2 ≤ b2 := (valley_sep hc hv1 hv2 (by omega)).resolve_right (by omega)
  by_cases h4 : b1 ≤ 4 ∧ b2 - b1 ≤ 4 ∧ k - b2 ≤ 4
  · exact exists_threeValley9_value_of_shapes G dom hdom hrel hk9 ε hc hw hb1 hb12 hb2 hv1 hv2
      hno h4.1 h4.2.1 h4.2.2 hX h234 h243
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
  have hcases : (b1 = 2 ∧ b2 = 4) ∨ (b1 = 2 ∧ b2 = 7) ∨ (b1 = 5 ∧ b2 = 7) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- windows two, two and five from `q`
    exact h225 q ⟨hF0, hF1, by rw [show (9 : ℕ) = k by omega]; exact hF2, o0, o1, o2, nb1, nb2,
      by rw [show (8 : ℕ) = k - 1 by omega]; exact nw⟩
  · -- windows two, five and two: the shape starts at `q + 7`
    have f0 : FreeOn ε (q + ((7 : ℕ) : ZMod k)) 0 2 := by
      have := freeOn_shift hF2
      rwa [show k - 7 = 2 by omega] at this
    have f1 : FreeOn ε (q + ((7 : ℕ) : ZMod k)) 2 4 := by
      have := freeOn_wrap hF0 (t := 7) (by omega)
      rwa [show 0 + (k - 7) = 2 by omega, show 2 + (k - 7) = 4 by omega] at this
    have f2 : FreeOn ε (q + ((7 : ℕ) : ZMod k)) 4 9 := by
      have := freeOn_wrap hF1 (t := 7) (by omega)
      rwa [show 2 + (k - 7) = 4 by omega, show 7 + (k - 7) = 9 by omega] at this
    exact h225 (q + ((7 : ℕ) : ZMod k)) ⟨f0, f1, f2,
      (outAt_shift_wrap (by omega)).mpr o2, (outAt_shift_wrap (by omega)).mpr o0,
      (outAt_shift_wrap (by omega)).mpr o1,
      fun h => nw (by rw [show k - 1 = 8 by omega]; exact (outAt_shift_wrap (by omega)).mp h),
      fun h => nb1 ((outAt_shift_wrap (by omega)).mp h),
      fun h => nb2 ((outAt_shift_wrap (by omega)).mp h)⟩
  · -- windows five, two and two: the shape starts at `q + 5`
    have f0 : FreeOn ε (q + ((5 : ℕ) : ZMod k)) 0 2 := freeOn_shift hF1
    have f1 : FreeOn ε (q + ((5 : ℕ) : ZMod k)) 2 4 := by
      have := freeOn_shift_by hF2 (t := 5) (by norm_num)
      rwa [show 7 - 5 = 2 by omega, show k - 5 = 4 by omega] at this
    have f2 : FreeOn ε (q + ((5 : ℕ) : ZMod k)) 4 9 := by
      have := freeOn_wrap hF0 (t := 5) (by omega)
      rwa [show 0 + (k - 5) = 4 by omega, show 5 + (k - 5) = 9 by omega] at this
    exact h225 (q + ((5 : ℕ) : ZMod k)) ⟨f0, f1, f2,
      (outAt_shift_wrap (by omega)).mpr o1, (outAt_shift_wrap (by omega)).mpr o2,
      (outAt_shift_wrap (by omega)).mpr o0,
      fun h => nb2 ((outAt_shift_wrap (by omega)).mp h),
      fun h => nw (by rw [show k - 1 = 8 by omega]; exact (outAt_shift_wrap (by omega)).mp h),
      fun h => nb1 ((outAt_shift_wrap (by omega)).mp h)⟩

/-- Over nine positions, a consistent alone class read from a wrap valley with exactly two further
valley exits, given values of size at most `B` of the residues at its corners, has a value of its
cycles of size at most four per-top bounds plus `B + 1` each, plus three. -/
theorem exists_threeValley9_any_res_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk9 : k = 9) (ε : ZMod k → Bool × Bool) (hc : Consistent ε) {q : ZMod k}
    (hw : WrapValley ε q) {b1 b2 : ℕ} (hb1 : 0 < b1) (hb12 : b1 < b2) (hb2 : b2 < k)
    (hv1 : ValleyAt ε q b1) (hv2 : ValleyAt ε q b2)
    (hno : ∀ b : ℕ, 0 < b → b < k → b ≠ b1 → b ≠ b2 → ¬ ValleyAt ε q b) {B : ℕ}
    (hra234 : ∀ p : ZMod k, Shape234 ε p → outAt ε p 3 → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (res234a G.deg p)).image tupleSet ∧
      t.size ≤ B)
    (hrb234 : ∀ p : ZMod k, Shape234 ε p → inAt ε p 7 → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (res234b G.deg p)).image tupleSet ∧
      t.size ≤ B)
    (hra243 : ∀ p : ZMod k, Shape243 ε p → outAt ε p 3 → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (res243a G.deg p)).image tupleSet ∧
      t.size ≤ B)
    (hrb243 : ∀ p : ZMod k, Shape243 ε p → inAt ε p 7 → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (res243b G.deg p)).image tupleSet ∧
      t.size ≤ B)
    (hra225 : ∀ p : ZMod k, Shape225 ε p → outAt ε p 5 ∨ (inAt ε p 6 ∨ inAt ε p 7) →
      ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (res225a G.deg ε p)).image tupleSet ∧
      t.size ≤ B)
    (hrb225 : ∀ p : ZMod k, Shape225 ε p → outAt ε p 7 → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (res2223a G.deg p)).image tupleSet ∧
      t.size ≤ B) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ 3 * (topBound9v k w (aloneSet G dom ε).card G.E.card + B + 1) + 2 +
        (4 * (topBound9 k w (aloneSet G dom ε).card G.E.card + B + 1) + 3) := by
  refine exists_threeValley9_any_value_of_shapes G dom hdom hrel hk9 ε hc hw hb1 hb12 hb2 hv1
    hv2 hno (by omega) (fun p hs => ?_) (fun p hs => ?_) (fun p hs => ?_)
  · obtain ⟨t, hv, he, hsz⟩ := exists_shape234_res_value G dom hdom hrel hk9 ε hc p hs
      (hra234 p hs) (hrb234 p hs)
    exact ⟨t, hv, he, by omega⟩
  · obtain ⟨t, hv, he, hsz⟩ := exists_shape243_res_value G dom hdom hrel hk9 ε hc p hs
      (hra243 p hs) (hrb243 p hs)
    exact ⟨t, hv, he, by omega⟩
  · obtain ⟨t, hv, he, hsz⟩ := exists_shape225_res_value G dom hdom hrel hk9 ε hc p hs
      (hra225 p hs) (hrb225 p hs)
    exact ⟨t, hv, he, by omega⟩

/-- The bound per alone class over `k` positions for `N` tuples, given bounds `B3` and `B4` on the
three- and four-valley classes: the one-valley and two-valley bounds plus those. -/
def classBound9c (k w N B3 B4 : ℕ) : ℕ :=
  (2 * k + 14) * (2 * ((4 * w) ^ ((k - 1) / 2) * N)) + 2 +
    ((8 * k + 60) * (4 ^ k * ((4 * w) ^ ((k - 1) / 2) * N)) + 2) + B3 + B4

/-- The bound per alone class over `k` positions for `N` tuples and residue values at most `B`:
the one-valley, two-valley, three-valley and four-valley bounds together. -/
def classBound9 (k w N B : ℕ) : ℕ :=
  (2 * k + 14) * (2 * ((4 * w) ^ ((k - 1) / 2) * N)) + 2 +
    ((8 * k + 60) * (4 ^ k * ((4 * w) ^ ((k - 1) / 2) * N)) + 2) +
    (3 * (topBound9v k w N N + B + 1) + 2 + (4 * (topBound9 k w N N + B + 1) + 3)) +
    (4 * (topBound9 k w N N + B + 1) + 3)

/-- The 9-cycles of every width-`w` chain graph have a value of size at most `4^9 + 1` plus `4^9`
per-class bounds, given values of size at most `B3` and `B4` of the three- and four-valley classes
read from a wrap valley: every alone class has one, two, three or four valleys, a class marking a
tuple both ways has no cycles, and the other classes have values of their cycles. -/
theorem exists_nine_cycles_value_of_corners (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk9 : k = 9) {B3 B4 : ℕ}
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
        t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧ t.size ≤ B4) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom G.E).image tupleSet ∧
      t.size ≤ 4 ^ k + 1 + 4 ^ k * classBound9c k w G.E.card B3 B4 := by
  classical
  have hval : ∀ ε : ZMod k → Bool × Bool, ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ classBound9c k w G.E.card B3 B4 := by
    intro ε
    have hcard : (aloneSet G dom ε).card ≤ G.E.card := Finset.card_le_card (aloneSet_subset ε)
    unfold classBound9c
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
              ⟨b1, b2, b3, hb1, hb12, hb23, hb3, hvb1, hvb2, hvb3, hno⟩⟩ :=
            exists_valleys9 hk9 hc h1 h2
          · obtain ⟨t, hv, he, hs⟩ := hc3 ε hc q b1 b2 hw hb1 hb12 hb2 hvb1 hvb2 hno
            exact ⟨t, hv, he, by omega⟩
          · obtain ⟨t, hv, he, hs⟩ := hc4 ε hc q b1 b2 b3 hw hb1 hb12 hb23 hb3 hvb1 hvb2 hvb3 hno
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
        4 ^ k * classBound9c k w G.E.card B3 B4 := by
      calc ∑ ε ∈ (Finset.univ : Finset (ZMod k → Bool × Bool)), (f ε).size
          ≤ ∑ _ε ∈ (Finset.univ : Finset (ZMod k → Bool × Bool)),
              classBound9c k w G.E.card B3 B4 := Finset.sum_le_sum (fun ε _ => hfs ε)
        _ = 4 ^ k * classBound9c k w G.E.card B3 B4 := by
            rw [Finset.sum_const, smul_eq_mul, hcard]
    rw [hcard]
    omega

/-- The 9-cycles of every width-`w` chain graph have a value of size at most `4^9 + 1` plus `4^9`
per-class bounds, each `O(w^4 N)` plus a residue bound `B`, given values of size at most `B` for the
residues of the three- and four-valley classes at their corners. -/
theorem exists_nine_cycles_value_of_residues (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk9 : k = 9) {B : ℕ}
    (hra234 : ∀ ε : ZMod k → Bool × Bool, Consistent ε → ∀ p : ZMod k, Shape234 ε p →
      outAt ε p 3 → ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
        t.exp = ((cycles dom (aloneSet G dom ε)).filter (res234a G.deg p)).image tupleSet ∧
        t.size ≤ B)
    (hrb234 : ∀ ε : ZMod k → Bool × Bool, Consistent ε → ∀ p : ZMod k, Shape234 ε p →
      inAt ε p 7 → ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
        t.exp = ((cycles dom (aloneSet G dom ε)).filter (res234b G.deg p)).image tupleSet ∧
        t.size ≤ B)
    (hra243 : ∀ ε : ZMod k → Bool × Bool, Consistent ε → ∀ p : ZMod k, Shape243 ε p →
      outAt ε p 3 → ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
        t.exp = ((cycles dom (aloneSet G dom ε)).filter (res243a G.deg p)).image tupleSet ∧
        t.size ≤ B)
    (hrb243 : ∀ ε : ZMod k → Bool × Bool, Consistent ε → ∀ p : ZMod k, Shape243 ε p →
      inAt ε p 7 → ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
        t.exp = ((cycles dom (aloneSet G dom ε)).filter (res243b G.deg p)).image tupleSet ∧
        t.size ≤ B)
    (hra225 : ∀ ε : ZMod k → Bool × Bool, Consistent ε → ∀ p : ZMod k, Shape225 ε p →
      outAt ε p 5 ∨ (inAt ε p 6 ∨ inAt ε p 7) → ∃ t : FVal (V × V),
        t.Valid (fun e : V × V => dom e.1) ∧
        t.exp = ((cycles dom (aloneSet G dom ε)).filter (res225a G.deg ε p)).image tupleSet ∧
        t.size ≤ B)
    (hrb225 : ∀ ε : ZMod k → Bool × Bool, Consistent ε → ∀ p : ZMod k, Shape225 ε p →
      outAt ε p 7 → ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
        t.exp = ((cycles dom (aloneSet G dom ε)).filter (res2223a G.deg p)).image tupleSet ∧
        t.size ≤ B)
    (hra2223 : ∀ ε : ZMod k → Bool × Bool, Consistent ε → ∀ p : ZMod k, Shape2223 ε p →
      outAt ε p 7 → ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
        t.exp = ((cycles dom (aloneSet G dom ε)).filter (res2223a G.deg p)).image tupleSet ∧
        t.size ≤ B)
    (hrb2223 : ∀ ε : ZMod k → Bool × Bool, Consistent ε → ∀ p : ZMod k, Shape2223 ε p →
      inAt ε p 7 → ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
        t.exp = ((cycles dom (aloneSet G dom ε)).filter (res2223b G.deg p)).image tupleSet ∧
        t.size ≤ B) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom G.E).image tupleSet ∧
      t.size ≤ 4 ^ k + 1 + 4 ^ k * classBound9 k w G.E.card B := by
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
  exact exists_nine_cycles_value_of_corners G dom hdom hrel hk9
    (fun ε hc q b1 b2 hw hb1 hb12 hb2 hv1 hv2 hno => by
      obtain ⟨t, hv, he, hs⟩ := exists_threeValley9_any_res_value G dom hdom hrel hk9 ε hc hw
        hb1 hb12 hb2 hv1 hv2 hno (hra234 ε hc) (hrb234 ε hc) (hra243 ε hc) (hrb243 ε hc)
        (hra225 ε hc) (hrb225 ε hc)
      have h := hmono ε
      exact ⟨t, hv, he, hs.trans (by omega)⟩)
    (fun ε hc q b1 b2 b3 hw hb1 hb12 hb23 hb3 hv1 hv2 hv3 hno => by
      obtain ⟨t, hv, he, hs⟩ := exists_fourValley9_res_value G dom hdom hrel hk9 ε hc hw hb1 hb12
        hb23 hb3 hv1 hv2 hv3 hno (hra2223 ε hc) (hrb2223 ε hc)
      have h := hmono ε
      exact ⟨t, hv, he, hs.trans (by omega)⟩)

end CutValue

end BaseMonoidLattice
