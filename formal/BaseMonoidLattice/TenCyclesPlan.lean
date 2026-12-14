/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.PlanRank
public import BaseMonoidLattice.TenCyclesValue

/-!
# The 10-cycles valued through the plan rank, given their run classes

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`, here `N w^4`. Over ten positions, an alone class read from `q` with free
windows `[0, 2)`, `[2, 5)`, `[5, 7)` and `[7, 10)` has a value of its cycles of size at most four
`planTopBound` plus three, every two consecutive windows running five positions
(`exists_free10_value`, by `exists_rot4_value`). The `Shape2323`, `Shape235` and `Shape253` classes
read from their valley `p` have such windows (`exists_shape2323_free_value`,
`exists_shape235_free_value`, `exists_shape253_free_value`). A `Shape244` or `Shape334` class has
three valleys, each with the offset five on strictly inside the window after its own, so ranked
over the three plans cut at the valleys and those offsets every valley as top has both halves five
long, its windows at most four long (`exists_shape244_plan_value`, `exists_shape334_plan_value`, by
`exists_tops3_value`). So the 10-cycles of every width-`w` chain graph have a value of size
`O(w^4 N)` given values of the `Shape2233`, `Valleys2224` and `Valleys22222` classes, the classes
holding a run of three valleys two apart (`exists_ten_cycles_value_of_runs`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

variable {V : Type*} [LinearOrder V] [Fintype V] {k w : ℕ} [NeZero k]

/-- Over ten positions, an alone class read from `q` with free windows `[0, 2)`, `[2, 5)`,
`[5, 7)` and `[7, 10)` has a value of its cycles of size at most four `planTopBound` plus three. -/
theorem exists_free10_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk10 : k = 10) (ε : ZMod k → Bool × Bool) (q : ZMod k) (hf0 : FreeOn ε q 0 2)
    (hf1 : FreeOn ε q 2 5) (hf2 : FreeOn ε q 5 7) (hf3 : FreeOn ε q 7 10) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ 4 * planTopBound k w 4 4 (aloneSet G dom ε).card G.E.card + 3 := by
  have hf3' : FreeOn ε q 7 k := by
    have h := hf3
    rw [show (10 : ℕ) = k by omega] at h
    exact h
  exact exists_rot4_value G dom hdom hrel ε q (a := 2) (b := 3) (c := 2) (d := 3) (e := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hf0 hf1 hf2 hf3'

/-- A `Shape2323` class read from its valley `p` has free windows two, three, two and three long. -/
theorem exists_shape2323_free_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk10 : k = 10) (ε : ZMod k → Bool × Bool) (p : ZMod k) (hs : Shape2323 ε p) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ 4 * planTopBound k w 4 4 (aloneSet G dom ε).card G.E.card + 3 := by
  obtain ⟨hf0, hf1, hf2, hf3, -⟩ := hs
  exact exists_free10_value G dom hdom hrel hk10 ε p hf0 hf1 hf2 hf3

/-- A `Shape235` class read from its valley `p` has free windows two, three, two and three long:
its five-long window splits after two. -/
theorem exists_shape235_free_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk10 : k = 10) (ε : ZMod k → Bool × Bool) (p : ZMod k) (hs : Shape235 ε p) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ 4 * planTopBound k w 4 4 (aloneSet G dom ε).card G.E.card + 3 := by
  obtain ⟨hf0, hf1, hf2, -⟩ := hs
  exact exists_free10_value G dom hdom hrel hk10 ε p hf0 hf1 (hf2.mono le_rfl (by norm_num))
    (hf2.mono (by norm_num) le_rfl)

/-- A `Shape253` class read from its valley `p` has free windows two, three, two and three long:
its five-long window splits after three. -/
theorem exists_shape253_free_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk10 : k = 10) (ε : ZMod k → Bool × Bool) (p : ZMod k) (hs : Shape253 ε p) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ 4 * planTopBound k w 4 4 (aloneSet G dom ε).card G.E.card + 3 := by
  obtain ⟨hf0, hf1, hf2, -⟩ := hs
  exact exists_free10_value G dom hdom hrel hk10 ε p hf0 (hf1.mono le_rfl (by norm_num))
    (hf1.mono (by norm_num) le_rfl) hf2

/-- A `Shape244` class read from its valley `p` has a value of its cycles of size at most three
`planTopBoundL` plus two: the offsets five on from its valleys `p`, `p + 2` and `p + 6` fall
strictly inside the windows after their own. -/
theorem exists_shape244_plan_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk10 : k = 10) (ε : ZMod k → Bool × Bool) (p : ZMod k) (hs : Shape244 ε p) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ 3 * planTopBoundL k w 4 3 4 (aloneSet G dom ε).card G.E.card + 2 := by
  obtain ⟨hf0, hf1, hf2, -, -⟩ := hs
  have hf2' : FreeOn ε p 6 k := by
    have h := hf2
    rw [show (10 : ℕ) = k by omega] at h
    exact h
  exact exists_tops3_value G dom hdom hrel ε p (g0 := 2) (g1 := 4) (g2 := 4) (d0 := 5) (d1 := 5)
    (d2 := 5) (e := 4) (L := 4) (by norm_num) (by norm_num) (by norm_num) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by omega⟩ ⟨by norm_num, by omega⟩ ⟨by norm_num, by omega⟩ hf0 hf1 hf2'

/-- A `Shape334` class read from its valley `p` has a value of its cycles of size at most three
`planTopBoundL` plus two: the offsets five on from its valleys `p`, `p + 3` and `p + 6` fall
strictly inside the windows after their own. -/
theorem exists_shape334_plan_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk10 : k = 10) (ε : ZMod k → Bool × Bool) (p : ZMod k) (hs : Shape334 ε p) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ 3 * planTopBoundL k w 4 3 4 (aloneSet G dom ε).card G.E.card + 2 := by
  obtain ⟨hf0, hf1, hf2, -⟩ := hs
  have hf2' : FreeOn ε p 6 k := by
    have h := hf2
    rw [show (10 : ℕ) = k by omega] at h
    exact h
  exact exists_tops3_value G dom hdom hrel ε p (g0 := 3) (g1 := 3) (g2 := 4) (d0 := 5) (d1 := 5)
    (d2 := 5) (e := 4) (L := 4) (by norm_num) (by norm_num) (by norm_num) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ⟨by norm_num, by omega⟩ ⟨by norm_num, by omega⟩ ⟨by norm_num, by omega⟩ hf0 hf1 hf2'

/-- The bound per alone class over ten positions for `N` tuples through the plan rank, given
values at most `B` of the classes holding a run of three valleys two apart. -/
def classBound10p (k w N B : ℕ) : ℕ :=
  classBound10c k w N
    (4 * planTopBound k w 4 4 N N + 3 + (3 * planTopBoundL k w 4 3 4 N N + 2) + B)
    (4 * planTopBound k w 4 4 N N + 3 + B) B

/-- The 10-cycles of every width-`w` chain graph have a value of size at most `4^10 + 1` plus
`4^10` per-class bounds, each `O(w^4 N)` plus `B`, given values of size at most `B` of the
`Shape2233`, `Valleys2224` and `Valleys22222` classes: every other three- and four-valley class is
valued through the plan rank. -/
theorem exists_ten_cycles_value_of_runs (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk10 : k = 10) {B : ℕ}
    (h2233 : ∀ ε : ZMod k → Bool × Bool, Consistent ε → ∀ p : ZMod k, Shape2233 ε p →
      ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
        t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧ t.size ≤ B)
    (h2224 : ∀ ε : ZMod k → Bool × Bool, Consistent ε → Valleys2224 ε →
      ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
        t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧ t.size ≤ B)
    (h22222 : ∀ ε : ZMod k → Bool × Bool, Consistent ε → Valleys22222 ε →
      ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
        t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧ t.size ≤ B) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom G.E).image tupleSet ∧
      t.size ≤ 4 ^ k + 1 + 4 ^ k * classBound10p k w G.E.card B := by
  have hmono : ∀ ε : ZMod k → Bool × Bool,
      planTopBound k w 4 4 (aloneSet G dom ε).card G.E.card ≤
        planTopBound k w 4 4 G.E.card G.E.card ∧
      planTopBoundL k w 4 3 4 (aloneSet G dom ε).card G.E.card ≤
        planTopBoundL k w 4 3 4 G.E.card G.E.card := by
    intro ε
    have hcard : (aloneSet G dom ε).card ≤ G.E.card := Finset.card_le_card (aloneSet_subset ε)
    refine ⟨?_, ?_⟩
    · unfold planTopBound
      gcongr
    · unfold planTopBoundL
      gcongr
  unfold classBound10p
  refine exists_ten_cycles_value_of_corners G dom hdom hrel hk10
    (fun ε hc q b1 b2 hw hb1 hb12 hb2 hv1 hv2 hno => ?_)
    (fun ε hc q b1 b2 b3 hw hb1 hb12 hb23 hb3 hv1 hv2 hv3 hno => ?_) h22222
  · have h := hmono ε
    refine exists_threeValley10_any_value_of_shapes G dom hk10 ε hc hw hb1 hb12 hb2 hv1 hv2 hno
      (fun p hs => ?_) (fun p hs => ?_) (fun p hs => ?_) (fun p hs => ?_) (fun p hs => ?_)
    · obtain ⟨t, hv, he, hsz⟩ := h2233 ε hc p hs
      exact ⟨t, hv, he, by omega⟩
    · obtain ⟨t, hv, he, hsz⟩ := exists_shape235_free_value G dom hdom hrel hk10 ε p hs
      exact ⟨t, hv, he, by omega⟩
    · obtain ⟨t, hv, he, hsz⟩ := exists_shape253_free_value G dom hdom hrel hk10 ε p hs
      exact ⟨t, hv, he, by omega⟩
    · obtain ⟨t, hv, he, hsz⟩ := exists_shape244_plan_value G dom hdom hrel hk10 ε p hs
      exact ⟨t, hv, he, by omega⟩
    · obtain ⟨t, hv, he, hsz⟩ := exists_shape334_plan_value G dom hdom hrel hk10 ε p hs
      exact ⟨t, hv, he, by omega⟩
  · have h := hmono ε
    refine exists_fourValley10_any_value_of_shapes G dom hk10 ε hc hw hb1 hb12 hb23 hb3 hv1 hv2
      hv3 hno (fun p hs => ?_) (fun p hs => ?_) (fun h' => ?_)
    · obtain ⟨t, hv, he, hsz⟩ := exists_shape2323_free_value G dom hdom hrel hk10 ε p hs
      exact ⟨t, hv, he, by omega⟩
    · obtain ⟨t, hv, he, hsz⟩ := h2233 ε hc p hs
      exact ⟨t, hv, he, by omega⟩
    · obtain ⟨t, hv, he, hsz⟩ := h2224 ε hc h'
      exact ⟨t, hv, he, by omega⟩

end CutValue

end BaseMonoidLattice
