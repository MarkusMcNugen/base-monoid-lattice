/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.PlanRank
public import BaseMonoidLattice.NineCycles

/-!
# The 9-cycles valued with no residue

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`, here `N w^4`. Over nine positions, an alone class read from `q` with free
windows `[0, 2)`, `[2, 4)`, `[4, 6)` and `[6, 9)` has a value of its cycles of size at most four
`planTopBound` plus three, every two consecutive windows running at most five positions
(`exists_free9_value`, by `exists_rot4_value`). Every corner class over nine positions has such
windows: a `Shape243`, `Shape225` or `Shape2223` class read from its valley `p`, and a `Shape234`
class read from its valley `p + 5` (`exists_shape234_free_value`, `exists_shape243_free_value`,
`exists_shape225_free_value`, `exists_shape2223_free_value`). So the 9-cycles of every width-`w`
chain graph have a value of size `O(w^4 N)` with no residue (`exists_nine_cycles_value`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

variable {V : Type*} [LinearOrder V] [Fintype V] {k w : ℕ} [NeZero k]

/-- Over nine positions, an alone class read from `q` with free windows `[0, 2)`, `[2, 4)`,
`[4, 6)` and `[6, 9)` has a value of its cycles of size at most four `planTopBound` plus three. -/
theorem exists_free9_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk9 : k = 9) (ε : ZMod k → Bool × Bool) (q : ZMod k) (hf0 : FreeOn ε q 0 2)
    (hf1 : FreeOn ε q 2 4) (hf2 : FreeOn ε q 4 6) (hf3 : FreeOn ε q 6 9) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ 4 * planTopBound k w 4 4 (aloneSet G dom ε).card G.E.card + 3 := by
  have hf3' : FreeOn ε q 6 k := by
    have h := hf3
    rw [show (9 : ℕ) = k by omega] at h
    exact h
  exact exists_rot4_value G dom hdom hrel ε q (a := 2) (b := 2) (c := 2) (d := 3) (e := 4)
    two_pos two_pos two_pos (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hf0 hf1 hf2 hf3'

/-- A `Shape234` class read from its valley `p` has, read from its valley `p + 5`, free windows
two, two, two and three long. -/
theorem exists_shape234_free_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk9 : k = 9) (ε : ZMod k → Bool × Bool) (p : ZMod k) (hs : Shape234 ε p) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ 4 * planTopBound k w 4 4 (aloneSet G dom ε).card G.E.card + 3 := by
  obtain ⟨hf0, hf1, hf2, -, -⟩ := hs
  have g0 : FreeOn ε (p + ((5 : ℕ) : ZMod k)) 0 4 := freeOn_shift hf2
  have g2 : FreeOn ε (p + ((5 : ℕ) : ZMod k)) 4 6 := by
    have h := freeOn_wrap hf0 (t := 5) (by omega)
    rwa [show 0 + (k - 5) = 4 by omega, show 2 + (k - 5) = 6 by omega] at h
  have g3 : FreeOn ε (p + ((5 : ℕ) : ZMod k)) 6 9 := by
    have h := freeOn_wrap hf1 (t := 5) (by omega)
    rwa [show 2 + (k - 5) = 6 by omega, show 5 + (k - 5) = 9 by omega] at h
  exact exists_free9_value G dom hdom hrel hk9 ε _ (g0.mono le_rfl (by norm_num))
    (g0.mono (by norm_num) le_rfl) g2 g3

/-- A `Shape243` class read from its valley `p` has free windows two, two, two and three long. -/
theorem exists_shape243_free_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk9 : k = 9) (ε : ZMod k → Bool × Bool) (p : ZMod k) (hs : Shape243 ε p) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ 4 * planTopBound k w 4 4 (aloneSet G dom ε).card G.E.card + 3 := by
  obtain ⟨hf0, hf1, hf2, -, -⟩ := hs
  exact exists_free9_value G dom hdom hrel hk9 ε p hf0 (hf1.mono le_rfl (by norm_num))
    (hf1.mono (by norm_num) le_rfl) hf2

/-- A `Shape225` class read from its valley `p` has free windows two, two, two and three long. -/
theorem exists_shape225_free_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk9 : k = 9) (ε : ZMod k → Bool × Bool) (p : ZMod k) (hs : Shape225 ε p) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ 4 * planTopBound k w 4 4 (aloneSet G dom ε).card G.E.card + 3 := by
  obtain ⟨hf0, hf1, hf2, -⟩ := hs
  exact exists_free9_value G dom hdom hrel hk9 ε p hf0 hf1 (hf2.mono le_rfl (by norm_num))
    (hf2.mono (by norm_num) le_rfl)

/-- A `Shape2223` class read from its valley `p` has free windows two, two, two and three long. -/
theorem exists_shape2223_free_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk9 : k = 9) (ε : ZMod k → Bool × Bool) (p : ZMod k) (hs : Shape2223 ε p) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ 4 * planTopBound k w 4 4 (aloneSet G dom ε).card G.E.card + 3 := by
  obtain ⟨hf0, hf1, hf2, hf3, -⟩ := hs
  exact exists_free9_value G dom hdom hrel hk9 ε p hf0 hf1 hf2 hf3

/-- The 9-cycles of every width-`w` chain graph have a value of size at most `4^9 + 1` plus `4^9`
per-class bounds, each `O(w^4 N)`: the three- and four-valley classes at the corners all have free
windows two, two, two and three long read from one of their valleys. -/
theorem exists_nine_cycles_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk9 : k = 9) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom G.E).image tupleSet ∧
      t.size ≤ 4 ^ k + 1 + 4 ^ k * classBound9c k w G.E.card
        (3 * topBound9v k w G.E.card G.E.card + 2 +
          (4 * planTopBound k w 4 4 G.E.card G.E.card + 3))
        (4 * planTopBound k w 4 4 G.E.card G.E.card + 3) := by
  have hmono : ∀ ε : ZMod k → Bool × Bool,
      planTopBound k w 4 4 (aloneSet G dom ε).card G.E.card ≤
        planTopBound k w 4 4 G.E.card G.E.card ∧
      topBound9v k w (aloneSet G dom ε).card G.E.card ≤ topBound9v k w G.E.card G.E.card := by
    intro ε
    have hcard : (aloneSet G dom ε).card ≤ G.E.card := Finset.card_le_card (aloneSet_subset ε)
    refine ⟨?_, ?_⟩
    · unfold planTopBound
      gcongr
    · unfold topBound9v
      gcongr
  refine exists_nine_cycles_value_of_corners G dom hdom hrel hk9
    (fun ε hc q b1 b2 hw hb1 hb12 hb2 hv1 hv2 hno => ?_)
    (fun ε hc q b1 b2 b3 hw hb1 hb12 hb23 hb3 hv1 hv2 hv3 hno => ?_)
  · have h := hmono ε
    refine exists_threeValley9_any_value_of_shapes G dom hdom hrel hk9 ε hc hw hb1 hb12 hb2 hv1
      hv2 hno (by omega) (fun p hs => ?_) (fun p hs => ?_) (fun p hs => ?_)
    · obtain ⟨t, hv, he, hsz⟩ := exists_shape234_free_value G dom hdom hrel hk9 ε p hs
      exact ⟨t, hv, he, by omega⟩
    · obtain ⟨t, hv, he, hsz⟩ := exists_shape243_free_value G dom hdom hrel hk9 ε p hs
      exact ⟨t, hv, he, by omega⟩
    · obtain ⟨t, hv, he, hsz⟩ := exists_shape225_free_value G dom hdom hrel hk9 ε p hs
      exact ⟨t, hv, he, by omega⟩
  · have h := hmono ε
    refine exists_fourValley9_value_of_shapes G dom hk9 ε hc hw hb1 hb12 hb23 hb3 hv1 hv2 hv3 hno
      (fun p hs => ?_)
    obtain ⟨t, hv, he, hsz⟩ := exists_shape2223_free_value G dom hdom hrel hk9 ε p hs
    exact ⟨t, hv, he, by omega⟩

end CutValue

end BaseMonoidLattice
