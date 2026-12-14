/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.TenCyclesPlan
public import BaseMonoidLattice.RunShape2233

/-!
# Ten-cycles given the two longer run classes

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`, here `N w^4`. Every `Shape2233` class has a value of size `shape2233Bound`
(`exists_shape2233_class_value`), which grows with its alone tuples (`shape2233Bound_mono`), so the
ten-cycles have a value of size `4^10 + 1` plus `4^10` per-class bounds, each `O(w^4 N)` plus `B`,
given values of size at most `B` of the `Valleys2224` and `Valleys22222` classes alone
(`exists_ten_cycles_value_of_long_runs`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

/-- The `Shape2233` bound grows with the alone tuples. -/
lemma shape2233Bound_mono (k w : ℕ) {n n' N : ℕ} (h : n ≤ n') :
    shape2233Bound k w n N ≤ shape2233Bound k w n' N := by
  unfold shape2233Bound typeOneBound compBound runTopB runRankBound chargedBound
  gcongr

variable {V : Type*} [LinearOrder V] [Fintype V] {k w : ℕ} [NeZero k]

/-- The ten-cycles of every width-`w` chain graph have a value of size at most `4^10 + 1` plus
`4^10` per-class bounds, given values of size at most `B` of the `Valleys2224` and `Valleys22222`
classes: every `Shape2233` class is valued within `shape2233Bound`. -/
theorem exists_ten_cycles_value_of_long_runs (G : ChainGraph V (ZMod k) w)
    (dom : V → ZMod k) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (hrel : ∀ e ∈ G.E, G.rel e = dom e.1) (hk10 : k = 10) {B : ℕ}
    (h2224 : ∀ ε : ZMod k → Bool × Bool, Consistent ε → Valleys2224 ε →
      ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
        t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧ t.size ≤ B)
    (h22222 : ∀ ε : ZMod k → Bool × Bool, Consistent ε → Valleys22222 ε →
      ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
        t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧ t.size ≤ B) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom G.E).image tupleSet ∧
      t.size ≤ 4 ^ k + 1 + 4 ^ k * classBound10p k w G.E.card
        (B + shape2233Bound k w G.E.card G.E.card) := by
  refine exists_ten_cycles_value_of_runs G dom hdom hrel hk10 (fun ε _ p hs => ?_)
    (fun ε hc h => ?_) (fun ε hc h => ?_)
  · obtain ⟨t, hv, he, hsz⟩ := exists_shape2233_class_value G dom hdom hrel hk10 ε p hs
    have hcard : (aloneSet G dom ε).card ≤ G.E.card := Finset.card_le_card (aloneSet_subset ε)
    exact ⟨t, hv, he, hsz.trans ((shape2233Bound_mono k w hcard).trans (Nat.le_add_left _ _))⟩
  · obtain ⟨t, hv, he, hsz⟩ := h2224 ε hc h
    exact ⟨t, hv, he, hsz.trans (Nat.le_add_right _ _)⟩
  · obtain ⟨t, hv, he, hsz⟩ := h22222 ε hc h
    exact ⟨t, hv, he, hsz.trans (Nat.le_add_right _ _)⟩

end CutValue

end BaseMonoidLattice
