/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.ThreeValleys
public import BaseMonoidLattice.ValleyCuts

/-!
# The cycles of a three-valley class with a given top

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`. Read an alone class from a valley at offset `0`, with valleys also at offsets
`b1` and `b2`, the windows `[0, b1)` and `[b2, k)` free. When the window `[b1, b2)` opposite the
valley at `0` holds no tuple fat at its second value alone strictly inside it, the forward top peel
from `0` values the cycles whose top is the valley at `0`; when it holds no tuple fat at its first
value alone after its first, the mirrored peel from `b2` does. Either way the cycles kept are those
whose values at `b1` and `b2` rank below the value at `0` (`exists_top0_value`).

Over seven positions a consistent alone class with neither one nor two valleys has exactly three,
cutting windows of lengths two, two and three, each free and so of one of the two shapes; rebasing
at each valley and summing the three tops' values gives a value of all its cycles of size
`O(w^3 |E|)` (`natCast_ne_of_lt`, `exists_threeValley7_value`). With the classes of one and two
valleys, and those marking a tuple both ways having no cycles, summing over all alone patterns
values the 7-cycles of every width-`w` chain graph at `4^7 + 1` plus `4^7` per-class bounds, each
`O(w^3 N)` (`classBound7`, `exists_seven_cycles_value`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

variable {V : Type*} [LinearOrder V] [Fintype V] {k w : ℕ} [NeZero k]

/-- Three valleys of an alone class read from the valley at offset `0`, with valleys at `b1` and
`b2` and the windows `[0, b1)` and `[b2, k)` free: if the window `[b1, b2)` holds no tuple fat at
its second value alone strictly inside it, or none fat at its first value alone after its first,
the cycles whose values at `b1` and `b2` rank below their value at `0` have a value of size at most
`2 (4 U + 1 + 3 R + 2 (R + 16 U w)) + (2 k + 2) U`, `U = 4 (4 w)^M |A|`, for any `R` bounding the
peels' Lemma A charges. -/
theorem exists_top0_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (ε : ZMod k → Bool × Bool) (hc : Consistent ε) (q : ZMod k) {b1 b2 : ℕ} (hb1 : 0 < b1)
    (hb12 : b1 + 2 ≤ b2) (hb2 : b2 < k) {M : ℕ} (hM0 : b1 ≤ M + 1) (hM1 : b2 - b1 ≤ M + 2)
    (hM2 : k - b2 ≤ M + 1) (hf0 : FreeOn ε q 0 b1) (hf2 : FreeOn ε q b2 k)
    (hout1 : outAt ε q b1)
    (hshape : (∀ r : ℕ, b1 < r → r + 1 < b2 → ¬ inAt ε q r) ∨
      (∀ r : ℕ, b1 < r → r < b2 → ¬ outAt ε q r))
    {R : ℕ} (hR0 : (16 * w) ^ b1 * (4 * G.E.card) ≤ R)
    (hR2 : (16 * w) ^ (k - b2) * (4 * G.E.card) ≤ R)
    (hRf : (4 * w) ^ (b2 - b1 - 2) * ((16 * w) ^ (k - b2) * (4 * G.E.card)) ≤ R)
    (hRm : (4 * w) ^ (b2 - b1 - 2) * ((16 * w) ^ b1 * (4 * G.E.card)) ≤ R) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        Below G.deg (x (q + (b1 : ZMod k))) (x q) ∧
          Below G.deg (x (q + (b2 : ZMod k))) (x q))).image tupleSet ∧
      t.size ≤ 2 * (4 * (4 * ((4 * w) ^ M * (aloneSet G dom ε).card)) + 1 + 3 * R +
        2 * (R + 4 * ((4 * w) ^ M * (aloneSet G dom ε).card) * (w * 16))) +
        (2 * k + 2) * (4 * ((4 * w) ^ M * (aloneSet G dom ε).card)) := by
  classical
  have hw0 : ∀ a b : ℕ, a < b → b < b1 →
      ¬ ((ε (q + (a : ZMod k) + 1)).1 = true ∧ (ε (q + (b : ZMod k))).2 = true) :=
    fun a b hab hb => hf0 a b (Nat.zero_le _) hab hb
  rcases hshape with hfwd | hmir
  · -- forward from the valley at `0`
    have hN1 : (ε (q + (b1 : ZMod k) + 1)).1 = false :=
      Bool.eq_false_iff.mpr (fun h => not_in_out_of_consistent hc q b1 ⟨h, hout1⟩)
    have hE1 : ∀ r : ℕ, r + 2 < b2 - b1 →
        (ε (q + ((b1 + 1 : ℕ) : ZMod k) + (r : ZMod k) + 1)).1 = false := by
      intro r hr
      refine Bool.eq_false_iff.mpr (fun h => hfwd (b1 + 1 + r) (by omega) (by omega) ?_)
      exact (inAt_shift ε q (b1 + 1) r).mp h
    have hw2 : ∀ a b : ℕ, a < b → b < k - (b1 + (b2 - b1)) →
        ¬ ((ε (q + ((b1 + (b2 - b1) : ℕ) : ZMod k) + (a : ZMod k) + 1)).1 = true ∧
          (ε (q + ((b1 + (b2 - b1) : ℕ) : ZMod k) + (b : ZMod k))).2 = true) := by
      intro a b hab hb ⟨hin, hout⟩
      exact hf2 (b1 + (b2 - b1) + a) (b1 + (b2 - b1) + b) (by omega) (by omega) (by omega)
        ⟨(inAt_shift ε q _ a).mp hin, (outAt_shift ε q _ b).mp hout⟩
    obtain ⟨t, hv, hex, hsz⟩ := exists_topThree_value G dom hdom hrel ε q (l0 := b1)
      (l1 := b2 - b1) hb1 (by omega) (by omega) hM0 hM1 (by omega) hw0 hw2 hN1 hE1
    refine ⟨t, hv, ?_, ?_⟩
    · rw [hex]
      congr 1
      apply Finset.filter_congr
      intro x _
      simp only [topQ]
      rw [topPlan_c0, topPlan_c1, topPlan_c3, show b1 + (b2 - b1) = b2 by omega]
    · refine hsz.trans ?_
      have h1 : (16 * w) ^ b1 * (4 * G.E.card) ≤ R := hR0
      have h2 : (4 * w) ^ (b2 - b1 - 2) * ((16 * w) ^ (k - (b1 + (b2 - b1))) *
          (4 * G.E.card)) ≤ R := by
        rw [show b1 + (b2 - b1) = b2 by omega]
        exact hRf
      nlinarith [h1, h2]
  · -- mirrored from the valley at `b2`
    have hl1' : 0 < b2 - b1 - 1 := by omega
    have hm : (k - b2) + b1 + (b2 - b1 - 1) < k := by omega
    have hw2' : ∀ a b : ℕ, a < b → b < k - b2 →
        ¬ ((ε (q + (b2 : ZMod k) + (a : ZMod k) + 1)).1 = true ∧
          (ε (q + (b2 : ZMod k) + (b : ZMod k))).2 = true) :=
      fun a b hab hb => freeOn_shift hf2 a b (Nat.zero_le _) hab hb
    have hwrap : ∀ a : ℕ, q + (b2 : ZMod k) + ((k - b2 : ℕ) : ZMod k) + (a : ZMod k) =
        q + (a : ZMod k) := by
      intro a
      rw [Nat.cast_sub hb2.le, ZMod.natCast_self]
      ring
    have hw0' : ∀ a b : ℕ, a < b → b < b1 →
        ¬ ((ε (q + (b2 : ZMod k) + ((k - b2 : ℕ) : ZMod k) + (a : ZMod k) + 1)).1 = true ∧
          (ε (q + (b2 : ZMod k) + ((k - b2 : ℕ) : ZMod k) + (b : ZMod k))).2 = true) := by
      intro a b hab hb
      rw [hwrap a, hwrap b]
      exact hw0 a b hab hb
    have hX1 : ∀ r : ℕ, 1 ≤ r → r < b2 - b1 →
        (ε (q + (b2 : ZMod k) + ((k - b2 + b1 : ℕ) : ZMod k) + (r : ZMod k))).2 = false := by
      intro r hr1 hr2
      have hpos : q + (b2 : ZMod k) + ((k - b2 + b1 : ℕ) : ZMod k) + (r : ZMod k) =
          q + ((b1 + r : ℕ) : ZMod k) := by
        rw [Nat.cast_add (k - b2) b1, Nat.cast_sub hb2.le, ZMod.natCast_self]
        push_cast
        ring
      rw [hpos]
      exact Bool.eq_false_iff.mpr (fun h => hmir (b1 + r) (by omega) (by omega) h)
    obtain ⟨t, hv, hex, hsz⟩ := exists_topThree1_value G dom hdom hrel ε (q + (b2 : ZMod k))
      (l2 := k - b2) (l0 := b1) (l1 := b2 - b1) (by omega) hb1 (by omega) hl1' (by omega) hm
      hM2 hM0 hM1 hw2' hw0' hX1
    refine ⟨t, hv, ?_, ?_⟩
    · rw [hex]
      congr 1
      apply Finset.filter_congr
      intro x _
      simp only [topQ1]
      have hc1 : q + (b2 : ZMod k) + ((k - b2 : ℕ) : ZMod k) = q := by
        rw [Nat.cast_sub hb2.le, ZMod.natCast_self]
        ring
      have hc2 : q + (b2 : ZMod k) + ((k - b2 + b1 : ℕ) : ZMod k) = q + (b1 : ZMod k) := by
        rw [Nat.cast_add (k - b2) b1, Nat.cast_sub hb2.le, ZMod.natCast_self]
        ring
      rw [mirPlan_c0, mirPlan_c1, mirPlan_c2, hc1, hc2]
      exact And.comm
    · refine hsz.trans ?_
      have h1 : (16 * w) ^ (k - b2) * (4 * G.E.card) ≤ R := hR2
      have h2 : (4 * w) ^ (b2 - b1 - 2) * ((16 * w) ^ b1 * (4 * G.E.card)) ≤ R := hRm
      nlinarith [h1, h2]

omit [LinearOrder V] [Fintype V] [NeZero k] in
/-- Distinct offsets below `k` name distinct positions. -/
lemma natCast_ne_of_lt {a b : ℕ} (ha : a < k) (hb : b < k) (hab : a ≠ b) (q : ZMod k) :
    q + (a : ZMod k) ≠ q + (b : ZMod k) := by
  intro h
  have h' : (a : ZMod k) = (b : ZMod k) := add_left_cancel h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h'
  exact hab h'

/-- A consistent alone class over seven positions with neither one nor two valleys has a value of
its cycles of size at most three per-top bounds plus two, with `M = 2` and
`R = (16 w)^3 4 |E|`: its three valleys cut windows of lengths two, two and three, each top is
peeled forward or mirrored by the shape of the window opposite it, and the three tops' values
sum. -/
theorem exists_threeValley7_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk7 : k = 7) (ε : ZMod k → Bool × Bool) (hc : Consistent ε) (h1 : ¬ OneValley ε)
    (h2 : ¬ TwoValleys ε) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ 3 * (2 * (4 * (4 * ((4 * w) ^ 2 * (aloneSet G dom ε).card)) + 1 +
        3 * ((16 * w) ^ 3 * (4 * G.E.card)) +
        2 * ((16 * w) ^ 3 * (4 * G.E.card) + 4 * ((4 * w) ^ 2 * (aloneSet G dom ε).card) *
          (w * 16))) + (2 * k + 2) * (4 * ((4 * w) ^ 2 * (aloneSet G dom ε).card))) + 2 := by
  classical
  have hA : ∀ e ∈ aloneSet G dom ε, dom e.2 = dom e.1 + 1 :=
    fun e he => hdom e (aloneSet_subset ε he)
  obtain ⟨q, b1, b2, hw, hb10, hb12, hb2k, hv1, hv2, hno⟩ :=
    exists_three_valleys (by omega) hc h1 h2
  obtain ⟨hb1lo, hb1hi⟩ := valley_bounds hc hw hb10 (by omega) hv1
  obtain ⟨hb2lo, hb2hi⟩ := valley_bounds hc hw (by omega) hb2k hv2
  have hsep : b1 + 2 ≤ b2 := by
    rcases valley_sep hc hv1 hv2 (by omega) with h | h
    · exact h
    · omega
  have hf0 : FreeOn ε q 0 b1 :=
    freeOn_of_no_valley (fun b h0 hb hv => hno b h0 (by omega) (by omega) (by omega) hv)
  have hf1 : FreeOn ε q b1 b2 :=
    freeOn_of_no_valley (fun b h0 hb hv => hno b (by omega) (by omega) (by omega) (by omega) hv)
  have hf2 : FreeOn ε q b2 k :=
    freeOn_of_no_valley (fun b h0 hb hv => hno b (by omega) hb (by omega) (by omega) hv)
  have hshift : ∀ {s e t : ℕ}, FreeOn ε q s e → t ≤ s →
      FreeOn ε (q + (t : ZMod k)) (s - t) (e - t) := by
    intro s e t h hts a b hsa hab hbe ⟨hin, hout⟩
    rw [inAt_shift] at hin
    rw [outAt_shift] at hout
    exact h (t + a) (t + b) (by omega) (by omega) (by omega) ⟨hin, hout⟩
  -- the Lemma A charges
  have hpow : ∀ c d : ℕ, c + d ≤ 3 → 1 ≤ d →
      (4 * w) ^ c * ((16 * w) ^ d * (4 * G.E.card)) ≤ (16 * w) ^ 3 * (4 * G.E.card) := by
    intro c d hcd hd
    rcases Nat.eq_zero_or_pos w with hw0 | hwpos
    · subst hw0
      simp [zero_pow (by omega : d ≠ 0)]
    · have h4 : (4 * w) ^ c ≤ (16 * w) ^ c := Nat.pow_le_pow_left (by omega) c
      calc (4 * w) ^ c * ((16 * w) ^ d * (4 * G.E.card))
          ≤ (16 * w) ^ c * ((16 * w) ^ d * (4 * G.E.card)) := Nat.mul_le_mul_right _ h4
        _ = (16 * w) ^ (c + d) * (4 * G.E.card) := by rw [pow_add]; ring
        _ ≤ (16 * w) ^ 3 * (4 * G.E.card) :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hcd)
  have hR : ∀ d : ℕ, 1 ≤ d → d ≤ 3 →
      (16 * w) ^ d * (4 * G.E.card) ≤ (16 * w) ^ 3 * (4 * G.E.card) := by
    intro d hd1 hd3
    have := hpow 0 d (by omega) hd1
    simpa using this
  -- top at the valley at `0`
  obtain ⟨t0, hv0, he0, hs0⟩ := exists_top0_value G dom hdom hrel ε hc q (b1 := b1) (b2 := b2)
    (by omega) hsep hb2k (M := 2) (by omega) (by omega) (by omega) hf0 hf2 hv1.1
    (shape_of_free hc (by omega) hf1) (hR b1 (by omega) (by omega)) (hR (k - b2) (by omega)
      (by omega)) (hpow _ _ (by omega) (by omega)) (hpow _ _ (by omega) (by omega))
  -- top at the valley at `b1`
  have hf0b : FreeOn ε (q + (b1 : ZMod k)) 0 (b2 - b1) := by
    have := hshift hf1 (le_refl b1)
    rwa [Nat.sub_self] at this
  have hf2b : FreeOn ε (q + (b1 : ZMod k)) (k - b1) k := by
    have := freeOn_wrap hf0 (t := b1) (by omega)
    rwa [zero_add, show b1 + (k - b1) = k by omega] at this
  have hmidb : FreeOn ε (q + (b1 : ZMod k)) (b2 - b1) (k - b1) := hshift hf2 (by omega)
  have hout1b : outAt ε (q + (b1 : ZMod k)) (b2 - b1) := by
    rw [outAt_shift, show b1 + (b2 - b1) = b2 by omega]
    exact hv2.1
  obtain ⟨t1, hv1', he1, hs1⟩ := exists_top0_value G dom hdom hrel ε hc (q + (b1 : ZMod k))
    (b1 := b2 - b1) (b2 := k - b1) (by omega) (by omega) (by omega) (M := 2) (by omega)
    (by omega) (by omega) hf0b hf2b hout1b (shape_of_free hc (by omega) hmidb)
    (hR _ (by omega) (by omega)) (hR _ (by omega) (by omega)) (hpow _ _ (by omega) (by omega))
    (hpow _ _ (by omega) (by omega))
  -- top at the valley at `b2`
  have hf0c : FreeOn ε (q + (b2 : ZMod k)) 0 (k - b2) := by
    have := hshift hf2 (le_refl b2)
    rwa [Nat.sub_self] at this
  have hf2c : FreeOn ε (q + (b2 : ZMod k)) (k - b2 + b1) k := by
    have := freeOn_wrap hf1 (t := b2) (by omega)
    rwa [show b1 + (k - b2) = k - b2 + b1 by omega, show b2 + (k - b2) = k by omega] at this
  have hmidc : FreeOn ε (q + (b2 : ZMod k)) (k - b2) (k - b2 + b1) := by
    have := freeOn_wrap hf0 (t := b2) (by omega)
    rwa [zero_add, show b1 + (k - b2) = k - b2 + b1 by omega] at this
  have hout1c : outAt ε (q + (b2 : ZMod k)) (k - b2) := by
    rw [outAt_shift, show b2 + (k - b2) = 0 + k by omega, outAt_add_k]
    exact hw.1
  obtain ⟨t2, hv2', he2, hs2⟩ := exists_top0_value G dom hdom hrel ε hc (q + (b2 : ZMod k))
    (b1 := k - b2) (b2 := k - b2 + b1) (by omega) (by omega) (by omega) (M := 2) (by omega)
    (by omega) (by omega) hf0c hf2c hout1c (shape_of_free hc (by omega) hmidc)
    (hR _ (by omega) (by omega)) (hR _ (by omega) (by omega)) (hpow _ _ (by omega) (by omega))
    (hpow _ _ (by omega) (by omega))
  -- the positions of the three valleys
  have hp1 : q + (b1 : ZMod k) + ((b2 - b1 : ℕ) : ZMod k) = q + (b2 : ZMod k) := by
    rw [Nat.cast_sub (by omega : b1 ≤ b2)]
    ring
  have hp2 : q + (b1 : ZMod k) + ((k - b1 : ℕ) : ZMod k) = q := by
    rw [Nat.cast_sub (by omega : b1 ≤ k), ZMod.natCast_self]
    ring
  have hp3 : q + (b2 : ZMod k) + ((k - b2 : ℕ) : ZMod k) = q := by
    rw [Nat.cast_sub (by omega : b2 ≤ k), ZMod.natCast_self]
    ring
  have hp4 : q + (b2 : ZMod k) + ((k - b2 + b1 : ℕ) : ZMod k) = q + (b1 : ZMod k) := by
    rw [Nat.cast_add, Nat.cast_sub (by omega : b2 ≤ k), ZMod.natCast_self]
    ring
  rw [hp1, hp2] at he1
  rw [hp3, hp4] at he2
  have hne01 : q ≠ q + (b1 : ZMod k) := by
    have := natCast_ne_of_lt (k := k) (a := 0) (b := b1) (by omega) (by omega) (by omega) q
    simpa using this
  have hne12 : q + (b1 : ZMod k) ≠ q + (b2 : ZMod k) :=
    natCast_ne_of_lt (by omega) (by omega) (by omega) q
  have hne20 : q + (b2 : ZMod k) ≠ q := by
    have := natCast_ne_of_lt (k := k) (a := b2) (b := 0) (by omega) (by omega) (by omega) q
    simpa using this
  obtain ⟨t, hv, hex, hs⟩ := exists_sum_tops hA G.deg hne01 hne12 hne20 hv0 hv1' hv2' he0 he1 he2
  exact ⟨t, hv, hex, by omega⟩

/-- The bound per alone class over `k` positions for `N` tuples: the one-valley, two-valley and
three-valley bounds together. -/
def classBound7 (k w N : ℕ) : ℕ :=
  (2 * k + 14) * (2 * ((4 * w) ^ ((k - 1) / 2) * N)) + 2 +
    ((8 * k + 60) * (4 ^ k * ((4 * w) ^ ((k - 1) / 2) * N)) + 2) +
    (3 * (2 * (4 * (4 * ((4 * w) ^ 2 * N)) + 1 + 3 * ((16 * w) ^ 3 * (4 * N)) +
      2 * ((16 * w) ^ 3 * (4 * N) + 4 * ((4 * w) ^ 2 * N) * (w * 16))) +
      (2 * k + 2) * (4 * ((4 * w) ^ 2 * N))) + 2)

/-- The 7-cycles of every width-`w` chain graph have a value of size at most `4^7 + 1` plus
`4^7` per-class bounds, each `O(w^3 N)`: every alone class has at most three valleys, a class
marking a tuple both ways has no cycles, and the classes of one, two and three valleys have values
of their cycles. -/
theorem exists_seven_cycles_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk7 : k = 7) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom G.E).image tupleSet ∧
      t.size ≤ 4 ^ k + 1 + 4 ^ k * classBound7 k w G.E.card := by
  classical
  have hval : ∀ ε : ZMod k → Bool × Bool, ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ classBound7 k w G.E.card := by
    intro ε
    have hcard : (aloneSet G dom ε).card ≤ G.E.card := Finset.card_le_card (aloneSet_subset ε)
    unfold classBound7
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
        · obtain ⟨t, hv, he, hs⟩ := exists_threeValley7_value G dom hdom hrel hk7 ε hc h1 h2
          refine ⟨t, hv, he, hs.trans ?_⟩
          have : 3 * (2 * (4 * (4 * ((4 * w) ^ 2 * (aloneSet G dom ε).card)) + 1 +
              3 * ((16 * w) ^ 3 * (4 * G.E.card)) + 2 * ((16 * w) ^ 3 * (4 * G.E.card) +
              4 * ((4 * w) ^ 2 * (aloneSet G dom ε).card) * (w * 16))) +
              (2 * k + 2) * (4 * ((4 * w) ^ 2 * (aloneSet G dom ε).card))) ≤
            3 * (2 * (4 * (4 * ((4 * w) ^ 2 * G.E.card)) + 1 +
              3 * ((16 * w) ^ 3 * (4 * G.E.card)) + 2 * ((16 * w) ^ 3 * (4 * G.E.card) +
              4 * ((4 * w) ^ 2 * G.E.card) * (w * 16))) +
              (2 * k + 2) * (4 * ((4 * w) ^ 2 * G.E.card))) := by gcongr
          omega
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
        4 ^ k * classBound7 k w G.E.card := by
      calc ∑ ε ∈ (Finset.univ : Finset (ZMod k → Bool × Bool)), (f ε).size
          ≤ ∑ _ε ∈ (Finset.univ : Finset (ZMod k → Bool × Bool)), classBound7 k w G.E.card :=
            Finset.sum_le_sum (fun ε _ => hfs ε)
        _ = 4 ^ k * classBound7 k w G.E.card := by rw [Finset.sum_const, smul_eq_mul, hcard]
    rw [hcard]
    omega

end CutValue

end BaseMonoidLattice
