/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.ThreeValleys8

/-!
# The 8-cycles up to the three-valley corners

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`. Over eight positions a consistent pattern with neither one nor two valleys
has, read from a wrap valley, two or three further valley exits: every exit lies in `[2, 6]` and any
two lie two apart, so three of them are `2`, `4` and `6` (`exists_valleys8`). The classes with one
or two valleys, three valleys outside the corners and four valleys have values of their cycles, so
summing over all alone patterns values the 8-cycles of every width-`w` chain graph at `4^8 + 1`
plus `4^8` per-class bounds, each `O(w^3 N)`, plus `4^8` times any bound `B` on the corner classes'
values (`classBound8`, `exists_eight_cycles_value_of_corners`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

variable {k : ℕ}

/-- A consistent pattern over eight positions with neither one nor two valleys has, read from a
wrap valley, exactly two further valley exits or three, the three at `2`, `4` and `6`. -/
lemma exists_valleys8 {ε : ZMod k → Bool × Bool} [NeZero k] (hk8 : k = 8) (hc : Consistent ε)
    (h1 : ¬ OneValley ε) (h2 : ¬ TwoValleys ε) :
    ∃ q, WrapValley ε q ∧
      ((∃ b1 b2, 0 < b1 ∧ b1 < b2 ∧ b2 < k ∧ ValleyAt ε q b1 ∧ ValleyAt ε q b2 ∧
          ∀ b : ℕ, 0 < b → b < k → b ≠ b1 → b ≠ b2 → ¬ ValleyAt ε q b) ∨
        (ValleyAt ε q 2 ∧ ValleyAt ε q 4 ∧ ValleyAt ε q 6)) := by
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
    have hin : ∀ n : ℕ, (n = a ∨ n = b ∨ n = c) → ValleyAt ε q n := by
      rintro n (rfl | rfl | rfl)
      · exact ((hmem n).mp ha).2.2
      · exact ((hmem n).mp hb).2.2
      · exact ((hmem n).mp hc').2.2
    exact ⟨hin 2 (by omega), hin 4 (by omega), hin 6 (by omega)⟩

variable {V : Type*} [LinearOrder V] [Fintype V] {w : ℕ} [NeZero k]

/-- The bound per alone class over `k` positions for `N` tuples: the one-valley, two-valley,
three-valley and four-valley bounds together. -/
def classBound8 (k w N : ℕ) : ℕ :=
  (2 * k + 14) * (2 * ((4 * w) ^ ((k - 1) / 2) * N)) + 2 +
    ((8 * k + 60) * (4 ^ k * ((4 * w) ^ ((k - 1) / 2) * N)) + 2) +
    (4 * topBound8 k w N N + 3) +
    (4 * (2 * (4 * (4 * w * N) + 1 + 6 * (4 * w * ((16 * w) ^ 2 * (4 * N))) +
      2 * (4 * w * ((16 * w) ^ 2 * (4 * N)))) + (2 * k + 2) * (4 * (4 * w * N))) + 3)

/-- The 8-cycles of every width-`w` chain graph have a value of size at most `4^8 + 1` plus `4^8`
per-class bounds, each `O(w^3 N)`, plus `4^8 B`, given values of size at most `B` for the
three-valley classes in the corners: every alone class has one, two, three or four valleys, a class
marking a tuple both ways has no cycles, and the other classes have values of their cycles. -/
theorem exists_eight_cycles_value_of_corners (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk8 : k = 8) {B : ℕ}
    (hcorner : ∀ ε : ZMod k → Bool × Bool, Consistent ε → ∀ (q : ZMod k) (b1 b2 : ℕ),
      WrapValley ε q → 0 < b1 → b1 < b2 → b2 < k → ValleyAt ε q b1 → ValleyAt ε q b2 →
      (∀ b : ℕ, 0 < b → b < k → b ≠ b1 → b ≠ b2 → ¬ ValleyAt ε q b) →
      ¬ NonCorner8 ε q b1 b2 →
      ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
        t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧ t.size ≤ B) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom G.E).image tupleSet ∧
      t.size ≤ 4 ^ k + 1 + 4 ^ k * (classBound8 k w G.E.card + B) := by
  classical
  have hval : ∀ ε : ZMod k → Bool × Bool, ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ classBound8 k w G.E.card + B := by
    intro ε
    have hcard : (aloneSet G dom ε).card ≤ G.E.card := Finset.card_le_card (aloneSet_subset ε)
    have hpow2 : (4 * w) ^ 2 * (aloneSet G dom ε).card ≤ (4 * w) ^ 2 * G.E.card :=
      Nat.mul_le_mul_left _ hcard
    have h4w : 4 * w * (aloneSet G dom ε).card ≤ 4 * w * G.E.card := Nat.mul_le_mul_left _ hcard
    have htop : topBound8 k w (aloneSet G dom ε).card G.E.card ≤
        topBound8 k w G.E.card G.E.card := by
      unfold topBound8
      gcongr
    unfold classBound8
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
        · obtain ⟨q, hw, hthree | ⟨hv2, hv4, hv6⟩⟩ := exists_valleys8 hk8 hc h1 h2
          · obtain ⟨b1, b2, hb1, hb12, hb2, hvb1, hvb2, hno⟩ := hthree
            by_cases hnc : NonCorner8 ε q b1 b2
            · obtain ⟨t, hv, he, hs⟩ := exists_threeValley8_value G dom hdom hrel hk8 ε hc hw
                hb1 hb12 hb2 hvb1 hvb2 hno hnc
              exact ⟨t, hv, he, by omega⟩
            · obtain ⟨t, hv, he, hs⟩ := hcorner ε hc q b1 b2 hw hb1 hb12 hb2 hvb1 hvb2 hno hnc
              exact ⟨t, hv, he, by omega⟩
          · obtain ⟨t, hv, he, hs⟩ := exists_fourValley8_value G dom hdom hrel hk8 ε hc hw
              (b1 := 2) (b2 := 4) (b3 := 6) (by norm_num) (by norm_num) (by norm_num) (by omega)
              hv2 hv4 hv6
            refine ⟨t, hv, he, hs.trans ?_⟩
            have : 4 * (2 * (4 * (4 * w * (aloneSet G dom ε).card) + 1 +
                6 * (4 * w * ((16 * w) ^ 2 * (4 * G.E.card))) +
                2 * (4 * w * ((16 * w) ^ 2 * (4 * G.E.card)))) +
                (2 * k + 2) * (4 * (4 * w * (aloneSet G dom ε).card))) ≤
              4 * (2 * (4 * (4 * w * G.E.card) + 1 +
                6 * (4 * w * ((16 * w) ^ 2 * (4 * G.E.card))) +
                2 * (4 * w * ((16 * w) ^ 2 * (4 * G.E.card)))) +
                (2 * k + 2) * (4 * (4 * w * G.E.card))) := by gcongr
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
        4 ^ k * (classBound8 k w G.E.card + B) := by
      calc ∑ ε ∈ (Finset.univ : Finset (ZMod k → Bool × Bool)), (f ε).size
          ≤ ∑ _ε ∈ (Finset.univ : Finset (ZMod k → Bool × Bool)),
              (classBound8 k w G.E.card + B) := Finset.sum_le_sum (fun ε _ => hfs ε)
        _ = 4 ^ k * (classBound8 k w G.E.card + B) := by
            rw [Finset.sum_const, smul_eq_mul, hcard]
    rw [hcard]
    omega

end CutValue

end BaseMonoidLattice
