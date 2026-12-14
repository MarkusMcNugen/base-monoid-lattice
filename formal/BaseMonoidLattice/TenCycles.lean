/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.NineCycles

/-!
# The 10-cycles' valley counts

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`, here `N w^4`. Over ten positions a consistent pattern with neither one nor two
valleys has, read from a wrap valley, exactly two, three or four further valley exits, the four at
`2`, `4`, `6` and `8`: every exit lies in `[2, 8]` and any two lie two apart, so halving the exits
is injective into `[1, 4]` (`exists_valleys10`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

variable {k : ℕ}

/-- A consistent pattern over ten positions with neither one nor two valleys has, read from a wrap
valley, exactly two further valley exits, exactly three, or four at `2`, `4`, `6` and `8`. -/
lemma exists_valleys10 {ε : ZMod k → Bool × Bool} [NeZero k] (hk10 : k = 10)
    (hc : Consistent ε) (h1 : ¬ OneValley ε) (h2 : ¬ TwoValleys ε) :
    ∃ q, WrapValley ε q ∧
      ((∃ b1 b2, 0 < b1 ∧ b1 < b2 ∧ b2 < k ∧ ValleyAt ε q b1 ∧ ValleyAt ε q b2 ∧
          ∀ b : ℕ, 0 < b → b < k → b ≠ b1 → b ≠ b2 → ¬ ValleyAt ε q b) ∨
        (∃ b1 b2 b3, 0 < b1 ∧ b1 < b2 ∧ b2 < b3 ∧ b3 < k ∧ ValleyAt ε q b1 ∧ ValleyAt ε q b2 ∧
          ValleyAt ε q b3 ∧ ∀ b : ℕ, 0 < b → b < k → b ≠ b1 → b ≠ b2 → b ≠ b3 →
            ¬ ValleyAt ε q b) ∨
        (ValleyAt ε q 2 ∧ ValleyAt ε q 4 ∧ ValleyAt ε q 6 ∧ ValleyAt ε q 8)) := by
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
  have hle4 : Vs.card ≤ 4 := by
    calc Vs.card ≤ (Finset.Icc 1 4).card := by
          apply Finset.card_le_card_of_injOn (fun b => b / 2)
          · intro b hb
            have := hfacts b (Finset.mem_coe.mp hb)
            refine Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨?_, ?_⟩)
            · change 1 ≤ b / 2
              omega
            · change b / 2 ≤ 4
              omega
          · intro a ha b hb hab
            have := hfacts a (Finset.mem_coe.mp ha)
            have := hfacts b (Finset.mem_coe.mp hb)
            by_contra hne
            have := hsep a (Finset.mem_coe.mp ha) b (Finset.mem_coe.mp hb) hne
            simp only at hab
            omega
      _ = 4 := by simp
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
  rcases (by omega : Vs.card = 2 ∨ Vs.card = 3 ∨ Vs.card = 4) with h | h | h
  · left
    obtain ⟨x, y, hxy, hVxy⟩ := Finset.card_eq_two.mp h
    have hx := (hmem x).mp (hVxy ▸ Finset.mem_insert_self x {y})
    have hy := (hmem y).mp (hVxy ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    have hother : ∀ b : ℕ, 0 < b → b < k → b ≠ x → b ≠ y → ¬ ValleyAt ε q b := by
      intro b hb0 hbk hbx hby hv
      have hbV := (hmem b).mpr ⟨hb0, hbk, hv⟩
      rw [hVxy, Finset.mem_insert, Finset.mem_singleton] at hbV
      rcases hbV with h' | h'
      · exact hbx h'
      · exact hby h'
    rcases lt_or_gt_of_ne hxy with h' | h'
    · exact ⟨x, y, hx.1, h', hy.2.1, hx.2.2, hy.2.2, hother⟩
    · exact ⟨y, x, hy.1, h', hx.2.1, hy.2.2, hx.2.2,
        fun b hb0 hbk hby hbx => hother b hb0 hbk hbx hby⟩
  · right
    left
    obtain ⟨a, b, c, hab, hac, hbc, hVabc⟩ := Finset.card_eq_three.mp h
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
  · right
    right
    obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hVabcd⟩ := Finset.card_eq_four.mp h
    have ha : a ∈ Vs := by rw [hVabcd]; simp
    have hb : b ∈ Vs := by rw [hVabcd]; simp
    have hc' : c ∈ Vs := by rw [hVabcd]; simp
    have hd : d ∈ Vs := by rw [hVabcd]; simp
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
    have hv : ∀ n : ℕ, (n = a ∨ n = b ∨ n = c ∨ n = d) → ValleyAt ε q n := by
      intro n hn
      have hnV : n ∈ Vs := by
        rw [hVabcd]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact hn
      exact ((hmem n).mp hnV).2.2
    exact ⟨hv 2 (by omega), hv 4 (by omega), hv 6 (by omega), hv 8 (by omega)⟩

/-- Over ten positions, a consistent pattern read from a wrap valley with valley exits at `2`, `4`,
`6` and `8` has the witnesses entering its valleys at the odd offsets: no tuple at an odd offset is
fat at its first value alone and none at an even offset at its second value alone. -/
lemma marks_of_fiveValleys10 (hk10 : k = 10) {ε : ZMod k → Bool × Bool} (hc : Consistent ε)
    {q : ZMod k} (hw : WrapValley ε q) (hv2 : ValleyAt ε q 2) (hv4 : ValleyAt ε q 4)
    (hv6 : ValleyAt ε q 6) (hv8 : ValleyAt ε q 8) :
    (∀ a : ℕ, a % 2 = 1 → ¬ outAt ε q a) ∧ (∀ a : ℕ, a % 2 = 0 → ¬ inAt ε q a) := by
  have o0 : outAt ε q 0 := hw.1
  have o2 : outAt ε q 2 := hv2.1
  have o4 : outAt ε q 4 := hv4.1
  have o6 : outAt ε q 6 := hv6.1
  have o8 : outAt ε q 8 := hv8.1
  have hodd : ∀ b : ℕ, outAt ε q b → ValleyAt ε q (b + 2) → inAt ε q (b + 1) := by
    intro b hb hv
    obtain ⟨j, hj0, hj2, hj⟩ := valley_gap hc hb (by omega) hv
    obtain rfl : j = b + 1 := by omega
    exact hj
  have i1 := hodd 0 o0 hv2
  have i3 := hodd 2 o2 hv4
  have i5 := hodd 4 o4 hv6
  have i7 := hodd 6 o6 hv8
  have i9 : inAt ε q 9 := by
    obtain ⟨j, hjk, hinj, hall⟩ := hw.2
    rcases Nat.lt_trichotomy j 8 with hj | rfl | hj
    · exact absurd o8 (hall 8 hj (by omega)).2
    · exact absurd ⟨hinj, o8⟩ (not_in_out_of_consistent hc q 8)
    · obtain rfl : j = 9 := by omega
      exact hinj
  have hmodo : ∀ a : ℕ, outAt ε q a ↔ outAt ε q (a % k) := by
    intro a
    unfold outAt
    rw [ZMod.natCast_mod]
  have hmodi : ∀ a : ℕ, inAt ε q a ↔ inAt ε q (a % k) := by
    intro a
    unfold inAt
    rw [ZMod.natCast_mod]
  refine ⟨fun a ha hout => ?_, fun a ha hin => ?_⟩
  · rw [hmodo] at hout
    have hr : a % k = 1 ∨ a % k = 3 ∨ a % k = 5 ∨ a % k = 7 ∨ a % k = 9 := by
      rw [hk10]
      omega
    rcases hr with h | h | h | h | h <;> rw [h] at hout
    · exact not_in_out_of_consistent hc q 1 ⟨i1, hout⟩
    · exact not_in_out_of_consistent hc q 3 ⟨i3, hout⟩
    · exact not_in_out_of_consistent hc q 5 ⟨i5, hout⟩
    · exact not_in_out_of_consistent hc q 7 ⟨i7, hout⟩
    · exact not_in_out_of_consistent hc q 9 ⟨i9, hout⟩
  · rw [hmodi] at hin
    have hr : a % k = 0 ∨ a % k = 2 ∨ a % k = 4 ∨ a % k = 6 ∨ a % k = 8 := by
      rw [hk10]
      omega
    rcases hr with h | h | h | h | h <;> rw [h] at hin
    · exact not_in_out_of_consistent hc q 0 ⟨hin, o0⟩
    · exact not_in_out_of_consistent hc q 2 ⟨hin, o2⟩
    · exact not_in_out_of_consistent hc q 4 ⟨hin, o4⟩
    · exact not_in_out_of_consistent hc q 6 ⟨hin, o6⟩
    · exact not_in_out_of_consistent hc q 8 ⟨hin, o8⟩

end CutValue

end BaseMonoidLattice
