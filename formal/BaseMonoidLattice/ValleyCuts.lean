/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.AloneClasses

/-!
# Valley exits of an alone pattern

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`. Read an alone pattern from `q` by offsets: the tuple at offset `a` is fat at
its second value alone when the pattern marks it so at `q + a + 1` (`inAt`), and fat at its first
value alone when it marks it so at `q + a` (`outAt`). A window of offsets `[s, e)` is free when no
tuple in it fat at its second value alone comes before one fat at its first value alone
(`FreeOn`). An offset is a valley exit when its tuple is fat at its first value alone and the last
offset before it holding a tuple fat at either value alone holds one fat at its second
(`ValleyAt`). A window with no valley exit after its first offset is free (`freeOn_of_no_valley`):
otherwise the first tuple fat at its first value alone after one fat at its second would be a
valley exit, the last such earlier tuple witnessing it.

Reading from a shifted base shifts the offsets, and offsets wrap after `k` (`inAt_shift`,
`outAt_shift`, `inAt_add_k`, `outAt_add_k`, `freeOn_shift`, `freeOn_wrap`). A consistent pattern
marks no tuple both ways (`Consistent`), and there a free window at most three long holds no tuple
fat at its second value alone strictly inside it or none fat at its first value alone after its
first (`shape_of_free`); there a valley exit after a tuple fat
at its first value alone lies two offsets later or more (`valley_gap`). A pattern without one valley
has a valley exit, and read from it offset `0` leaves a valley (`WrapValley`, `exists_wrapValley`).
Read so, no further valley exit gives one valley (`oneValley_of_wrap`), and exactly one gives two
valleys with windows at least two long (`twoValleys_of_wrap`). Every further valley exit lies in
`[2, k - 2]` and any two lie two apart (`valley_bounds`, `valley_sep`), so over at most seven
positions a consistent pattern with neither one nor two valleys has exactly two further valley exits
(`exists_three_valleys`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

variable {k : ℕ}

/-- Read from `q`, the tuple at offset `a` is marked fat at its second value alone. -/
def inAt (ε : ZMod k → Bool × Bool) (q : ZMod k) (a : ℕ) : Prop :=
  (ε (q + (a : ZMod k) + 1)).1 = true

/-- Read from `q`, the tuple at offset `a` is marked fat at its first value alone. -/
def outAt (ε : ZMod k → Bool × Bool) (q : ZMod k) (a : ℕ) : Prop :=
  (ε (q + (a : ZMod k))).2 = true

instance (ε : ZMod k → Bool × Bool) (q : ZMod k) (a : ℕ) : Decidable (inAt ε q a) := by
  unfold inAt
  infer_instance

instance (ε : ZMod k → Bool × Bool) (q : ZMod k) (a : ℕ) : Decidable (outAt ε q a) := by
  unfold outAt
  infer_instance

/-- The offsets `[s, e)` hold no tuple fat at its second value alone before one fat at its first
value alone. -/
def FreeOn (ε : ZMod k → Bool × Bool) (q : ZMod k) (s e : ℕ) : Prop :=
  ∀ a b : ℕ, s ≤ a → a < b → b < e → ¬ (inAt ε q a ∧ outAt ε q b)

/-- Offset `b` is a valley exit: its tuple is fat at its first value alone, and the last earlier
offset whose tuple is fat at either value alone holds one fat at its second value alone. -/
def ValleyAt (ε : ZMod k → Bool × Bool) (q : ZMod k) (b : ℕ) : Prop :=
  outAt ε q b ∧ ∃ j < b, inAt ε q j ∧
    ∀ i : ℕ, j < i → i < b → ¬ inAt ε q i ∧ ¬ outAt ε q i

/-- A window with no valley exit after its first offset is free: the first tuple fat at its first
value alone after one fat at its second would be a valley exit. -/
lemma freeOn_of_no_valley {ε : ZMod k → Bool × Bool} {q : ZMod k} {s e : ℕ}
    (hno : ∀ b : ℕ, s < b → b < e → ¬ ValleyAt ε q b) : FreeOn ε q s e := by
  classical
  intro a b hsa hab hbe ⟨hin, hout⟩
  have hex : ∃ b', a < b' ∧ b' ≤ b ∧ outAt ε q b' := ⟨b, hab, le_refl _, hout⟩
  obtain ⟨hab', hb'b, hout'⟩ := Nat.find_spec hex
  have hmin : ∀ i : ℕ, a < i → i < Nat.find hex → ¬ outAt ε q i := fun i hai hib hi =>
    Nat.find_min hex hib ⟨hai, hib.le.trans hb'b, hi⟩
  set J := (Finset.Ico a (Nat.find hex)).filter (fun j => inAt ε q j) with hJ
  have hJne : J.Nonempty :=
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_refl _, hab'⟩, hin⟩⟩
  have hjm := Finset.mem_filter.mp (J.max'_mem hJne)
  have hjIco := Finset.mem_Ico.mp hjm.1
  apply hno (Nat.find hex) (by omega) (by omega)
  refine ⟨hout', J.max' hJne, hjIco.2, hjm.2,
    fun i hji hib' => ⟨fun hi => ?_, hmin i (by omega) hib'⟩⟩
  have hiJ : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hib'⟩, hi⟩
  have := J.le_max' i hiJ
  omega

/-- Read from `q + s`, offset `a` is offset `s + a` read from `q`. -/
lemma inAt_shift (ε : ZMod k → Bool × Bool) (q : ZMod k) (s a : ℕ) :
    inAt ε (q + (s : ZMod k)) a ↔ inAt ε q (s + a) := by
  unfold inAt
  rw [show q + (s : ZMod k) + (a : ZMod k) = q + ((s + a : ℕ) : ZMod k) by push_cast; ring]

lemma outAt_shift (ε : ZMod k → Bool × Bool) (q : ZMod k) (s a : ℕ) :
    outAt ε (q + (s : ZMod k)) a ↔ outAt ε q (s + a) := by
  unfold outAt
  rw [show q + (s : ZMod k) + (a : ZMod k) = q + ((s + a : ℕ) : ZMod k) by push_cast; ring]

/-- Offsets wrap after `k`. -/
lemma inAt_add_k (ε : ZMod k → Bool × Bool) (q : ZMod k) (a : ℕ) :
    inAt ε q (a + k) ↔ inAt ε q a := by
  unfold inAt
  rw [Nat.cast_add, ZMod.natCast_self, add_zero]

lemma outAt_add_k (ε : ZMod k → Bool × Bool) (q : ZMod k) (a : ℕ) :
    outAt ε q (a + k) ↔ outAt ε q a := by
  unfold outAt
  rw [Nat.cast_add, ZMod.natCast_self, add_zero]

/-- A free window read from a shifted base. -/
lemma freeOn_shift {ε : ZMod k → Bool × Bool} {q : ZMod k} {s e : ℕ} (h : FreeOn ε q s e) :
    FreeOn ε (q + (s : ZMod k)) 0 (e - s) := by
  intro a b _ hab hbe ⟨hin, hout⟩
  rw [inAt_shift] at hin
  rw [outAt_shift] at hout
  exact h (s + a) (s + b) (by omega) (by omega) (by omega) ⟨hin, hout⟩

/-- A free window read from a base past its end, the offsets wrapping after `k`. -/
lemma freeOn_wrap {ε : ZMod k → Bool × Bool} {q : ZMod k} {s e t : ℕ} (h : FreeOn ε q s e)
    (htk : t ≤ k) : FreeOn ε (q + (t : ZMod k)) (s + (k - t)) (e + (k - t)) := by
  intro a b hsa hab hbe ⟨hin, hout⟩
  rw [inAt_shift, show t + a = (a - (k - t)) + k by omega, inAt_add_k] at hin
  rw [outAt_shift, show t + b = (b - (k - t)) + k by omega, outAt_add_k] at hout
  exact h (a - (k - t)) (b - (k - t)) (by omega) (by omega) (by omega) ⟨hin, hout⟩

/-- A pattern is consistent when it marks no tuple both fat at its first value alone and fat at its
second value alone. -/
def Consistent (ε : ZMod k → Bool × Bool) : Prop :=
  ∀ p : ZMod k, ¬ ((ε p).2 = true ∧ (ε (p + 1)).1 = true)

lemma not_in_out_of_consistent {ε : ZMod k → Bool × Bool} (hc : Consistent ε) (q : ZMod k)
    (a : ℕ) : ¬ (inAt ε q a ∧ outAt ε q a) := fun h => hc (q + (a : ZMod k)) ⟨h.2, h.1⟩

/-- A free window at most three long has no tuple fat at its second value alone strictly inside it,
or none fat at its first value alone after its first: a middle tuple fat at its second value alone
is not fat at its first, and no later one is, the window being free. -/
lemma shape_of_free {ε : ZMod k → Bool × Bool} (hc : Consistent ε) {q : ZMod k} {s e : ℕ}
    (hse : e ≤ s + 3) (hf : FreeOn ε q s e) :
    (∀ r : ℕ, s < r → r + 1 < e → ¬ inAt ε q r) ∨ (∀ r : ℕ, s < r → r < e → ¬ outAt ε q r) := by
  by_cases h : inAt ε q (s + 1) ∧ s + 2 < e
  · right
    intro r hr1 hr2 hout
    rcases Nat.lt_or_ge r (s + 2) with hr | hr
    · have hrs : r = s + 1 := by omega
      subst hrs
      exact not_in_out_of_consistent hc q (s + 1) ⟨h.1, hout⟩
    · exact hf (s + 1) r (by omega) (by omega) hr2 ⟨h.1, hout⟩
  · left
    intro r hr1 hr2 hin
    have hrs : r = s + 1 := by omega
    subst hrs
    exact h ⟨hin, by omega⟩

/-- A valley exit after a tuple fat at its first value alone lies at least two offsets later: its
witness fat at its second value alone falls strictly between them. -/
lemma valley_gap {ε : ZMod k → Bool × Bool} (hc : Consistent ε) {q : ZMod k} {b b' : ℕ}
    (hb : outAt ε q b) (hbb : b < b') (hv : ValleyAt ε q b') :
    ∃ j, b < j ∧ j < b' ∧ inAt ε q j := by
  obtain ⟨_, j, hjb, hin, hall⟩ := hv
  refine ⟨j, ?_, hjb, hin⟩
  rcases lt_trichotomy j b with h | h | h
  · exact absurd hb (hall b h hbb).2
  · subst h
    exact absurd ⟨hin, hb⟩ (not_in_out_of_consistent hc q j)
  · exact h

/-- Reading from `q`, the tuple at offset `0` leaves a valley: it is fat at its first value alone,
and the last offset before `k` whose tuple is fat at either value alone holds one fat at its second
value alone. -/
def WrapValley (ε : ZMod k → Bool × Bool) (q : ZMod k) : Prop :=
  outAt ε q 0 ∧ ∃ j < k, inAt ε q j ∧ ∀ i : ℕ, j < i → i < k → ¬ inAt ε q i ∧ ¬ outAt ε q i

/-- A pattern without one valley has a valley exit, and read from it the tuple at offset `0` leaves
a valley. -/
lemma exists_wrapValley [NeZero k] {ε : ZMod k → Bool × Bool} (h : ¬ OneValley ε) :
    ∃ q, WrapValley ε q := by
  classical
  have hnf : ¬ FreeOn ε 0 0 k := by
    intro hf
    exact h ⟨0, fun a b hab hbk => hf a b (Nat.zero_le _) hab hbk⟩
  have hv : ∃ b, 0 < b ∧ b < k ∧ ValleyAt ε 0 b := by
    by_contra hno
    push Not at hno
    exact hnf (freeOn_of_no_valley (fun b h0 hbk hv => hno b h0 hbk hv))
  obtain ⟨b, hb0, hbk, hout, j, hjb, hin, hall⟩ := hv
  have hcast : ∀ i : ℕ, k ≤ i + b →
      ((b : ZMod k) + (i : ZMod k)) = ((i + b - k : ℕ) : ZMod k) := by
    intro i hi
    rw [Nat.cast_sub hi, Nat.cast_add, ZMod.natCast_self, sub_zero, add_comm]
  refine ⟨(b : ZMod k), ?_, j + (k - b), by omega, ?_, fun i hi1 hi2 => ?_⟩
  · unfold outAt at hout ⊢
    simpa using hout
  · unfold inAt at hin ⊢
    rw [hcast (j + (k - b)) (by omega), show j + (k - b) + b - k = j by omega]
    simpa using hin
  · have hi := hall (i + b - k) (by omega) (by omega)
    unfold inAt outAt at hi ⊢
    rw [hcast i (by omega)]
    simpa using hi

/-- Read from a wrap valley with no further valley exit, the pattern has one valley. -/
lemma oneValley_of_wrap {ε : ZMod k → Bool × Bool} {q : ZMod k}
    (hno : ∀ b : ℕ, 0 < b → b < k → ¬ ValleyAt ε q b) : OneValley ε :=
  ⟨q, fun a b hab hbk => freeOn_of_no_valley hno a b (Nat.zero_le _) hab hbk⟩

/-- Read from a wrap valley with exactly one further valley exit `b1`, the pattern has two valleys
cut at `q` and `q + b1`, each window at least two long: each window holds its valley exit and, after
it, the witness entering the next valley. -/
lemma twoValleys_of_wrap {ε : ZMod k → Bool × Bool} (hc : Consistent ε) {q : ZMod k}
    (hw : WrapValley ε q) {b1 : ℕ} (hb1 : 0 < b1) (hb1k : b1 < k) (hv1 : ValleyAt ε q b1)
    (hno : ∀ b : ℕ, 0 < b → b < k → b ≠ b1 → ¬ ValleyAt ε q b) : TwoValleys ε := by
  obtain ⟨hout0, j, hjk, hinj, hallj⟩ := hw
  obtain ⟨j1, hj10, hj1b, _⟩ := valley_gap hc hout0 hb1 hv1
  have hjb1 : b1 < j := by
    rcases lt_trichotomy j b1 with h | h | h
    · exact absurd hv1.1 (hallj b1 h hb1k).2
    · subst h
      exact absurd ⟨hinj, hv1.1⟩ (not_in_out_of_consistent hc q j)
    · exact h
  have hf0 : FreeOn ε q 0 b1 :=
    freeOn_of_no_valley (fun b h0 hb => hno b h0 (by omega) (by omega))
  have hf1 : FreeOn ε q b1 k :=
    freeOn_of_no_valley (fun b h0 hb => hno b (by omega) hb (by omega))
  refine ⟨q, b1, by omega, by omega, fun a b hab hbk hwin => ?_⟩
  rcases hwin with hb | ha
  · exact hf0 a b (Nat.zero_le _) hab hb
  · exact hf1 a b ha hab hbk

/-- Read from a wrap valley, a further valley exit `b` has `2 ≤ b` and `b + 2 ≤ k`: the witnesses
entering its valley and the wrapped one fall strictly between it and the ends. -/
lemma valley_bounds {ε : ZMod k → Bool × Bool} (hc : Consistent ε) {q : ZMod k}
    (hw : WrapValley ε q) {b : ℕ} (hb0 : 0 < b) (hbk : b < k) (hv : ValleyAt ε q b) :
    2 ≤ b ∧ b + 2 ≤ k := by
  obtain ⟨hout0, j, hjk, hinj, hallj⟩ := hw
  obtain ⟨j1, hj10, hj1b, _⟩ := valley_gap hc hout0 hb0 hv
  have hjb : b < j := by
    rcases lt_trichotomy j b with h | h | h
    · exact absurd hv.1 (hallj b h hbk).2
    · subst h
      exact absurd ⟨hinj, hv.1⟩ (not_in_out_of_consistent hc q j)
    · exact h
  omega

/-- Two valley exits lie two offsets apart or more. -/
lemma valley_sep {ε : ZMod k → Bool × Bool} (hc : Consistent ε) {q : ZMod k} {b b' : ℕ}
    (hv : ValleyAt ε q b) (hv' : ValleyAt ε q b') (hne : b ≠ b') : b + 2 ≤ b' ∨ b' + 2 ≤ b := by
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨j, hj1, hj2, _⟩ := valley_gap hc hv.1 h hv'
    omega
  · obtain ⟨j, hj1, hj2, _⟩ := valley_gap hc hv'.1 h hv
    omega

/-- A consistent pattern over at most seven positions with neither one nor two valleys has, read
from a wrap valley, exactly two further valley exits `b1 < b2`. -/
lemma exists_three_valleys {ε : ZMod k → Bool × Bool} [NeZero k] (hk : k ≤ 7)
    (hc : Consistent ε) (h1 : ¬ OneValley ε) (h2 : ¬ TwoValleys ε) :
    ∃ q b1 b2, WrapValley ε q ∧ 0 < b1 ∧ b1 < b2 ∧ b2 < k ∧ ValleyAt ε q b1 ∧
      ValleyAt ε q b2 ∧ ∀ b : ℕ, 0 < b → b < k → b ≠ b1 → b ≠ b2 → ¬ ValleyAt ε q b := by
  classical
  obtain ⟨q, hw⟩ := exists_wrapValley h1
  set Vs := (Finset.Ioo 0 k).filter (fun b => ValleyAt ε q b) with hVs
  have hmem : ∀ b, b ∈ Vs ↔ 0 < b ∧ b < k ∧ ValleyAt ε q b := by
    intro b
    rw [hVs, Finset.mem_filter, Finset.mem_Ioo, and_assoc]
  have hnot3 : ¬ 2 < Vs.card := by
    intro h3
    obtain ⟨a, b, c, ha, hb, hc', hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp h3
    obtain ⟨ha0, hak, hva⟩ := (hmem a).mp ha
    obtain ⟨hb0, hbk, hvb⟩ := (hmem b).mp hb
    obtain ⟨hc0, hck, hvc⟩ := (hmem c).mp hc'
    have := valley_bounds hc hw ha0 hak hva
    have := valley_bounds hc hw hb0 hbk hvb
    have := valley_bounds hc hw hc0 hck hvc
    have := valley_sep hc hva hvb hab
    have := valley_sep hc hva hvc hac
    have := valley_sep hc hvb hvc hbc
    omega
  have hcard : Vs.card = 2 := by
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
    · omega
  obtain ⟨x, y, hxy, hVxy⟩ := Finset.card_eq_two.mp hcard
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
  · exact ⟨q, x, y, hw, hx.1, h, hy.2.1, hx.2.2, hy.2.2, hother⟩
  · exact ⟨q, y, x, hw, hy.1, h, hx.2.1, hy.2.2, hx.2.2,
      fun b hb0 hbk hby hbx => hother b hb0 hbk hbx hby⟩

end CutValue

end BaseMonoidLattice
