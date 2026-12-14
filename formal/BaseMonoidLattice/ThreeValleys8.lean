/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.DiagAlone

/-!
# Tops of three-valley classes over eight positions

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`. A free window splits at its last tuple fat at its first value alone: no tuple
before the split is fat at its second value alone and none after it at its first
(`exists_mark_split`).

Over eight positions, read an alone class from a valley at `q`. When the windows out of `q` and into
`q` are two and three long and the window between them is three long with its middle tuple not fat
at its first value alone, the diagonal cut two positions into that window values the cycles whose
other two valleys rank below `q` (`exists_top8_two`). When the window out of `q` is three long, the
diagonal cut one position into the opposite window does, provided that window, if three long, has
its middle tuple not fat at its second value alone (`exists_top8_three`). When the four windows of
lengths two cut at `q`, `q + 2`, `q + 4` and `q + 6` have the first and last free, the tuple at
offset `3` not fat at its first value alone and the one at offset `4` not fat at its second value
alone, the diagonal values the cycles whose top among those four cuts is `q`
(`exists_top8_four`). Each value has size at most `2 (16 (4 w)^2 |A| + 1 + 8 (16 w)^3 4 |E|)`
plus `(2 k + 2) 4 (4 w)^2 |A|` (`topBound8`).

With windows two, three and three from a valley the three tops' values sum to a value of the
class's cycles (`exists_shape233_value`); with windows two, two and four, cut at the even offsets,
the four tops' values do (`exists_shape224_value`). Read from a wrap valley with exactly two
further valley exits, a consistent class has one of those shapes rebased at one of its valleys, and
outside the corners where a top's opposite window has the wrong middle tuple (`NonCorner8`) it has
a value of its cycles of size at most four per-top bounds plus three (`not_outAt_before_valley`,
`not_outAt_before_wrap`, `outAt_shift_wrap`, `inAt_shift_wrap`, `exists_threeValley8_value`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

variable {k : ℕ}

/-- A free window splits at its last tuple fat at its first value alone: no tuple before the split
is fat at its second value alone and none after it at its first. -/
lemma exists_mark_split {ε : ZMod k → Bool × Bool} {q : ZMod k} {s e : ℕ} (hse : s < e)
    (hf : FreeOn ε q s e) :
    ∃ j, s ≤ j ∧ j < e ∧ (∀ r : ℕ, s ≤ r → r < j → ¬ inAt ε q r) ∧
      (∀ r : ℕ, j < r → r < e → ¬ outAt ε q r) := by
  classical
  set So := (Finset.Ico s e).filter (fun r => outAt ε q r) with hSo
  by_cases hne : So.Nonempty
  · have hm := Finset.mem_filter.mp (So.max'_mem hne)
    have hmI := Finset.mem_Ico.mp hm.1
    refine ⟨So.max' hne, hmI.1, hmI.2, fun r hr1 hr2 hin => ?_, fun r hr1 hr2 hout => ?_⟩
    · exact hf r (So.max' hne) hr1 hr2 hmI.2 ⟨hin, hm.2⟩
    · have hmem : r ∈ So := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hr2⟩, hout⟩
      have := So.le_max' r hmem
      omega
  · refine ⟨s, le_refl s, hse, fun r hr1 hr2 => absurd hr2 (by omega), fun r hr1 hr2 hout => ?_⟩
    exact hne ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hr2⟩, hout⟩⟩

variable {V : Type*} [LinearOrder V] [Fintype V] {w : ℕ} [NeZero k]

/-- The size bound of one top over eight positions. -/
def topBound8 (k w A N : ℕ) : ℕ :=
  2 * (4 * ((4 * w) ^ 2 * A) + 1 + 8 * ((16 * w) ^ 3 * (4 * N))) +
    (2 * k + 2) * (4 * ((4 * w) ^ 2 * A))

omit [LinearOrder V] [Fintype V] [NeZero k] in
/-- `(4 w)^c (16 w)^d 4 |E|` with `c + d ≤ 3` is at most `(16 w)^3 4 |E|`. -/
lemma pow_mix_le {N : ℕ} {c d : ℕ} (hcd : c + d ≤ 3) (hd : 1 ≤ d) :
    (4 * w) ^ c * ((16 * w) ^ d * (4 * N)) ≤ (16 * w) ^ 3 * (4 * N) := by
  rcases Nat.eq_zero_or_pos w with hw0 | hwpos
  · subst hw0
    simp [zero_pow (by omega : d ≠ 0)]
  · have h4 : (4 * w) ^ c ≤ (16 * w) ^ c := Nat.pow_le_pow_left (by omega) c
    calc (4 * w) ^ c * ((16 * w) ^ d * (4 * N))
        ≤ (16 * w) ^ c * ((16 * w) ^ d * (4 * N)) := Nat.mul_le_mul_right _ h4
      _ = (16 * w) ^ (c + d) * (4 * N) := by rw [pow_add]; ring
      _ ≤ (16 * w) ^ 3 * (4 * N) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hcd)

/-- Over eight positions, an alone class read from `q` with free windows `[0, 2)`, `[2, 5)` and
`[5, 8)`, the tuple at offset `3` not fat at its first value alone: the cycles whose values at
offsets `2` and `5` rank below their value at `q` have a value of size at most `topBound8`. -/
theorem exists_top8_two (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk8 : k = 8) (ε : ZMod k → Bool × Bool) (q : ZMod k) (hf0 : FreeOn ε q 0 2)
    (hf2 : FreeOn ε q 5 8) (h3 : ¬ outAt ε q 3) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        Below G.deg (x (q + ((2 : ℕ) : ZMod k))) (x q) ∧
        Below G.deg (x (q + ((5 : ℕ) : ZMod k))) (x q))).image tupleSet ∧
      t.size ≤ topBound8 k w (aloneSet G dom ε).card G.E.card := by
  classical
  obtain ⟨j0, -, hj0, hin0, hout0⟩ := exists_mark_split (by norm_num) hf0
  obtain ⟨j3, hj3lo, hj3, hin3, hout3⟩ := exists_mark_split (by norm_num) hf2
  obtain ⟨t, hv, hex, hsz⟩ := exists_diagAlone_value G dom hdom hrel ε q (a := 2) (b := 2) (c := 1)
    (by norm_num) (by norm_num) (by norm_num) (by omega) (fun _ => True) (M := 2) (by norm_num)
    (by norm_num) (by norm_num) (by omega) (j0 := j0) hj0 (fun r hr => hin0 r (by omega) hr)
    hout0 (fun j hj1 hj => by
      obtain rfl : j = 1 := by omega
      exact h3)
    (fun j hj => absurd hj (by omega)) (j3 := j3 - 5) (by omega)
    (fun r hr => hin3 (2 + 2 + 1 + r) (by omega) (by omega))
    (fun r hr1 hr2 => hout3 (2 + 2 + 1 + r) (by omega) (by omega))
  refine ⟨t, hv, ?_, ?_⟩
  · rw [hex]
    congr 1
    apply Finset.filter_congr
    intro x _
    simp only [and_true]
  · refine hsz.trans ?_
    unfold topBound8
    have e1 := pow_mix_le (w := w) (N := G.E.card) (c := 2 - 1) (d := 2) (by norm_num) (by norm_num)
    have e2 := pow_mix_le (w := w) (N := G.E.card) (c := 1 - 1) (d := k - (2 + 2 + 1))
      (by omega) (by omega)
    omega

/-- Over eight positions, an alone class read from `q` with free windows `[0, 3)`,
`[3, 3 + l1)` and `[3 + l1, 8)`, `l1` two or three, and, when `l1` is three, the tuple at offset
`4` not fat at its second value alone: the cycles whose values at offsets `3` and `3 + l1` rank
below their value at `q` have a value of size at most `topBound8`. -/
theorem exists_top8_three (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk8 : k = 8) (ε : ZMod k → Bool × Bool) (q : ZMod k) {l1 : ℕ} (hl1 : 2 ≤ l1)
    (hl1' : l1 ≤ 3) (hf0 : FreeOn ε q 0 3) (hf2 : FreeOn ε q (3 + l1) 8)
    (h4 : l1 = 3 → ¬ inAt ε q 4) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        Below G.deg (x (q + ((3 : ℕ) : ZMod k))) (x q) ∧
        Below G.deg (x (q + ((3 + l1 : ℕ) : ZMod k))) (x q))).image tupleSet ∧
      t.size ≤ topBound8 k w (aloneSet G dom ε).card G.E.card := by
  classical
  obtain ⟨j0, -, hj0, hin0, hout0⟩ := exists_mark_split (by norm_num) hf0
  obtain ⟨j3, hj3lo, hj3, hin3, hout3⟩ := exists_mark_split (by omega) hf2
  obtain ⟨t, hv, hex, hsz⟩ := exists_diagAlone_value G dom hdom hrel ε q (a := 3) (b := 1)
    (c := l1 - 1) (by norm_num) (by norm_num) (by omega) (by omega) (fun _ => True) (M := 2)
    (by norm_num) (by norm_num) (by omega) (by omega) (j0 := j0) hj0
    (fun r hr => hin0 r (by omega) hr) hout0 (fun j hj1 hj => absurd hj (by omega))
    (fun j hj => by
      obtain rfl : j = 0 := by omega
      exact h4 (by omega))
    (j3 := j3 - (3 + l1)) (by omega)
    (fun r hr => by
      have := hin3 (3 + 1 + (l1 - 1) + r) (by omega) (by omega)
      exact this)
    (fun r hr1 hr2 => hout3 (3 + 1 + (l1 - 1) + r) (by omega) (by omega))
  refine ⟨t, hv, ?_, ?_⟩
  · rw [hex]
    congr 1
    apply Finset.filter_congr
    intro x _
    simp only [and_true]
    rw [show 3 + 1 + (l1 - 1) = 3 + l1 by omega]
  · refine hsz.trans ?_
    unfold topBound8
    have e1 := pow_mix_le (w := w) (N := G.E.card) (c := 1 - 1) (d := 3) (by norm_num) (by norm_num)
    have e2 := pow_mix_le (w := w) (N := G.E.card) (c := l1 - 1 - 1) (d := k - (3 + 1 + (l1 - 1)))
      (by omega) (by omega)
    omega

/-- Over eight positions, an alone class read from `q` with free windows `[0, 2)` and `[6, 8)`, the
tuple at offset `3` not fat at its first value alone and the one at offset `4` not fat at its second
value alone: the cycles whose top among the values at offsets `0`, `2`, `4` and `6` is the one at
`q` have a value of size at most `topBound8`. -/
theorem exists_top8_four (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk8 : k = 8) (ε : ZMod k → Bool × Bool) (q : ZMod k) (hf0 : FreeOn ε q 0 2)
    (hf3 : FreeOn ε q 6 8) (h3 : ¬ outAt ε q 3) (h4 : ¬ inAt ε q 4) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        Below G.deg (x (q + ((2 : ℕ) : ZMod k))) (x q) ∧
        Below G.deg (x (q + ((4 : ℕ) : ZMod k))) (x q) ∧
        Below G.deg (x (q + ((6 : ℕ) : ZMod k))) (x q))).image tupleSet ∧
      t.size ≤ topBound8 k w (aloneSet G dom ε).card G.E.card := by
  classical
  obtain ⟨j0, -, hj0, hin0, hout0⟩ := exists_mark_split (by norm_num) hf0
  obtain ⟨j3, hj3lo, hj3, hin3, hout3⟩ := exists_mark_split (by norm_num) hf3
  obtain ⟨t, hv, hex, hsz⟩ := exists_diagAlone_value G dom hdom hrel ε q (a := 2) (b := 2) (c := 2)
    (by norm_num) (by norm_num) (by norm_num) (by omega) (fun vu => Below G.deg vu.2 vu.1)
    (M := 2) (by norm_num) (by norm_num) (by norm_num) (by omega) (j0 := j0) hj0
    (fun r hr => hin0 r (by omega) hr) hout0
    (fun j hj1 hj => by
      obtain rfl : j = 1 := by omega
      exact h3)
    (fun j hj => by
      obtain rfl : j = 0 := by omega
      exact h4)
    (j3 := j3 - 6) (by omega)
    (fun r hr => hin3 (2 + 2 + 2 + r) (by omega) (by omega))
    (fun r hr1 hr2 => hout3 (2 + 2 + 2 + r) (by omega) (by omega))
  refine ⟨t, hv, ?_, ?_⟩
  · rw [hex]
    congr 1
    apply Finset.filter_congr
    intro x _
    constructor
    · rintro ⟨h1, h2, h3'⟩
      exact ⟨h1, h3', h2⟩
    · rintro ⟨h1, h2, h3'⟩
      exact ⟨h1, h3', h2⟩
  · refine hsz.trans ?_
    unfold topBound8
    have e1 := pow_mix_le (w := w) (N := G.E.card) (c := 2 - 1) (d := 2) (by norm_num) (by norm_num)
    have e2 := pow_mix_le (w := w) (N := G.E.card) (c := 2 - 1) (d := k - (2 + 2 + 2))
      (by omega) (by omega)
    omega

omit [LinearOrder V] [Fintype V] [NeZero k] in
/-- A free window is free on each window inside it. -/
lemma FreeOn.mono {ε : ZMod k → Bool × Bool} {q : ZMod k} {s e s' e' : ℕ} (h : FreeOn ε q s e)
    (hs : s ≤ s') (he : e' ≤ e) : FreeOn ε q s' e' :=
  fun a b hsa hab hbe => h a b (by omega) hab (by omega)

omit [LinearOrder V] [Fintype V] [NeZero k] in
/-- Offsets `s` then `t` past `q` reach offset `u` when `s + t` is `u` or `u + k`. -/
lemma natCast_add_pos {q : ZMod k} {s t u : ℕ} (h : s + t = u ∨ s + t = u + k) :
    q + (s : ZMod k) + (t : ZMod k) = q + (u : ZMod k) := by
  rw [add_assoc, ← Nat.cast_add]
  rcases h with h | h
  · rw [h]
  · rw [h, Nat.cast_add, ZMod.natCast_self, add_zero]

/-- Over eight positions, an alone class read from a valley at `q` with free windows `[0, 2)`,
`[2, 5)` and `[5, 8)`, the tuple at offset `3` not fat at its first value alone and the one at `6`
not fat at its second value alone: the three tops' diagonal values sum to a value of its cycles of
size at most three per-top bounds plus two. -/
theorem exists_shape233_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk8 : k = 8) (ε : ZMod k → Bool × Bool) (q : ZMod k) (hf0 : FreeOn ε q 0 2)
    (hf1 : FreeOn ε q 2 5) (hf2 : FreeOn ε q 5 8) (h3 : ¬ outAt ε q 3) (h6 : ¬ inAt ε q 6) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ 3 * topBound8 k w (aloneSet G dom ε).card G.E.card + 2 := by
  classical
  have hA : ∀ e ∈ aloneSet G dom ε, dom e.2 = dom e.1 + 1 :=
    fun e he => hdom e (aloneSet_subset ε he)
  obtain ⟨t0, hv0, he0, hs0⟩ := exists_top8_two G dom hdom hrel hk8 ε q hf0 hf2 h3
  have hf0b : FreeOn ε (q + ((2 : ℕ) : ZMod k)) 0 3 := freeOn_shift hf1
  have hf2b : FreeOn ε (q + ((2 : ℕ) : ZMod k)) (3 + 3) 8 := by
    have := freeOn_wrap hf0 (t := 2) (by omega)
    rwa [show 0 + (k - 2) = 3 + 3 by omega, show 2 + (k - 2) = 8 by omega] at this
  obtain ⟨t1, hv1, he1, hs1⟩ := exists_top8_three G dom hdom hrel hk8 ε
    (q + ((2 : ℕ) : ZMod k)) (l1 := 3) (by norm_num) (by norm_num) hf0b hf2b
    (fun _ h => h6 (by rwa [inAt_shift] at h))
  have hf0c : FreeOn ε (q + ((5 : ℕ) : ZMod k)) 0 3 := freeOn_shift hf2
  have hf2c : FreeOn ε (q + ((5 : ℕ) : ZMod k)) (3 + 2) 8 := by
    have := freeOn_wrap hf1 (t := 5) (by omega)
    rwa [show 2 + (k - 5) = 3 + 2 by omega, show 5 + (k - 5) = 8 by omega] at this
  obtain ⟨t2, hv2, he2, hs2⟩ := exists_top8_three G dom hdom hrel hk8 ε
    (q + ((5 : ℕ) : ZMod k)) (l1 := 2) (by norm_num) (by norm_num) hf0c hf2c
    (fun h => absurd h (by norm_num))
  rw [natCast_add_pos (s := 2) (t := 3) (u := 5) (by omega),
    natCast_add_pos (s := 2) (t := 3 + 3) (u := 0) (by omega), Nat.cast_zero, add_zero] at he1
  rw [natCast_add_pos (s := 5) (t := 3) (u := 0) (by omega),
    natCast_add_pos (s := 5) (t := 3 + 2) (u := 2) (by omega), Nat.cast_zero, add_zero] at he2
  have hne01 : q ≠ q + ((2 : ℕ) : ZMod k) := by
    have := natCast_ne_of_lt (k := k) (a := 0) (b := 2) (by omega) (by omega) (by omega) q
    simpa using this
  have hne12 : q + ((2 : ℕ) : ZMod k) ≠ q + ((5 : ℕ) : ZMod k) :=
    natCast_ne_of_lt (by omega) (by omega) (by omega) q
  have hne20 : q + ((5 : ℕ) : ZMod k) ≠ q := by
    have := natCast_ne_of_lt (k := k) (a := 5) (b := 0) (by omega) (by omega) (by omega) q
    simpa using this
  obtain ⟨t, hv, hex, hs⟩ := exists_sum_tops hA G.deg hne01 hne12 hne20 hv0 hv1 hv2 he0 he1 he2
  exact ⟨t, hv, hex, by omega⟩

/-- Over eight positions, a consistent alone class read from a valley at `q` with free windows
`[0, 2)`, `[2, 4)` and `[4, 8)`, its tuples at offsets `0`, `2` and `4` fat at their first value
alone, those at `1`, `3`, `5` and `7` not, and the one at `6` not fat at its second value alone:
cut at the even offsets, the four tops' diagonal values sum to a value of its cycles of size at most
four per-top bounds plus three. -/
theorem exists_shape224_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk8 : k = 8) (ε : ZMod k → Bool × Bool) (hc : Consistent ε) (q : ZMod k)
    (hf0 : FreeOn ε q 0 2) (hf1 : FreeOn ε q 2 4) (hf2 : FreeOn ε q 4 8)
    (o0 : outAt ε q 0) (o2 : outAt ε q 2) (o4 : outAt ε q 4) (n1 : ¬ outAt ε q 1)
    (n3 : ¬ outAt ε q 3) (n5 : ¬ outAt ε q 5) (n7 : ¬ outAt ε q 7) (h6 : ¬ inAt ε q 6) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ 4 * topBound8 k w (aloneSet G dom ε).card G.E.card + 3 := by
  classical
  have hA : ∀ e ∈ aloneSet G dom ε, dom e.2 = dom e.1 + 1 :=
    fun e he => hdom e (aloneSet_subset ε he)
  have hnin : ∀ a : ℕ, outAt ε q a → ¬ inAt ε q a := fun a ho hi =>
    not_in_out_of_consistent hc q a ⟨hi, ho⟩
  have hso : ∀ s a : ℕ, ¬ outAt ε q (s + a) → ¬ outAt ε (q + (s : ZMod k)) a := by
    intro s a h h'
    rw [outAt_shift] at h'
    exact h h'
  have hsi : ∀ s a : ℕ, ¬ inAt ε q (s + a) → ¬ inAt ε (q + (s : ZMod k)) a := by
    intro s a h h'
    rw [inAt_shift] at h'
    exact h h'
  have hwo : ∀ a : ℕ, ¬ outAt ε q a → ¬ outAt ε q (a + k) := fun a h h' =>
    h ((outAt_add_k ε q a).mp h')
  have hwi : ∀ a : ℕ, ¬ inAt ε q a → ¬ inAt ε q (a + k) := fun a h h' =>
    h ((inAt_add_k ε q a).mp h')
  have hk' : k = 8 := hk8
  -- the free windows read from each of the four cuts
  have f00 : FreeOn ε (q + ((0 : ℕ) : ZMod k)) 0 2 := by
    rw [Nat.cast_zero, add_zero]
    exact hf0
  have f03 : FreeOn ε (q + ((0 : ℕ) : ZMod k)) 6 8 := by
    rw [Nat.cast_zero, add_zero]
    exact hf2.mono (by norm_num) (le_refl _)
  have f20 : FreeOn ε (q + ((2 : ℕ) : ZMod k)) 0 2 := freeOn_shift hf1
  have f23 : FreeOn ε (q + ((2 : ℕ) : ZMod k)) 6 8 := by
    have := freeOn_wrap hf0 (t := 2) (by omega)
    rwa [show 0 + (k - 2) = 6 by omega, show 2 + (k - 2) = 8 by omega] at this
  have f40 : FreeOn ε (q + ((4 : ℕ) : ZMod k)) 0 2 := by
    have := freeOn_shift hf2
    exact this.mono (le_refl _) (by omega)
  have f43 : FreeOn ε (q + ((4 : ℕ) : ZMod k)) 6 8 := by
    have := freeOn_wrap hf1 (t := 4) (by omega)
    rwa [show 2 + (k - 4) = 6 by omega, show 4 + (k - 4) = 8 by omega] at this
  have f60 : FreeOn ε (q + ((6 : ℕ) : ZMod k)) 0 2 := by
    have := freeOn_shift (hf2.mono (by norm_num) (le_refl _) : FreeOn ε q 6 8)
    exact this.mono (le_refl _) (by omega)
  have f63 : FreeOn ε (q + ((6 : ℕ) : ZMod k)) 6 8 := by
    have := freeOn_wrap (hf2.mono (le_refl _) (by norm_num) : FreeOn ε q 4 6) (t := 6) (by omega)
    rwa [show 4 + (k - 6) = 6 by omega, show 6 + (k - 6) = 8 by omega] at this
  obtain ⟨t0, hv0, he0, hs0⟩ := exists_top8_four G dom hdom hrel hk8 ε (q + ((0 : ℕ) : ZMod k))
    f00 f03 (hso 0 3 n3) (hsi 0 4 (hnin 4 o4))
  obtain ⟨t1, hv1, he1, hs1⟩ := exists_top8_four G dom hdom hrel hk8 ε (q + ((2 : ℕ) : ZMod k))
    f20 f23 (hso 2 3 n5) (hsi 2 4 h6)
  obtain ⟨t2, hv2, he2, hs2⟩ := exists_top8_four G dom hdom hrel hk8 ε (q + ((4 : ℕ) : ZMod k))
    f40 f43 (hso 4 3 n7) (hsi 4 4 (by rw [show 4 + 4 = 0 + k by omega]; exact hwi 0 (hnin 0 o0)))
  obtain ⟨t3, hv3, he3, hs3⟩ := exists_top8_four G dom hdom hrel hk8 ε (q + ((6 : ℕ) : ZMod k))
    f60 f63 (hso 6 3 (by rw [show 6 + 3 = 1 + k by omega]; exact hwo 1 n1))
    (hsi 6 4 (by rw [show 6 + 4 = 2 + k by omega]; exact hwi 2 (hnin 2 o2)))
  rw [natCast_add_pos (s := 0) (t := 2) (u := 2) (by omega),
    natCast_add_pos (s := 0) (t := 4) (u := 4) (by omega),
    natCast_add_pos (s := 0) (t := 6) (u := 6) (by omega)] at he0
  rw [natCast_add_pos (s := 2) (t := 2) (u := 4) (by omega),
    natCast_add_pos (s := 2) (t := 4) (u := 6) (by omega),
    natCast_add_pos (s := 2) (t := 6) (u := 0) (by omega)] at he1
  rw [natCast_add_pos (s := 4) (t := 2) (u := 6) (by omega),
    natCast_add_pos (s := 4) (t := 4) (u := 0) (by omega),
    natCast_add_pos (s := 4) (t := 6) (u := 2) (by omega)] at he2
  rw [natCast_add_pos (s := 6) (t := 2) (u := 0) (by omega),
    natCast_add_pos (s := 6) (t := 4) (u := 2) (by omega),
    natCast_add_pos (s := 6) (t := 6) (u := 4) (by omega)] at he3
  have hne : ∀ a b : ℕ, a < k → b < k → a ≠ b → q + (a : ZMod k) ≠ q + (b : ZMod k) :=
    fun a b ha hb hab => natCast_ne_of_lt ha hb hab q
  obtain ⟨t, hv, hex, hs⟩ := exists_sum_tops4 hA G.deg
    (hne 0 2 (by omega) (by omega) (by omega)) (hne 0 4 (by omega) (by omega) (by omega))
    (hne 0 6 (by omega) (by omega) (by omega)) (hne 2 4 (by omega) (by omega) (by omega))
    (hne 2 6 (by omega) (by omega) (by omega)) (hne 4 6 (by omega) (by omega) (by omega))
    hv0 hv1 hv2 hv3 he0 he1 he2 he3
  exact ⟨t, hv, hex, by omega⟩

omit [LinearOrder V] [Fintype V] [NeZero k] in
/-- A mark read from a shifted base is the mark at the summed offset, wrapping after `k`. -/
lemma outAt_shift_wrap {ε : ZMod k → Bool × Bool} {q : ZMod k} {s a c : ℕ}
    (h : s + a = c ∨ s + a = c + k) : outAt ε (q + (s : ZMod k)) a ↔ outAt ε q c := by
  rw [outAt_shift]
  rcases h with h | h
  · rw [h]
  · rw [h, outAt_add_k]

omit [LinearOrder V] [Fintype V] [NeZero k] in
lemma inAt_shift_wrap {ε : ZMod k → Bool × Bool} {q : ZMod k} {s a c : ℕ}
    (h : s + a = c ∨ s + a = c + k) : inAt ε (q + (s : ZMod k)) a ↔ inAt ε q c := by
  rw [inAt_shift]
  rcases h with h | h
  · rw [h]
  · rw [h, inAt_add_k]

omit [LinearOrder V] [Fintype V] [NeZero k] in
/-- The tuple just before a valley exit is not fat at its first value alone. -/
lemma not_outAt_before_valley {ε : ZMod k → Bool × Bool} (hc : Consistent ε) {q : ZMod k}
    {b : ℕ} (hv : ValleyAt ε q b) : ¬ outAt ε q (b - 1) := by
  obtain ⟨-, j, hjb, hinj, hall⟩ := hv
  intro hout
  rcases Nat.lt_or_ge j (b - 1) with h | h
  · exact (hall (b - 1) h (by omega)).2 hout
  · obtain rfl : j = b - 1 := by omega
    exact not_in_out_of_consistent hc q _ ⟨hinj, hout⟩

omit [LinearOrder V] [Fintype V] [NeZero k] in
/-- The tuple just before a wrap valley's exit is not fat at its first value alone. -/
lemma not_outAt_before_wrap {ε : ZMod k → Bool × Bool} (hc : Consistent ε) {q : ZMod k}
    (hw : WrapValley ε q) : ¬ outAt ε q (k - 1) := by
  obtain ⟨-, j, hjk, hinj, hall⟩ := hw
  intro hout
  rcases Nat.lt_or_ge j (k - 1) with h | h
  · exact (hall (k - 1) h (by omega)).2 hout
  · obtain rfl : j = k - 1 := by omega
    exact not_in_out_of_consistent hc q _ ⟨hinj, hout⟩

/-- The three-valley classes over eight positions whose tops the diagonal reaches: read from a wrap
valley with further valley exits at `b1 < b2`, the tuple in the middle of the window opposite each
top flanked by windows of lengths two and three is not fat at the value alone that would leave the
top's half too long. -/
def NonCorner8 (ε : ZMod k → Bool × Bool) (q : ZMod k) (b1 b2 : ℕ) : Prop :=
  (b1 = 2 → b2 = 4 → ¬ outAt ε q 5 ∧ ¬ inAt ε q 6) ∧
  (b1 = 2 → b2 = 5 → ¬ outAt ε q 3 ∧ ¬ inAt ε q 6) ∧
  (b1 = 2 → b2 = 6 → ¬ outAt ε q 3 ∧ ¬ inAt ε q 4) ∧
  (b1 = 3 → b2 = 5 → ¬ outAt ε q 6 ∧ ¬ inAt ε q 1) ∧
  (b1 = 3 → b2 = 6 → ¬ outAt ε q 1 ∧ ¬ inAt ε q 4) ∧
  (b1 = 4 → b2 = 6 → ¬ outAt ε q 1 ∧ ¬ inAt ε q 2)

/-- Over eight positions, a consistent alone class read from a wrap valley with exactly two further
valley exits `b1 < b2`, outside the corners (`NonCorner8`), has a value of its cycles of size at
most four per-top bounds plus three: its windows are two, three and three or two, two and four
long, and rebased at the valley where the shape starts, the tops' diagonal values sum. -/
theorem exists_threeValley8_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk8 : k = 8) (ε : ZMod k → Bool × Bool) (hc : Consistent ε) {q : ZMod k}
    (hw : WrapValley ε q) {b1 b2 : ℕ} (hb1 : 0 < b1) (hb12 : b1 < b2) (hb2 : b2 < k)
    (hv1 : ValleyAt ε q b1) (hv2 : ValleyAt ε q b2)
    (hno : ∀ b : ℕ, 0 < b → b < k → b ≠ b1 → b ≠ b2 → ¬ ValleyAt ε q b)
    (hnc : NonCorner8 ε q b1 b2) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ 4 * topBound8 k w (aloneSet G dom ε).card G.E.card + 3 := by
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
  have hbound : 3 * topBound8 k w (aloneSet G dom ε).card G.E.card + 2 ≤
      4 * topBound8 k w (aloneSet G dom ε).card G.E.card + 3 := by omega
  obtain ⟨n24, n25, n26, n35, n36, n46⟩ := hnc
  have hcases : (b1 = 2 ∧ b2 = 4) ∨ (b1 = 2 ∧ b2 = 5) ∨ (b1 = 2 ∧ b2 = 6) ∨
      (b1 = 3 ∧ b2 = 5) ∨ (b1 = 3 ∧ b2 = 6) ∨ (b1 = 4 ∧ b2 = 6) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
  · -- windows two, two and four from `q`
    obtain ⟨c5, c6⟩ := n24 rfl rfl
    exact exists_shape224_value G dom hdom hrel hk8 ε hc q hF0 hF1
      (by rw [show (8 : ℕ) = k by omega]; exact hF2) o0 o1 o2 nb1 nb2 c5
      (by rw [show (7 : ℕ) = k - 1 by omega]; exact nw) c6
  · -- windows two, three and three from `q`
    obtain ⟨c3, c6⟩ := n25 rfl rfl
    obtain ⟨t, hv, he, hs⟩ := exists_shape233_value G dom hdom hrel hk8 ε q hF0 hF1
      (by rw [show (8 : ℕ) = k by omega]; exact hF2) c3 c6
    exact ⟨t, hv, he, hs.trans hbound⟩
  · -- windows two, four and two: the shape starts at `q + 6`
    obtain ⟨c3, c4⟩ := n26 rfl rfl
    have f0 : FreeOn ε (q + ((6 : ℕ) : ZMod k)) 0 2 := by
      have := freeOn_shift hF2
      rwa [show k - 6 = 2 by omega] at this
    have f1 : FreeOn ε (q + ((6 : ℕ) : ZMod k)) 2 4 := by
      have := freeOn_wrap hF0 (t := 6) (by omega)
      rwa [show 0 + (k - 6) = 2 by omega, show 2 + (k - 6) = 4 by omega] at this
    have f2 : FreeOn ε (q + ((6 : ℕ) : ZMod k)) 4 8 := by
      have := freeOn_wrap hF1 (t := 6) (by omega)
      rwa [show 2 + (k - 6) = 4 by omega, show 6 + (k - 6) = 8 by omega] at this
    exact exists_shape224_value G dom hdom hrel hk8 ε hc (q + ((6 : ℕ) : ZMod k)) f0 f1 f2
      ((outAt_shift_wrap (by omega)).mpr o2) ((outAt_shift_wrap (by omega)).mpr o0)
      ((outAt_shift_wrap (by omega)).mpr o1)
      (fun h => nw (by rw [show k - 1 = 7 by omega]; exact (outAt_shift_wrap (by omega)).mp h))
      (fun h => nb1 ((outAt_shift_wrap (by omega)).mp h))
      (fun h => c3 ((outAt_shift_wrap (by omega)).mp h))
      (fun h => nb2 ((outAt_shift_wrap (by omega)).mp h))
      (fun h => c4 ((inAt_shift_wrap (by omega)).mp h))
  · -- windows three, two and three: the shape starts at `q + 3`
    obtain ⟨c6, c1⟩ := n35 rfl rfl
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
    obtain ⟨t, hv, he, hs⟩ := exists_shape233_value G dom hdom hrel hk8 ε
      (q + ((3 : ℕ) : ZMod k)) f0 f1 f2 (fun h => c6 ((outAt_shift_wrap (by omega)).mp h))
      (fun h => c1 ((inAt_shift_wrap (by omega)).mp h))
    exact ⟨t, hv, he, hs.trans hbound⟩
  · -- windows three, three and two: the shape starts at `q + 6`
    obtain ⟨c1, c4⟩ := n36 rfl rfl
    have f0 : FreeOn ε (q + ((6 : ℕ) : ZMod k)) 0 2 := by
      have := freeOn_shift hF2
      rwa [show k - 6 = 2 by omega] at this
    have f1 : FreeOn ε (q + ((6 : ℕ) : ZMod k)) 2 5 := by
      have := freeOn_wrap hF0 (t := 6) (by omega)
      rwa [show 0 + (k - 6) = 2 by omega, show 3 + (k - 6) = 5 by omega] at this
    have f2 : FreeOn ε (q + ((6 : ℕ) : ZMod k)) 5 8 := by
      have := freeOn_wrap hF1 (t := 6) (by omega)
      rwa [show 3 + (k - 6) = 5 by omega, show 6 + (k - 6) = 8 by omega] at this
    obtain ⟨t, hv, he, hs⟩ := exists_shape233_value G dom hdom hrel hk8 ε
      (q + ((6 : ℕ) : ZMod k)) f0 f1 f2 (fun h => c1 ((outAt_shift_wrap (by omega)).mp h))
      (fun h => c4 ((inAt_shift_wrap (by omega)).mp h))
    exact ⟨t, hv, he, hs.trans hbound⟩
  · -- windows four, two and two: the shape starts at `q + 4`
    obtain ⟨c1, c2⟩ := n46 rfl rfl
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
    exact exists_shape224_value G dom hdom hrel hk8 ε hc (q + ((4 : ℕ) : ZMod k)) f0 f1 f2
      ((outAt_shift_wrap (by omega)).mpr o1) ((outAt_shift_wrap (by omega)).mpr o2)
      ((outAt_shift_wrap (by omega)).mpr o0)
      (fun h => nb2 ((outAt_shift_wrap (by omega)).mp h))
      (fun h => nw (by rw [show k - 1 = 7 by omega]; exact (outAt_shift_wrap (by omega)).mp h))
      (fun h => c1 ((outAt_shift_wrap (by omega)).mp h))
      (fun h => nb1 ((outAt_shift_wrap (by omega)).mp h))
      (fun h => c2 ((inAt_shift_wrap (by omega)).mp h))

end CutValue

end BaseMonoidLattice
