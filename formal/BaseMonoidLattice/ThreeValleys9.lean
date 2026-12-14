/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.FourValleys9

/-!
# Three valleys over nine positions, windows three long

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`, here `N w^4`. Read an alone class over nine positions from `q` and cut it at
offsets `0`, `a`, `a + b` and `a + b + c`, each window free and at most four long and each half at
most five long: with its halves charged at the ends the flags choose, the cycles whose values at
offsets `a` and `a + b + c` rank below their value at `q`, with the far-end ranks the flags keep,
have a value of size at most `topBound9v` =
`2 (16 (4 w)^3 |A| + 1 + 8 (16 w)^4 4 |E|) + (2 k + 2) 4 (4 w)^3 |A|` (`exists_top9v_value`).

A class read from a valley `p` with free windows three, three and three long (`Shape333`) has each
top's opposite window three long, its middle tuple not fat at both values alone: cut one place into
that window when the middle tuple is not fat at its second value alone and two places in when it is
not fat at its first, both halves are charged at the top. The three tops' values sum to a value of
the class's cycles of size at most three per-top bounds plus two (`exists_shape333_value`), so every
consistent class over nine positions read from a wrap valley with valley exits at `3` and `6` and no
other has one (`exists_threeValley9_333_value`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

variable {k : ℕ}

/-- The size bound of one three-valley top over nine positions, windows at most four long. -/
def topBound9v (k w A N : ℕ) : ℕ :=
  2 * (4 * ((4 * w) ^ 3 * A) + 1 + 8 * ((16 * w) ^ 4 * (4 * N))) +
    (2 * k + 2) * (4 * ((4 * w) ^ 3 * A))

/-- A class over nine positions read from a valley `p` with free windows three, three and three
long. -/
def Shape333 (ε : ZMod k → Bool × Bool) (p : ZMod k) : Prop :=
  FreeOn ε p 0 3 ∧ FreeOn ε p 3 6 ∧ FreeOn ε p 6 9

variable {V : Type*} [LinearOrder V] [Fintype V] {w : ℕ} [NeZero k]

/-- An alone class read from `q` and cut at offsets `0`, `a`, `a + b` and `a + b + c`, each window
free and at most four long and each half at most five long, its halves charged at the ends the
flags choose: the cycles whose values at offsets `a` and `a + b + c` rank below their value at `q`,
with the far-end ranks the flags keep, have a value of size at most `topBound9v`. -/
theorem exists_top9v_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (ε : ZMod k → Bool × Bool) (q : ZMod k) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hm : a + b + c < k) (hMa : a ≤ 4) (hMb : b ≤ 4) (hMc : c ≤ 4) (hMd : k - (a + b + c) ≤ 4)
    (hL5 : a + b ≤ 5) (hR5 : k - (a + b) ≤ 5)
    (hf0 : FreeOn ε q 0 a) (hf1 : FreeOn ε q a (a + b)) (hf2 : FreeOn ε q (a + b) (a + b + c))
    (hf3 : FreeOn ε q (a + b + c) k) (l2 r2 : Bool)
    (hL : cond l2 (∀ j : ℕ, j + 1 < a → ¬ inAt ε q j)
      (∀ j : ℕ, 1 ≤ j → j < b → ¬ outAt ε q (a + j)))
    (hR : cond r2 (∀ j : ℕ, 1 ≤ j → j < k - (a + b + c) → ¬ outAt ε q (a + b + c + j))
      (∀ j : ℕ, j + 1 < c → ¬ inAt ε q (a + b + j))) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        Below G.deg (x (q + (a : ZMod k))) (x q) ∧
        Below G.deg (x (q + ((a + b + c : ℕ) : ZMod k))) (x q) ∧
        (l2 = true → Below G.deg (x (q + (a : ZMod k))) (x (q + ((a + b : ℕ) : ZMod k)))) ∧
        (r2 = true → Below G.deg (x (q + ((a + b + c : ℕ) : ZMod k)))
          (x (q + ((a + b : ℕ) : ZMod k)))))).image tupleSet ∧
      t.size ≤ topBound9v k w (aloneSet G dom ε).card G.E.card := by
  classical
  obtain ⟨j0, -, hj0, hin0, hout0⟩ := exists_mark_split ha hf0
  obtain ⟨j1, hj1lo, hj1, hin1, hout1⟩ := exists_mark_split (by omega) hf1
  obtain ⟨j2, hj2lo, hj2, hin2, hout2⟩ := exists_mark_split (by omega) hf2
  obtain ⟨j3, hj3lo, hj3, hin3, hout3⟩ := exists_mark_split hm hf3
  obtain ⟨t, hv, hex, hsz⟩ := exists_diagAloneMixed_value G dom hdom hrel ε q ha hb hc hm
    (fun _ => True) (M := 3) (by omega) (by omega) (by omega) (by omega)
    (j0 := j0) hj0 (fun r hr => hin0 r (by omega) hr) hout0
    (j1 := j1 - a) (by omega) (fun r hr => hin1 (a + r) (by omega) (by omega))
    (fun r hr1 hr2 => hout1 (a + r) (by omega) (by omega))
    (j2 := j2 - (a + b)) (by omega) (fun r hr => hin2 (a + b + r) (by omega) (by omega))
    (fun r hr1 hr2 => hout2 (a + b + r) (by omega) (by omega))
    (j3 := j3 - (a + b + c)) (by omega)
    (fun r hr => hin3 (a + b + c + r) (by omega) (by omega))
    (fun r hr1 hr2 => hout3 (a + b + c + r) (by omega) (by omega))
    l2 r2 hL hR
  refine ⟨t, hv, ?_, hsz.trans ?_⟩
  · rw [hex]
    congr 1
    apply Finset.filter_congr
    intro x _
    constructor
    · rintro ⟨h1, h3, hl, hr, -⟩
      exact ⟨h1, h3, hl, hr⟩
    · rintro ⟨h1, h3, hl, hr⟩
      exact ⟨h1, h3, hl, hr, trivial⟩
  · unfold topBound9v
    have e1 := pow_mix_le_gen (w := w) (N := G.E.card) (n := 4) (c := a - 1) (d := b)
      (by omega) hb
    have e2 := pow_mix_le_gen (w := w) (N := G.E.card) (n := 4) (c := b - 1) (d := a)
      (by omega) ha
    have e3 := pow_mix_le_gen (w := w) (N := G.E.card) (n := 4) (c := k - (a + b + c) - 1)
      (d := c) (by omega) hc
    have e4 := pow_mix_le_gen (w := w) (N := G.E.card) (n := 4) (c := c - 1)
      (d := k - (a + b + c)) (by omega) (by omega)
    have hB0 := cond_le (b := l2) e1 e2
    have hB2 := cond_le (b := r2) e3 e4
    omega

/-- Over nine positions, an alone class read from `q` with free windows `[0, 3)`, `[3, 6)` and
`[6, 9)`: the cycles whose values at offsets `3` and `6` rank below their value at `q` have a value
of size at most `topBound9v`, cut one place into the middle window when its middle tuple is not fat
at its second value alone and two places in otherwise. -/
theorem exists_top333_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk9 : k = 9) (ε : ZMod k → Bool × Bool) (hc : Consistent ε) (q : ZMod k)
    (hf0 : FreeOn ε q 0 3) (hf1 : FreeOn ε q 3 6) (hf2 : FreeOn ε q 6 9) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        Below G.deg (x (q + ((3 : ℕ) : ZMod k))) (x q) ∧
        Below G.deg (x (q + ((6 : ℕ) : ZMod k))) (x q))).image tupleSet ∧
      t.size ≤ topBound9v k w (aloneSet G dom ε).card G.E.card := by
  classical
  have hf2k : FreeOn ε q 6 k := fun a b h1 h2 h3 => hf2 a b h1 h2 (by omega)
  have hfalse : ∀ P : Prop, (false = true → P) := fun P h => absurd h (by decide)
  by_cases h4 : inAt ε q 4
  · have h4' : ¬ outAt ε q 4 := fun h => not_in_out_of_consistent hc q 4 ⟨h4, h⟩
    obtain ⟨t, hv, he, hs⟩ := exists_top9v_value G dom hdom hrel ε q (a := 3) (b := 2) (c := 1)
      (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by norm_num) (by omega) hf0 (hf1.mono (le_refl _) (by norm_num))
      (hf1.mono (by norm_num) (le_refl _)) hf2k false false
      (by
        change ∀ j : ℕ, 1 ≤ j → j < 2 → ¬ outAt ε q (3 + j)
        intro j hj1 hj
        obtain rfl : j = 1 := by omega
        exact h4')
      (by
        change ∀ j : ℕ, j + 1 < 1 → ¬ inAt ε q (3 + 2 + j)
        intro j hj
        exact absurd hj (by omega))
    refine ⟨t, hv, ?_, hs⟩
    rw [he]
    congr 1
    apply Finset.filter_congr
    intro x _
    constructor
    · rintro ⟨h1, h2, -, -⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, h2, hfalse _, hfalse _⟩
  · obtain ⟨t, hv, he, hs⟩ := exists_top9v_value G dom hdom hrel ε q (a := 3) (b := 1) (c := 2)
      (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by norm_num) (by omega) hf0 (hf1.mono (le_refl _) (by norm_num))
      (hf1.mono (by norm_num) (le_refl _)) hf2k false false
      (by
        change ∀ j : ℕ, 1 ≤ j → j < 1 → ¬ outAt ε q (3 + j)
        intro j hj1 hj
        exact absurd hj (by omega))
      (by
        change ∀ j : ℕ, j + 1 < 2 → ¬ inAt ε q (3 + 1 + j)
        intro j hj
        obtain rfl : j = 0 := by omega
        exact h4)
    refine ⟨t, hv, ?_, hs⟩
    rw [he]
    congr 1
    apply Finset.filter_congr
    intro x _
    constructor
    · rintro ⟨h1, h2, -, -⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, h2, hfalse _, hfalse _⟩

/-- A `Shape333` class over nine positions has a value of its cycles of size at most three per-top
bounds plus two: rebased at each valley, the top's value is the diagonal through the opposite
window, and the three tops' values sum. -/
theorem exists_shape333_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk9 : k = 9) (ε : ZMod k → Bool × Bool) (hc : Consistent ε) (p : ZMod k)
    (hs : Shape333 ε p) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ 3 * topBound9v k w (aloneSet G dom ε).card G.E.card + 2 := by
  classical
  obtain ⟨hf0, hf1, hf2⟩ := hs
  have hA : ∀ e ∈ aloneSet G dom ε, dom e.2 = dom e.1 + 1 :=
    fun e he => hdom e (aloneSet_subset ε he)
  have hf2k : FreeOn ε p 6 k := fun a b h1 h2 h3 => hf2 a b h1 h2 (by omega)
  -- the top at `p`
  obtain ⟨t0, hv0, he0, hs0⟩ := exists_top333_value G dom hdom hrel hk9 ε hc p hf0 hf1 hf2
  -- the top at `p + 3`
  have f30 : FreeOn ε (p + ((3 : ℕ) : ZMod k)) 0 3 := freeOn_shift hf1
  have f31 : FreeOn ε (p + ((3 : ℕ) : ZMod k)) 3 6 := by
    have := freeOn_shift_by hf2k (t := 3) (by norm_num)
    rwa [show 6 - 3 = 3 by omega, show k - 3 = 6 by omega] at this
  have f32 : FreeOn ε (p + ((3 : ℕ) : ZMod k)) 6 9 := by
    have := freeOn_wrap hf0 (t := 3) (by omega)
    rwa [show 0 + (k - 3) = 6 by omega, show 3 + (k - 3) = 9 by omega] at this
  obtain ⟨t1, hv1, he1, hs1⟩ := exists_top333_value G dom hdom hrel hk9 ε hc
    (p + ((3 : ℕ) : ZMod k)) f30 f31 f32
  rw [natCast_add_pos (s := 3) (t := 3) (u := 6) (by omega),
    natCast_add_pos (s := 3) (t := 6) (u := 0) (by omega), Nat.cast_zero, add_zero] at he1
  -- the top at `p + 6`
  have f60 : FreeOn ε (p + ((6 : ℕ) : ZMod k)) 0 3 := by
    have := freeOn_shift hf2k
    rwa [show k - 6 = 3 by omega] at this
  have f61 : FreeOn ε (p + ((6 : ℕ) : ZMod k)) 3 6 := by
    have := freeOn_wrap hf0 (t := 6) (by omega)
    rwa [show 0 + (k - 6) = 3 by omega, show 3 + (k - 6) = 6 by omega] at this
  have f62 : FreeOn ε (p + ((6 : ℕ) : ZMod k)) 6 9 := by
    have := freeOn_wrap hf1 (t := 6) (by omega)
    rwa [show 3 + (k - 6) = 6 by omega, show 6 + (k - 6) = 9 by omega] at this
  obtain ⟨t2, hv2, he2, hs2⟩ := exists_top333_value G dom hdom hrel hk9 ε hc
    (p + ((6 : ℕ) : ZMod k)) f60 f61 f62
  rw [natCast_add_pos (s := 6) (t := 3) (u := 0) (by omega),
    natCast_add_pos (s := 6) (t := 6) (u := 3) (by omega), Nat.cast_zero, add_zero] at he2
  have hne01 : p ≠ p + ((3 : ℕ) : ZMod k) := by
    have := natCast_ne_of_lt (k := k) (a := 0) (b := 3) (by omega) (by omega) (by omega) p
    rwa [Nat.cast_zero, add_zero] at this
  have hne12 : p + ((3 : ℕ) : ZMod k) ≠ p + ((6 : ℕ) : ZMod k) :=
    natCast_ne_of_lt (by omega) (by omega) (by omega) p
  have hne20 : p + ((6 : ℕ) : ZMod k) ≠ p := by
    have := natCast_ne_of_lt (k := k) (a := 6) (b := 0) (by omega) (by omega) (by omega) p
    rwa [Nat.cast_zero, add_zero] at this
  obtain ⟨t, hv, hex, hsz⟩ := exists_sum_tops hA G.deg hne01 hne12 hne20 hv0 hv1 hv2 he0 he1 he2
  exact ⟨t, hv, hex, by omega⟩

/-- Over nine positions, a consistent alone class read from a wrap valley with further valley exits
at `3` and `6` and no other has a value of its cycles of size at most three per-top bounds plus
two. -/
theorem exists_threeValley9_333_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk9 : k = 9) (ε : ZMod k → Bool × Bool) (hc : Consistent ε) {q : ZMod k}
    (hno : ∀ b : ℕ, 0 < b → b < k → b ≠ 3 → b ≠ 6 → ¬ ValleyAt ε q b) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ 3 * topBound9v k w (aloneSet G dom ε).card G.E.card + 2 := by
  have hF0 : FreeOn ε q 0 3 := freeOn_of_no_valley (fun b h0 hb hv =>
    hno b h0 (by omega) (by omega) (by omega) hv)
  have hF1 : FreeOn ε q 3 6 := freeOn_of_no_valley (fun b h0 hb hv =>
    hno b (by omega) (by omega) (by omega) (by omega) hv)
  have hF2 : FreeOn ε q 6 9 := freeOn_of_no_valley (fun b h0 hb hv =>
    hno b (by omega) (by omega) (by omega) (by omega) hv)
  exact exists_shape333_value G dom hdom hrel hk9 ε hc q ⟨hF0, hF1, hF2⟩

end CutValue

end BaseMonoidLattice
