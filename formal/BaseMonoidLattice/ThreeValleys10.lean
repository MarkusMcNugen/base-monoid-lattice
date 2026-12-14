/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.FourValleys10

/-!
# Three valleys over ten positions with windows two, four and four long

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`, here `N w^4`. A class read from a valley `p` with windows two, four and four
long (`Shape244`) joins each valley by a diagonal to the offset five on, both halves five long,
every window at most four long, so `exists_top9v_value` values each top among the three valleys.
The top at `p + 6` is charged at the top on both halves. The top at `p` is charged at its far end
on the half meeting a tuple at offset `3` or `4` fat at its first value alone, keeping its value at
`p + 2` below the one at `p + 5`, and the top at `p + 2` on the half meeting a tuple at offset `7`
or `8` fat at its second value alone, keeping its value at `p` below the one at `p + 7`. The
cycles left are the residues (`res244a`, `res244b`). Given values of them the class has a value of
its cycles (`exists_shape244_res_value`), and so does every consistent class over ten positions
read from a wrap valley with two further valley exits whose windows are two, four and four long
in some order, rebased at the valley that starts the two-long window
(`exists_threeValley10_244_res_value`). Given instead a value of every `Shape244` reading's cycles,
so does every such class (`exists_threeValley10_244_value_of_shapes`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

variable {k : ℕ}

/-- A class over ten positions read from a valley `p` with free windows two, four and four long,
its exit at `p` and the tuple at offset `1` not fat at its first value alone. -/
def Shape244 (ε : ZMod k → Bool × Bool) (p : ZMod k) : Prop :=
  FreeOn ε p 0 2 ∧ FreeOn ε p 2 6 ∧ FreeOn ε p 6 10 ∧ outAt ε p 0 ∧ ¬ outAt ε p 1

section Residues

variable {V : Type*} [LinearOrder V]

/-- The cycles of a `Shape244` class with their top at `p` whose value at `p + 5` ranks below the
one at `p + 2`. -/
def res244a (deg : V → ℕ) (p : ZMod k) (x : ZMod k → V) : Prop :=
  Below deg (x (p + ((2 : ℕ) : ZMod k))) (x p) ∧ Below deg (x (p + ((6 : ℕ) : ZMod k))) (x p) ∧
    Below deg (x (p + ((5 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k)))

instance (deg : V → ℕ) (p : ZMod k) : DecidablePred (res244a deg p) := fun x => by
  unfold res244a
  infer_instance

/-- The cycles of a `Shape244` class with their top at `p + 2` whose value at `p + 7` ranks below
the one at `p`. -/
def res244b (deg : V → ℕ) (p : ZMod k) (x : ZMod k → V) : Prop :=
  Below deg (x (p + ((6 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
    Below deg (x p) (x (p + ((2 : ℕ) : ZMod k))) ∧
    Below deg (x (p + ((7 : ℕ) : ZMod k))) (x p)

instance (deg : V → ℕ) (p : ZMod k) : DecidablePred (res244b deg p) := fun x => by
  unfold res244b
  infer_instance

end Residues

variable {V : Type*} [LinearOrder V] [Fintype V] {w : ℕ} [NeZero k]

/-- A `Shape244` class over ten positions, given values of size at most `B` of its residues at the
corners it meets, has a value of its cycles of size at most three per-top bounds plus `B + 1`
each, plus two. -/
theorem exists_shape244_res_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk10 : k = 10) (ε : ZMod k → Bool × Bool) (hc : Consistent ε) (p : ZMod k)
    (hs : Shape244 ε p) {B : ℕ}
    (hra : outAt ε p 3 ∨ outAt ε p 4 → ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (res244a G.deg p)).image tupleSet ∧
      t.size ≤ B)
    (hrb : inAt ε p 7 ∨ inAt ε p 8 → ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (res244b G.deg p)).image tupleSet ∧
      t.size ≤ B) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ 3 * (topBound9v k w (aloneSet G dom ε).card G.E.card + B + 1) + 2 := by
  classical
  obtain ⟨hf0, hf1, hf2, o0, n1⟩ := hs
  have hA : ∀ e ∈ aloneSet G dom ε, dom e.2 = dom e.1 + 1 :=
    fun e he => hdom e (aloneSet_subset ε he)
  have hso : ∀ s a : ℕ, ¬ outAt ε p (s + a) → ¬ outAt ε (p + (s : ZMod k)) a := by
    intro s a h h'
    rw [outAt_shift] at h'
    exact h h'
  have hsi : ∀ s a : ℕ, ¬ inAt ε p (s + a) → ¬ inAt ε (p + (s : ZMod k)) a := by
    intro s a h h'
    rw [inAt_shift] at h'
    exact h h'
  have hwo : ∀ a : ℕ, ¬ outAt ε p a → ¬ outAt ε p (a + k) := fun a h h' =>
    h ((outAt_add_k ε p a).mp h')
  have hf2k : FreeOn ε p 6 k := fun a b h1 h2 h3 => hf2 a b h1 h2 (by omega)
  have hfalse : ∀ P : Prop, (false = true → P) := fun P h => absurd h (by decide)
  set T := topBound9v k w (aloneSet G dom ε).card G.E.card with hT
  have hne : ∀ a b : ℕ, a < k → b < k → a ≠ b → p + (a : ZMod k) ≠ p + (b : ZMod k) :=
    fun a b ha hb hab => natCast_ne_of_lt ha hb hab p
  have hne0 : ∀ b : ℕ, 0 < b → b < k → p ≠ p + (b : ZMod k) := by
    intro b hb0 hbk
    have := natCast_ne_of_lt (k := k) (a := 0) (b := b) (by omega) hbk (by omega) p
    rwa [Nat.cast_zero, add_zero] at this
  -- the top at `p`
  obtain ⟨t0, hv0, he0, hs0⟩ : ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        Below G.deg (x (p + ((2 : ℕ) : ZMod k))) (x p) ∧
        Below G.deg (x (p + ((6 : ℕ) : ZMod k))) (x p))).image tupleSet ∧
      t.size ≤ T + B + 1 := by
    have hR0 : cond false (∀ j : ℕ, 1 ≤ j → j < k - (2 + 3 + 1) →
        ¬ outAt ε p (2 + 3 + 1 + j)) (∀ j : ℕ, j + 1 < 1 → ¬ inAt ε p (2 + 3 + j)) := by
      change ∀ j : ℕ, j + 1 < 1 → ¬ inAt ε p (2 + 3 + j)
      intro j hj
      exact absurd hj (by omega)
    by_cases h34 : outAt ε p 3 ∨ outAt ε p 4
    · obtain ⟨tc, hvc, hec, hsc⟩ := exists_top9v_value G dom hdom hrel ε p (a := 2) (b := 3)
        (c := 1) (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
        (by norm_num) (by norm_num) (by omega) (by norm_num) (by omega) hf0
        (hf1.mono (le_refl _) (by norm_num)) (hf1.mono (by norm_num) (le_refl _)) hf2k true false
        (by
          change ∀ j : ℕ, j + 1 < 2 → ¬ inAt ε p j
          intro j hj
          obtain rfl : j = 0 := by omega
          exact fun h => not_in_out_of_consistent hc p 0 ⟨h, o0⟩)
        hR0
      obtain ⟨tr, hvr, her, hsr⟩ := hra h34
      obtain ⟨r, hvr', her', hsr'⟩ := exists_top_corner_value hA G.deg
        (fun x => Below G.deg (x (p + ((2 : ℕ) : ZMod k))) (x p) ∧
          Below G.deg (x (p + ((6 : ℕ) : ZMod k))) (x p))
        (hne 2 5 (by omega) (by omega) (by omega)) hvc hvr
        (by
          rw [hec]
          congr 1
          apply Finset.filter_congr
          intro x _
          constructor
          · rintro ⟨h1, h2, hl, -⟩
            exact ⟨⟨h1, h2⟩, hl rfl⟩
          · rintro ⟨⟨h1, h2⟩, hl⟩
            exact ⟨h1, h2, fun _ => hl, hfalse _⟩)
        (by
          rw [her]
          congr 1
          apply Finset.filter_congr
          intro x _
          unfold res244a
          exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩)
      exact ⟨r, hvr', her', by omega⟩
    · rw [not_or] at h34
      obtain ⟨tc, hvc, hec, hsc⟩ := exists_top9v_value G dom hdom hrel ε p (a := 2) (b := 3)
        (c := 1) (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
        (by norm_num) (by norm_num) (by omega) (by norm_num) (by omega) hf0
        (hf1.mono (le_refl _) (by norm_num)) (hf1.mono (by norm_num) (le_refl _)) hf2k false
        false
        (by
          change ∀ j : ℕ, 1 ≤ j → j < 3 → ¬ outAt ε p (2 + j)
          intro j hj1 hj
          rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
          · exact h34.1
          · exact h34.2)
        hR0
      refine ⟨tc, hvc, ?_, by omega⟩
      rw [hec]
      congr 1
      apply Finset.filter_congr
      intro x _
      constructor
      · rintro ⟨h1, h2, -, -⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, h2, hfalse _, hfalse _⟩
  -- the top at `p + 2`
  have g0 : FreeOn ε (p + ((2 : ℕ) : ZMod k)) 0 4 := freeOn_shift hf1
  have g1 : FreeOn ε (p + ((2 : ℕ) : ZMod k)) 4 8 := by
    have := freeOn_shift_by hf2k (t := 2) (by norm_num)
    rwa [show 6 - 2 = 4 by omega, show k - 2 = 8 by omega] at this
  have g3 : FreeOn ε (p + ((2 : ℕ) : ZMod k)) 8 k := by
    have := freeOn_wrap hf0 (t := 2) (by omega)
    rwa [show 0 + (k - 2) = 8 by omega, show 2 + (k - 2) = k by omega] at this
  obtain ⟨t1, hv1, he1, hs1⟩ : ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        Below G.deg (x (p + ((6 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
        Below G.deg (x p) (x (p + ((2 : ℕ) : ZMod k))))).image tupleSet ∧
      t.size ≤ T + B + 1 := by
    have hL2 : cond false (∀ j : ℕ, j + 1 < 4 → ¬ inAt ε (p + ((2 : ℕ) : ZMod k)) j)
        (∀ j : ℕ, 1 ≤ j → j < 1 → ¬ outAt ε (p + ((2 : ℕ) : ZMod k)) (4 + j)) := by
      change ∀ j : ℕ, 1 ≤ j → j < 1 → ¬ outAt ε (p + ((2 : ℕ) : ZMod k)) (4 + j)
      intro j hj1 hj
      exact absurd hj (by omega)
    by_cases h78 : inAt ε p 7 ∨ inAt ε p 8
    · obtain ⟨tc, hvc, hec, hsc⟩ := exists_top9v_value G dom hdom hrel ε
        (p + ((2 : ℕ) : ZMod k)) (a := 4) (b := 1) (c := 3) (by norm_num) (by norm_num)
        (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by omega)
        (by norm_num) (by omega) g0 (g1.mono (le_refl _) (by norm_num))
        (g1.mono (by norm_num) (le_refl _)) g3 false true hL2
        (by
          change ∀ j : ℕ, 1 ≤ j → j < k - (4 + 1 + 3) →
            ¬ outAt ε (p + ((2 : ℕ) : ZMod k)) (4 + 1 + 3 + j)
          intro j hj1 hj
          obtain rfl : j = 1 := by omega
          exact hso 2 (4 + 1 + 3 + 1)
            (by rw [show 2 + (4 + 1 + 3 + 1) = 1 + k by omega]; exact hwo 1 n1))
      rw [natCast_add_pos (s := 2) (t := 4) (u := 6) (by omega),
        natCast_add_pos (s := 2) (t := 4 + 1) (u := 7) (by omega),
        natCast_add_pos (s := 2) (t := 4 + 1 + 3) (u := 0) (by omega), Nat.cast_zero,
        add_zero] at hec
      obtain ⟨tr, hvr, her, hsr⟩ := hrb h78
      obtain ⟨r, hvr', her', hsr'⟩ := exists_top_corner_value hA G.deg
        (fun x => Below G.deg (x (p + ((6 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
          Below G.deg (x p) (x (p + ((2 : ℕ) : ZMod k))))
        (hne0 7 (by norm_num) (by omega)) hvc hvr
        (by
          rw [hec]
          congr 1
          apply Finset.filter_congr
          intro x _
          constructor
          · rintro ⟨h1, h2, -, hr⟩
            exact ⟨⟨h1, h2⟩, hr rfl⟩
          · rintro ⟨⟨h1, h2⟩, hr⟩
            exact ⟨h1, h2, hfalse _, fun _ => hr⟩)
        (by
          rw [her]
          congr 1
          apply Finset.filter_congr
          intro x _
          unfold res244b
          exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩)
      exact ⟨r, hvr', her', by omega⟩
    · rw [not_or] at h78
      obtain ⟨tc, hvc, hec, hsc⟩ := exists_top9v_value G dom hdom hrel ε
        (p + ((2 : ℕ) : ZMod k)) (a := 4) (b := 1) (c := 3) (by norm_num) (by norm_num)
        (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by omega)
        (by norm_num) (by omega) g0 (g1.mono (le_refl _) (by norm_num))
        (g1.mono (by norm_num) (le_refl _)) g3 false false hL2
        (by
          change ∀ j : ℕ, j + 1 < 3 → ¬ inAt ε (p + ((2 : ℕ) : ZMod k)) (4 + 1 + j)
          intro j hj
          rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
          · exact hsi 2 (4 + 1 + 0) h78.1
          · exact hsi 2 (4 + 1 + 1) h78.2)
      rw [natCast_add_pos (s := 2) (t := 4) (u := 6) (by omega),
        natCast_add_pos (s := 2) (t := 4 + 1 + 3) (u := 0) (by omega), Nat.cast_zero,
        add_zero] at hec
      refine ⟨tc, hvc, ?_, by omega⟩
      rw [hec]
      congr 1
      apply Finset.filter_congr
      intro x _
      constructor
      · rintro ⟨h1, h2, -, -⟩
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, h2, hfalse _, hfalse _⟩
  -- the top at `p + 6`
  have k0 : FreeOn ε (p + ((6 : ℕ) : ZMod k)) 0 4 := freeOn_shift hf2
  have k1 : FreeOn ε (p + ((6 : ℕ) : ZMod k)) 4 6 := by
    have := freeOn_wrap hf0 (t := 6) (by omega)
    rwa [show 0 + (k - 6) = 4 by omega, show 2 + (k - 6) = 6 by omega] at this
  have k3 : FreeOn ε (p + ((6 : ℕ) : ZMod k)) 6 k := by
    have := freeOn_wrap hf1 (t := 6) (by omega)
    rwa [show 2 + (k - 6) = 6 by omega, show 6 + (k - 6) = k by omega] at this
  obtain ⟨t2, hv2, he2, hs2⟩ := exists_top9v_value G dom hdom hrel ε (p + ((6 : ℕ) : ZMod k))
    (a := 4) (b := 1) (c := 1) (by norm_num) (by norm_num) (by norm_num) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num) (by omega) k0
    (k1.mono (le_refl _) (by norm_num)) (k1.mono (by norm_num) (le_refl _)) k3 false false
    (by
      change ∀ j : ℕ, 1 ≤ j → j < 1 → ¬ outAt ε (p + ((6 : ℕ) : ZMod k)) (4 + j)
      intro j hj1 hj
      exact absurd hj (by omega))
    (by
      change ∀ j : ℕ, j + 1 < 1 → ¬ inAt ε (p + ((6 : ℕ) : ZMod k)) (4 + 1 + j)
      intro j hj
      exact absurd hj (by omega))
  rw [natCast_add_pos (s := 6) (t := 4) (u := 0) (by omega),
    natCast_add_pos (s := 6) (t := 4 + 1 + 1) (u := 2) (by omega), Nat.cast_zero,
    add_zero] at he2
  have he2' : t2.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
      Below G.deg (x p) (x (p + ((6 : ℕ) : ZMod k))) ∧
      Below G.deg (x (p + ((2 : ℕ) : ZMod k))) (x (p + ((6 : ℕ) : ZMod k))))).image tupleSet := by
    rw [he2]
    congr 1
    apply Finset.filter_congr
    intro x _
    constructor
    · rintro ⟨h1, h2, -, -⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, h2, hfalse _, hfalse _⟩
  have hne60 : p + ((6 : ℕ) : ZMod k) ≠ p := (hne0 6 (by norm_num) (by omega)).symm
  obtain ⟨t, hv, hex, hsz⟩ := exists_sum_tops hA G.deg (hne0 2 (by norm_num) (by omega))
    (hne 2 6 (by omega) (by omega) (by omega)) hne60 hv0 hv1 hv2 he0 he1 he2'
  exact ⟨t, hv, hex, by omega⟩

/-- Over ten positions, a consistent alone class read from a wrap valley with two further valley
exits and no other, its windows two, four and four long in some order, given a value of size at
most `X` of the cycles of every `Shape244` reading, has a value of its cycles of size at most `X`:
rebased at the valley that starts its two-long window it is a `Shape244` class. -/
theorem exists_threeValley10_244_value_of_shapes (G : ChainGraph V (ZMod k) w)
    (dom : V → ZMod k) (hk10 : k = 10) (ε : ZMod k → Bool × Bool) (hc : Consistent ε)
    {q : ZMod k} (hw : WrapValley ε q) {b1 b2 : ℕ}
    (hb : (b1 = 2 ∧ b2 = 6) ∨ (b1 = 4 ∧ b2 = 6) ∨ (b1 = 4 ∧ b2 = 8))
    (hv1 : ValleyAt ε q b1) (hv2 : ValleyAt ε q b2)
    (hno : ∀ b : ℕ, 0 < b → b < k → b ≠ b1 → b ≠ b2 → ¬ ValleyAt ε q b) {X : ℕ}
    (hshape : ∀ p : ZMod k, Shape244 ε p → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧ t.size ≤ X) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧ t.size ≤ X := by
  have nb1 := not_outAt_before_valley hc hv1
  have nb2 := not_outAt_before_valley hc hv2
  have nw := not_outAt_before_wrap hc hw
  have o0 : outAt ε q 0 := hw.1
  have o1 : outAt ε q b1 := hv1.1
  have o2 : outAt ε q b2 := hv2.1
  rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- windows two, four and four from `q`
    have hF0 : FreeOn ε q 0 2 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b h0 (by omega) (by omega) (by omega) hv)
    have hF1 : FreeOn ε q 2 6 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) (by omega) (by omega) (by omega) hv)
    have hF2 : FreeOn ε q 6 10 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) (by omega) (by omega) (by omega) hv)
    exact hshape q ⟨hF0, hF1, hF2, o0, nb1⟩
  · -- windows four, two and four from `q`: the shape starts at `q + 4`
    have hF0 : FreeOn ε q 0 4 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b h0 (by omega) (by omega) (by omega) hv)
    have hF1 : FreeOn ε q 4 6 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) (by omega) (by omega) (by omega) hv)
    have hF2 : FreeOn ε q 6 k := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) hb (by omega) (by omega) hv)
    have f0 : FreeOn ε (q + ((4 : ℕ) : ZMod k)) 0 2 := freeOn_shift hF1
    have f1 : FreeOn ε (q + ((4 : ℕ) : ZMod k)) 2 6 := by
      have := freeOn_shift_by hF2 (t := 4) (by norm_num)
      rwa [show 6 - 4 = 2 by omega, show k - 4 = 6 by omega] at this
    have f2 : FreeOn ε (q + ((4 : ℕ) : ZMod k)) 6 10 := by
      have := freeOn_wrap hF0 (t := 4) (by omega)
      rwa [show 0 + (k - 4) = 6 by omega, show 4 + (k - 4) = 10 by omega] at this
    exact hshape (q + ((4 : ℕ) : ZMod k)) ⟨f0, f1, f2, (outAt_shift_wrap (by omega)).mpr o1,
      fun h => nb2 ((outAt_shift_wrap (by omega)).mp h)⟩
  · -- windows four, four and two from `q`: the shape starts at `q + 8`
    have hF0 : FreeOn ε q 0 4 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b h0 (by omega) (by omega) (by omega) hv)
    have hF1 : FreeOn ε q 4 8 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) (by omega) (by omega) (by omega) hv)
    have hF2 : FreeOn ε q 8 k := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) hb (by omega) (by omega) hv)
    have f0 : FreeOn ε (q + ((8 : ℕ) : ZMod k)) 0 2 := by
      have := freeOn_shift hF2
      rwa [show k - 8 = 2 by omega] at this
    have f1 : FreeOn ε (q + ((8 : ℕ) : ZMod k)) 2 6 := by
      have := freeOn_wrap hF0 (t := 8) (by omega)
      rwa [show 0 + (k - 8) = 2 by omega, show 4 + (k - 8) = 6 by omega] at this
    have f2 : FreeOn ε (q + ((8 : ℕ) : ZMod k)) 6 10 := by
      have := freeOn_wrap hF1 (t := 8) (by omega)
      rwa [show 4 + (k - 8) = 6 by omega, show 8 + (k - 8) = 10 by omega] at this
    exact hshape (q + ((8 : ℕ) : ZMod k)) ⟨f0, f1, f2, (outAt_shift_wrap (by omega)).mpr o2,
      fun h => nw (by rw [show k - 1 = 9 by omega]; exact (outAt_shift_wrap (by omega)).mp h)⟩

/-- Over ten positions, a consistent alone class read from a wrap valley with two further valley
exits and no other, its windows two, four and four long in some order, given values of size at
most `B` of the residues of every `Shape244` reading, has a value of its cycles of size at most
three per-top bounds plus `B + 1` each, plus two. -/
theorem exists_threeValley10_244_res_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk10 : k = 10) (ε : ZMod k → Bool × Bool) (hc : Consistent ε) {q : ZMod k}
    (hw : WrapValley ε q) {b1 b2 : ℕ}
    (hb : (b1 = 2 ∧ b2 = 6) ∨ (b1 = 4 ∧ b2 = 6) ∨ (b1 = 4 ∧ b2 = 8))
    (hv1 : ValleyAt ε q b1) (hv2 : ValleyAt ε q b2)
    (hno : ∀ b : ℕ, 0 < b → b < k → b ≠ b1 → b ≠ b2 → ¬ ValleyAt ε q b) {B : ℕ}
    (hra : ∀ p : ZMod k, Shape244 ε p → outAt ε p 3 ∨ outAt ε p 4 → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (res244a G.deg p)).image tupleSet ∧
      t.size ≤ B)
    (hrb : ∀ p : ZMod k, Shape244 ε p → inAt ε p 7 ∨ inAt ε p 8 → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (res244b G.deg p)).image tupleSet ∧
      t.size ≤ B) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ 3 * (topBound9v k w (aloneSet G dom ε).card G.E.card + B + 1) + 2 :=
  exists_threeValley10_244_value_of_shapes G dom hk10 ε hc hw hb hv1 hv2 hno
    (fun p hs => exists_shape244_res_value G dom hdom hrel hk10 ε hc p hs (hra p hs) (hrb p hs))

end CutValue

end BaseMonoidLattice
