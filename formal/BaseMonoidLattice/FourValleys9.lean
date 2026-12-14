/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.Corners8

/-!
# Four valleys over nine positions

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`, here `N w^4`. Read an alone class over nine positions from `q` and cut it at
offsets `0`, `a`, `a + b` and `a + b + c`, each window free and at most three long and each half at
most five long: with its halves charged at the ends the flags choose, the cycles whose top among
the four cut values is the one at `q`, with the far-end ranks the flags keep, have a value of size
at most `topBound9` = `2 (16 (4 w)^2 |A| + 1 + 8 (16 w)^4 4 |E|) + (2 k + 2) 4 (4 w)^2 |A|`
(`pow_mix_le_gen`, `exists_top9_value`).

A class read from a valley `p` with windows two, two, two and three long (`Shape2223`) has its four
tops' diagonals to the opposite valleys charged at the top except where a half meets the middle
tuple of the three-long window fat at the wrong end: the top at `p + 4` when that tuple is fat at
its first value alone, keeping its value at `p + 6` below the one at `p`, and the top at `p + 2`
when it is fat at its second value alone, keeping the value at `p` below the one at `p + 6`. The
cycles left are the residues (`res2223a`, `res2223b`). Given values of them the class has a value
of its cycles (`exists_shape2223_res_value`), and so does every consistent class over nine
positions read from a wrap valley with three further valley exits, rebased at the valley that
starts its shape (`exists_fourValley9_res_value`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

variable {k : ℕ}

/-- `(4 w)^c (16 w)^d 4 |E|` with `c + d ≤ n` and `d ≥ 1` is at most `(16 w)^n 4 |E|`. -/
lemma pow_mix_le_gen {w N n c d : ℕ} (hcd : c + d ≤ n) (hd : 1 ≤ d) :
    (4 * w) ^ c * ((16 * w) ^ d * (4 * N)) ≤ (16 * w) ^ n * (4 * N) := by
  rcases Nat.eq_zero_or_pos w with hw0 | hwpos
  · subst hw0
    simp [zero_pow (by omega : d ≠ 0)]
  · have h4 : (4 * w) ^ c ≤ (16 * w) ^ c := Nat.pow_le_pow_left (by omega) c
    calc (4 * w) ^ c * ((16 * w) ^ d * (4 * N))
        ≤ (16 * w) ^ c * ((16 * w) ^ d * (4 * N)) := Nat.mul_le_mul_right _ h4
      _ = (16 * w) ^ (c + d) * (4 * N) := by rw [pow_add]; ring
      _ ≤ (16 * w) ^ n * (4 * N) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hcd)

/-- The size bound of one top over nine positions. -/
def topBound9 (k w A N : ℕ) : ℕ :=
  2 * (4 * ((4 * w) ^ 2 * A) + 1 + 8 * ((16 * w) ^ 4 * (4 * N))) +
    (2 * k + 2) * (4 * ((4 * w) ^ 2 * A))

/-- A class over nine positions read from a valley `p` with free windows two, two, two and three
long: valley exits at offsets `0`, `2`, `4` and `6`, the tuples just before them not fat at their
first value alone. -/
def Shape2223 (ε : ZMod k → Bool × Bool) (p : ZMod k) : Prop :=
  FreeOn ε p 0 2 ∧ FreeOn ε p 2 4 ∧ FreeOn ε p 4 6 ∧ FreeOn ε p 6 9 ∧ outAt ε p 0 ∧
    outAt ε p 2 ∧ outAt ε p 4 ∧ outAt ε p 6 ∧ ¬ outAt ε p 1 ∧ ¬ outAt ε p 3 ∧ ¬ outAt ε p 5 ∧
    ¬ outAt ε p 8

section Residues

variable {V : Type*} [LinearOrder V]

/-- The cycles of a `Shape2223` class with their top among the four valleys at `p + 4` whose value
at `p` ranks below the one at `p + 6`. -/
def res2223a (deg : V → ℕ) (p : ZMod k) (x : ZMod k → V) : Prop :=
  Below deg (x (p + ((6 : ℕ) : ZMod k))) (x (p + ((4 : ℕ) : ZMod k))) ∧
    Below deg (x p) (x (p + ((4 : ℕ) : ZMod k))) ∧
    Below deg (x (p + ((2 : ℕ) : ZMod k))) (x (p + ((4 : ℕ) : ZMod k))) ∧
    Below deg (x p) (x (p + ((6 : ℕ) : ZMod k)))

instance (deg : V → ℕ) (p : ZMod k) : DecidablePred (res2223a deg p) := fun x => by
  unfold res2223a
  infer_instance

/-- The cycles of a `Shape2223` class with their top among the four valleys at `p + 2` whose value
at `p + 6` ranks below the one at `p`. -/
def res2223b (deg : V → ℕ) (p : ZMod k) (x : ZMod k → V) : Prop :=
  Below deg (x (p + ((4 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
    Below deg (x (p + ((6 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
    Below deg (x p) (x (p + ((2 : ℕ) : ZMod k))) ∧
    Below deg (x (p + ((6 : ℕ) : ZMod k))) (x p)

instance (deg : V → ℕ) (p : ZMod k) : DecidablePred (res2223b deg p) := fun x => by
  unfold res2223b
  infer_instance

end Residues

variable {V : Type*} [LinearOrder V] [Fintype V] {w : ℕ} [NeZero k]

/-- An alone class read from `q` and cut at offsets `0`, `a`, `a + b` and `a + b + c`, each window
free and at most three long and each half at most five long, its halves charged at the ends the
flags choose: the cycles whose values at the three other cuts rank below their value at `q`, with
the far-end ranks the flags keep, have a value of size at most `topBound9`. -/
theorem exists_top9_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (ε : ZMod k → Bool × Bool) (q : ZMod k) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hm : a + b + c < k) (hMa : a ≤ 3) (hMb : b ≤ 3) (hMc : c ≤ 3) (hMd : k - (a + b + c) ≤ 3)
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
        Below G.deg (x (q + ((a + b : ℕ) : ZMod k))) (x q) ∧
        Below G.deg (x (q + ((a + b + c : ℕ) : ZMod k))) (x q) ∧
        (l2 = true → Below G.deg (x (q + (a : ZMod k))) (x (q + ((a + b : ℕ) : ZMod k)))) ∧
        (r2 = true → Below G.deg (x (q + ((a + b + c : ℕ) : ZMod k)))
          (x (q + ((a + b : ℕ) : ZMod k)))))).image tupleSet ∧
      t.size ≤ topBound9 k w (aloneSet G dom ε).card G.E.card := by
  classical
  obtain ⟨j0, -, hj0, hin0, hout0⟩ := exists_mark_split ha hf0
  obtain ⟨j1, hj1lo, hj1, hin1, hout1⟩ := exists_mark_split (by omega) hf1
  obtain ⟨j2, hj2lo, hj2, hin2, hout2⟩ := exists_mark_split (by omega) hf2
  obtain ⟨j3, hj3lo, hj3, hin3, hout3⟩ := exists_mark_split hm hf3
  obtain ⟨t, hv, hex, hsz⟩ := exists_diagAloneMixed_value G dom hdom hrel ε q ha hb hc hm
    (fun vu => Below G.deg vu.2 vu.1) (M := 2) (by omega) (by omega) (by omega) (by omega)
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
    · rintro ⟨h1, h3, hl, hr, h2⟩
      exact ⟨h1, h2, h3, hl, hr⟩
    · rintro ⟨h1, h2, h3, hl, hr⟩
      exact ⟨h1, h3, hl, hr, h2⟩
  · unfold topBound9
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

/-- A `Shape2223` class over nine positions, given values of size at most `B` of its residue at the
corner it meets, has a value of its cycles of size at most four per-top bounds plus `B + 1` each,
plus three: each top's value is the diagonal to the opposite valley, or at the corner the far-end
diagonal plus the residue. -/
theorem exists_shape2223_res_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk9 : k = 9) (ε : ZMod k → Bool × Bool) (hc : Consistent ε) (p : ZMod k)
    (hs : Shape2223 ε p) {B : ℕ}
    (hra : outAt ε p 7 → ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (res2223a G.deg p)).image tupleSet ∧
      t.size ≤ B)
    (hrb : inAt ε p 7 → ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (res2223b G.deg p)).image tupleSet ∧
      t.size ≤ B) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ 4 * (topBound9 k w (aloneSet G dom ε).card G.E.card + B + 1) + 3 := by
  classical
  obtain ⟨hf0, hf1, hf2, hf3, o0, o2, o4, o6, n1, n3, n5, n8⟩ := hs
  have hA : ∀ e ∈ aloneSet G dom ε, dom e.2 = dom e.1 + 1 :=
    fun e he => hdom e (aloneSet_subset ε he)
  have hdist : ∀ x ∈ cycles dom (aloneSet G dom ε), ∀ i j : ZMod k, i ≠ j → x i ≠ x j := by
    intro x hx i j hij h
    have hd := dom_of_mem_cycles hA hx
    exact hij ((hd i).symm.trans (by rw [h, hd j]))
  have hnin : ∀ a : ℕ, outAt ε p a → ¬ inAt ε p a := fun a ho hi =>
    not_in_out_of_consistent hc p a ⟨hi, ho⟩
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
  have hwi : ∀ a : ℕ, ¬ inAt ε p a → ¬ inAt ε p (a + k) := fun a h h' =>
    h ((inAt_add_k ε p a).mp h')
  have hf3k : FreeOn ε p 6 k := fun a b h1 h2 h3 => hf3 a b h1 h2 (by omega)
  set T := topBound9 k w (aloneSet G dom ε).card G.E.card with hT
  have hfalse : ∀ P : Prop, (false = true → P) := fun P h => absurd h (by decide)
  -- the top at `p`
  obtain ⟨t0, hv0, he0, hs0⟩ := exists_top9_value G dom hdom hrel ε p (a := 2) (b := 2) (c := 2)
    (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num)
    (by omega) (by norm_num) (by omega) hf0 hf1 hf2 hf3k false false
    (by
      change ∀ j : ℕ, 1 ≤ j → j < 2 → ¬ outAt ε p (2 + j)
      intro j hj1 hj
      obtain rfl : j = 1 := by omega
      exact n3)
    (by
      change ∀ j : ℕ, j + 1 < 2 → ¬ inAt ε p (2 + 2 + j)
      intro j hj
      obtain rfl : j = 0 := by omega
      exact hnin 4 o4)
  have he0' : t0.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
      Below G.deg (x (p + ((2 : ℕ) : ZMod k))) (x p) ∧
      Below G.deg (x (p + ((4 : ℕ) : ZMod k))) (x p) ∧
      Below G.deg (x (p + ((6 : ℕ) : ZMod k))) (x p))).image tupleSet := by
    rw [he0]
    congr 1
    apply Finset.filter_congr
    intro x _
    constructor
    · rintro ⟨h1, h2, h3, -, -⟩
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, h3, hfalse _, hfalse _⟩
  -- the top at `p + 2`
  have f20 : FreeOn ε (p + ((2 : ℕ) : ZMod k)) 0 2 := freeOn_shift hf1
  have f21 : FreeOn ε (p + ((2 : ℕ) : ZMod k)) 2 (2 + 2) := freeOn_shift_by hf2 (by norm_num)
  have f22 : FreeOn ε (p + ((2 : ℕ) : ZMod k)) (2 + 2) (2 + 2 + 3) :=
    freeOn_shift_by hf3 (by norm_num)
  have f23 : FreeOn ε (p + ((2 : ℕ) : ZMod k)) (2 + 2 + 3) k := by
    have := freeOn_wrap hf0 (t := 2) (by omega)
    rwa [show 0 + (k - 2) = 2 + 2 + 3 by omega, show 2 + (k - 2) = k by omega] at this
  have hL2 : cond false (∀ j : ℕ, j + 1 < 2 → ¬ inAt ε (p + ((2 : ℕ) : ZMod k)) j)
      (∀ j : ℕ, 1 ≤ j → j < 2 → ¬ outAt ε (p + ((2 : ℕ) : ZMod k)) (2 + j)) := by
    change ∀ j : ℕ, 1 ≤ j → j < 2 → ¬ outAt ε (p + ((2 : ℕ) : ZMod k)) (2 + j)
    intro j hj1 hj
    obtain rfl : j = 1 := by omega
    exact hso 2 3 n5
  obtain ⟨t1, hv1, he1, hs1⟩ : ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        Below G.deg (x (p + ((4 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
        Below G.deg (x (p + ((6 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
        Below G.deg (x p) (x (p + ((2 : ℕ) : ZMod k))))).image tupleSet ∧
      t.size ≤ T + B + 1 := by
    by_cases h7 : inAt ε p 7
    · obtain ⟨tc, hvc, hec, hsc⟩ := exists_top9_value G dom hdom hrel ε
        (p + ((2 : ℕ) : ZMod k)) (a := 2) (b := 2) (c := 3) (by norm_num) (by norm_num)
        (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by omega)
        (by norm_num) (by omega) f20 f21 f22 f23 false true hL2
        (by
          change ∀ j : ℕ, 1 ≤ j → j < k - (2 + 2 + 3) →
            ¬ outAt ε (p + ((2 : ℕ) : ZMod k)) (2 + 2 + 3 + j)
          intro j hj1 hj
          obtain rfl : j = 1 := by omega
          exact hso 2 (2 + 2 + 3 + 1)
            (by rw [show 2 + (2 + 2 + 3 + 1) = 1 + k by omega]; exact hwo 1 n1))
      rw [natCast_add_pos (s := 2) (t := 2) (u := 4) (by omega),
        natCast_add_pos (s := 2) (t := 2 + 2) (u := 6) (by omega),
        natCast_add_pos (s := 2) (t := 2 + 2 + 3) (u := 0) (by omega), Nat.cast_zero,
        add_zero] at hec
      obtain ⟨tr, hvr, her, hsr⟩ := hrb h7
      have h06 : p ≠ p + ((6 : ℕ) : ZMod k) := by
        have := natCast_ne_of_lt (k := k) (a := 0) (b := 6) (by omega) (by omega) (by omega) p
        simpa using this
      obtain ⟨u, hvu, heu, hsu⟩ := exists_filter_split hA
        (fun x => Below G.deg (x (p + ((4 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
          Below G.deg (x (p + ((6 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
          Below G.deg (x p) (x (p + ((2 : ℕ) : ZMod k))))
        (fun x => Below G.deg (x (p + ((4 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
          Below G.deg (x (p + ((6 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
          Below G.deg (x p) (x (p + ((2 : ℕ) : ZMod k))) ∧
          (false = true → Below G.deg (x (p + ((4 : ℕ) : ZMod k)))
            (x (p + ((6 : ℕ) : ZMod k)))) ∧
          (true = true → Below G.deg (x p) (x (p + ((6 : ℕ) : ZMod k)))))
        (res2223b G.deg p)
        (fun x h => ⟨h.1, h.2.1, h.2.2.1⟩)
        (fun x h => by
          obtain ⟨h1, h2, h3, -⟩ := h
          exact ⟨h1, h2, h3⟩)
        (fun x hx h => by
          rcases below_total G.deg (hdist x hx _ _ h06) with h' | h'
          · exact Or.inl ⟨h.1, h.2.1, h.2.2, hfalse _, fun _ => h'⟩
          · right
            unfold res2223b
            exact ⟨h.1, h.2.1, h.2.2, h'⟩)
        (fun x _ hR hS => by
          obtain ⟨-, -, -, h'⟩ := hS
          exact below_asymm (hR.2.2.2.2 rfl) h')
        hvc hvr hec her
      exact ⟨u, hvu, heu, by omega⟩
    · obtain ⟨tc, hvc, hec, hsc⟩ := exists_top9_value G dom hdom hrel ε
        (p + ((2 : ℕ) : ZMod k)) (a := 2) (b := 2) (c := 3) (by norm_num) (by norm_num)
        (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by omega)
        (by norm_num) (by omega) f20 f21 f22 f23 false false hL2
        (by
          change ∀ j : ℕ, j + 1 < 3 → ¬ inAt ε (p + ((2 : ℕ) : ZMod k)) (2 + 2 + j)
          intro j hj
          rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
          · exact hsi 2 (2 + 2 + 0) (hnin 6 o6)
          · exact hsi 2 (2 + 2 + 1) h7)
      rw [natCast_add_pos (s := 2) (t := 2) (u := 4) (by omega),
        natCast_add_pos (s := 2) (t := 2 + 2) (u := 6) (by omega),
        natCast_add_pos (s := 2) (t := 2 + 2 + 3) (u := 0) (by omega), Nat.cast_zero,
        add_zero] at hec
      refine ⟨tc, hvc, ?_, by omega⟩
      rw [hec]
      congr 1
      apply Finset.filter_congr
      intro x _
      constructor
      · rintro ⟨h1, h2, h3, -, -⟩
        exact ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h2, h3, hfalse _, hfalse _⟩
  -- the top at `p + 4`
  have f40 : FreeOn ε (p + ((4 : ℕ) : ZMod k)) 0 2 := freeOn_shift hf2
  have f41 : FreeOn ε (p + ((4 : ℕ) : ZMod k)) 2 (2 + 3) := freeOn_shift_by hf3 (by norm_num)
  have f42 : FreeOn ε (p + ((4 : ℕ) : ZMod k)) (2 + 3) (2 + 3 + 2) := by
    have := freeOn_wrap hf0 (t := 4) (by omega)
    rwa [show 0 + (k - 4) = 2 + 3 by omega, show 2 + (k - 4) = 2 + 3 + 2 by omega] at this
  have f43 : FreeOn ε (p + ((4 : ℕ) : ZMod k)) (2 + 3 + 2) k := by
    have := freeOn_wrap hf1 (t := 4) (by omega)
    rwa [show 2 + (k - 4) = 2 + 3 + 2 by omega, show 4 + (k - 4) = k by omega] at this
  have hR4 : cond false (∀ j : ℕ, 1 ≤ j → j < k - (2 + 3 + 2) →
      ¬ outAt ε (p + ((4 : ℕ) : ZMod k)) (2 + 3 + 2 + j))
      (∀ j : ℕ, j + 1 < 2 → ¬ inAt ε (p + ((4 : ℕ) : ZMod k)) (2 + 3 + j)) := by
    change ∀ j : ℕ, j + 1 < 2 → ¬ inAt ε (p + ((4 : ℕ) : ZMod k)) (2 + 3 + j)
    intro j hj
    obtain rfl : j = 0 := by omega
    exact hsi 4 (2 + 3 + 0) (by rw [show 4 + (2 + 3 + 0) = 0 + k by omega]; exact hwi 0 (hnin 0 o0))
  obtain ⟨t2, hv2, he2, hs2⟩ : ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        Below G.deg (x (p + ((6 : ℕ) : ZMod k))) (x (p + ((4 : ℕ) : ZMod k))) ∧
        Below G.deg (x p) (x (p + ((4 : ℕ) : ZMod k))) ∧
        Below G.deg (x (p + ((2 : ℕ) : ZMod k))) (x (p + ((4 : ℕ) : ZMod k))))).image tupleSet ∧
      t.size ≤ T + B + 1 := by
    by_cases h7 : outAt ε p 7
    · obtain ⟨tc, hvc, hec, hsc⟩ := exists_top9_value G dom hdom hrel ε
        (p + ((4 : ℕ) : ZMod k)) (a := 2) (b := 3) (c := 2) (by norm_num) (by norm_num)
        (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by omega)
        (by norm_num) (by omega) f40 f41 f42 f43 true false
        (by
          change ∀ j : ℕ, j + 1 < 2 → ¬ inAt ε (p + ((4 : ℕ) : ZMod k)) j
          intro j hj
          obtain rfl : j = 0 := by omega
          exact hsi 4 0 (hnin 4 o4))
        hR4
      rw [natCast_add_pos (s := 4) (t := 2) (u := 6) (by omega),
        natCast_add_pos (s := 4) (t := 2 + 3) (u := 0) (by omega),
        natCast_add_pos (s := 4) (t := 2 + 3 + 2) (u := 2) (by omega), Nat.cast_zero,
        add_zero] at hec
      obtain ⟨tr, hvr, her, hsr⟩ := hra h7
      have h06 : p ≠ p + ((6 : ℕ) : ZMod k) := by
        have := natCast_ne_of_lt (k := k) (a := 0) (b := 6) (by omega) (by omega) (by omega) p
        simpa using this
      obtain ⟨u, hvu, heu, hsu⟩ := exists_filter_split hA
        (fun x => Below G.deg (x (p + ((6 : ℕ) : ZMod k))) (x (p + ((4 : ℕ) : ZMod k))) ∧
          Below G.deg (x p) (x (p + ((4 : ℕ) : ZMod k))) ∧
          Below G.deg (x (p + ((2 : ℕ) : ZMod k))) (x (p + ((4 : ℕ) : ZMod k))))
        (fun x => Below G.deg (x (p + ((6 : ℕ) : ZMod k))) (x (p + ((4 : ℕ) : ZMod k))) ∧
          Below G.deg (x p) (x (p + ((4 : ℕ) : ZMod k))) ∧
          Below G.deg (x (p + ((2 : ℕ) : ZMod k))) (x (p + ((4 : ℕ) : ZMod k))) ∧
          (true = true → Below G.deg (x (p + ((6 : ℕ) : ZMod k))) (x p)) ∧
          (false = true → Below G.deg (x (p + ((2 : ℕ) : ZMod k))) (x p)))
        (res2223a G.deg p)
        (fun x h => ⟨h.1, h.2.1, h.2.2.1⟩)
        (fun x h => by
          obtain ⟨h1, h2, h3, -⟩ := h
          exact ⟨h1, h2, h3⟩)
        (fun x hx h => by
          rcases below_total G.deg (hdist x hx _ _ h06) with h' | h'
          · right
            unfold res2223a
            exact ⟨h.1, h.2.1, h.2.2, h'⟩
          · exact Or.inl ⟨h.1, h.2.1, h.2.2, fun _ => h', hfalse _⟩)
        (fun x _ hR hS => by
          obtain ⟨-, -, -, h'⟩ := hS
          exact below_asymm (hR.2.2.2.1 rfl) h')
        hvc hvr hec her
      exact ⟨u, hvu, heu, by omega⟩
    · obtain ⟨tc, hvc, hec, hsc⟩ := exists_top9_value G dom hdom hrel ε
        (p + ((4 : ℕ) : ZMod k)) (a := 2) (b := 3) (c := 2) (by norm_num) (by norm_num)
        (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by omega)
        (by norm_num) (by omega) f40 f41 f42 f43 false false
        (by
          change ∀ j : ℕ, 1 ≤ j → j < 3 → ¬ outAt ε (p + ((4 : ℕ) : ZMod k)) (2 + j)
          intro j hj1 hj
          rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
          · exact hso 4 (2 + 1) h7
          · exact hso 4 (2 + 2) n8)
        hR4
      rw [natCast_add_pos (s := 4) (t := 2) (u := 6) (by omega),
        natCast_add_pos (s := 4) (t := 2 + 3) (u := 0) (by omega),
        natCast_add_pos (s := 4) (t := 2 + 3 + 2) (u := 2) (by omega), Nat.cast_zero,
        add_zero] at hec
      refine ⟨tc, hvc, ?_, by omega⟩
      rw [hec]
      congr 1
      apply Finset.filter_congr
      intro x _
      constructor
      · rintro ⟨h1, h2, h3, -, -⟩
        exact ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h2, h3, hfalse _, hfalse _⟩
  -- the top at `p + 6`
  have f60 : FreeOn ε (p + ((6 : ℕ) : ZMod k)) 0 3 := by
    have := freeOn_shift hf3k
    rwa [show k - 6 = 3 by omega] at this
  have f61 : FreeOn ε (p + ((6 : ℕ) : ZMod k)) 3 (3 + 2) := by
    have := freeOn_wrap hf0 (t := 6) (by omega)
    rwa [show 0 + (k - 6) = 3 by omega, show 2 + (k - 6) = 3 + 2 by omega] at this
  have f62 : FreeOn ε (p + ((6 : ℕ) : ZMod k)) (3 + 2) (3 + 2 + 2) := by
    have := freeOn_wrap hf1 (t := 6) (by omega)
    rwa [show 2 + (k - 6) = 3 + 2 by omega, show 4 + (k - 6) = 3 + 2 + 2 by omega] at this
  have f63 : FreeOn ε (p + ((6 : ℕ) : ZMod k)) (3 + 2 + 2) k := by
    have := freeOn_wrap hf2 (t := 6) (by omega)
    rwa [show 4 + (k - 6) = 3 + 2 + 2 by omega, show 6 + (k - 6) = k by omega] at this
  obtain ⟨t3, hv3, he3, hs3⟩ := exists_top9_value G dom hdom hrel ε (p + ((6 : ℕ) : ZMod k))
    (a := 3) (b := 2) (c := 2) (by norm_num) (by norm_num) (by norm_num) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num) (by omega)
    f60 f61 f62 f63 false false
    (by
      change ∀ j : ℕ, 1 ≤ j → j < 2 → ¬ outAt ε (p + ((6 : ℕ) : ZMod k)) (3 + j)
      intro j hj1 hj
      obtain rfl : j = 1 := by omega
      exact hso 6 (3 + 1) (by rw [show 6 + (3 + 1) = 1 + k by omega]; exact hwo 1 n1))
    (by
      change ∀ j : ℕ, j + 1 < 2 → ¬ inAt ε (p + ((6 : ℕ) : ZMod k)) (3 + 2 + j)
      intro j hj
      obtain rfl : j = 0 := by omega
      exact hsi 6 (3 + 2 + 0)
        (by rw [show 6 + (3 + 2 + 0) = 2 + k by omega]; exact hwi 2 (hnin 2 o2)))
  rw [natCast_add_pos (s := 6) (t := 3) (u := 0) (by omega),
    natCast_add_pos (s := 6) (t := 3 + 2) (u := 2) (by omega),
    natCast_add_pos (s := 6) (t := 3 + 2 + 2) (u := 4) (by omega), Nat.cast_zero,
    add_zero] at he3
  have he3' : t3.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
      Below G.deg (x p) (x (p + ((6 : ℕ) : ZMod k))) ∧
      Below G.deg (x (p + ((2 : ℕ) : ZMod k))) (x (p + ((6 : ℕ) : ZMod k))) ∧
      Below G.deg (x (p + ((4 : ℕ) : ZMod k))) (x (p + ((6 : ℕ) : ZMod k))))).image tupleSet := by
    rw [he3]
    congr 1
    apply Finset.filter_congr
    intro x _
    constructor
    · rintro ⟨h1, h2, h3, -, -⟩
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, h3, hfalse _, hfalse _⟩
  -- the four tops sum
  have hne0 : ∀ b : ℕ, 0 < b → b < k → p ≠ p + (b : ZMod k) := by
    intro b hb0 hbk
    have := natCast_ne_of_lt (k := k) (a := 0) (b := b) (by omega) hbk (by omega) p
    rwa [Nat.cast_zero, add_zero] at this
  have hne : ∀ a b : ℕ, a < k → b < k → a ≠ b → p + (a : ZMod k) ≠ p + (b : ZMod k) :=
    fun a b ha hb hab => natCast_ne_of_lt ha hb hab p
  obtain ⟨t, hv, hex, hsz⟩ := exists_sum_tops4 hA G.deg
    (hne0 2 (by norm_num) (by omega)) (hne0 4 (by norm_num) (by omega))
    (hne0 6 (by norm_num) (by omega)) (hne 2 4 (by omega) (by omega) (by omega))
    (hne 2 6 (by omega) (by omega) (by omega)) (hne 4 6 (by omega) (by omega) (by omega))
    hv0 hv1 hv2 hv3 he0' he1 he2 he3'
  exact ⟨t, hv, hex, by omega⟩

/-- Over nine positions, a consistent alone class read from a wrap valley with three further valley
exits and no other, given values of size at most `X` of its cycles whenever it is a `Shape2223`
class read from some valley, has a value of its cycles of size at most `X`: its windows are two,
two, two and three long, and rebased at the valley after the three-long window it is a `Shape2223`
class. -/
theorem exists_fourValley9_value_of_shapes (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hk9 : k = 9) (ε : ZMod k → Bool × Bool) (hc : Consistent ε) {q : ZMod k}
    (hw : WrapValley ε q) {b1 b2 b3 : ℕ} (hb1 : 0 < b1) (hb12 : b1 < b2) (hb23 : b2 < b3)
    (hb3 : b3 < k) (hv1 : ValleyAt ε q b1) (hv2 : ValleyAt ε q b2) (hv3 : ValleyAt ε q b3)
    (hno : ∀ b : ℕ, 0 < b → b < k → b ≠ b1 → b ≠ b2 → b ≠ b3 → ¬ ValleyAt ε q b) {X : ℕ}
    (hshape : ∀ p : ZMod k, Shape2223 ε p → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧ t.size ≤ X) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧ t.size ≤ X := by
  classical
  obtain ⟨hb1lo, -⟩ := valley_bounds hc hw hb1 (by omega) hv1
  obtain ⟨-, hb3hi⟩ := valley_bounds hc hw (by omega) hb3 hv3
  have hs12 : b1 + 2 ≤ b2 := (valley_sep hc hv1 hv2 (by omega)).resolve_right (by omega)
  have hs23 : b2 + 2 ≤ b3 := (valley_sep hc hv2 hv3 (by omega)).resolve_right (by omega)
  have hF0 : FreeOn ε q 0 b1 := freeOn_of_no_valley (fun b h0 hb hv =>
    hno b h0 (by omega) (by omega) (by omega) (by omega) hv)
  have hF1 : FreeOn ε q b1 b2 := freeOn_of_no_valley (fun b h0 hb hv =>
    hno b (by omega) (by omega) (by omega) (by omega) (by omega) hv)
  have hF2 : FreeOn ε q b2 b3 := freeOn_of_no_valley (fun b h0 hb hv =>
    hno b (by omega) (by omega) (by omega) (by omega) (by omega) hv)
  have hF3 : FreeOn ε q b3 k := freeOn_of_no_valley (fun b h0 hb hv =>
    hno b (by omega) hb (by omega) (by omega) (by omega) hv)
  have nb1 := not_outAt_before_valley hc hv1
  have nb2 := not_outAt_before_valley hc hv2
  have nb3 := not_outAt_before_valley hc hv3
  have nw := not_outAt_before_wrap hc hw
  have o0 : outAt ε q 0 := hw.1
  have o1 : outAt ε q b1 := hv1.1
  have o2 : outAt ε q b2 := hv2.1
  have o3 : outAt ε q b3 := hv3.1
  have hcases : (b1 = 2 ∧ b2 = 4 ∧ b3 = 6) ∨ (b1 = 2 ∧ b2 = 4 ∧ b3 = 7) ∨
      (b1 = 2 ∧ b2 = 5 ∧ b3 = 7) ∨ (b1 = 3 ∧ b2 = 5 ∧ b3 = 7) := by omega
  rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · -- windows two, two, two and three from `q`
    exact hshape q ⟨hF0, hF1, hF2, by rw [show (9 : ℕ) = k by omega]; exact hF3, o0, o1, o2, o3,
      nb1, nb2, nb3, by rw [show (8 : ℕ) = k - 1 by omega]; exact nw⟩
  · -- the three-long window third: the shape starts at `q + 7`
    have f0 : FreeOn ε (q + ((7 : ℕ) : ZMod k)) 0 2 := by
      have := freeOn_shift hF3
      rwa [show k - 7 = 2 by omega] at this
    have f1 : FreeOn ε (q + ((7 : ℕ) : ZMod k)) 2 4 := by
      have := freeOn_wrap hF0 (t := 7) (by omega)
      rwa [show 0 + (k - 7) = 2 by omega, show 2 + (k - 7) = 4 by omega] at this
    have f2 : FreeOn ε (q + ((7 : ℕ) : ZMod k)) 4 6 := by
      have := freeOn_wrap hF1 (t := 7) (by omega)
      rwa [show 2 + (k - 7) = 4 by omega, show 4 + (k - 7) = 6 by omega] at this
    have f3 : FreeOn ε (q + ((7 : ℕ) : ZMod k)) 6 9 := by
      have := freeOn_wrap hF2 (t := 7) (by omega)
      rwa [show 4 + (k - 7) = 6 by omega, show 7 + (k - 7) = 9 by omega] at this
    exact hshape (q + ((7 : ℕ) : ZMod k)) ⟨f0, f1, f2, f3,
      (outAt_shift_wrap (by omega)).mpr o3, (outAt_shift_wrap (by omega)).mpr o0,
      (outAt_shift_wrap (by omega)).mpr o1, (outAt_shift_wrap (by omega)).mpr o2,
      fun h => nw (by rw [show k - 1 = 8 by omega]; exact (outAt_shift_wrap (by omega)).mp h),
      fun h => nb1 ((outAt_shift_wrap (by omega)).mp h),
      fun h => nb2 ((outAt_shift_wrap (by omega)).mp h),
      fun h => nb3 ((outAt_shift_wrap (by omega)).mp h)⟩
  · -- the three-long window second: the shape starts at `q + 5`
    have f0 : FreeOn ε (q + ((5 : ℕ) : ZMod k)) 0 2 := freeOn_shift hF2
    have f1 : FreeOn ε (q + ((5 : ℕ) : ZMod k)) 2 4 := by
      have := freeOn_shift_by hF3 (t := 5) (by norm_num)
      rwa [show 7 - 5 = 2 by omega, show k - 5 = 4 by omega] at this
    have f2 : FreeOn ε (q + ((5 : ℕ) : ZMod k)) 4 6 := by
      have := freeOn_wrap hF0 (t := 5) (by omega)
      rwa [show 0 + (k - 5) = 4 by omega, show 2 + (k - 5) = 6 by omega] at this
    have f3 : FreeOn ε (q + ((5 : ℕ) : ZMod k)) 6 9 := by
      have := freeOn_wrap hF1 (t := 5) (by omega)
      rwa [show 2 + (k - 5) = 6 by omega, show 5 + (k - 5) = 9 by omega] at this
    exact hshape (q + ((5 : ℕ) : ZMod k)) ⟨f0, f1, f2, f3,
      (outAt_shift_wrap (by omega)).mpr o2, (outAt_shift_wrap (by omega)).mpr o3,
      (outAt_shift_wrap (by omega)).mpr o0, (outAt_shift_wrap (by omega)).mpr o1,
      fun h => nb3 ((outAt_shift_wrap (by omega)).mp h),
      fun h => nw (by rw [show k - 1 = 8 by omega]; exact (outAt_shift_wrap (by omega)).mp h),
      fun h => nb1 ((outAt_shift_wrap (by omega)).mp h),
      fun h => nb2 ((outAt_shift_wrap (by omega)).mp h)⟩
  · -- the three-long window first: the shape starts at `q + 3`
    have f0 : FreeOn ε (q + ((3 : ℕ) : ZMod k)) 0 2 := freeOn_shift hF1
    have f1 : FreeOn ε (q + ((3 : ℕ) : ZMod k)) 2 4 := by
      have := freeOn_shift_by hF2 (t := 3) (by norm_num)
      rwa [show 5 - 3 = 2 by omega, show 7 - 3 = 4 by omega] at this
    have f2 : FreeOn ε (q + ((3 : ℕ) : ZMod k)) 4 6 := by
      have := freeOn_shift_by hF3 (t := 3) (by norm_num)
      rwa [show 7 - 3 = 4 by omega, show k - 3 = 6 by omega] at this
    have f3 : FreeOn ε (q + ((3 : ℕ) : ZMod k)) 6 9 := by
      have := freeOn_wrap hF0 (t := 3) (by omega)
      rwa [show 0 + (k - 3) = 6 by omega, show 3 + (k - 3) = 9 by omega] at this
    exact hshape (q + ((3 : ℕ) : ZMod k)) ⟨f0, f1, f2, f3,
      (outAt_shift_wrap (by omega)).mpr o1, (outAt_shift_wrap (by omega)).mpr o2,
      (outAt_shift_wrap (by omega)).mpr o3, (outAt_shift_wrap (by omega)).mpr o0,
      fun h => nb2 ((outAt_shift_wrap (by omega)).mp h),
      fun h => nb3 ((outAt_shift_wrap (by omega)).mp h),
      fun h => nw (by rw [show k - 1 = 8 by omega]; exact (outAt_shift_wrap (by omega)).mp h),
      fun h => nb1 ((outAt_shift_wrap (by omega)).mp h)⟩

/-- Over nine positions, a consistent alone class read from a wrap valley with three further valley
exits and no other, given values of size at most `B` of the residues at its corner, has a value of
its cycles of size at most four per-top bounds plus `B + 1` each, plus three: its windows are two,
two, two and three long, and rebased at the valley after the three-long window it is a `Shape2223`
class. -/
theorem exists_fourValley9_res_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk9 : k = 9) (ε : ZMod k → Bool × Bool) (hc : Consistent ε) {q : ZMod k}
    (hw : WrapValley ε q) {b1 b2 b3 : ℕ} (hb1 : 0 < b1) (hb12 : b1 < b2) (hb23 : b2 < b3)
    (hb3 : b3 < k) (hv1 : ValleyAt ε q b1) (hv2 : ValleyAt ε q b2) (hv3 : ValleyAt ε q b3)
    (hno : ∀ b : ℕ, 0 < b → b < k → b ≠ b1 → b ≠ b2 → b ≠ b3 → ¬ ValleyAt ε q b) {B : ℕ}
    (hra : ∀ p : ZMod k, Shape2223 ε p → outAt ε p 7 → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (res2223a G.deg p)).image tupleSet ∧
      t.size ≤ B)
    (hrb : ∀ p : ZMod k, Shape2223 ε p → inAt ε p 7 → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (res2223b G.deg p)).image tupleSet ∧
      t.size ≤ B) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ 4 * (topBound9 k w (aloneSet G dom ε).card G.E.card + B + 1) + 3 :=
  exists_fourValley9_value_of_shapes G dom hk9 ε hc hw hb1 hb12 hb23 hb3 hv1 hv2 hv3 hno
    (fun p hs => exists_shape2223_res_value G dom hdom hrel hk9 ε hc p hs (hra p hs) (hrb p hs))

end CutValue

end BaseMonoidLattice
