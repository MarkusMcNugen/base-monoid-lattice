/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.ThreeValleys10d

/-!
# Runs of three valleys over ten positions

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`, here `N w^4`. A class read from a valley `p` with valley exits at `p + 2` and
`p + 4` and free windows `[4, 7)` and `[7, 10)` (`Shape2233`) holds a run of three valleys two
apart. Cut at `p`, `p + 2`, `p + 4` and `p + 7`, its windows are two, two, three and three long.
The tops at the run's ends, `p` and `p + 4`, have no balanced diagonal: the half from either to
the offset five on holds two valley exits. The top at `p + 7` is charged at the top on both halves,
and the top at `p + 2` leaves only far-end residues: through its left half when a tuple at offset
`5` or `6` is fat at its first value alone, those whose value at `p + 7` ranks below the one at
`p + 4`, and through its right half when a tuple at offset `7` or `8` is fat at its second value
alone, those whose value at `p + 7` ranks below the one at `p` (`lo2233b`). Given values of the
cycles with their top at the run's ends (`run2233a`, `run2233c`) and of that leftover the class has
a value of its cycles (`exists_shape2233_value`). Every consistent class over ten positions read
from a wrap valley whose windows are two, two and six long, or two, two, three and three long, in
that cyclic order is such a class rebased at the run's first valley
(`exists_threeValley10_226_value`, `exists_fourValley10_2233_value`). Given instead a value of
every `Shape2233` reading's cycles, so does every such class
(`exists_threeValley10_226_value_of_shapes`, `exists_fourValley10_2233_value_of_shapes`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

variable {k : ℕ}

/-- A class over ten positions read from a valley `p` with free windows `[0, 2)`, `[2, 4)`,
`[4, 7)` and `[7, 10)`: its exit at `p + 2` and the tuple at offset `1` not fat at its first value
alone. -/
def Shape2233 (ε : ZMod k → Bool × Bool) (p : ZMod k) : Prop :=
  FreeOn ε p 0 2 ∧ FreeOn ε p 2 4 ∧ FreeOn ε p 4 7 ∧ FreeOn ε p 7 10 ∧ outAt ε p 2 ∧
    ¬ outAt ε p 1

section Leftovers

variable {V : Type*} [LinearOrder V]

/-- The cycles of a `Shape2233` class with their top among its four cuts at `p`. -/
def run2233a (deg : V → ℕ) (p : ZMod k) (x : ZMod k → V) : Prop :=
  Below deg (x (p + ((2 : ℕ) : ZMod k))) (x p) ∧ Below deg (x (p + ((4 : ℕ) : ZMod k))) (x p) ∧
    Below deg (x (p + ((7 : ℕ) : ZMod k))) (x p)

instance (deg : V → ℕ) (p : ZMod k) : DecidablePred (run2233a deg p) := fun x => by
  unfold run2233a
  infer_instance

/-- The cycles of a `Shape2233` class with their top among its four cuts at `p + 2` that its plan
leaves: through its left half when a tuple at offset `5` or `6` is fat at its first value alone,
those whose value at `p + 7` ranks below the one at `p + 4`; through its right half when a tuple at
offset `7` or `8` is fat at its second value alone, those whose value at `p + 7` ranks below the one
at `p`. -/
def lo2233b (ε : ZMod k → Bool × Bool) (deg : V → ℕ) (p : ZMod k) (x : ZMod k → V) : Prop :=
  Below deg (x (p + ((4 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
    Below deg (x (p + ((7 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
    Below deg (x p) (x (p + ((2 : ℕ) : ZMod k))) ∧
    (((outAt ε p 5 ∨ outAt ε p 6) ∧
        Below deg (x (p + ((7 : ℕ) : ZMod k))) (x (p + ((4 : ℕ) : ZMod k)))) ∨
      ((inAt ε p 7 ∨ inAt ε p 8) ∧ Below deg (x (p + ((7 : ℕ) : ZMod k))) (x p)))

instance (ε : ZMod k → Bool × Bool) (deg : V → ℕ) (p : ZMod k) :
    DecidablePred (lo2233b ε deg p) := fun x => by
  unfold lo2233b
  infer_instance

/-- The cycles of a `Shape2233` class with their top among its four cuts at `p + 4`. -/
def run2233c (deg : V → ℕ) (p : ZMod k) (x : ZMod k → V) : Prop :=
  Below deg (x (p + ((7 : ℕ) : ZMod k))) (x (p + ((4 : ℕ) : ZMod k))) ∧
    Below deg (x p) (x (p + ((4 : ℕ) : ZMod k))) ∧
    Below deg (x (p + ((2 : ℕ) : ZMod k))) (x (p + ((4 : ℕ) : ZMod k)))

instance (deg : V → ℕ) (p : ZMod k) : DecidablePred (run2233c deg p) := fun x => by
  unfold run2233c
  infer_instance

end Leftovers

variable {V : Type*} [LinearOrder V] [Fintype V] {w : ℕ} [NeZero k]

/-- A `Shape2233` class over ten positions, given values of size at most `B` of its cycles with
their top at the run's ends and of the top at `p + 2`'s leftover, has a value of its cycles of size
at most four per-top bounds plus `B + 1` each, plus three. -/
theorem exists_shape2233_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk10 : k = 10) (ε : ZMod k → Bool × Bool) (hc : Consistent ε) (p : ZMod k)
    (hs : Shape2233 ε p) {B : ℕ}
    (hra : ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (run2233a G.deg p)).image tupleSet ∧
      t.size ≤ B)
    (hrb : outAt ε p 5 ∨ outAt ε p 6 ∨ inAt ε p 7 ∨ inAt ε p 8 → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (lo2233b ε G.deg p)).image tupleSet ∧
      t.size ≤ B)
    (hrc : ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (run2233c G.deg p)).image tupleSet ∧
      t.size ≤ B) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ 4 * (topBound9 k w (aloneSet G dom ε).card G.E.card + B + 1) + 3 := by
  classical
  obtain ⟨hf0, hf1, hf2, hf3, o2, n1⟩ := hs
  have hA : ∀ e ∈ aloneSet G dom ε, dom e.2 = dom e.1 + 1 :=
    fun e he => hdom e (aloneSet_subset ε he)
  have hdist : ∀ x ∈ cycles dom (aloneSet G dom ε), ∀ i j : ZMod k, i ≠ j → x i ≠ x j := by
    intro x hx i j hij h
    have hd := dom_of_mem_cycles hA hx
    exact hij ((hd i).symm.trans (by rw [h, hd j]))
  have hnb : ∀ x ∈ cycles dom (aloneSet G dom ε), ∀ i j : ZMod k, i ≠ j →
      (¬ Below G.deg (x i) (x j) → Below G.deg (x j) (x i)) := by
    intro x hx i j hij h
    rcases below_total G.deg (hdist x hx i j hij) with h' | h'
    · exact absurd h' h
    · exact h'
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
  have hf3k : FreeOn ε p 7 k := fun a b h1 h2 h3 => hf3 a b h1 h2 (by omega)
  have hfalse : ∀ P : Prop, (false = true → P) := fun P h => absurd h (by decide)
  set T := topBound9 k w (aloneSet G dom ε).card G.E.card with hT
  have hne : ∀ a b : ℕ, a < k → b < k → a ≠ b → p + (a : ZMod k) ≠ p + (b : ZMod k) :=
    fun a b ha hb hab => natCast_ne_of_lt ha hb hab p
  have hne0 : ∀ b : ℕ, 0 < b → b < k → p ≠ p + (b : ZMod k) := by
    intro b hb0 hbk
    have := natCast_ne_of_lt (k := k) (a := 0) (b := b) (by omega) hbk (by omega) p
    rwa [Nat.cast_zero, add_zero] at this
  have h74 : p + ((7 : ℕ) : ZMod k) ≠ p + ((4 : ℕ) : ZMod k) :=
    hne 7 4 (by omega) (by omega) (by omega)
  have h70 : p + ((7 : ℕ) : ZMod k) ≠ p := (hne0 7 (by norm_num) (by omega)).symm
  -- the top at `p`
  obtain ⟨t0, hv0, he0, hs0⟩ : ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        Below G.deg (x (p + ((2 : ℕ) : ZMod k))) (x p) ∧
        Below G.deg (x (p + ((4 : ℕ) : ZMod k))) (x p) ∧
        Below G.deg (x (p + ((7 : ℕ) : ZMod k))) (x p))).image tupleSet ∧
      t.size ≤ T + B + 1 := by
    obtain ⟨tr, hvr, her, hsr⟩ := hra
    refine ⟨tr, hvr, ?_, by omega⟩
    rw [her]
    congr 1
  -- the top at `p + 2`
  have g0 : FreeOn ε (p + ((2 : ℕ) : ZMod k)) 0 2 := freeOn_shift hf1
  have g1 : FreeOn ε (p + ((2 : ℕ) : ZMod k)) 2 (2 + 3) := by
    have := freeOn_shift_by hf2 (t := 2) (by norm_num)
    rwa [show 4 - 2 = 2 by omega, show 7 - 2 = 2 + 3 by omega] at this
  have g2 : FreeOn ε (p + ((2 : ℕ) : ZMod k)) (2 + 3) (2 + 3 + 3) := by
    have := freeOn_shift_by hf3k (t := 2) (by norm_num)
    rwa [show 7 - 2 = 2 + 3 by omega, show k - 2 = 2 + 3 + 3 by omega] at this
  have g3 : FreeOn ε (p + ((2 : ℕ) : ZMod k)) (2 + 3 + 3) k := by
    have := freeOn_wrap hf0 (t := 2) (by omega)
    rwa [show 0 + (k - 2) = 2 + 3 + 3 by omega, show 2 + (k - 2) = k by omega] at this
  have hcast2 : ∀ x : ZMod k → V,
      x (p + ((2 : ℕ) : ZMod k) + ((2 : ℕ) : ZMod k)) = x (p + ((4 : ℕ) : ZMod k)) ∧
      x (p + ((2 : ℕ) : ZMod k) + ((2 + 3 : ℕ) : ZMod k)) = x (p + ((7 : ℕ) : ZMod k)) ∧
      x (p + ((2 : ℕ) : ZMod k) + ((2 + 3 + 3 : ℕ) : ZMod k)) = x p := by
    intro x
    refine ⟨by rw [natCast_add_pos (s := 2) (t := 2) (u := 4) (by omega)],
      by rw [natCast_add_pos (s := 2) (t := 2 + 3) (u := 7) (by omega)], ?_⟩
    rw [natCast_add_pos (s := 2) (t := 2 + 3 + 3) (u := 0) (by omega), Nat.cast_zero, add_zero]
  have hP2 : ∀ x, lo2233b ε G.deg p x →
      Below G.deg (x (p + ((2 : ℕ) : ZMod k) + ((2 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
      Below G.deg (x (p + ((2 : ℕ) : ZMod k) + ((2 + 3 : ℕ) : ZMod k)))
        (x (p + ((2 : ℕ) : ZMod k))) ∧
      Below G.deg (x (p + ((2 : ℕ) : ZMod k) + ((2 + 3 + 3 : ℕ) : ZMod k)))
        (x (p + ((2 : ℕ) : ZMod k))) := by
    intro x h
    obtain ⟨c1, c2, c3⟩ := hcast2 x
    rw [c1, c2, c3]
    obtain ⟨h1', h2', h3', -⟩ := h
    exact ⟨h1', h2', h3'⟩
  have hL2t : ∀ j : ℕ, j + 1 < 2 → ¬ inAt ε (p + ((2 : ℕ) : ZMod k)) j := by
    intro j hj
    obtain rfl : j = 0 := by omega
    exact hsi 2 0 (hnin 2 o2)
  have hR2t : ∀ j : ℕ, 1 ≤ j → j < k - (2 + 3 + 3) →
      ¬ outAt ε (p + ((2 : ℕ) : ZMod k)) (2 + 3 + 3 + j) := by
    intro j hj1 hj
    obtain rfl : j = 1 := by omega
    exact hso 2 (2 + 3 + 3 + 1)
      (by rw [show 2 + (2 + 3 + 3 + 1) = 1 + k by omega]; exact hwo 1 n1)
  have hout2 : ∀ (u : FVal (V × V)), u.Valid (fun e : V × V => dom e.1) →
      u.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        Below G.deg (x (p + ((2 : ℕ) : ZMod k) + ((2 : ℕ) : ZMod k)))
          (x (p + ((2 : ℕ) : ZMod k))) ∧
        Below G.deg (x (p + ((2 : ℕ) : ZMod k) + ((2 + 3 : ℕ) : ZMod k)))
          (x (p + ((2 : ℕ) : ZMod k))) ∧
        Below G.deg (x (p + ((2 : ℕ) : ZMod k) + ((2 + 3 + 3 : ℕ) : ZMod k)))
          (x (p + ((2 : ℕ) : ZMod k))))).image tupleSet →
      u.size ≤ T + B + 1 → ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        Below G.deg (x (p + ((4 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
        Below G.deg (x (p + ((7 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
        Below G.deg (x p) (x (p + ((2 : ℕ) : ZMod k))))).image tupleSet ∧
      t.size ≤ T + B + 1 := by
    intro u hvu heu hsu
    rw [natCast_add_pos (s := 2) (t := 2) (u := 4) (by omega),
      natCast_add_pos (s := 2) (t := 2 + 3) (u := 7) (by omega),
      natCast_add_pos (s := 2) (t := 2 + 3 + 3) (u := 0) (by omega), Nat.cast_zero,
      add_zero] at heu
    exact ⟨u, hvu, heu, hsu⟩
  obtain ⟨t1, hv1, he1, hs1⟩ : ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        Below G.deg (x (p + ((4 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
        Below G.deg (x (p + ((7 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
        Below G.deg (x p) (x (p + ((2 : ℕ) : ZMod k))))).image tupleSet ∧
      t.size ≤ T + B + 1 := by
    by_cases hl : outAt ε p 5 ∨ outAt ε p 6
    · by_cases hr : inAt ε p 7 ∨ inAt ε p 8
      · -- both halves charged at their far ends
        obtain ⟨u, hvu, heu, hsu⟩ := exists_top9_left_value G dom hdom hrel ε
          (p + ((2 : ℕ) : ZMod k)) (a := 2) (b := 3) (c := 3) (by norm_num) (by norm_num)
          (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by omega)
          (by norm_num) (by omega) g0 g1 g2 g3 true true hL2t hR2t (lo2233b ε G.deg p) hP2
          (fun x hx => by
            obtain ⟨c1, c2, c3⟩ := hcast2 x
            rw [c1, c2, c3]
            intro h1' h2' h3'
            unfold lo2233b
            constructor
            · rintro ⟨-, -, -, hor⟩ ⟨hl', hr'⟩
              rcases hor with ⟨-, h⟩ | ⟨-, h⟩
              · exact below_asymm (hl' rfl) h
              · exact below_asymm (hr' rfl) h
            · intro hn
              refine ⟨h1', h2', h3', ?_⟩
              by_cases hb : Below G.deg (x (p + ((7 : ℕ) : ZMod k))) (x (p + ((4 : ℕ) : ZMod k)))
              · exact Or.inl ⟨hl, hb⟩
              · by_cases hb' : Below G.deg (x (p + ((7 : ℕ) : ZMod k))) (x p)
                · exact Or.inr ⟨hr, hb'⟩
                · exact (hn ⟨fun _ => hnb x hx _ _ h74 hb,
                    fun _ => hnb x hx _ _ h70 hb'⟩).elim)
          (hrb (hl.elim Or.inl (fun h => Or.inr (Or.inl h))))
        exact hout2 u hvu heu hsu
      · -- the left half charged at its far end
        rw [not_or] at hr
        obtain ⟨u, hvu, heu, hsu⟩ := exists_top9_left_value G dom hdom hrel ε
          (p + ((2 : ℕ) : ZMod k)) (a := 2) (b := 3) (c := 3) (by norm_num) (by norm_num)
          (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by omega)
          (by norm_num) (by omega) g0 g1 g2 g3 true false hL2t
          (by
            change ∀ j : ℕ, j + 1 < 3 → ¬ inAt ε (p + ((2 : ℕ) : ZMod k)) (2 + 3 + j)
            intro j hj
            rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
            · exact hsi 2 (2 + 3 + 0) hr.1
            · exact hsi 2 (2 + 3 + 1) hr.2)
          (lo2233b ε G.deg p) hP2
          (fun x hx => by
            obtain ⟨c1, c2, c3⟩ := hcast2 x
            rw [c1, c2, c3]
            intro h1' h2' h3'
            unfold lo2233b
            constructor
            · rintro ⟨-, -, -, hor⟩ ⟨hl', -⟩
              rcases hor with ⟨-, h⟩ | ⟨h | h, -⟩
              · exact below_asymm (hl' rfl) h
              · exact hr.1 h
              · exact hr.2 h
            · intro hn
              exact ⟨h1', h2', h3', Or.inl ⟨hl, hnb x hx _ _ h74.symm
                (fun h => hn ⟨fun _ => h, hfalse _⟩)⟩⟩)
          (hrb (hl.elim Or.inl (fun h => Or.inr (Or.inl h))))
        exact hout2 u hvu heu hsu
    · have h5 : ¬ outAt ε p 5 := fun h => hl (Or.inl h)
      have h6 : ¬ outAt ε p 6 := fun h => hl (Or.inr h)
      have hL2f : ∀ j : ℕ, 1 ≤ j → j < 3 → ¬ outAt ε (p + ((2 : ℕ) : ZMod k)) (2 + j) := by
        intro j hj1 hj
        rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
        · exact hso 2 (2 + 1) h5
        · exact hso 2 (2 + 2) h6
      by_cases hr : inAt ε p 7 ∨ inAt ε p 8
      · -- the right half charged at its far end
        obtain ⟨u, hvu, heu, hsu⟩ := exists_top9_left_value G dom hdom hrel ε
          (p + ((2 : ℕ) : ZMod k)) (a := 2) (b := 3) (c := 3) (by norm_num) (by norm_num)
          (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by omega)
          (by norm_num) (by omega) g0 g1 g2 g3 false true hL2f hR2t (lo2233b ε G.deg p) hP2
          (fun x hx => by
            obtain ⟨c1, c2, c3⟩ := hcast2 x
            rw [c1, c2, c3]
            intro h1' h2' h3'
            unfold lo2233b
            constructor
            · rintro ⟨-, -, -, hor⟩ ⟨-, hr'⟩
              rcases hor with ⟨h, -⟩ | ⟨-, h⟩
              · exact hl h
              · exact below_asymm (hr' rfl) h
            · intro hn
              exact ⟨h1', h2', h3', Or.inr ⟨hr, hnb x hx _ _ h70.symm
                (fun h => hn ⟨hfalse _, fun _ => h⟩)⟩⟩)
          (hrb (Or.inr (Or.inr hr)))
        exact hout2 u hvu heu hsu
      · -- both halves charged at the top
        rw [not_or] at hr
        obtain ⟨tc, hvc, hec, hsc⟩ := exists_top9_value G dom hdom hrel ε
          (p + ((2 : ℕ) : ZMod k)) (a := 2) (b := 3) (c := 3) (by norm_num) (by norm_num)
          (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by omega)
          (by norm_num) (by omega) g0 g1 g2 g3 false false hL2f
          (by
            change ∀ j : ℕ, j + 1 < 3 → ¬ inAt ε (p + ((2 : ℕ) : ZMod k)) (2 + 3 + j)
            intro j hj
            rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
            · exact hsi 2 (2 + 3 + 0) hr.1
            · exact hsi 2 (2 + 3 + 1) hr.2)
        refine hout2 tc hvc ?_ (by omega)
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
  obtain ⟨t2, hv2, he2, hs2⟩ : ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        Below G.deg (x (p + ((7 : ℕ) : ZMod k))) (x (p + ((4 : ℕ) : ZMod k))) ∧
        Below G.deg (x p) (x (p + ((4 : ℕ) : ZMod k))) ∧
        Below G.deg (x (p + ((2 : ℕ) : ZMod k))) (x (p + ((4 : ℕ) : ZMod k))))).image tupleSet ∧
      t.size ≤ T + B + 1 := by
    obtain ⟨tr, hvr, her, hsr⟩ := hrc
    refine ⟨tr, hvr, ?_, by omega⟩
    rw [her]
    congr 1
  -- the top at `p + 7`
  have f70 : FreeOn ε (p + ((7 : ℕ) : ZMod k)) 0 3 := freeOn_shift hf3
  have f71 : FreeOn ε (p + ((7 : ℕ) : ZMod k)) 3 (3 + 2) := by
    have := freeOn_wrap hf0 (t := 7) (by omega)
    rwa [show 0 + (k - 7) = 3 by omega, show 2 + (k - 7) = 3 + 2 by omega] at this
  have f72 : FreeOn ε (p + ((7 : ℕ) : ZMod k)) (3 + 2) (3 + 2 + 2) := by
    have := freeOn_wrap hf1 (t := 7) (by omega)
    rwa [show 2 + (k - 7) = 3 + 2 by omega, show 4 + (k - 7) = 3 + 2 + 2 by omega] at this
  have f73 : FreeOn ε (p + ((7 : ℕ) : ZMod k)) (3 + 2 + 2) k := by
    have := freeOn_wrap hf2 (t := 7) (by omega)
    rwa [show 4 + (k - 7) = 3 + 2 + 2 by omega, show 7 + (k - 7) = k by omega] at this
  obtain ⟨tc, hvc, hec, hsc⟩ := exists_top9_value G dom hdom hrel ε (p + ((7 : ℕ) : ZMod k))
    (a := 3) (b := 2) (c := 2) (by norm_num) (by norm_num) (by norm_num) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num) (by omega)
    f70 f71 f72 f73 false false
    (by
      change ∀ j : ℕ, 1 ≤ j → j < 2 → ¬ outAt ε (p + ((7 : ℕ) : ZMod k)) (3 + j)
      intro j hj1 hj
      obtain rfl : j = 1 := by omega
      exact hso 7 (3 + 1) (by rw [show 7 + (3 + 1) = 1 + k by omega]; exact hwo 1 n1))
    (by
      change ∀ j : ℕ, j + 1 < 2 → ¬ inAt ε (p + ((7 : ℕ) : ZMod k)) (3 + 2 + j)
      intro j hj
      obtain rfl : j = 0 := by omega
      exact hsi 7 (3 + 2 + 0)
        (by rw [show 7 + (3 + 2 + 0) = 2 + k by omega]; exact hwi 2 (hnin 2 o2)))
  rw [natCast_add_pos (s := 7) (t := 3) (u := 0) (by omega),
    natCast_add_pos (s := 7) (t := 3 + 2) (u := 2) (by omega),
    natCast_add_pos (s := 7) (t := 3 + 2 + 2) (u := 4) (by omega), Nat.cast_zero,
    add_zero] at hec
  have he3 : tc.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
      Below G.deg (x p) (x (p + ((7 : ℕ) : ZMod k))) ∧
      Below G.deg (x (p + ((2 : ℕ) : ZMod k))) (x (p + ((7 : ℕ) : ZMod k))) ∧
      Below G.deg (x (p + ((4 : ℕ) : ZMod k))) (x (p + ((7 : ℕ) : ZMod k))))).image tupleSet := by
    rw [hec]
    congr 1
    apply Finset.filter_congr
    intro x _
    constructor
    · rintro ⟨h1, h2, h3, -, -⟩
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, h3, hfalse _, hfalse _⟩
  -- the four tops sum
  obtain ⟨t, hv, hex, hsz⟩ := exists_sum_tops4 hA G.deg
    (hne0 2 (by norm_num) (by omega)) (hne0 4 (by norm_num) (by omega))
    (hne0 7 (by norm_num) (by omega)) (hne 2 4 (by omega) (by omega) (by omega))
    (hne 2 7 (by omega) (by omega) (by omega)) h74.symm hv0 hv1 hv2 hvc he0 he1 he2 he3
  exact ⟨t, hv, hex, by omega⟩

/-- Over ten positions, a consistent alone class read from a wrap valley with two further valley
exits and no other, its windows two, two and six long in that cyclic order, given a value of size
at most `X` of the cycles of every `Shape2233` reading, has a value of its cycles of size at most
`X`: rebased at the run's first valley it is a `Shape2233` class. -/
theorem exists_threeValley10_226_value_of_shapes (G : ChainGraph V (ZMod k) w)
    (dom : V → ZMod k) (hk10 : k = 10) (ε : ZMod k → Bool × Bool) (hc : Consistent ε)
    {q : ZMod k} (hw : WrapValley ε q) {b1 b2 : ℕ}
    (hb : (b1 = 2 ∧ b2 = 4) ∨ (b1 = 2 ∧ b2 = 8) ∨ (b1 = 6 ∧ b2 = 8))
    (hv1 : ValleyAt ε q b1) (hv2 : ValleyAt ε q b2)
    (hno : ∀ b : ℕ, 0 < b → b < k → b ≠ b1 → b ≠ b2 → ¬ ValleyAt ε q b) {X : ℕ}
    (hshape : ∀ p : ZMod k, Shape2233 ε p → ∃ t : FVal (V × V),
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
  · -- windows two, two and six from `q`
    have hF0 : FreeOn ε q 0 2 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b h0 (by omega) (by omega) (by omega) hv)
    have hF1 : FreeOn ε q 2 4 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) (by omega) (by omega) (by omega) hv)
    have hF2 : FreeOn ε q 4 10 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) (by omega) (by omega) (by omega) hv)
    exact hshape q ⟨hF0, hF1, hF2.mono (le_refl _) (by norm_num),
      hF2.mono (by norm_num) (le_refl _), o1, nb1⟩
  · -- windows two, six and two from `q`: the run starts at `q + 8`
    have hF0 : FreeOn ε q 0 2 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b h0 (by omega) (by omega) (by omega) hv)
    have hF1 : FreeOn ε q 2 8 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) (by omega) (by omega) (by omega) hv)
    have hF2 : FreeOn ε q 8 k := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) hb (by omega) (by omega) hv)
    have f0 : FreeOn ε (q + ((8 : ℕ) : ZMod k)) 0 2 := by
      have := freeOn_shift hF2
      rwa [show k - 8 = 2 by omega] at this
    have f1 : FreeOn ε (q + ((8 : ℕ) : ZMod k)) 2 4 := by
      have := freeOn_wrap hF0 (t := 8) (by omega)
      rwa [show 0 + (k - 8) = 2 by omega, show 2 + (k - 8) = 4 by omega] at this
    have f2 : FreeOn ε (q + ((8 : ℕ) : ZMod k)) 4 10 := by
      have := freeOn_wrap hF1 (t := 8) (by omega)
      rwa [show 2 + (k - 8) = 4 by omega, show 8 + (k - 8) = 10 by omega] at this
    exact hshape (q + ((8 : ℕ) : ZMod k)) ⟨f0, f1, f2.mono (le_refl _) (by norm_num),
      f2.mono (by norm_num) (le_refl _), (outAt_shift_wrap (by omega)).mpr o0,
      fun h => nw (by rw [show k - 1 = 9 by omega]; exact (outAt_shift_wrap (by omega)).mp h)⟩
  · -- windows six, two and two from `q`: the run starts at `q + 6`
    have hF0 : FreeOn ε q 0 6 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b h0 (by omega) (by omega) (by omega) hv)
    have hF1 : FreeOn ε q 6 8 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) (by omega) (by omega) (by omega) hv)
    have hF2 : FreeOn ε q 8 k := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) hb (by omega) (by omega) hv)
    have f0 : FreeOn ε (q + ((6 : ℕ) : ZMod k)) 0 2 := freeOn_shift hF1
    have f1 : FreeOn ε (q + ((6 : ℕ) : ZMod k)) 2 4 := by
      have := freeOn_shift_by hF2 (t := 6) (by norm_num)
      rwa [show 8 - 6 = 2 by omega, show k - 6 = 4 by omega] at this
    have f2 : FreeOn ε (q + ((6 : ℕ) : ZMod k)) 4 10 := by
      have := freeOn_wrap hF0 (t := 6) (by omega)
      rwa [show 0 + (k - 6) = 4 by omega, show 6 + (k - 6) = 10 by omega] at this
    exact hshape (q + ((6 : ℕ) : ZMod k)) ⟨f0, f1, f2.mono (le_refl _) (by norm_num),
      f2.mono (by norm_num) (le_refl _), (outAt_shift_wrap (by omega)).mpr o2,
      fun h => nb2 ((outAt_shift_wrap (by omega)).mp h)⟩

/-- Over ten positions, a consistent alone class read from a wrap valley with two further valley
exits and no other, its windows two, two and six long in that cyclic order, given values of size
at most `B` of the cycles of every `Shape2233` reading with their top at the run's ends and of the
top at the run's middle's leftover, has a value of its cycles of size at most four per-top bounds
plus `B + 1` each, plus three. -/
theorem exists_threeValley10_226_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk10 : k = 10) (ε : ZMod k → Bool × Bool) (hc : Consistent ε) {q : ZMod k}
    (hw : WrapValley ε q) {b1 b2 : ℕ}
    (hb : (b1 = 2 ∧ b2 = 4) ∨ (b1 = 2 ∧ b2 = 8) ∨ (b1 = 6 ∧ b2 = 8))
    (hv1 : ValleyAt ε q b1) (hv2 : ValleyAt ε q b2)
    (hno : ∀ b : ℕ, 0 < b → b < k → b ≠ b1 → b ≠ b2 → ¬ ValleyAt ε q b) {B : ℕ}
    (hra : ∀ p : ZMod k, Shape2233 ε p → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (run2233a G.deg p)).image tupleSet ∧
      t.size ≤ B)
    (hrb : ∀ p : ZMod k, Shape2233 ε p → outAt ε p 5 ∨ outAt ε p 6 ∨ inAt ε p 7 ∨ inAt ε p 8 →
      ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (lo2233b ε G.deg p)).image tupleSet ∧
      t.size ≤ B)
    (hrc : ∀ p : ZMod k, Shape2233 ε p → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (run2233c G.deg p)).image tupleSet ∧
      t.size ≤ B) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ 4 * (topBound9 k w (aloneSet G dom ε).card G.E.card + B + 1) + 3 :=
  exists_threeValley10_226_value_of_shapes G dom hk10 ε hc hw hb hv1 hv2 hno
    (fun p hs => exists_shape2233_value G dom hdom hrel hk10 ε hc p hs (hra p hs) (hrb p hs)
      (hrc p hs))

/-- Over ten positions, a consistent alone class read from a wrap valley with three further valley
exits and no other, its windows two, two, three and three long in that cyclic order, given a value
of size at most `X` of the cycles of every `Shape2233` reading, has a value of its cycles of size at
most `X`: rebased at the run's first valley it is a `Shape2233` class. -/
theorem exists_fourValley10_2233_value_of_shapes (G : ChainGraph V (ZMod k) w)
    (dom : V → ZMod k) (hk10 : k = 10) (ε : ZMod k → Bool × Bool) (hc : Consistent ε)
    {q : ZMod k} (hw : WrapValley ε q) {b1 b2 b3 : ℕ}
    (hb : (b1 = 2 ∧ b2 = 4 ∧ b3 = 7) ∨ (b1 = 2 ∧ b2 = 5 ∧ b3 = 8) ∨
      (b1 = 3 ∧ b2 = 6 ∧ b3 = 8) ∨ (b1 = 3 ∧ b2 = 5 ∧ b3 = 7))
    (hv1 : ValleyAt ε q b1) (hv2 : ValleyAt ε q b2) (hv3 : ValleyAt ε q b3)
    (hno : ∀ b : ℕ, 0 < b → b < k → b ≠ b1 → b ≠ b2 → b ≠ b3 → ¬ ValleyAt ε q b) {X : ℕ}
    (hshape : ∀ p : ZMod k, Shape2233 ε p → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧ t.size ≤ X) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧ t.size ≤ X := by
  have nb1 := not_outAt_before_valley hc hv1
  have nb2 := not_outAt_before_valley hc hv2
  have nb3 := not_outAt_before_valley hc hv3
  have nw := not_outAt_before_wrap hc hw
  have o0 : outAt ε q 0 := hw.1
  have o1 : outAt ε q b1 := hv1.1
  have o2 : outAt ε q b2 := hv2.1
  have o3 : outAt ε q b3 := hv3.1
  rcases hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · -- windows two, two, three and three from `q`
    have hF0 : FreeOn ε q 0 2 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b h0 (by omega) (by omega) (by omega) (by omega) hv)
    have hF1 : FreeOn ε q 2 4 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) (by omega) (by omega) (by omega) (by omega) hv)
    have hF2 : FreeOn ε q 4 7 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) (by omega) (by omega) (by omega) (by omega) hv)
    have hF3 : FreeOn ε q 7 10 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) (by omega) (by omega) (by omega) (by omega) hv)
    exact hshape q ⟨hF0, hF1, hF2, hF3, o1, nb1⟩
  · -- windows two, three, three and two from `q`: the run starts at `q + 8`
    have hF0 : FreeOn ε q 0 2 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b h0 (by omega) (by omega) (by omega) (by omega) hv)
    have hF1 : FreeOn ε q 2 5 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) (by omega) (by omega) (by omega) (by omega) hv)
    have hF2 : FreeOn ε q 5 8 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) (by omega) (by omega) (by omega) (by omega) hv)
    have hF3 : FreeOn ε q 8 k := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) hb (by omega) (by omega) (by omega) hv)
    have f0 : FreeOn ε (q + ((8 : ℕ) : ZMod k)) 0 2 := by
      have := freeOn_shift hF3
      rwa [show k - 8 = 2 by omega] at this
    have f1 : FreeOn ε (q + ((8 : ℕ) : ZMod k)) 2 4 := by
      have := freeOn_wrap hF0 (t := 8) (by omega)
      rwa [show 0 + (k - 8) = 2 by omega, show 2 + (k - 8) = 4 by omega] at this
    have f2 : FreeOn ε (q + ((8 : ℕ) : ZMod k)) 4 7 := by
      have := freeOn_wrap hF1 (t := 8) (by omega)
      rwa [show 2 + (k - 8) = 4 by omega, show 5 + (k - 8) = 7 by omega] at this
    have f3 : FreeOn ε (q + ((8 : ℕ) : ZMod k)) 7 10 := by
      have := freeOn_wrap hF2 (t := 8) (by omega)
      rwa [show 5 + (k - 8) = 7 by omega, show 8 + (k - 8) = 10 by omega] at this
    exact hshape (q + ((8 : ℕ) : ZMod k)) ⟨f0, f1, f2, f3, (outAt_shift_wrap (by omega)).mpr o0,
      fun h => nw (by rw [show k - 1 = 9 by omega]; exact (outAt_shift_wrap (by omega)).mp h)⟩
  · -- windows three, three, two and two from `q`: the run starts at `q + 6`
    have hF0 : FreeOn ε q 0 3 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b h0 (by omega) (by omega) (by omega) (by omega) hv)
    have hF1 : FreeOn ε q 3 6 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) (by omega) (by omega) (by omega) (by omega) hv)
    have hF2 : FreeOn ε q 6 8 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) (by omega) (by omega) (by omega) (by omega) hv)
    have hF3 : FreeOn ε q 8 k := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) hb (by omega) (by omega) (by omega) hv)
    have f0 : FreeOn ε (q + ((6 : ℕ) : ZMod k)) 0 2 := freeOn_shift hF2
    have f1 : FreeOn ε (q + ((6 : ℕ) : ZMod k)) 2 4 := by
      have := freeOn_shift_by hF3 (t := 6) (by norm_num)
      rwa [show 8 - 6 = 2 by omega, show k - 6 = 4 by omega] at this
    have f2 : FreeOn ε (q + ((6 : ℕ) : ZMod k)) 4 7 := by
      have := freeOn_wrap hF0 (t := 6) (by omega)
      rwa [show 0 + (k - 6) = 4 by omega, show 3 + (k - 6) = 7 by omega] at this
    have f3 : FreeOn ε (q + ((6 : ℕ) : ZMod k)) 7 10 := by
      have := freeOn_wrap hF1 (t := 6) (by omega)
      rwa [show 3 + (k - 6) = 7 by omega, show 6 + (k - 6) = 10 by omega] at this
    exact hshape (q + ((6 : ℕ) : ZMod k)) ⟨f0, f1, f2, f3, (outAt_shift_wrap (by omega)).mpr o3,
      fun h => nb3 ((outAt_shift_wrap (by omega)).mp h)⟩
  · -- windows three, two, two and three from `q`: the run starts at `q + 3`
    have hF0 : FreeOn ε q 0 3 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b h0 (by omega) (by omega) (by omega) (by omega) hv)
    have hF1 : FreeOn ε q 3 5 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) (by omega) (by omega) (by omega) (by omega) hv)
    have hF2 : FreeOn ε q 5 7 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) (by omega) (by omega) (by omega) (by omega) hv)
    have hF3 : FreeOn ε q 7 k := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) hb (by omega) (by omega) (by omega) hv)
    have f0 : FreeOn ε (q + ((3 : ℕ) : ZMod k)) 0 2 := freeOn_shift hF1
    have f1 : FreeOn ε (q + ((3 : ℕ) : ZMod k)) 2 4 := by
      have := freeOn_shift_by hF2 (t := 3) (by norm_num)
      rwa [show 5 - 3 = 2 by omega, show 7 - 3 = 4 by omega] at this
    have f2 : FreeOn ε (q + ((3 : ℕ) : ZMod k)) 4 7 := by
      have := freeOn_shift_by hF3 (t := 3) (by norm_num)
      rwa [show 7 - 3 = 4 by omega, show k - 3 = 7 by omega] at this
    have f3 : FreeOn ε (q + ((3 : ℕ) : ZMod k)) 7 10 := by
      have := freeOn_wrap hF0 (t := 3) (by omega)
      rwa [show 0 + (k - 3) = 7 by omega, show 3 + (k - 3) = 10 by omega] at this
    exact hshape (q + ((3 : ℕ) : ZMod k)) ⟨f0, f1, f2, f3, (outAt_shift_wrap (by omega)).mpr o2,
      fun h => nb2 ((outAt_shift_wrap (by omega)).mp h)⟩

/-- Over ten positions, a consistent alone class read from a wrap valley with three further valley
exits and no other, its windows two, two, three and three long in that cyclic order, given values
of size at most `B` of the cycles of every `Shape2233` reading with their top at the run's ends and
of the top at the run's middle's leftover, has a value of its cycles of size at most four per-top
bounds plus `B + 1` each, plus three. -/
theorem exists_fourValley10_2233_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk10 : k = 10) (ε : ZMod k → Bool × Bool) (hc : Consistent ε) {q : ZMod k}
    (hw : WrapValley ε q) {b1 b2 b3 : ℕ}
    (hb : (b1 = 2 ∧ b2 = 4 ∧ b3 = 7) ∨ (b1 = 2 ∧ b2 = 5 ∧ b3 = 8) ∨
      (b1 = 3 ∧ b2 = 6 ∧ b3 = 8) ∨ (b1 = 3 ∧ b2 = 5 ∧ b3 = 7))
    (hv1 : ValleyAt ε q b1) (hv2 : ValleyAt ε q b2) (hv3 : ValleyAt ε q b3)
    (hno : ∀ b : ℕ, 0 < b → b < k → b ≠ b1 → b ≠ b2 → b ≠ b3 → ¬ ValleyAt ε q b) {B : ℕ}
    (hra : ∀ p : ZMod k, Shape2233 ε p → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (run2233a G.deg p)).image tupleSet ∧
      t.size ≤ B)
    (hrb : ∀ p : ZMod k, Shape2233 ε p → outAt ε p 5 ∨ outAt ε p 6 ∨ inAt ε p 7 ∨ inAt ε p 8 →
      ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (lo2233b ε G.deg p)).image tupleSet ∧
      t.size ≤ B)
    (hrc : ∀ p : ZMod k, Shape2233 ε p → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (run2233c G.deg p)).image tupleSet ∧
      t.size ≤ B) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ 4 * (topBound9 k w (aloneSet G dom ε).card G.E.card + B + 1) + 3 :=
  exists_fourValley10_2233_value_of_shapes G dom hk10 ε hc hw hb hv1 hv2 hv3 hno
    (fun p hs => exists_shape2233_value G dom hdom hrel hk10 ε hc p hs (hra p hs) (hrb p hs)
      (hrc p hs))

end CutValue

end BaseMonoidLattice
