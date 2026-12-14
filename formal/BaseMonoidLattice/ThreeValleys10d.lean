/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.ThreeValleys10c

/-!
# Three valleys over ten positions with windows two, five and three long

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`, here `N w^4`. A class read from a valley `p` with windows two, five and three
long (`Shape253`) is cut at its valleys and once more at `p + 5`, so its four cuts lie two, three,
two and three apart and each cut's diagonal to the cut five on has both halves five long, every
window at most three. Read by the top among the four cuts: the top at `p` leaves cycles through its
left half when a tuple at offset `3` or `4` is fat at its first value alone, those whose value at
`p + 5` ranks below the one at `p + 2`, and through its right half when the tuple at offset `5` is
fat at its second value alone, all of them if the one at offset `8` is fat at its first, else those
whose value at `p + 5` ranks below the one at `p + 7` (`lo253a`); the top at `p + 2` leaves, when
the tuple at offset `8` is fat at its second value alone, those whose value at `p + 7` ranks below
the one at `p` (`res253b`); the top at `p + 5` leaves, when the tuple at offset `8` is fat at its
first value alone, all its cycles if the one at offset `5` is fat at its second, else those whose
value at `p` ranks below the one at `p + 7` (`lo253c`); and the top at `p + 7` leaves, when the
tuple at offset `3` is fat at its second value alone, those whose value at `p + 2` ranks below the
one at `p + 5` (`res253d`). Given values of these the class has a value of its cycles
(`exists_shape253_res_value`), and so does every consistent class over ten positions read from a
wrap valley whose windows are two, five and three long in that cyclic order
(`exists_threeValley10_253_res_value`). Given instead a value of every `Shape253` reading's
cycles, so does every such class (`exists_threeValley10_253_value_of_shapes`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

variable {k : ℕ}

/-- A class over ten positions read from a valley `p` with free windows two, five and three long:
its exits at `p`, `p + 2` and `p + 7`, the tuples at offsets `1`, `6` and `9` not fat at their first
value alone. -/
def Shape253 (ε : ZMod k → Bool × Bool) (p : ZMod k) : Prop :=
  FreeOn ε p 0 2 ∧ FreeOn ε p 2 7 ∧ FreeOn ε p 7 10 ∧ outAt ε p 0 ∧ outAt ε p 2 ∧ outAt ε p 7 ∧
    ¬ outAt ε p 1 ∧ ¬ outAt ε p 6 ∧ ¬ outAt ε p 9

section Leftovers

variable {V : Type*} [LinearOrder V]

/-- The cycles of a `Shape253` class with their top among its four cuts at `p` that its plan
leaves: through its left half when a tuple at offset `3` or `4` is fat at its first value alone,
those whose value at `p + 5` ranks below the one at `p + 2`; through its right half when the tuple
at offset `5` is fat at its second value alone, all of them when the one at offset `8` is fat at its
first value alone, else those whose value at `p + 5` ranks below the one at `p + 7`. -/
def lo253a (ε : ZMod k → Bool × Bool) (deg : V → ℕ) (p : ZMod k) (x : ZMod k → V) : Prop :=
  Below deg (x (p + ((2 : ℕ) : ZMod k))) (x p) ∧ Below deg (x (p + ((5 : ℕ) : ZMod k))) (x p) ∧
    Below deg (x (p + ((7 : ℕ) : ZMod k))) (x p) ∧
    (((outAt ε p 3 ∨ outAt ε p 4) ∧
        Below deg (x (p + ((5 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k)))) ∨
      (inAt ε p 5 ∧ (outAt ε p 8 ∨
        Below deg (x (p + ((5 : ℕ) : ZMod k))) (x (p + ((7 : ℕ) : ZMod k))))))

instance (ε : ZMod k → Bool × Bool) (deg : V → ℕ) (p : ZMod k) :
    DecidablePred (lo253a ε deg p) := fun x => by
  unfold lo253a
  infer_instance

/-- The cycles of a `Shape253` class with their top among its four cuts at `p + 2` whose value at
`p + 7` ranks below the one at `p`. -/
def res253b (deg : V → ℕ) (p : ZMod k) (x : ZMod k → V) : Prop :=
  Below deg (x (p + ((5 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
    Below deg (x (p + ((7 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
    Below deg (x p) (x (p + ((2 : ℕ) : ZMod k))) ∧
    Below deg (x (p + ((7 : ℕ) : ZMod k))) (x p)

instance (deg : V → ℕ) (p : ZMod k) : DecidablePred (res253b deg p) := fun x => by
  unfold res253b
  infer_instance

/-- The cycles of a `Shape253` class with their top among its four cuts at `p + 5` that its plan
leaves when the tuple at offset `8` is fat at its first value alone: all of them when the one at
offset `5` is fat at its second value alone, else those whose value at `p` ranks below the one at
`p + 7`. -/
def lo253c (ε : ZMod k → Bool × Bool) (deg : V → ℕ) (p : ZMod k) (x : ZMod k → V) : Prop :=
  Below deg (x (p + ((7 : ℕ) : ZMod k))) (x (p + ((5 : ℕ) : ZMod k))) ∧
    Below deg (x p) (x (p + ((5 : ℕ) : ZMod k))) ∧
    Below deg (x (p + ((2 : ℕ) : ZMod k))) (x (p + ((5 : ℕ) : ZMod k))) ∧
    (inAt ε p 5 ∨ Below deg (x p) (x (p + ((7 : ℕ) : ZMod k))))

instance (ε : ZMod k → Bool × Bool) (deg : V → ℕ) (p : ZMod k) :
    DecidablePred (lo253c ε deg p) := fun x => by
  unfold lo253c
  infer_instance

/-- The cycles of a `Shape253` class with their top among its four cuts at `p + 7` whose value at
`p + 2` ranks below the one at `p + 5`. -/
def res253d (deg : V → ℕ) (p : ZMod k) (x : ZMod k → V) : Prop :=
  Below deg (x p) (x (p + ((7 : ℕ) : ZMod k))) ∧
    Below deg (x (p + ((2 : ℕ) : ZMod k))) (x (p + ((7 : ℕ) : ZMod k))) ∧
    Below deg (x (p + ((5 : ℕ) : ZMod k))) (x (p + ((7 : ℕ) : ZMod k))) ∧
    Below deg (x (p + ((2 : ℕ) : ZMod k))) (x (p + ((5 : ℕ) : ZMod k)))

instance (deg : V → ℕ) (p : ZMod k) : DecidablePred (res253d deg p) := fun x => by
  unfold res253d
  infer_instance

end Leftovers

variable {V : Type*} [LinearOrder V] [Fintype V] {w : ℕ} [NeZero k]

/-- A `Shape253` class over ten positions, given values of size at most `B` of the leftovers of its
four tops, has a value of its cycles of size at most four per-top bounds plus `B + 1` each, plus
three. -/
theorem exists_shape253_res_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk10 : k = 10) (ε : ZMod k → Bool × Bool) (hc : Consistent ε) (p : ZMod k)
    (hs : Shape253 ε p) {B : ℕ}
    (hra : outAt ε p 3 ∨ outAt ε p 4 ∨ inAt ε p 5 → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (lo253a ε G.deg p)).image tupleSet ∧
      t.size ≤ B)
    (hrb : inAt ε p 8 → ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (res253b G.deg p)).image tupleSet ∧
      t.size ≤ B)
    (hrc : outAt ε p 8 → ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (lo253c ε G.deg p)).image tupleSet ∧
      t.size ≤ B)
    (hrd : inAt ε p 3 → ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (res253d G.deg p)).image tupleSet ∧
      t.size ≤ B) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ 4 * (topBound9 k w (aloneSet G dom ε).card G.E.card + B + 1) + 3 := by
  classical
  obtain ⟨hf0, hf1, hf2, o0, o2, o7, n1, n6, n9⟩ := hs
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
  have hf2k : FreeOn ε p 7 k := fun a b h1 h2 h3 => hf2 a b h1 h2 (by omega)
  have hf25 : FreeOn ε p 2 5 := hf1.mono (le_refl _) (by norm_num)
  have hf57 : FreeOn ε p 5 7 := hf1.mono (by norm_num) (le_refl _)
  have hfalse : ∀ P : Prop, (false = true → P) := fun P h => absurd h (by decide)
  set T := topBound9 k w (aloneSet G dom ε).card G.E.card with hT
  have hne : ∀ a b : ℕ, a < k → b < k → a ≠ b → p + (a : ZMod k) ≠ p + (b : ZMod k) :=
    fun a b ha hb hab => natCast_ne_of_lt ha hb hab p
  have hne0 : ∀ b : ℕ, 0 < b → b < k → p ≠ p + (b : ZMod k) := by
    intro b hb0 hbk
    have := natCast_ne_of_lt (k := k) (a := 0) (b := b) (by omega) hbk (by omega) p
    rwa [Nat.cast_zero, add_zero] at this
  have h25 : p + ((2 : ℕ) : ZMod k) ≠ p + ((5 : ℕ) : ZMod k) :=
    hne 2 5 (by omega) (by omega) (by omega)
  have h57 : p + ((5 : ℕ) : ZMod k) ≠ p + ((7 : ℕ) : ZMod k) :=
    hne 5 7 (by omega) (by omega) (by omega)
  have h70 : p + ((7 : ℕ) : ZMod k) ≠ p := (hne0 7 (by norm_num) (by omega)).symm
  -- the top at `p`
  have hL0t : ∀ j : ℕ, j + 1 < 2 → ¬ inAt ε p j := by
    intro j hj
    obtain rfl : j = 0 := by omega
    exact hnin 0 o0
  have hR0t : ¬ outAt ε p 8 → ∀ j : ℕ, 1 ≤ j → j < k - (2 + 3 + 2) →
      ¬ outAt ε p (2 + 3 + 2 + j) := by
    intro h j hj1 hj
    rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
    · exact h
    · exact n9
  have hP0 : ∀ x, lo253a ε G.deg p x → Below G.deg (x (p + ((2 : ℕ) : ZMod k))) (x p) ∧
      Below G.deg (x (p + ((2 + 3 : ℕ) : ZMod k))) (x p) ∧
      Below G.deg (x (p + ((2 + 3 + 2 : ℕ) : ZMod k))) (x p) := by
    intro x h
    obtain ⟨h1', h2', h3', -⟩ := h
    exact ⟨h1', h2', h3'⟩
  obtain ⟨t0, hv0, he0, hs0⟩ : ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        Below G.deg (x (p + ((2 : ℕ) : ZMod k))) (x p) ∧
        Below G.deg (x (p + ((5 : ℕ) : ZMod k))) (x p) ∧
        Below G.deg (x (p + ((7 : ℕ) : ZMod k))) (x p))).image tupleSet ∧
      t.size ≤ T + B + 1 := by
    by_cases h58 : inAt ε p 5 ∧ outAt ε p 8
    · -- no plan: the leftover is every cycle of the top
      obtain ⟨tr, hvr, her, hsr⟩ := hra (Or.inr (Or.inr h58.1))
      refine ⟨tr, hvr, ?_, by omega⟩
      rw [her]
      congr 1
      apply Finset.filter_congr
      intro x _
      unfold lo253a
      exact ⟨fun ⟨h1', h2', h3', _⟩ => ⟨h1', h2', h3'⟩,
        fun ⟨h1', h2', h3'⟩ => ⟨h1', h2', h3', Or.inr ⟨h58.1, Or.inl h58.2⟩⟩⟩
    · by_cases h34 : outAt ε p 3 ∨ outAt ε p 4
      · by_cases h5 : inAt ε p 5
        · -- both halves charged at their far ends
          have h8 : ¬ outAt ε p 8 := fun h => h58 ⟨h5, h⟩
          obtain ⟨u, hvu, heu, hsu⟩ := exists_top9_left_value G dom hdom hrel ε p (a := 2)
            (b := 3) (c := 2) (by norm_num) (by norm_num) (by norm_num) (by omega)
            (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num) (by omega) hf0
            hf25 hf57 hf2k true true hL0t (hR0t h8) (lo253a ε G.deg p) hP0
            (fun x hx h1' h2' h3' => by
              unfold lo253a
              constructor
              · rintro ⟨-, -, -, hor⟩ ⟨hl, hr⟩
                rcases hor with ⟨-, h⟩ | ⟨-, h | h⟩
                · exact below_asymm (hl rfl) h
                · exact h8 h
                · exact below_asymm (hr rfl) h
              · intro hn
                refine ⟨h1', h2', h3', ?_⟩
                by_cases hb : Below G.deg (x (p + ((5 : ℕ) : ZMod k)))
                    (x (p + ((2 : ℕ) : ZMod k)))
                · exact Or.inl ⟨h34, hb⟩
                · by_cases hb' : Below G.deg (x (p + ((5 : ℕ) : ZMod k)))
                      (x (p + ((7 : ℕ) : ZMod k)))
                  · exact Or.inr ⟨h5, Or.inr hb'⟩
                  · exact (hn ⟨fun _ => hnb x hx _ _ h25.symm hb,
                      fun _ => hnb x hx _ _ h57 hb'⟩).elim)
            (hra (h34.elim Or.inl (fun h => Or.inr (Or.inl h))))
          exact ⟨u, hvu, heu, hsu⟩
        · -- the left half charged at its far end
          obtain ⟨u, hvu, heu, hsu⟩ := exists_top9_left_value G dom hdom hrel ε p (a := 2)
            (b := 3) (c := 2) (by norm_num) (by norm_num) (by norm_num) (by omega)
            (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num) (by omega) hf0
            hf25 hf57 hf2k true false hL0t
            (by
              change ∀ j : ℕ, j + 1 < 2 → ¬ inAt ε p (2 + 3 + j)
              intro j hj
              obtain rfl : j = 0 := by omega
              exact h5)
            (lo253a ε G.deg p) hP0
            (fun x hx h1' h2' h3' => by
              unfold lo253a
              constructor
              · rintro ⟨-, -, -, hor⟩ ⟨hl, -⟩
                rcases hor with ⟨-, h⟩ | ⟨h, -⟩
                · exact below_asymm (hl rfl) h
                · exact h5 h
              · intro hn
                exact ⟨h1', h2', h3', Or.inl ⟨h34, hnb x hx _ _ h25
                  (fun h => hn ⟨fun _ => h, hfalse _⟩)⟩⟩)
            (hra (h34.elim Or.inl (fun h => Or.inr (Or.inl h))))
          exact ⟨u, hvu, heu, hsu⟩
      · have h3 : ¬ outAt ε p 3 := fun h => h34 (Or.inl h)
        have h4 : ¬ outAt ε p 4 := fun h => h34 (Or.inr h)
        have hL0 : ∀ j : ℕ, 1 ≤ j → j < 3 → ¬ outAt ε p (2 + j) := by
          intro j hj1 hj
          rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
          · exact h3
          · exact h4
        by_cases h5 : inAt ε p 5
        · -- the right half charged at its far end
          have h8 : ¬ outAt ε p 8 := fun h => h58 ⟨h5, h⟩
          obtain ⟨u, hvu, heu, hsu⟩ := exists_top9_left_value G dom hdom hrel ε p (a := 2)
            (b := 3) (c := 2) (by norm_num) (by norm_num) (by norm_num) (by omega)
            (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num) (by omega) hf0
            hf25 hf57 hf2k false true hL0 (hR0t h8) (lo253a ε G.deg p) hP0
            (fun x hx h1' h2' h3' => by
              unfold lo253a
              constructor
              · rintro ⟨-, -, -, hor⟩ ⟨-, hr⟩
                rcases hor with ⟨h, -⟩ | ⟨-, h | h⟩
                · exact h34 h
                · exact h8 h
                · exact below_asymm (hr rfl) h
              · intro hn
                exact ⟨h1', h2', h3', Or.inr ⟨h5, Or.inr (hnb x hx _ _ h57.symm
                  (fun h => hn ⟨hfalse _, fun _ => h⟩))⟩⟩)
            (hra (Or.inr (Or.inr h5)))
          exact ⟨u, hvu, heu, hsu⟩
        · -- both halves charged at the top
          obtain ⟨tc, hvc, hec, hsc⟩ := exists_top9_value G dom hdom hrel ε p (a := 2) (b := 3)
            (c := 2) (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
            (by norm_num) (by norm_num) (by omega) (by norm_num) (by omega) hf0 hf25 hf57 hf2k
            false false hL0
            (by
              change ∀ j : ℕ, j + 1 < 2 → ¬ inAt ε p (2 + 3 + j)
              intro j hj
              obtain rfl : j = 0 := by omega
              exact h5)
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
  -- the top at `p + 2`
  have g05 : FreeOn ε (p + ((2 : ℕ) : ZMod k)) 0 5 := freeOn_shift hf1
  have g2 : FreeOn ε (p + ((2 : ℕ) : ZMod k)) (3 + 2) (3 + 2 + 3) := by
    have := freeOn_shift_by hf2k (t := 2) (by norm_num)
    rwa [show 7 - 2 = 3 + 2 by omega, show k - 2 = 3 + 2 + 3 by omega] at this
  have g3 : FreeOn ε (p + ((2 : ℕ) : ZMod k)) (3 + 2 + 3) k := by
    have := freeOn_wrap hf0 (t := 2) (by omega)
    rwa [show 0 + (k - 2) = 3 + 2 + 3 by omega, show 2 + (k - 2) = k by omega] at this
  have hL2 : cond false (∀ j : ℕ, j + 1 < 3 → ¬ inAt ε (p + ((2 : ℕ) : ZMod k)) j)
      (∀ j : ℕ, 1 ≤ j → j < 2 → ¬ outAt ε (p + ((2 : ℕ) : ZMod k)) (3 + j)) := by
    change ∀ j : ℕ, 1 ≤ j → j < 2 → ¬ outAt ε (p + ((2 : ℕ) : ZMod k)) (3 + j)
    intro j hj1 hj
    obtain rfl : j = 1 := by omega
    exact hso 2 (3 + 1) n6
  obtain ⟨t1, hv1, he1, hs1⟩ : ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        Below G.deg (x (p + ((5 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
        Below G.deg (x (p + ((7 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
        Below G.deg (x p) (x (p + ((2 : ℕ) : ZMod k))))).image tupleSet ∧
      t.size ≤ T + B + 1 := by
    by_cases h8 : inAt ε p 8
    · obtain ⟨u, hvu, heu, hsu⟩ := exists_top9_left_value G dom hdom hrel ε
        (p + ((2 : ℕ) : ZMod k)) (a := 3) (b := 2) (c := 3) (by norm_num) (by norm_num)
        (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by omega)
        (by norm_num) (by omega) (g05.mono (le_refl _) (by norm_num))
        (g05.mono (by norm_num) (le_refl _)) g2 g3 false true hL2
        (by
          change ∀ j : ℕ, 1 ≤ j → j < k - (3 + 2 + 3) →
            ¬ outAt ε (p + ((2 : ℕ) : ZMod k)) (3 + 2 + 3 + j)
          intro j hj1 hj
          obtain rfl : j = 1 := by omega
          exact hso 2 (3 + 2 + 3 + 1)
            (by rw [show 2 + (3 + 2 + 3 + 1) = 1 + k by omega]; exact hwo 1 n1))
        (res253b G.deg p)
        (fun x h => by
          rw [natCast_add_pos (s := 2) (t := 3) (u := 5) (by omega),
            natCast_add_pos (s := 2) (t := 3 + 2) (u := 7) (by omega),
            natCast_add_pos (s := 2) (t := 3 + 2 + 3) (u := 0) (by omega), Nat.cast_zero,
            add_zero]
          obtain ⟨h1', h2', h3', -⟩ := h
          exact ⟨h1', h2', h3'⟩)
        (fun x hx => by
          rw [natCast_add_pos (s := 2) (t := 3) (u := 5) (by omega),
            natCast_add_pos (s := 2) (t := 3 + 2) (u := 7) (by omega),
            natCast_add_pos (s := 2) (t := 3 + 2 + 3) (u := 0) (by omega), Nat.cast_zero,
            add_zero]
          intro h1' h2' h3'
          unfold res253b
          constructor
          · rintro ⟨-, -, -, h⟩ ⟨-, hr⟩
            exact below_asymm (hr rfl) h
          · intro hn
            exact ⟨h1', h2', h3', hnb x hx _ _ h70.symm (fun h => hn ⟨hfalse _, fun _ => h⟩)⟩)
        (hrb h8)
      rw [natCast_add_pos (s := 2) (t := 3) (u := 5) (by omega),
        natCast_add_pos (s := 2) (t := 3 + 2) (u := 7) (by omega),
        natCast_add_pos (s := 2) (t := 3 + 2 + 3) (u := 0) (by omega), Nat.cast_zero,
        add_zero] at heu
      exact ⟨u, hvu, heu, hsu⟩
    · obtain ⟨tc, hvc, hec, hsc⟩ := exists_top9_value G dom hdom hrel ε
        (p + ((2 : ℕ) : ZMod k)) (a := 3) (b := 2) (c := 3) (by norm_num) (by norm_num)
        (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by omega)
        (by norm_num) (by omega) (g05.mono (le_refl _) (by norm_num))
        (g05.mono (by norm_num) (le_refl _)) g2 g3 false false hL2
        (by
          change ∀ j : ℕ, j + 1 < 3 → ¬ inAt ε (p + ((2 : ℕ) : ZMod k)) (3 + 2 + j)
          intro j hj
          rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
          · exact hsi 2 (3 + 2 + 0) (hnin 7 o7)
          · exact hsi 2 (3 + 2 + 1) h8)
      rw [natCast_add_pos (s := 2) (t := 3) (u := 5) (by omega),
        natCast_add_pos (s := 2) (t := 3 + 2) (u := 7) (by omega),
        natCast_add_pos (s := 2) (t := 3 + 2 + 3) (u := 0) (by omega), Nat.cast_zero,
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
  -- the top at `p + 5`
  have f50 : FreeOn ε (p + ((5 : ℕ) : ZMod k)) 0 2 := freeOn_shift hf57
  have f51 : FreeOn ε (p + ((5 : ℕ) : ZMod k)) 2 (2 + 3) := by
    have := freeOn_shift_by hf2k (t := 5) (by norm_num)
    rwa [show 7 - 5 = 2 by omega, show k - 5 = 2 + 3 by omega] at this
  have f52 : FreeOn ε (p + ((5 : ℕ) : ZMod k)) (2 + 3) (2 + 3 + 2) := by
    have := freeOn_wrap hf0 (t := 5) (by omega)
    rwa [show 0 + (k - 5) = 2 + 3 by omega, show 2 + (k - 5) = 2 + 3 + 2 by omega] at this
  have f53 : FreeOn ε (p + ((5 : ℕ) : ZMod k)) (2 + 3 + 2) k := by
    have := freeOn_wrap hf25 (t := 5) (by omega)
    rwa [show 2 + (k - 5) = 2 + 3 + 2 by omega, show 5 + (k - 5) = k by omega] at this
  have hR5 : cond false (∀ j : ℕ, 1 ≤ j → j < k - (2 + 3 + 2) →
      ¬ outAt ε (p + ((5 : ℕ) : ZMod k)) (2 + 3 + 2 + j))
      (∀ j : ℕ, j + 1 < 2 → ¬ inAt ε (p + ((5 : ℕ) : ZMod k)) (2 + 3 + j)) := by
    change ∀ j : ℕ, j + 1 < 2 → ¬ inAt ε (p + ((5 : ℕ) : ZMod k)) (2 + 3 + j)
    intro j hj
    obtain rfl : j = 0 := by omega
    exact hsi 5 (2 + 3 + 0)
      (by rw [show 5 + (2 + 3 + 0) = 0 + k by omega]; exact hwi 0 (hnin 0 o0))
  obtain ⟨t2, hv2, he2, hs2⟩ : ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        Below G.deg (x (p + ((7 : ℕ) : ZMod k))) (x (p + ((5 : ℕ) : ZMod k))) ∧
        Below G.deg (x p) (x (p + ((5 : ℕ) : ZMod k))) ∧
        Below G.deg (x (p + ((2 : ℕ) : ZMod k))) (x (p + ((5 : ℕ) : ZMod k))))).image tupleSet ∧
      t.size ≤ T + B + 1 := by
    by_cases h8 : outAt ε p 8
    · by_cases h5 : inAt ε p 5
      · -- no plan: the leftover is every cycle of the top
        obtain ⟨tr, hvr, her, hsr⟩ := hrc h8
        refine ⟨tr, hvr, ?_, by omega⟩
        rw [her]
        congr 1
        apply Finset.filter_congr
        intro x _
        unfold lo253c
        exact ⟨fun ⟨h1', h2', h3', _⟩ => ⟨h1', h2', h3'⟩,
          fun ⟨h1', h2', h3'⟩ => ⟨h1', h2', h3', Or.inl h5⟩⟩
      · obtain ⟨u, hvu, heu, hsu⟩ := exists_top9_left_value G dom hdom hrel ε
          (p + ((5 : ℕ) : ZMod k)) (a := 2) (b := 3) (c := 2) (by norm_num) (by norm_num)
          (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by omega)
          (by norm_num) (by omega) f50 f51 f52 f53 true false
          (by
            change ∀ j : ℕ, j + 1 < 2 → ¬ inAt ε (p + ((5 : ℕ) : ZMod k)) j
            intro j hj
            obtain rfl : j = 0 := by omega
            exact hsi 5 0 h5)
          hR5 (lo253c ε G.deg p)
          (fun x h => by
            rw [natCast_add_pos (s := 5) (t := 2) (u := 7) (by omega),
              natCast_add_pos (s := 5) (t := 2 + 3) (u := 0) (by omega),
              natCast_add_pos (s := 5) (t := 2 + 3 + 2) (u := 2) (by omega), Nat.cast_zero,
              add_zero]
            obtain ⟨h1', h2', h3', -⟩ := h
            exact ⟨h1', h2', h3'⟩)
          (fun x hx => by
            rw [natCast_add_pos (s := 5) (t := 2) (u := 7) (by omega),
              natCast_add_pos (s := 5) (t := 2 + 3) (u := 0) (by omega),
              natCast_add_pos (s := 5) (t := 2 + 3 + 2) (u := 2) (by omega), Nat.cast_zero,
              add_zero]
            intro h1' h2' h3'
            unfold lo253c
            constructor
            · rintro ⟨-, -, -, hor⟩ ⟨hl, -⟩
              rcases hor with h | h
              · exact h5 h
              · exact below_asymm (hl rfl) h
            · intro hn
              exact ⟨h1', h2', h3', Or.inr (hnb x hx _ _ h70
                (fun h => hn ⟨fun _ => h, hfalse _⟩))⟩)
          (hrc h8)
        rw [natCast_add_pos (s := 5) (t := 2) (u := 7) (by omega),
          natCast_add_pos (s := 5) (t := 2 + 3) (u := 0) (by omega),
          natCast_add_pos (s := 5) (t := 2 + 3 + 2) (u := 2) (by omega), Nat.cast_zero,
          add_zero] at heu
        exact ⟨u, hvu, heu, hsu⟩
    · obtain ⟨tc, hvc, hec, hsc⟩ := exists_top9_value G dom hdom hrel ε
        (p + ((5 : ℕ) : ZMod k)) (a := 2) (b := 3) (c := 2) (by norm_num) (by norm_num)
        (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by omega)
        (by norm_num) (by omega) f50 f51 f52 f53 false false
        (by
          change ∀ j : ℕ, 1 ≤ j → j < 3 → ¬ outAt ε (p + ((5 : ℕ) : ZMod k)) (2 + j)
          intro j hj1 hj
          rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
          · exact hso 5 (2 + 1) h8
          · exact hso 5 (2 + 2) n9)
        hR5
      rw [natCast_add_pos (s := 5) (t := 2) (u := 7) (by omega),
        natCast_add_pos (s := 5) (t := 2 + 3) (u := 0) (by omega),
        natCast_add_pos (s := 5) (t := 2 + 3 + 2) (u := 2) (by omega), Nat.cast_zero,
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
  -- the top at `p + 7`
  have f70 : FreeOn ε (p + ((7 : ℕ) : ZMod k)) 0 3 := freeOn_shift hf2
  have f71 : FreeOn ε (p + ((7 : ℕ) : ZMod k)) 3 (3 + 2) := by
    have := freeOn_wrap hf0 (t := 7) (by omega)
    rwa [show 0 + (k - 7) = 3 by omega, show 2 + (k - 7) = 3 + 2 by omega] at this
  have f72 : FreeOn ε (p + ((7 : ℕ) : ZMod k)) (3 + 2) (3 + 2 + 3) := by
    have := freeOn_wrap hf25 (t := 7) (by omega)
    rwa [show 2 + (k - 7) = 3 + 2 by omega, show 5 + (k - 7) = 3 + 2 + 3 by omega] at this
  have f73 : FreeOn ε (p + ((7 : ℕ) : ZMod k)) (3 + 2 + 3) k := by
    have := freeOn_wrap hf57 (t := 7) (by omega)
    rwa [show 5 + (k - 7) = 3 + 2 + 3 by omega, show 7 + (k - 7) = k by omega] at this
  have hL7 : cond false (∀ j : ℕ, j + 1 < 3 → ¬ inAt ε (p + ((7 : ℕ) : ZMod k)) j)
      (∀ j : ℕ, 1 ≤ j → j < 2 → ¬ outAt ε (p + ((7 : ℕ) : ZMod k)) (3 + j)) := by
    change ∀ j : ℕ, 1 ≤ j → j < 2 → ¬ outAt ε (p + ((7 : ℕ) : ZMod k)) (3 + j)
    intro j hj1 hj
    obtain rfl : j = 1 := by omega
    exact hso 7 (3 + 1) (by rw [show 7 + (3 + 1) = 1 + k by omega]; exact hwo 1 n1)
  obtain ⟨t3, hv3, he3, hs3⟩ : ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        Below G.deg (x p) (x (p + ((7 : ℕ) : ZMod k))) ∧
        Below G.deg (x (p + ((2 : ℕ) : ZMod k))) (x (p + ((7 : ℕ) : ZMod k))) ∧
        Below G.deg (x (p + ((5 : ℕ) : ZMod k))) (x (p + ((7 : ℕ) : ZMod k))))).image tupleSet ∧
      t.size ≤ T + B + 1 := by
    by_cases h3 : inAt ε p 3
    · obtain ⟨u, hvu, heu, hsu⟩ := exists_top9_left_value G dom hdom hrel ε
        (p + ((7 : ℕ) : ZMod k)) (a := 3) (b := 2) (c := 3) (by norm_num) (by norm_num)
        (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by omega)
        (by norm_num) (by omega) f70 f71 f72 f73 false true hL7
        (by
          change ∀ j : ℕ, 1 ≤ j → j < k - (3 + 2 + 3) →
            ¬ outAt ε (p + ((7 : ℕ) : ZMod k)) (3 + 2 + 3 + j)
          intro j hj1 hj
          obtain rfl : j = 1 := by omega
          exact hso 7 (3 + 2 + 3 + 1)
            (by rw [show 7 + (3 + 2 + 3 + 1) = 6 + k by omega]; exact hwo 6 n6))
        (res253d G.deg p)
        (fun x h => by
          rw [natCast_add_pos (s := 7) (t := 3) (u := 0) (by omega),
            natCast_add_pos (s := 7) (t := 3 + 2) (u := 2) (by omega),
            natCast_add_pos (s := 7) (t := 3 + 2 + 3) (u := 5) (by omega), Nat.cast_zero,
            add_zero]
          obtain ⟨h1', h2', h3', -⟩ := h
          exact ⟨h1', h2', h3'⟩)
        (fun x hx => by
          rw [natCast_add_pos (s := 7) (t := 3) (u := 0) (by omega),
            natCast_add_pos (s := 7) (t := 3 + 2) (u := 2) (by omega),
            natCast_add_pos (s := 7) (t := 3 + 2 + 3) (u := 5) (by omega), Nat.cast_zero,
            add_zero]
          intro h1' h2' h3'
          unfold res253d
          constructor
          · rintro ⟨-, -, -, h⟩ ⟨-, hr⟩
            exact below_asymm (hr rfl) h
          · intro hn
            exact ⟨h1', h2', h3', hnb x hx _ _ h25.symm (fun h => hn ⟨hfalse _, fun _ => h⟩)⟩)
        (hrd h3)
      rw [natCast_add_pos (s := 7) (t := 3) (u := 0) (by omega),
        natCast_add_pos (s := 7) (t := 3 + 2) (u := 2) (by omega),
        natCast_add_pos (s := 7) (t := 3 + 2 + 3) (u := 5) (by omega), Nat.cast_zero,
        add_zero] at heu
      exact ⟨u, hvu, heu, hsu⟩
    · obtain ⟨tc, hvc, hec, hsc⟩ := exists_top9_value G dom hdom hrel ε
        (p + ((7 : ℕ) : ZMod k)) (a := 3) (b := 2) (c := 3) (by norm_num) (by norm_num)
        (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by omega)
        (by norm_num) (by omega) f70 f71 f72 f73 false false hL7
        (by
          change ∀ j : ℕ, j + 1 < 3 → ¬ inAt ε (p + ((7 : ℕ) : ZMod k)) (3 + 2 + j)
          intro j hj
          rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
          · exact hsi 7 (3 + 2 + 0)
              (by rw [show 7 + (3 + 2 + 0) = 2 + k by omega]; exact hwi 2 (hnin 2 o2))
          · exact hsi 7 (3 + 2 + 1)
              (by rw [show 7 + (3 + 2 + 1) = 3 + k by omega]; exact hwi 3 h3))
      rw [natCast_add_pos (s := 7) (t := 3) (u := 0) (by omega),
        natCast_add_pos (s := 7) (t := 3 + 2) (u := 2) (by omega),
        natCast_add_pos (s := 7) (t := 3 + 2 + 3) (u := 5) (by omega), Nat.cast_zero,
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
  -- the four tops sum
  obtain ⟨t, hv, hex, hsz⟩ := exists_sum_tops4 hA G.deg
    (hne0 2 (by norm_num) (by omega)) (hne0 5 (by norm_num) (by omega))
    (hne0 7 (by norm_num) (by omega)) h25 (hne 2 7 (by omega) (by omega) (by omega)) h57
    hv0 hv1 hv2 hv3 he0 he1 he2 he3
  exact ⟨t, hv, hex, by omega⟩

/-- Over ten positions, a consistent alone class read from a wrap valley with two further valley
exits and no other, its windows two, five and three long in that cyclic order, given a value of
size at most `X` of the cycles of every `Shape253` reading, has a value of its cycles of size at
most `X`: rebased at the valley that starts its two-long window it is a `Shape253` class. -/
theorem exists_threeValley10_253_value_of_shapes (G : ChainGraph V (ZMod k) w)
    (dom : V → ZMod k) (hk10 : k = 10) (ε : ZMod k → Bool × Bool) (hc : Consistent ε)
    {q : ZMod k} (hw : WrapValley ε q) {b1 b2 : ℕ}
    (hb : (b1 = 2 ∧ b2 = 7) ∨ (b1 = 5 ∧ b2 = 8) ∨ (b1 = 3 ∧ b2 = 5))
    (hv1 : ValleyAt ε q b1) (hv2 : ValleyAt ε q b2)
    (hno : ∀ b : ℕ, 0 < b → b < k → b ≠ b1 → b ≠ b2 → ¬ ValleyAt ε q b) {X : ℕ}
    (hshape : ∀ p : ZMod k, Shape253 ε p → ∃ t : FVal (V × V),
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
  · -- windows two, five and three from `q`
    have hF0 : FreeOn ε q 0 2 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b h0 (by omega) (by omega) (by omega) hv)
    have hF1 : FreeOn ε q 2 7 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) (by omega) (by omega) (by omega) hv)
    have hF2 : FreeOn ε q 7 10 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) (by omega) (by omega) (by omega) hv)
    exact hshape q ⟨hF0, hF1, hF2, o0, o1, o2, nb1, nb2,
      by rw [show (9 : ℕ) = k - 1 by omega]; exact nw⟩
  · -- windows five, three and two from `q`: the shape starts at `q + 8`
    have hF0 : FreeOn ε q 0 5 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b h0 (by omega) (by omega) (by omega) hv)
    have hF1 : FreeOn ε q 5 8 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) (by omega) (by omega) (by omega) hv)
    have hF2 : FreeOn ε q 8 k := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) hb (by omega) (by omega) hv)
    have f0 : FreeOn ε (q + ((8 : ℕ) : ZMod k)) 0 2 := by
      have := freeOn_shift hF2
      rwa [show k - 8 = 2 by omega] at this
    have f1 : FreeOn ε (q + ((8 : ℕ) : ZMod k)) 2 7 := by
      have := freeOn_wrap hF0 (t := 8) (by omega)
      rwa [show 0 + (k - 8) = 2 by omega, show 5 + (k - 8) = 7 by omega] at this
    have f2 : FreeOn ε (q + ((8 : ℕ) : ZMod k)) 7 10 := by
      have := freeOn_wrap hF1 (t := 8) (by omega)
      rwa [show 5 + (k - 8) = 7 by omega, show 8 + (k - 8) = 10 by omega] at this
    exact hshape (q + ((8 : ℕ) : ZMod k)) ⟨f0, f1, f2, (outAt_shift_wrap (by omega)).mpr o2,
      (outAt_shift_wrap (by omega)).mpr o0, (outAt_shift_wrap (by omega)).mpr o1,
      fun h => nw (by rw [show k - 1 = 9 by omega]; exact (outAt_shift_wrap (by omega)).mp h),
      fun h => nb1 ((outAt_shift_wrap (by omega)).mp h),
      fun h => nb2 ((outAt_shift_wrap (by omega)).mp h)⟩
  · -- windows three, two and five from `q`: the shape starts at `q + 3`
    have hF0 : FreeOn ε q 0 3 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b h0 (by omega) (by omega) (by omega) hv)
    have hF1 : FreeOn ε q 3 5 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) (by omega) (by omega) (by omega) hv)
    have hF2 : FreeOn ε q 5 k := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) hb (by omega) (by omega) hv)
    have f0 : FreeOn ε (q + ((3 : ℕ) : ZMod k)) 0 2 := freeOn_shift hF1
    have f1 : FreeOn ε (q + ((3 : ℕ) : ZMod k)) 2 7 := by
      have := freeOn_shift_by hF2 (t := 3) (by norm_num)
      rwa [show 5 - 3 = 2 by omega, show k - 3 = 7 by omega] at this
    have f2 : FreeOn ε (q + ((3 : ℕ) : ZMod k)) 7 10 := by
      have := freeOn_wrap hF0 (t := 3) (by omega)
      rwa [show 0 + (k - 3) = 7 by omega, show 3 + (k - 3) = 10 by omega] at this
    exact hshape (q + ((3 : ℕ) : ZMod k)) ⟨f0, f1, f2, (outAt_shift_wrap (by omega)).mpr o1,
      (outAt_shift_wrap (by omega)).mpr o2, (outAt_shift_wrap (by omega)).mpr o0,
      fun h => nb2 ((outAt_shift_wrap (by omega)).mp h),
      fun h => nw (by rw [show k - 1 = 9 by omega]; exact (outAt_shift_wrap (by omega)).mp h),
      fun h => nb1 ((outAt_shift_wrap (by omega)).mp h)⟩

/-- Over ten positions, a consistent alone class read from a wrap valley with two further valley
exits and no other, its windows two, five and three long in that cyclic order, given values of
size at most `B` of the leftovers of every `Shape253` reading, has a value of its cycles of size at
most four per-top bounds plus `B + 1` each, plus three. -/
theorem exists_threeValley10_253_res_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk10 : k = 10) (ε : ZMod k → Bool × Bool) (hc : Consistent ε) {q : ZMod k}
    (hw : WrapValley ε q) {b1 b2 : ℕ}
    (hb : (b1 = 2 ∧ b2 = 7) ∨ (b1 = 5 ∧ b2 = 8) ∨ (b1 = 3 ∧ b2 = 5))
    (hv1 : ValleyAt ε q b1) (hv2 : ValleyAt ε q b2)
    (hno : ∀ b : ℕ, 0 < b → b < k → b ≠ b1 → b ≠ b2 → ¬ ValleyAt ε q b) {B : ℕ}
    (hra : ∀ p : ZMod k, Shape253 ε p → outAt ε p 3 ∨ outAt ε p 4 ∨ inAt ε p 5 →
      ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (lo253a ε G.deg p)).image tupleSet ∧
      t.size ≤ B)
    (hrb : ∀ p : ZMod k, Shape253 ε p → inAt ε p 8 → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (res253b G.deg p)).image tupleSet ∧
      t.size ≤ B)
    (hrc : ∀ p : ZMod k, Shape253 ε p → outAt ε p 8 → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (lo253c ε G.deg p)).image tupleSet ∧
      t.size ≤ B)
    (hrd : ∀ p : ZMod k, Shape253 ε p → inAt ε p 3 → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (res253d G.deg p)).image tupleSet ∧
      t.size ≤ B) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ 4 * (topBound9 k w (aloneSet G dom ε).card G.E.card + B + 1) + 3 :=
  exists_threeValley10_253_value_of_shapes G dom hk10 ε hc hw hb hv1 hv2 hno
    (fun p hs => exists_shape253_res_value G dom hdom hrel hk10 ε hc p hs (hra p hs) (hrb p hs)
      (hrc p hs) (hrd p hs))

end CutValue

end BaseMonoidLattice
