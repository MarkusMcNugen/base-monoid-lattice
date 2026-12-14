/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.TenCycles

/-!
# Four valleys over ten positions with windows two, three, two and three long

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`, here `N w^4`. A class read from a valley `p` with windows two, three, two and
three long (`Shape2323`) joins each of its four cuts by a diagonal to the cut five offsets on, both
halves five long and every window at most three, so `exists_top9_value` values every top. Each
half is charged at its top except where it meets the tuple at offset `3` fat at the wrong end: the
top at `p` when that tuple is fat at its first value alone, keeping its value at `p + 2` below the
one at `p + 5`, and the top at `p + 7` when it is fat at its second value alone, keeping the value
at `p + 5` below the one at `p + 2`. The cycles left are the residues (`res2323a`, `res2323b`).
Read from `p + 5` the class has the same shape (`shape2323_shift`), so the tuple at offset `8`
places the same corners at the tops `p + 5` and `p + 2`. Given values of the residues the tops at
`p` and `p + 7` have values (`exists_tops2323_value`), the class has a value of its cycles
(`exists_shape2323_res_value`), and so does every consistent class over ten positions read from a
wrap valley whose valley exits lie two, three, two and three apart, rebased at the valley that
starts its shape (`exists_fourValley10_2323_res_value`). Given instead a value of every
`Shape2323` reading's cycles, so does every such class (`exists_fourValley10_2323_value_of_shapes`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

variable {k : ℕ}

/-- A class over ten positions read from a valley `p` with free windows two, three, two and three
long: valley exits at offsets `0`, `2`, `5` and `7`, the tuples just before them not fat at their
first value alone. -/
def Shape2323 (ε : ZMod k → Bool × Bool) (p : ZMod k) : Prop :=
  FreeOn ε p 0 2 ∧ FreeOn ε p 2 5 ∧ FreeOn ε p 5 7 ∧ FreeOn ε p 7 10 ∧ outAt ε p 0 ∧
    outAt ε p 2 ∧ outAt ε p 5 ∧ outAt ε p 7 ∧ ¬ outAt ε p 1 ∧ ¬ outAt ε p 4 ∧ ¬ outAt ε p 6 ∧
    ¬ outAt ε p 9

/-- Over ten positions a `Shape2323` class read from `p` has the same shape read from `p + 5`. -/
lemma shape2323_shift (hk10 : k = 10) {ε : ZMod k → Bool × Bool} {p : ZMod k}
    (hs : Shape2323 ε p) : Shape2323 ε (p + ((5 : ℕ) : ZMod k)) := by
  obtain ⟨hf0, hf1, hf2, hf3, o0, o2, o5, o7, n1, n4, n6, n9⟩ := hs
  have f0 : FreeOn ε (p + ((5 : ℕ) : ZMod k)) 0 2 := freeOn_shift hf2
  have f1 : FreeOn ε (p + ((5 : ℕ) : ZMod k)) 2 5 := by
    have := freeOn_shift_by hf3 (t := 5) (by norm_num)
    rwa [show 7 - 5 = 2 by omega, show 10 - 5 = 5 by omega] at this
  have f2 : FreeOn ε (p + ((5 : ℕ) : ZMod k)) 5 7 := by
    have := freeOn_wrap hf0 (t := 5) (by omega)
    rwa [show 0 + (k - 5) = 5 by omega, show 2 + (k - 5) = 7 by omega] at this
  have f3 : FreeOn ε (p + ((5 : ℕ) : ZMod k)) 7 10 := by
    have := freeOn_wrap hf1 (t := 5) (by omega)
    rwa [show 2 + (k - 5) = 7 by omega, show 5 + (k - 5) = 10 by omega] at this
  exact ⟨f0, f1, f2, f3, (outAt_shift_wrap (by omega)).mpr o5,
    (outAt_shift_wrap (by omega)).mpr o7, (outAt_shift_wrap (by omega)).mpr o0,
    (outAt_shift_wrap (by omega)).mpr o2, fun h => n6 ((outAt_shift_wrap (by omega)).mp h),
    fun h => n9 ((outAt_shift_wrap (by omega)).mp h),
    fun h => n1 ((outAt_shift_wrap (by omega)).mp h),
    fun h => n4 ((outAt_shift_wrap (by omega)).mp h)⟩

section Residues

variable {V : Type*} [LinearOrder V]

/-- The cycles of a `Shape2323` class with their top among the four valleys at `p` whose value at
`p + 5` ranks below the one at `p + 2`. -/
def res2323a (deg : V → ℕ) (p : ZMod k) (x : ZMod k → V) : Prop :=
  Below deg (x (p + ((2 : ℕ) : ZMod k))) (x p) ∧ Below deg (x (p + ((5 : ℕ) : ZMod k))) (x p) ∧
    Below deg (x (p + ((7 : ℕ) : ZMod k))) (x p) ∧
    Below deg (x (p + ((5 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k)))

instance (deg : V → ℕ) (p : ZMod k) : DecidablePred (res2323a deg p) := fun x => by
  unfold res2323a
  infer_instance

/-- The cycles of a `Shape2323` class with their top among the four valleys at `p + 7` whose value
at `p + 2` ranks below the one at `p + 5`. -/
def res2323b (deg : V → ℕ) (p : ZMod k) (x : ZMod k → V) : Prop :=
  Below deg (x p) (x (p + ((7 : ℕ) : ZMod k))) ∧
    Below deg (x (p + ((2 : ℕ) : ZMod k))) (x (p + ((7 : ℕ) : ZMod k))) ∧
    Below deg (x (p + ((5 : ℕ) : ZMod k))) (x (p + ((7 : ℕ) : ZMod k))) ∧
    Below deg (x (p + ((2 : ℕ) : ZMod k))) (x (p + ((5 : ℕ) : ZMod k)))

instance (deg : V → ℕ) (p : ZMod k) : DecidablePred (res2323b deg p) := fun x => by
  unfold res2323b
  infer_instance

end Residues

variable {V : Type*} [LinearOrder V] [Fintype V] {w : ℕ} [NeZero k]

/-- A `Shape2323` class over ten positions, given values of size at most `B` of its residues at
`p`, has values of the cycles whose top among its four valleys is at `p` and of those whose top is
at `p + 7`, each of size at most `topBound9` plus `B + 1`: each top's diagonal to the cut five
offsets on is charged at the top, or on the half meeting the tuple at offset `3` fat at the wrong
end at its far end, with the residue beside it. -/
theorem exists_tops2323_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk10 : k = 10) (ε : ZMod k → Bool × Bool) (hc : Consistent ε) (p : ZMod k)
    (hs : Shape2323 ε p) {B : ℕ}
    (hra : outAt ε p 3 → ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (res2323a G.deg p)).image tupleSet ∧
      t.size ≤ B)
    (hrb : inAt ε p 3 → ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (res2323b G.deg p)).image tupleSet ∧
      t.size ≤ B) :
    (∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        Below G.deg (x (p + ((2 : ℕ) : ZMod k))) (x p) ∧
        Below G.deg (x (p + ((5 : ℕ) : ZMod k))) (x p) ∧
        Below G.deg (x (p + ((7 : ℕ) : ZMod k))) (x p))).image tupleSet ∧
      t.size ≤ topBound9 k w (aloneSet G dom ε).card G.E.card + B + 1) ∧
    (∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        Below G.deg (x p) (x (p + ((7 : ℕ) : ZMod k))) ∧
        Below G.deg (x (p + ((2 : ℕ) : ZMod k))) (x (p + ((7 : ℕ) : ZMod k))) ∧
        Below G.deg (x (p + ((5 : ℕ) : ZMod k))) (x (p + ((7 : ℕ) : ZMod k))))).image tupleSet ∧
      t.size ≤ topBound9 k w (aloneSet G dom ε).card G.E.card + B + 1) := by
  classical
  obtain ⟨hf0, hf1, hf2, hf3, o0, o2, o5, -, n1, n4, n6, -⟩ := hs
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
  have hf3k : FreeOn ε p 7 k := fun a b h1 h2 h3 => hf3 a b h1 h2 (by omega)
  have hfalse : ∀ P : Prop, (false = true → P) := fun P h => absurd h (by decide)
  have h25 : p + ((2 : ℕ) : ZMod k) ≠ p + ((5 : ℕ) : ZMod k) :=
    natCast_ne_of_lt (by omega) (by omega) (by omega) p
  refine ⟨?_, ?_⟩
  · -- the top at `p`
    have hR0 : cond false (∀ j : ℕ, 1 ≤ j → j < k - (2 + 3 + 2) →
        ¬ outAt ε p (2 + 3 + 2 + j))
        (∀ j : ℕ, j + 1 < 2 → ¬ inAt ε p (2 + 3 + j)) := by
      change ∀ j : ℕ, j + 1 < 2 → ¬ inAt ε p (2 + 3 + j)
      intro j hj
      obtain rfl : j = 0 := by omega
      exact hnin 5 o5
    by_cases h3 : outAt ε p 3
    · obtain ⟨tc, hvc, hec, hsc⟩ := exists_top9_value G dom hdom hrel ε p (a := 2) (b := 3)
        (c := 2) (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num)
        (by norm_num) (by omega) (by norm_num) (by omega) hf0 hf1 hf2 hf3k true false
        (by
          change ∀ j : ℕ, j + 1 < 2 → ¬ inAt ε p j
          intro j hj
          obtain rfl : j = 0 := by omega
          exact hnin 0 o0)
        hR0
      obtain ⟨tr, hvr, her, hsr⟩ := hra h3
      obtain ⟨u, hvu, heu, hsu⟩ := exists_filter_split hA
        (fun x => Below G.deg (x (p + ((2 : ℕ) : ZMod k))) (x p) ∧
          Below G.deg (x (p + ((5 : ℕ) : ZMod k))) (x p) ∧
          Below G.deg (x (p + ((7 : ℕ) : ZMod k))) (x p))
        (fun x => Below G.deg (x (p + ((2 : ℕ) : ZMod k))) (x p) ∧
          Below G.deg (x (p + ((2 + 3 : ℕ) : ZMod k))) (x p) ∧
          Below G.deg (x (p + ((2 + 3 + 2 : ℕ) : ZMod k))) (x p) ∧
          (true = true → Below G.deg (x (p + ((2 : ℕ) : ZMod k)))
            (x (p + ((2 + 3 : ℕ) : ZMod k)))) ∧
          (false = true → Below G.deg (x (p + ((2 + 3 + 2 : ℕ) : ZMod k)))
            (x (p + ((2 + 3 : ℕ) : ZMod k)))))
        (res2323a G.deg p)
        (fun x h => ⟨h.1, h.2.1, h.2.2.1⟩)
        (fun x h => by
          obtain ⟨h1, h2, h3, -⟩ := h
          exact ⟨h1, h2, h3⟩)
        (fun x hx h => by
          rcases below_total G.deg (hdist x hx _ _ h25) with h' | h'
          · exact Or.inl ⟨h.1, h.2.1, h.2.2, fun _ => h', hfalse _⟩
          · right
            unfold res2323a
            exact ⟨h.1, h.2.1, h.2.2, h'⟩)
        (fun x _ hR hS => by
          obtain ⟨-, -, -, h'⟩ := hS
          exact below_asymm (hR.2.2.2.1 rfl) h')
        hvc hvr hec her
      exact ⟨u, hvu, heu, by omega⟩
    · obtain ⟨tc, hvc, hec, hsc⟩ := exists_top9_value G dom hdom hrel ε p (a := 2) (b := 3)
        (c := 2) (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num)
        (by norm_num) (by omega) (by norm_num) (by omega) hf0 hf1 hf2 hf3k false false
        (by
          change ∀ j : ℕ, 1 ≤ j → j < 3 → ¬ outAt ε p (2 + j)
          intro j hj1 hj
          rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
          · exact h3
          · exact n4)
        hR0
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
  · -- the top at `p + 7`
    have f70 : FreeOn ε (p + ((7 : ℕ) : ZMod k)) 0 3 := freeOn_shift hf3
    have f71 : FreeOn ε (p + ((7 : ℕ) : ZMod k)) 3 (3 + 2) := by
      have := freeOn_wrap hf0 (t := 7) (by omega)
      rwa [show 0 + (k - 7) = 3 by omega, show 2 + (k - 7) = 3 + 2 by omega] at this
    have f72 : FreeOn ε (p + ((7 : ℕ) : ZMod k)) (3 + 2) (3 + 2 + 3) := by
      have := freeOn_wrap hf1 (t := 7) (by omega)
      rwa [show 2 + (k - 7) = 3 + 2 by omega, show 5 + (k - 7) = 3 + 2 + 3 by omega] at this
    have f73 : FreeOn ε (p + ((7 : ℕ) : ZMod k)) (3 + 2 + 3) k := by
      have := freeOn_wrap hf2 (t := 7) (by omega)
      rwa [show 5 + (k - 7) = 3 + 2 + 3 by omega, show 7 + (k - 7) = k by omega] at this
    have hL7 : cond false (∀ j : ℕ, j + 1 < 3 → ¬ inAt ε (p + ((7 : ℕ) : ZMod k)) j)
        (∀ j : ℕ, 1 ≤ j → j < 2 → ¬ outAt ε (p + ((7 : ℕ) : ZMod k)) (3 + j)) := by
      change ∀ j : ℕ, 1 ≤ j → j < 2 → ¬ outAt ε (p + ((7 : ℕ) : ZMod k)) (3 + j)
      intro j hj1 hj
      obtain rfl : j = 1 := by omega
      exact hso 7 (3 + 1) (by rw [show 7 + (3 + 1) = 1 + k by omega]; exact hwo 1 n1)
    by_cases h3 : inAt ε p 3
    · obtain ⟨tc, hvc, hec, hsc⟩ := exists_top9_value G dom hdom hrel ε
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
      rw [natCast_add_pos (s := 7) (t := 3) (u := 0) (by omega),
        natCast_add_pos (s := 7) (t := 3 + 2) (u := 2) (by omega),
        natCast_add_pos (s := 7) (t := 3 + 2 + 3) (u := 5) (by omega), Nat.cast_zero,
        add_zero] at hec
      obtain ⟨tr, hvr, her, hsr⟩ := hrb h3
      obtain ⟨u, hvu, heu, hsu⟩ := exists_filter_split hA
        (fun x => Below G.deg (x p) (x (p + ((7 : ℕ) : ZMod k))) ∧
          Below G.deg (x (p + ((2 : ℕ) : ZMod k))) (x (p + ((7 : ℕ) : ZMod k))) ∧
          Below G.deg (x (p + ((5 : ℕ) : ZMod k))) (x (p + ((7 : ℕ) : ZMod k))))
        (fun x => Below G.deg (x p) (x (p + ((7 : ℕ) : ZMod k))) ∧
          Below G.deg (x (p + ((2 : ℕ) : ZMod k))) (x (p + ((7 : ℕ) : ZMod k))) ∧
          Below G.deg (x (p + ((5 : ℕ) : ZMod k))) (x (p + ((7 : ℕ) : ZMod k))) ∧
          (false = true → Below G.deg (x p) (x (p + ((2 : ℕ) : ZMod k)))) ∧
          (true = true → Below G.deg (x (p + ((5 : ℕ) : ZMod k)))
            (x (p + ((2 : ℕ) : ZMod k)))))
        (res2323b G.deg p)
        (fun x h => ⟨h.1, h.2.1, h.2.2.1⟩)
        (fun x h => by
          obtain ⟨h1, h2, h3, -⟩ := h
          exact ⟨h1, h2, h3⟩)
        (fun x hx h => by
          rcases below_total G.deg (hdist x hx _ _ h25) with h' | h'
          · right
            unfold res2323b
            exact ⟨h.1, h.2.1, h.2.2, h'⟩
          · exact Or.inl ⟨h.1, h.2.1, h.2.2, hfalse _, fun _ => h'⟩)
        (fun x _ hR hS => by
          obtain ⟨-, -, -, h'⟩ := hS
          exact below_asymm (hR.2.2.2.2 rfl) h')
        hvc hvr hec her
      exact ⟨u, hvu, heu, by omega⟩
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

/-- A `Shape2323` class over ten positions, given values of size at most `B` of the residues of
every `Shape2323` reading, has a value of its cycles of size at most four per-top bounds plus
`B + 1` each, plus three: the tops at `p` and `p + 7` are valued read from `p`, those at `p + 5`
and `p + 2` read from `p + 5`, and the four tops' values sum. -/
theorem exists_shape2323_res_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk10 : k = 10) (ε : ZMod k → Bool × Bool) (hc : Consistent ε) (p : ZMod k)
    (hs : Shape2323 ε p) {B : ℕ}
    (hra : ∀ q : ZMod k, Shape2323 ε q → outAt ε q 3 → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (res2323a G.deg q)).image tupleSet ∧
      t.size ≤ B)
    (hrb : ∀ q : ZMod k, Shape2323 ε q → inAt ε q 3 → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (res2323b G.deg q)).image tupleSet ∧
      t.size ≤ B) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ 4 * (topBound9 k w (aloneSet G dom ε).card G.E.card + B + 1) + 3 := by
  classical
  have hA : ∀ e ∈ aloneSet G dom ε, dom e.2 = dom e.1 + 1 :=
    fun e he => hdom e (aloneSet_subset ε he)
  have hs5 := shape2323_shift hk10 hs
  obtain ⟨⟨t0, hv0, he0, hs0⟩, ⟨t3, hv3, he3, hs3⟩⟩ :=
    exists_tops2323_value G dom hdom hrel hk10 ε hc p hs (hra p hs) (hrb p hs)
  obtain ⟨⟨t2, hv2, he2, hs2⟩, ⟨t1, hv1, he1, hs1⟩⟩ :=
    exists_tops2323_value G dom hdom hrel hk10 ε hc (p + ((5 : ℕ) : ZMod k)) hs5
      (hra _ hs5) (hrb _ hs5)
  rw [natCast_add_pos (s := 5) (t := 2) (u := 7) (by omega),
    natCast_add_pos (s := 5) (t := 5) (u := 0) (by omega),
    natCast_add_pos (s := 5) (t := 7) (u := 2) (by omega), Nat.cast_zero, add_zero] at he2
  rw [natCast_add_pos (s := 5) (t := 2) (u := 7) (by omega),
    natCast_add_pos (s := 5) (t := 5) (u := 0) (by omega),
    natCast_add_pos (s := 5) (t := 7) (u := 2) (by omega), Nat.cast_zero, add_zero] at he1
  have hne0 : ∀ b : ℕ, 0 < b → b < k → p ≠ p + (b : ZMod k) := by
    intro b hb0 hbk
    have := natCast_ne_of_lt (k := k) (a := 0) (b := b) (by omega) hbk (by omega) p
    rwa [Nat.cast_zero, add_zero] at this
  have hne : ∀ a b : ℕ, a < k → b < k → a ≠ b → p + (a : ZMod k) ≠ p + (b : ZMod k) :=
    fun a b ha hb hab => natCast_ne_of_lt ha hb hab p
  obtain ⟨t, hv, hex, hsz⟩ := exists_sum_tops4 hA G.deg
    (hne0 2 (by norm_num) (by omega)) (hne0 5 (by norm_num) (by omega))
    (hne0 7 (by norm_num) (by omega)) (hne 2 5 (by omega) (by omega) (by omega))
    (hne 2 7 (by omega) (by omega) (by omega)) (hne 5 7 (by omega) (by omega) (by omega))
    hv0 hv1 hv2 hv3 he0 he1 he2 he3
  exact ⟨t, hv, hex, by omega⟩

/-- Over ten positions, a consistent alone class read from a wrap valley whose three further valley
exits lie two, three, two and three apart, given a value of size at most `X` of the cycles of
every `Shape2323` reading, has a value of its cycles of size at most `X`: read from the wrap
valley, or from the valley three on, it is a `Shape2323` class. -/
theorem exists_fourValley10_2323_value_of_shapes (G : ChainGraph V (ZMod k) w)
    (dom : V → ZMod k) (hk10 : k = 10) (ε : ZMod k → Bool × Bool) (hc : Consistent ε)
    {q : ZMod k} (hw : WrapValley ε q) {b1 b2 b3 : ℕ}
    (hb : (b1 = 2 ∧ b2 = 5 ∧ b3 = 7) ∨ (b1 = 3 ∧ b2 = 5 ∧ b3 = 8))
    (hv1 : ValleyAt ε q b1) (hv2 : ValleyAt ε q b2) (hv3 : ValleyAt ε q b3)
    (hno : ∀ b : ℕ, 0 < b → b < k → b ≠ b1 → b ≠ b2 → b ≠ b3 → ¬ ValleyAt ε q b) {X : ℕ}
    (hshape : ∀ p : ZMod k, Shape2323 ε p → ∃ t : FVal (V × V),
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
  rcases hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · -- windows two, three, two and three from `q`
    have hF0 : FreeOn ε q 0 2 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b h0 (by omega) (by omega) (by omega) (by omega) hv)
    have hF1 : FreeOn ε q 2 5 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) (by omega) (by omega) (by omega) (by omega) hv)
    have hF2 : FreeOn ε q 5 7 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) (by omega) (by omega) (by omega) (by omega) hv)
    have hF3 : FreeOn ε q 7 10 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) (by omega) (by omega) (by omega) (by omega) hv)
    exact hshape q ⟨hF0, hF1, hF2, hF3, o0, o1, o2, o3, nb1, nb2, nb3,
      by rw [show (9 : ℕ) = k - 1 by omega]; exact nw⟩
  · -- windows three, two, three and two from `q`: the shape starts at `q + 3`
    have hF0 : FreeOn ε q 0 3 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b h0 (by omega) (by omega) (by omega) (by omega) hv)
    have hF1 : FreeOn ε q 3 5 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) (by omega) (by omega) (by omega) (by omega) hv)
    have hF2 : FreeOn ε q 5 8 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) (by omega) (by omega) (by omega) (by omega) hv)
    have hF3 : FreeOn ε q 8 k := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) hb (by omega) (by omega) (by omega) hv)
    have f0 : FreeOn ε (q + ((3 : ℕ) : ZMod k)) 0 2 := freeOn_shift hF1
    have f1 : FreeOn ε (q + ((3 : ℕ) : ZMod k)) 2 5 := by
      have := freeOn_shift_by hF2 (t := 3) (by norm_num)
      rwa [show 5 - 3 = 2 by omega, show 8 - 3 = 5 by omega] at this
    have f2 : FreeOn ε (q + ((3 : ℕ) : ZMod k)) 5 7 := by
      have := freeOn_shift_by hF3 (t := 3) (by norm_num)
      rwa [show 8 - 3 = 5 by omega, show k - 3 = 7 by omega] at this
    have f3 : FreeOn ε (q + ((3 : ℕ) : ZMod k)) 7 10 := by
      have := freeOn_wrap hF0 (t := 3) (by omega)
      rwa [show 0 + (k - 3) = 7 by omega, show 3 + (k - 3) = 10 by omega] at this
    exact hshape (q + ((3 : ℕ) : ZMod k)) ⟨f0, f1, f2, f3,
      (outAt_shift_wrap (by omega)).mpr o1, (outAt_shift_wrap (by omega)).mpr o2,
      (outAt_shift_wrap (by omega)).mpr o3, (outAt_shift_wrap (by omega)).mpr o0,
      fun h => nb2 ((outAt_shift_wrap (by omega)).mp h),
      fun h => nb3 ((outAt_shift_wrap (by omega)).mp h),
      fun h => nw (by rw [show k - 1 = 9 by omega]; exact (outAt_shift_wrap (by omega)).mp h),
      fun h => nb1 ((outAt_shift_wrap (by omega)).mp h)⟩

/-- Over ten positions, a consistent alone class read from a wrap valley whose three further valley
exits lie two, three, two and three apart, given values of size at most `B` of the residues of
every `Shape2323` reading, has a value of its cycles of size at most four per-top bounds plus
`B + 1` each, plus three. -/
theorem exists_fourValley10_2323_res_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk10 : k = 10) (ε : ZMod k → Bool × Bool) (hc : Consistent ε) {q : ZMod k}
    (hw : WrapValley ε q) {b1 b2 b3 : ℕ}
    (hb : (b1 = 2 ∧ b2 = 5 ∧ b3 = 7) ∨ (b1 = 3 ∧ b2 = 5 ∧ b3 = 8))
    (hv1 : ValleyAt ε q b1) (hv2 : ValleyAt ε q b2) (hv3 : ValleyAt ε q b3)
    (hno : ∀ b : ℕ, 0 < b → b < k → b ≠ b1 → b ≠ b2 → b ≠ b3 → ¬ ValleyAt ε q b) {B : ℕ}
    (hra : ∀ p : ZMod k, Shape2323 ε p → outAt ε p 3 → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (res2323a G.deg p)).image tupleSet ∧
      t.size ≤ B)
    (hrb : ∀ p : ZMod k, Shape2323 ε p → inAt ε p 3 → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (res2323b G.deg p)).image tupleSet ∧
      t.size ≤ B) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ 4 * (topBound9 k w (aloneSet G dom ε).card G.E.card + B + 1) + 3 :=
  exists_fourValley10_2323_value_of_shapes G dom hk10 ε hc hw hb hv1 hv2 hv3 hno
    (fun p hs => exists_shape2323_res_value G dom hdom hrel hk10 ε hc p hs hra hrb)

end CutValue

end BaseMonoidLattice
