/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.ThreeValleys10b

/-!
# Three valleys over ten positions with windows two, three and five long

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`, here `N w^4`. A four-cut top's plan whose flags charge some halves at their
far ends values all the top's cycles given a value of the cycles the flags leave
(`exists_top9_left_value`).

A class read from a valley `p` with windows two, three and five long (`Shape235`) is cut at its
valleys and once more at `p + 7`, so its four cuts lie two, three, two and three apart and each
cut's diagonal to the cut five on has both halves five long, every window at most three. Read by
the top among the four cuts: the top at `p` leaves, when the tuple at offset `3` is fat at its first
value alone, the cycles whose value at `p + 5` ranks below the one at `p + 2` (`res235a`); the top
at `p + 5` leaves, when the tuple at offset `8` is, those whose value at `p` ranks below the one at
`p + 7` (`res235c`); the top at `p + 7` leaves, when the tuple at offset `3` is fat at its second
value alone, all its cycles if the one at offset `6` is fat at its first, else those whose value at
`p + 2` ranks below the one at `p + 5` (`lo235d`); and the top at `p + 2` leaves cycles through its
left half when the tuple at offset `6` is fat at its first value alone, all of them if the one at
`3` is fat at its second, and through its right half when a tuple at offset `7` or `8` is fat at
its second value alone (`lo235b`). Given values of these the class has a value of its cycles
(`exists_shape235_res_value`), and so does every consistent class over ten positions read from a
wrap valley whose windows are two, three and five long in that cyclic order
(`exists_threeValley10_235_res_value`). Given instead a value of every `Shape235` reading's
cycles, so does every such class (`exists_threeValley10_235_value_of_shapes`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

variable {k : ℕ}

/-- A class over ten positions read from a valley `p` with free windows two, three and five long:
its exits at `p`, `p + 2` and `p + 5`, the tuples at offsets `1`, `4` and `9` not fat at their first
value alone. -/
def Shape235 (ε : ZMod k → Bool × Bool) (p : ZMod k) : Prop :=
  FreeOn ε p 0 2 ∧ FreeOn ε p 2 5 ∧ FreeOn ε p 5 10 ∧ outAt ε p 0 ∧ outAt ε p 2 ∧ outAt ε p 5 ∧
    ¬ outAt ε p 1 ∧ ¬ outAt ε p 4 ∧ ¬ outAt ε p 9

section Leftovers

variable {V : Type*} [LinearOrder V]

/-- The cycles of a `Shape235` class with their top among its four cuts at `p` whose value at
`p + 5` ranks below the one at `p + 2`. -/
def res235a (deg : V → ℕ) (p : ZMod k) (x : ZMod k → V) : Prop :=
  Below deg (x (p + ((2 : ℕ) : ZMod k))) (x p) ∧ Below deg (x (p + ((5 : ℕ) : ZMod k))) (x p) ∧
    Below deg (x (p + ((7 : ℕ) : ZMod k))) (x p) ∧
    Below deg (x (p + ((5 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k)))

instance (deg : V → ℕ) (p : ZMod k) : DecidablePred (res235a deg p) := fun x => by
  unfold res235a
  infer_instance

/-- The cycles of a `Shape235` class with their top among its four cuts at `p + 2` that its plan
leaves: through its left half when the tuple at offset `6` is fat at its first value alone, all of
them when the one at offset `3` is fat at its second value alone, else those whose value at `p + 7`
ranks below the one at `p + 5`; through its right half when a tuple at offset `7` or `8` is fat at
its second value alone, those whose value at `p + 7` ranks below the one at `p`. -/
def lo235b (ε : ZMod k → Bool × Bool) (deg : V → ℕ) (p : ZMod k) (x : ZMod k → V) : Prop :=
  Below deg (x (p + ((5 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
    Below deg (x (p + ((7 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
    Below deg (x p) (x (p + ((2 : ℕ) : ZMod k))) ∧
    ((outAt ε p 6 ∧ (inAt ε p 3 ∨
        Below deg (x (p + ((7 : ℕ) : ZMod k))) (x (p + ((5 : ℕ) : ZMod k))))) ∨
      ((inAt ε p 7 ∨ inAt ε p 8) ∧ Below deg (x (p + ((7 : ℕ) : ZMod k))) (x p)))

instance (ε : ZMod k → Bool × Bool) (deg : V → ℕ) (p : ZMod k) :
    DecidablePred (lo235b ε deg p) := fun x => by
  unfold lo235b
  infer_instance

/-- The cycles of a `Shape235` class with their top among its four cuts at `p + 5` whose value at
`p` ranks below the one at `p + 7`. -/
def res235c (deg : V → ℕ) (p : ZMod k) (x : ZMod k → V) : Prop :=
  Below deg (x (p + ((7 : ℕ) : ZMod k))) (x (p + ((5 : ℕ) : ZMod k))) ∧
    Below deg (x p) (x (p + ((5 : ℕ) : ZMod k))) ∧
    Below deg (x (p + ((2 : ℕ) : ZMod k))) (x (p + ((5 : ℕ) : ZMod k))) ∧
    Below deg (x p) (x (p + ((7 : ℕ) : ZMod k)))

instance (deg : V → ℕ) (p : ZMod k) : DecidablePred (res235c deg p) := fun x => by
  unfold res235c
  infer_instance

/-- The cycles of a `Shape235` class with their top among its four cuts at `p + 7` that its plan
leaves when the tuple at offset `3` is fat at its second value alone: all of them when the one at
offset `6` is fat at its first value alone, else those whose value at `p + 2` ranks below the one
at `p + 5`. -/
def lo235d (ε : ZMod k → Bool × Bool) (deg : V → ℕ) (p : ZMod k) (x : ZMod k → V) : Prop :=
  Below deg (x p) (x (p + ((7 : ℕ) : ZMod k))) ∧
    Below deg (x (p + ((2 : ℕ) : ZMod k))) (x (p + ((7 : ℕ) : ZMod k))) ∧
    Below deg (x (p + ((5 : ℕ) : ZMod k))) (x (p + ((7 : ℕ) : ZMod k))) ∧
    (outAt ε p 6 ∨ Below deg (x (p + ((2 : ℕ) : ZMod k))) (x (p + ((5 : ℕ) : ZMod k))))

instance (ε : ZMod k → Bool × Bool) (deg : V → ℕ) (p : ZMod k) :
    DecidablePred (lo235d ε deg p) := fun x => by
  unfold lo235d
  infer_instance

end Leftovers

variable {V : Type*} [LinearOrder V] [Fintype V] {w : ℕ} [NeZero k]

/-- A four-cut top's plan with flags `l2` and `r2`, given a value of size at most `B` of the top's
cycles that the flags' far-end ranks leave, values all the top's cycles at size at most `topBound9`
plus `B + 1`. -/
theorem exists_top9_left_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (ε : ZMod k → Bool × Bool) (q : ZMod k) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hm : a + b + c < k) (hMa : a ≤ 3) (hMb : b ≤ 3) (hMc : c ≤ 3) (hMd : k - (a + b + c) ≤ 3)
    (hL5 : a + b ≤ 5) (hR5 : k - (a + b) ≤ 5)
    (hf0 : FreeOn ε q 0 a) (hf1 : FreeOn ε q a (a + b)) (hf2 : FreeOn ε q (a + b) (a + b + c))
    (hf3 : FreeOn ε q (a + b + c) k) (l2 r2 : Bool)
    (hL : cond l2 (∀ j : ℕ, j + 1 < a → ¬ inAt ε q j)
      (∀ j : ℕ, 1 ≤ j → j < b → ¬ outAt ε q (a + j)))
    (hR : cond r2 (∀ j : ℕ, 1 ≤ j → j < k - (a + b + c) → ¬ outAt ε q (a + b + c + j))
      (∀ j : ℕ, j + 1 < c → ¬ inAt ε q (a + b + j)))
    (L : (ZMod k → V) → Prop) [DecidablePred L]
    (hLP : ∀ x, L x → Below G.deg (x (q + (a : ZMod k))) (x q) ∧
      Below G.deg (x (q + ((a + b : ℕ) : ZMod k))) (x q) ∧
      Below G.deg (x (q + ((a + b + c : ℕ) : ZMod k))) (x q))
    (hLiff : ∀ x ∈ cycles dom (aloneSet G dom ε), Below G.deg (x (q + (a : ZMod k))) (x q) →
      Below G.deg (x (q + ((a + b : ℕ) : ZMod k))) (x q) →
      Below G.deg (x (q + ((a + b + c : ℕ) : ZMod k))) (x q) →
      (L x ↔ ¬ ((l2 = true →
          Below G.deg (x (q + (a : ZMod k))) (x (q + ((a + b : ℕ) : ZMod k)))) ∧
        (r2 = true → Below G.deg (x (q + ((a + b + c : ℕ) : ZMod k)))
          (x (q + ((a + b : ℕ) : ZMod k)))))))
    {B : ℕ} (hval : ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter L).image tupleSet ∧ t.size ≤ B) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        Below G.deg (x (q + (a : ZMod k))) (x q) ∧
        Below G.deg (x (q + ((a + b : ℕ) : ZMod k))) (x q) ∧
        Below G.deg (x (q + ((a + b + c : ℕ) : ZMod k))) (x q))).image tupleSet ∧
      t.size ≤ topBound9 k w (aloneSet G dom ε).card G.E.card + B + 1 := by
  classical
  have hA : ∀ e ∈ aloneSet G dom ε, dom e.2 = dom e.1 + 1 :=
    fun e he => hdom e (aloneSet_subset ε he)
  obtain ⟨tc, hvc, hec, hsc⟩ := exists_top9_value G dom hdom hrel ε q ha hb hc hm hMa hMb hMc
    hMd hL5 hR5 hf0 hf1 hf2 hf3 l2 r2 hL hR
  obtain ⟨tr, hvr, her, hsr⟩ := hval
  obtain ⟨u, hvu, heu, hsu⟩ := exists_filter_split hA
    (fun x => Below G.deg (x (q + (a : ZMod k))) (x q) ∧
      Below G.deg (x (q + ((a + b : ℕ) : ZMod k))) (x q) ∧
      Below G.deg (x (q + ((a + b + c : ℕ) : ZMod k))) (x q))
    (fun x => Below G.deg (x (q + (a : ZMod k))) (x q) ∧
      Below G.deg (x (q + ((a + b : ℕ) : ZMod k))) (x q) ∧
      Below G.deg (x (q + ((a + b + c : ℕ) : ZMod k))) (x q) ∧
      (l2 = true → Below G.deg (x (q + (a : ZMod k))) (x (q + ((a + b : ℕ) : ZMod k)))) ∧
      (r2 = true → Below G.deg (x (q + ((a + b + c : ℕ) : ZMod k)))
        (x (q + ((a + b : ℕ) : ZMod k)))))
    L (fun x h => ⟨h.1, h.2.1, h.2.2.1⟩) hLP
    (fun x hx h => by
      by_cases hf : (l2 = true →
          Below G.deg (x (q + (a : ZMod k))) (x (q + ((a + b : ℕ) : ZMod k)))) ∧
          (r2 = true → Below G.deg (x (q + ((a + b + c : ℕ) : ZMod k)))
            (x (q + ((a + b : ℕ) : ZMod k))))
      · exact Or.inl ⟨h.1, h.2.1, h.2.2, hf.1, hf.2⟩
      · exact Or.inr ((hLiff x hx h.1 h.2.1 h.2.2).mpr hf))
    (fun x hx hR hS => (hLiff x hx hR.1 hR.2.1 hR.2.2.1).mp hS ⟨hR.2.2.2.1, hR.2.2.2.2⟩)
    hvc hvr hec her
  exact ⟨u, hvu, heu, by omega⟩

/-- A `Shape235` class over ten positions, given values of size at most `B` of the leftovers of its
four tops, has a value of its cycles of size at most four per-top bounds plus `B + 1` each, plus
three. -/
theorem exists_shape235_res_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk10 : k = 10) (ε : ZMod k → Bool × Bool) (hc : Consistent ε) (p : ZMod k)
    (hs : Shape235 ε p) {B : ℕ}
    (hra : outAt ε p 3 → ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (res235a G.deg p)).image tupleSet ∧
      t.size ≤ B)
    (hrb : outAt ε p 6 ∨ inAt ε p 7 ∨ inAt ε p 8 → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (lo235b ε G.deg p)).image tupleSet ∧
      t.size ≤ B)
    (hrc : outAt ε p 8 → ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (res235c G.deg p)).image tupleSet ∧
      t.size ≤ B)
    (hrd : inAt ε p 3 → ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (lo235d ε G.deg p)).image tupleSet ∧
      t.size ≤ B) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ 4 * (topBound9 k w (aloneSet G dom ε).card G.E.card + B + 1) + 3 := by
  classical
  obtain ⟨hf0, hf1, hf2, o0, o2, o5, n1, n4, n9⟩ := hs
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
  have hf2k : FreeOn ε p 5 k := fun a b h1 h2 h3 => hf2 a b h1 h2 (by omega)
  have hf57 : FreeOn ε p 5 7 := hf2.mono (le_refl _) (by norm_num)
  have hf7 : FreeOn ε p 7 10 := hf2.mono (by norm_num) (le_refl _)
  have hf7k : FreeOn ε p 7 k := fun a b h1 h2 h3 => hf7 a b h1 h2 (by omega)
  have hfalse : ∀ P : Prop, (false = true → P) := fun P h => absurd h (by decide)
  set T := topBound9 k w (aloneSet G dom ε).card G.E.card with hT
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
        Below G.deg (x (p + ((5 : ℕ) : ZMod k))) (x p) ∧
        Below G.deg (x (p + ((7 : ℕ) : ZMod k))) (x p))).image tupleSet ∧
      t.size ≤ T + B + 1 := by
    have hR0 : cond false (∀ j : ℕ, 1 ≤ j → j < k - (2 + 3 + 2) →
        ¬ outAt ε p (2 + 3 + 2 + j)) (∀ j : ℕ, j + 1 < 2 → ¬ inAt ε p (2 + 3 + j)) := by
      change ∀ j : ℕ, j + 1 < 2 → ¬ inAt ε p (2 + 3 + j)
      intro j hj
      obtain rfl : j = 0 := by omega
      exact hnin 5 o5
    by_cases h3 : outAt ε p 3
    · obtain ⟨u, hvu, heu, hsu⟩ := exists_top9_left_value G dom hdom hrel ε p (a := 2) (b := 3)
        (c := 2) (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num)
        (by norm_num) (by omega) (by norm_num) (by omega) hf0 hf1 hf57 hf7k true false
        (by
          change ∀ j : ℕ, j + 1 < 2 → ¬ inAt ε p j
          intro j hj
          obtain rfl : j = 0 := by omega
          exact hnin 0 o0)
        hR0 (res235a G.deg p)
        (fun x h => by
          obtain ⟨h1', h2', h3', -⟩ := h
          exact ⟨h1', h2', h3'⟩)
        (fun x hx h1' h2' h3' => by
          unfold res235a
          constructor
          · rintro ⟨-, -, -, h⟩ ⟨hl, -⟩
            exact below_asymm (hl rfl) h
          · intro hn
            exact ⟨h1', h2', h3', hnb x hx _ _ (hne 2 5 (by omega) (by omega) (by omega))
              (fun h => hn ⟨fun _ => h, hfalse _⟩)⟩)
        (hra h3)
      exact ⟨u, hvu, heu, hsu⟩
    · obtain ⟨tc, hvc, hec, hsc⟩ := exists_top9_value G dom hdom hrel ε p (a := 2) (b := 3)
        (c := 2) (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num)
        (by norm_num) (by omega) (by norm_num) (by omega) hf0 hf1 hf57 hf7k false false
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
  -- the top at `p + 2`
  have g0 : FreeOn ε (p + ((2 : ℕ) : ZMod k)) 0 3 := freeOn_shift hf1
  have g1 : FreeOn ε (p + ((2 : ℕ) : ZMod k)) 3 8 := by
    have := freeOn_shift_by hf2k (t := 2) (by norm_num)
    rwa [show 5 - 2 = 3 by omega, show k - 2 = 8 by omega] at this
  have g3 : FreeOn ε (p + ((2 : ℕ) : ZMod k)) 8 k := by
    have := freeOn_wrap hf0 (t := 2) (by omega)
    rwa [show 0 + (k - 2) = 8 by omega, show 2 + (k - 2) = k by omega] at this
  have hcast2 : ∀ x : ZMod k → V,
      x (p + ((2 : ℕ) : ZMod k) + ((3 : ℕ) : ZMod k)) = x (p + ((5 : ℕ) : ZMod k)) ∧
      x (p + ((2 : ℕ) : ZMod k) + ((3 + 2 : ℕ) : ZMod k)) = x (p + ((7 : ℕ) : ZMod k)) ∧
      x (p + ((2 : ℕ) : ZMod k) + ((3 + 2 + 3 : ℕ) : ZMod k)) = x p := by
    intro x
    refine ⟨by rw [natCast_add_pos (s := 2) (t := 3) (u := 5) (by omega)],
      by rw [natCast_add_pos (s := 2) (t := 3 + 2) (u := 7) (by omega)], ?_⟩
    rw [natCast_add_pos (s := 2) (t := 3 + 2 + 3) (u := 0) (by omega), Nat.cast_zero, add_zero]
  have hP2 : ∀ x, lo235b ε G.deg p x →
      Below G.deg (x (p + ((2 : ℕ) : ZMod k) + ((3 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
      Below G.deg (x (p + ((2 : ℕ) : ZMod k) + ((3 + 2 : ℕ) : ZMod k)))
        (x (p + ((2 : ℕ) : ZMod k))) ∧
      Below G.deg (x (p + ((2 : ℕ) : ZMod k) + ((3 + 2 + 3 : ℕ) : ZMod k)))
        (x (p + ((2 : ℕ) : ZMod k))) := by
    intro x h
    obtain ⟨c1, c2, c3⟩ := hcast2 x
    rw [c1, c2, c3]
    obtain ⟨h1', h2', h3', -⟩ := h
    exact ⟨h1', h2', h3'⟩
  have hL2t : ¬ inAt ε p 3 → ∀ j : ℕ, j + 1 < 3 → ¬ inAt ε (p + ((2 : ℕ) : ZMod k)) j := by
    intro h j hj
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact hsi 2 0 (hnin 2 o2)
    · exact hsi 2 1 h
  have hR2t : ∀ j : ℕ, 1 ≤ j → j < k - (3 + 2 + 3) →
      ¬ outAt ε (p + ((2 : ℕ) : ZMod k)) (3 + 2 + 3 + j) := by
    intro j hj1 hj
    obtain rfl : j = 1 := by omega
    exact hso 2 (3 + 2 + 3 + 1)
      (by rw [show 2 + (3 + 2 + 3 + 1) = 1 + k by omega]; exact hwo 1 n1)
  have h75 : p + ((7 : ℕ) : ZMod k) ≠ p + ((5 : ℕ) : ZMod k) :=
    hne 7 5 (by omega) (by omega) (by omega)
  have h70 : p + ((7 : ℕ) : ZMod k) ≠ p := (hne0 7 (by norm_num) (by omega)).symm
  have hout2 : ∀ (u : FVal (V × V)), u.Valid (fun e : V × V => dom e.1) →
      u.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        Below G.deg (x (p + ((2 : ℕ) : ZMod k) + ((3 : ℕ) : ZMod k)))
          (x (p + ((2 : ℕ) : ZMod k))) ∧
        Below G.deg (x (p + ((2 : ℕ) : ZMod k) + ((3 + 2 : ℕ) : ZMod k)))
          (x (p + ((2 : ℕ) : ZMod k))) ∧
        Below G.deg (x (p + ((2 : ℕ) : ZMod k) + ((3 + 2 + 3 : ℕ) : ZMod k)))
          (x (p + ((2 : ℕ) : ZMod k))))).image tupleSet →
      u.size ≤ T + B + 1 → ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        Below G.deg (x (p + ((5 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
        Below G.deg (x (p + ((7 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
        Below G.deg (x p) (x (p + ((2 : ℕ) : ZMod k))))).image tupleSet ∧
      t.size ≤ T + B + 1 := by
    intro u hvu heu hsu
    rw [natCast_add_pos (s := 2) (t := 3) (u := 5) (by omega),
      natCast_add_pos (s := 2) (t := 3 + 2) (u := 7) (by omega),
      natCast_add_pos (s := 2) (t := 3 + 2 + 3) (u := 0) (by omega), Nat.cast_zero,
      add_zero] at heu
    exact ⟨u, hvu, heu, hsu⟩
  obtain ⟨t1, hv1, he1, hs1⟩ : ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        Below G.deg (x (p + ((5 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
        Below G.deg (x (p + ((7 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
        Below G.deg (x p) (x (p + ((2 : ℕ) : ZMod k))))).image tupleSet ∧
      t.size ≤ T + B + 1 := by
    by_cases h6 : outAt ε p 6
    · by_cases h3 : inAt ε p 3
      · -- no plan: the leftover is every cycle of the top
        obtain ⟨tr, hvr, her, hsr⟩ := hrb (Or.inl h6)
        refine ⟨tr, hvr, ?_, by omega⟩
        rw [her]
        congr 1
        apply Finset.filter_congr
        intro x _
        unfold lo235b
        exact ⟨fun ⟨h1', h2', h3', _⟩ => ⟨h1', h2', h3'⟩,
          fun ⟨h1', h2', h3'⟩ => ⟨h1', h2', h3', Or.inl ⟨h6, Or.inl h3⟩⟩⟩
      · by_cases h78 : inAt ε p 7 ∨ inAt ε p 8
        · -- both halves charged at their far ends
          obtain ⟨u, hvu, heu, hsu⟩ := exists_top9_left_value G dom hdom hrel ε
            (p + ((2 : ℕ) : ZMod k)) (a := 3) (b := 2) (c := 3) (by norm_num) (by norm_num)
            (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by omega)
            (by norm_num) (by omega) g0 (g1.mono (le_refl _) (by norm_num))
            (g1.mono (by norm_num) (le_refl _)) g3 true true (hL2t h3) hR2t
            (lo235b ε G.deg p) hP2
            (fun x hx => by
              obtain ⟨c1, c2, c3⟩ := hcast2 x
              rw [c1, c2, c3]
              intro h1' h2' h3'
              unfold lo235b
              constructor
              · rintro ⟨-, -, -, hor⟩ ⟨hl, hr⟩
                rcases hor with ⟨-, h | h⟩ | ⟨-, h⟩
                · exact h3 h
                · exact below_asymm (hl rfl) h
                · exact below_asymm (hr rfl) h
              · intro hn
                refine ⟨h1', h2', h3', ?_⟩
                by_cases hb : Below G.deg (x (p + ((7 : ℕ) : ZMod k)))
                    (x (p + ((5 : ℕ) : ZMod k)))
                · exact Or.inl ⟨h6, Or.inr hb⟩
                · by_cases hb' : Below G.deg (x (p + ((7 : ℕ) : ZMod k))) (x p)
                  · exact Or.inr ⟨h78, hb'⟩
                  · exact (hn ⟨fun _ => hnb x hx _ _ h75 hb,
                      fun _ => hnb x hx _ _ h70 hb'⟩).elim)
            (hrb (Or.inl h6))
          exact hout2 u hvu heu hsu
        · -- the left half charged at its far end
          rw [not_or] at h78
          obtain ⟨u, hvu, heu, hsu⟩ := exists_top9_left_value G dom hdom hrel ε
            (p + ((2 : ℕ) : ZMod k)) (a := 3) (b := 2) (c := 3) (by norm_num) (by norm_num)
            (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by omega)
            (by norm_num) (by omega) g0 (g1.mono (le_refl _) (by norm_num))
            (g1.mono (by norm_num) (le_refl _)) g3 true false (hL2t h3)
            (by
              change ∀ j : ℕ, j + 1 < 3 → ¬ inAt ε (p + ((2 : ℕ) : ZMod k)) (3 + 2 + j)
              intro j hj
              rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
              · exact hsi 2 (3 + 2 + 0) h78.1
              · exact hsi 2 (3 + 2 + 1) h78.2)
            (lo235b ε G.deg p) hP2
            (fun x hx => by
              obtain ⟨c1, c2, c3⟩ := hcast2 x
              rw [c1, c2, c3]
              intro h1' h2' h3'
              unfold lo235b
              constructor
              · rintro ⟨-, -, -, hor⟩ ⟨hl, -⟩
                rcases hor with ⟨-, h | h⟩ | ⟨h | h, -⟩
                · exact h3 h
                · exact below_asymm (hl rfl) h
                · exact h78.1 h
                · exact h78.2 h
              · intro hn
                exact ⟨h1', h2', h3', Or.inl ⟨h6, Or.inr (hnb x hx _ _ h75.symm
                  (fun h => hn ⟨fun _ => h, hfalse _⟩))⟩⟩)
            (hrb (Or.inl h6))
          exact hout2 u hvu heu hsu
    · by_cases h78 : inAt ε p 7 ∨ inAt ε p 8
      · -- the right half charged at its far end
        obtain ⟨u, hvu, heu, hsu⟩ := exists_top9_left_value G dom hdom hrel ε
          (p + ((2 : ℕ) : ZMod k)) (a := 3) (b := 2) (c := 3) (by norm_num) (by norm_num)
          (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by omega)
          (by norm_num) (by omega) g0 (g1.mono (le_refl _) (by norm_num))
          (g1.mono (by norm_num) (le_refl _)) g3 false true
          (by
            change ∀ j : ℕ, 1 ≤ j → j < 2 → ¬ outAt ε (p + ((2 : ℕ) : ZMod k)) (3 + j)
            intro j hj1 hj
            obtain rfl : j = 1 := by omega
            exact hso 2 (3 + 1) h6)
          hR2t (lo235b ε G.deg p) hP2
          (fun x hx => by
            obtain ⟨c1, c2, c3⟩ := hcast2 x
            rw [c1, c2, c3]
            intro h1' h2' h3'
            unfold lo235b
            constructor
            · rintro ⟨-, -, -, hor⟩ ⟨-, hr⟩
              rcases hor with ⟨h, -⟩ | ⟨-, h⟩
              · exact h6 h
              · exact below_asymm (hr rfl) h
            · intro hn
              exact ⟨h1', h2', h3', Or.inr ⟨h78, hnb x hx _ _ h70.symm
                (fun h => hn ⟨hfalse _, fun _ => h⟩)⟩⟩)
          (hrb (Or.inr h78))
        exact hout2 u hvu heu hsu
      · -- both halves charged at the top
        rw [not_or] at h78
        obtain ⟨tc, hvc, hec, hsc⟩ := exists_top9_value G dom hdom hrel ε
          (p + ((2 : ℕ) : ZMod k)) (a := 3) (b := 2) (c := 3) (by norm_num) (by norm_num)
          (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by omega)
          (by norm_num) (by omega) g0 (g1.mono (le_refl _) (by norm_num))
          (g1.mono (by norm_num) (le_refl _)) g3 false false
          (by
            change ∀ j : ℕ, 1 ≤ j → j < 2 → ¬ outAt ε (p + ((2 : ℕ) : ZMod k)) (3 + j)
            intro j hj1 hj
            obtain rfl : j = 1 := by omega
            exact hso 2 (3 + 1) h6)
          (by
            change ∀ j : ℕ, j + 1 < 3 → ¬ inAt ε (p + ((2 : ℕ) : ZMod k)) (3 + 2 + j)
            intro j hj
            rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
            · exact hsi 2 (3 + 2 + 0) h78.1
            · exact hsi 2 (3 + 2 + 1) h78.2)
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
  -- the top at `p + 5`
  have f50 : FreeOn ε (p + ((5 : ℕ) : ZMod k)) 0 5 := freeOn_shift hf2
  have f52 : FreeOn ε (p + ((5 : ℕ) : ZMod k)) (2 + 3) (2 + 3 + 2) := by
    have := freeOn_wrap hf0 (t := 5) (by omega)
    rwa [show 0 + (k - 5) = 2 + 3 by omega, show 2 + (k - 5) = 2 + 3 + 2 by omega] at this
  have f53 : FreeOn ε (p + ((5 : ℕ) : ZMod k)) (2 + 3 + 2) k := by
    have := freeOn_wrap hf1 (t := 5) (by omega)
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
    · obtain ⟨u, hvu, heu, hsu⟩ := exists_top9_left_value G dom hdom hrel ε
        (p + ((5 : ℕ) : ZMod k)) (a := 2) (b := 3) (c := 2) (by norm_num) (by norm_num)
        (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by omega)
        (by norm_num) (by omega) (f50.mono (le_refl _) (by norm_num))
        (f50.mono (by norm_num) (le_refl _)) f52 f53 true false
        (by
          change ∀ j : ℕ, j + 1 < 2 → ¬ inAt ε (p + ((5 : ℕ) : ZMod k)) j
          intro j hj
          obtain rfl : j = 0 := by omega
          exact hsi 5 0 (hnin 5 o5))
        hR5 (res235c G.deg p)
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
          unfold res235c
          constructor
          · rintro ⟨-, -, -, h⟩ ⟨hl, -⟩
            exact below_asymm (hl rfl) h
          · intro hn
            exact ⟨h1', h2', h3', hnb x hx _ _ h70 (fun h => hn ⟨fun _ => h, hfalse _⟩)⟩)
        (hrc h8)
      rw [natCast_add_pos (s := 5) (t := 2) (u := 7) (by omega),
        natCast_add_pos (s := 5) (t := 2 + 3) (u := 0) (by omega),
        natCast_add_pos (s := 5) (t := 2 + 3 + 2) (u := 2) (by omega), Nat.cast_zero,
        add_zero] at heu
      exact ⟨u, hvu, heu, hsu⟩
    · obtain ⟨tc, hvc, hec, hsc⟩ := exists_top9_value G dom hdom hrel ε
        (p + ((5 : ℕ) : ZMod k)) (a := 2) (b := 3) (c := 2) (by norm_num) (by norm_num)
        (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by omega)
        (by norm_num) (by omega) (f50.mono (le_refl _) (by norm_num))
        (f50.mono (by norm_num) (le_refl _)) f52 f53 false false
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
  have f70 : FreeOn ε (p + ((7 : ℕ) : ZMod k)) 0 3 := freeOn_shift hf7
  have f71 : FreeOn ε (p + ((7 : ℕ) : ZMod k)) 3 (3 + 2) := by
    have := freeOn_wrap hf0 (t := 7) (by omega)
    rwa [show 0 + (k - 7) = 3 by omega, show 2 + (k - 7) = 3 + 2 by omega] at this
  have f72 : FreeOn ε (p + ((7 : ℕ) : ZMod k)) (3 + 2) (3 + 2 + 3) := by
    have := freeOn_wrap hf1 (t := 7) (by omega)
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
    · by_cases h6 : outAt ε p 6
      · obtain ⟨tr, hvr, her, hsr⟩ := hrd h3
        refine ⟨tr, hvr, ?_, by omega⟩
        rw [her]
        congr 1
        apply Finset.filter_congr
        intro x _
        unfold lo235d
        exact ⟨fun ⟨h1', h2', h3', _⟩ => ⟨h1', h2', h3'⟩,
          fun ⟨h1', h2', h3'⟩ => ⟨h1', h2', h3', Or.inl h6⟩⟩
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
              (by rw [show 7 + (3 + 2 + 3 + 1) = 6 + k by omega]; exact hwo 6 h6))
          (lo235d ε G.deg p)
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
            unfold lo235d
            constructor
            · rintro ⟨-, -, -, hor⟩ ⟨-, hr⟩
              rcases hor with h | h
              · exact h6 h
              · exact below_asymm (hr rfl) h
            · intro hn
              exact ⟨h1', h2', h3', Or.inr (hnb x hx _ _ (hne 5 2 (by omega) (by omega)
                (by omega)) (fun h => hn ⟨hfalse _, fun _ => h⟩))⟩)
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
    (hne0 7 (by norm_num) (by omega)) (hne 2 5 (by omega) (by omega) (by omega))
    (hne 2 7 (by omega) (by omega) (by omega)) (hne 5 7 (by omega) (by omega) (by omega))
    hv0 hv1 hv2 hv3 he0 he1 he2 he3
  exact ⟨t, hv, hex, by omega⟩

/-- Over ten positions, a consistent alone class read from a wrap valley with two further valley
exits and no other, its windows two, three and five long in that cyclic order, given a value of
size at most `X` of the cycles of every `Shape235` reading, has a value of its cycles of size at
most `X`: rebased at the valley that starts its two-long window it is a `Shape235` class. -/
theorem exists_threeValley10_235_value_of_shapes (G : ChainGraph V (ZMod k) w)
    (dom : V → ZMod k) (hk10 : k = 10) (ε : ZMod k → Bool × Bool) (hc : Consistent ε)
    {q : ZMod k} (hw : WrapValley ε q) {b1 b2 : ℕ}
    (hb : (b1 = 2 ∧ b2 = 5) ∨ (b1 = 3 ∧ b2 = 8) ∨ (b1 = 5 ∧ b2 = 7))
    (hv1 : ValleyAt ε q b1) (hv2 : ValleyAt ε q b2)
    (hno : ∀ b : ℕ, 0 < b → b < k → b ≠ b1 → b ≠ b2 → ¬ ValleyAt ε q b) {X : ℕ}
    (hshape : ∀ p : ZMod k, Shape235 ε p → ∃ t : FVal (V × V),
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
  · -- windows two, three and five from `q`
    have hF0 : FreeOn ε q 0 2 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b h0 (by omega) (by omega) (by omega) hv)
    have hF1 : FreeOn ε q 2 5 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) (by omega) (by omega) (by omega) hv)
    have hF2 : FreeOn ε q 5 10 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) (by omega) (by omega) (by omega) hv)
    exact hshape q ⟨hF0, hF1, hF2, o0, o1, o2, nb1, nb2,
      by rw [show (9 : ℕ) = k - 1 by omega]; exact nw⟩
  · -- windows three, five and two from `q`: the shape starts at `q + 8`
    have hF0 : FreeOn ε q 0 3 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b h0 (by omega) (by omega) (by omega) hv)
    have hF1 : FreeOn ε q 3 8 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) (by omega) (by omega) (by omega) hv)
    have hF2 : FreeOn ε q 8 k := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) hb (by omega) (by omega) hv)
    have f0 : FreeOn ε (q + ((8 : ℕ) : ZMod k)) 0 2 := by
      have := freeOn_shift hF2
      rwa [show k - 8 = 2 by omega] at this
    have f1 : FreeOn ε (q + ((8 : ℕ) : ZMod k)) 2 5 := by
      have := freeOn_wrap hF0 (t := 8) (by omega)
      rwa [show 0 + (k - 8) = 2 by omega, show 3 + (k - 8) = 5 by omega] at this
    have f2 : FreeOn ε (q + ((8 : ℕ) : ZMod k)) 5 10 := by
      have := freeOn_wrap hF1 (t := 8) (by omega)
      rwa [show 3 + (k - 8) = 5 by omega, show 8 + (k - 8) = 10 by omega] at this
    exact hshape (q + ((8 : ℕ) : ZMod k)) ⟨f0, f1, f2, (outAt_shift_wrap (by omega)).mpr o2,
      (outAt_shift_wrap (by omega)).mpr o0, (outAt_shift_wrap (by omega)).mpr o1,
      fun h => nw (by rw [show k - 1 = 9 by omega]; exact (outAt_shift_wrap (by omega)).mp h),
      fun h => nb1 ((outAt_shift_wrap (by omega)).mp h),
      fun h => nb2 ((outAt_shift_wrap (by omega)).mp h)⟩
  · -- windows five, two and three from `q`: the shape starts at `q + 5`
    have hF0 : FreeOn ε q 0 5 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b h0 (by omega) (by omega) (by omega) hv)
    have hF1 : FreeOn ε q 5 7 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) (by omega) (by omega) (by omega) hv)
    have hF2 : FreeOn ε q 7 k := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) hb (by omega) (by omega) hv)
    have f0 : FreeOn ε (q + ((5 : ℕ) : ZMod k)) 0 2 := freeOn_shift hF1
    have f1 : FreeOn ε (q + ((5 : ℕ) : ZMod k)) 2 5 := by
      have := freeOn_shift_by hF2 (t := 5) (by norm_num)
      rwa [show 7 - 5 = 2 by omega, show k - 5 = 5 by omega] at this
    have f2 : FreeOn ε (q + ((5 : ℕ) : ZMod k)) 5 10 := by
      have := freeOn_wrap hF0 (t := 5) (by omega)
      rwa [show 0 + (k - 5) = 5 by omega, show 5 + (k - 5) = 10 by omega] at this
    exact hshape (q + ((5 : ℕ) : ZMod k)) ⟨f0, f1, f2, (outAt_shift_wrap (by omega)).mpr o1,
      (outAt_shift_wrap (by omega)).mpr o2, (outAt_shift_wrap (by omega)).mpr o0,
      fun h => nb2 ((outAt_shift_wrap (by omega)).mp h),
      fun h => nw (by rw [show k - 1 = 9 by omega]; exact (outAt_shift_wrap (by omega)).mp h),
      fun h => nb1 ((outAt_shift_wrap (by omega)).mp h)⟩

/-- Over ten positions, a consistent alone class read from a wrap valley with two further valley
exits and no other, its windows two, three and five long in that cyclic order, given values of
size at most `B` of the leftovers of every `Shape235` reading, has a value of its cycles of size at
most four per-top bounds plus `B + 1` each, plus three. -/
theorem exists_threeValley10_235_res_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk10 : k = 10) (ε : ZMod k → Bool × Bool) (hc : Consistent ε) {q : ZMod k}
    (hw : WrapValley ε q) {b1 b2 : ℕ}
    (hb : (b1 = 2 ∧ b2 = 5) ∨ (b1 = 3 ∧ b2 = 8) ∨ (b1 = 5 ∧ b2 = 7))
    (hv1 : ValleyAt ε q b1) (hv2 : ValleyAt ε q b2)
    (hno : ∀ b : ℕ, 0 < b → b < k → b ≠ b1 → b ≠ b2 → ¬ ValleyAt ε q b) {B : ℕ}
    (hra : ∀ p : ZMod k, Shape235 ε p → outAt ε p 3 → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (res235a G.deg p)).image tupleSet ∧
      t.size ≤ B)
    (hrb : ∀ p : ZMod k, Shape235 ε p → outAt ε p 6 ∨ inAt ε p 7 ∨ inAt ε p 8 →
      ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (lo235b ε G.deg p)).image tupleSet ∧
      t.size ≤ B)
    (hrc : ∀ p : ZMod k, Shape235 ε p → outAt ε p 8 → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (res235c G.deg p)).image tupleSet ∧
      t.size ≤ B)
    (hrd : ∀ p : ZMod k, Shape235 ε p → inAt ε p 3 → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (lo235d ε G.deg p)).image tupleSet ∧
      t.size ≤ B) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ 4 * (topBound9 k w (aloneSet G dom ε).card G.E.card + B + 1) + 3 :=
  exists_threeValley10_235_value_of_shapes G dom hk10 ε hc hw hb hv1 hv2 hno
    (fun p hs => exists_shape235_res_value G dom hdom hrel hk10 ε hc p hs (hra p hs) (hrb p hs)
      (hrc p hs) (hrd p hs))

end CutValue

end BaseMonoidLattice
