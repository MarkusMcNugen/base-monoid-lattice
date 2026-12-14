/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.ThreeValleys9b

/-!
# Three valleys over nine positions, windows two, two and five

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`, here `N w^4`. A class read from a valley `p` with free windows two, two and
five long (`Shape225`), cut at its three valleys and two places into the five-long window, has the
four cut values' tops charged at the top except at the top `p + 2`, whose first half meets a corner
when the tuple at offset `5` is fat at its first value alone and whose second half meets one when
the tuple at `6` or `7` is fat at its second value alone, and the top `p + 4`, whose first half
meets one when the tuple at `7` is fat at its first value alone. Those halves are charged at their
far ends, and the cycles left are the residues (`res225a`, `res225b`). Given values of them the
class has a value of its cycles (`exists_shape225_res_value`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

variable {k : ℕ}

/-- A class over nine positions read from a valley `p` with free windows two, two and five long:
valley exits at `0`, `2` and `4`, the tuples just before them not fat at their first value alone. -/
def Shape225 (ε : ZMod k → Bool × Bool) (p : ZMod k) : Prop :=
  FreeOn ε p 0 2 ∧ FreeOn ε p 2 4 ∧ FreeOn ε p 4 9 ∧ outAt ε p 0 ∧ outAt ε p 2 ∧
    outAt ε p 4 ∧ ¬ outAt ε p 1 ∧ ¬ outAt ε p 3 ∧ ¬ outAt ε p 8

section Residues

variable {V : Type*} [LinearOrder V]

/-- The cycles of a `Shape225` class with their top among the four cuts at `p + 2` whose value at
`p + 6` ranks below the one at `p + 4` while the tuple at offset `5` is fat at its first value
alone, or below the one at `p` while the tuple at `6` or `7` is fat at its second value alone. -/
def res225a (deg : V → ℕ) (ε : ZMod k → Bool × Bool) (p : ZMod k) (x : ZMod k → V) : Prop :=
  Below deg (x (p + ((4 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
    Below deg (x (p + ((6 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
    Below deg (x p) (x (p + ((2 : ℕ) : ZMod k))) ∧
    ((outAt ε p 5 ∧ Below deg (x (p + ((6 : ℕ) : ZMod k))) (x (p + ((4 : ℕ) : ZMod k)))) ∨
      ((inAt ε p 6 ∨ inAt ε p 7) ∧ Below deg (x (p + ((6 : ℕ) : ZMod k))) (x p)))

instance (deg : V → ℕ) (ε : ZMod k → Bool × Bool) (p : ZMod k) :
    DecidablePred (res225a deg ε p) := fun x => by
  unfold res225a
  infer_instance

end Residues

variable {V : Type*} [LinearOrder V] [Fintype V] {w : ℕ} [NeZero k]

/-- A `Shape225` class over nine positions, given values of size at most `B` of its residues at
the corners it meets, has a value of its cycles of size at most four per-top bounds plus `B + 1`
each, plus three. The top `p + 4`'s residue is `res2223a`. -/
theorem exists_shape225_res_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk9 : k = 9) (ε : ZMod k → Bool × Bool) (hc : Consistent ε) (p : ZMod k)
    (hs : Shape225 ε p) {B : ℕ}
    (hra : outAt ε p 5 ∨ (inAt ε p 6 ∨ inAt ε p 7) → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (res225a G.deg ε p)).image tupleSet ∧
      t.size ≤ B)
    (hrb : outAt ε p 7 → ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (res2223a G.deg p)).image tupleSet ∧
      t.size ≤ B) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ 4 * (topBound9 k w (aloneSet G dom ε).card G.E.card + B + 1) + 3 := by
  classical
  obtain ⟨hf0, hf1, hf2, o0, o2, o4, n1, n3, n8⟩ := hs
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
  have hf4k : FreeOn ε p 4 k := fun a b h1 h2 h3 => hf2 a b h1 h2 (by omega)
  have hf6k : FreeOn ε p 6 k := hf4k.mono (by norm_num) (le_refl _)
  set T := topBound9 k w (aloneSet G dom ε).card G.E.card with hT
  have hfalse : ∀ P : Prop, (false = true → P) := fun P h => absurd h (by decide)
  have h06 : p ≠ p + ((6 : ℕ) : ZMod k) := by
    have := natCast_ne_of_lt (k := k) (a := 0) (b := 6) (by omega) (by omega) (by omega) p
    simpa using this
  -- the top at `p`
  obtain ⟨t0, hv0, he0, hs0⟩ := exists_top9_value G dom hdom hrel ε p (a := 2) (b := 2) (c := 2)
    (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num)
    (by omega) (by norm_num) (by omega) hf0 hf1 (hf2.mono (le_refl _) (by norm_num)) hf6k
    false false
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
  have f21 : FreeOn ε (p + ((2 : ℕ) : ZMod k)) 2 (2 + 2) := by
    have := freeOn_shift_by hf4k (t := 2) (by norm_num)
    exact this.mono (by norm_num) (by omega)
  have f22 : FreeOn ε (p + ((2 : ℕ) : ZMod k)) (2 + 2) (2 + 2 + 3) := by
    have := freeOn_shift_by hf4k (t := 2) (by norm_num)
    exact this.mono (by norm_num) (by omega)
  have f23 : FreeOn ε (p + ((2 : ℕ) : ZMod k)) (2 + 2 + 3) k := by
    have := freeOn_wrap hf0 (t := 2) (by omega)
    rwa [show 0 + (k - 2) = 2 + 2 + 3 by omega, show 2 + (k - 2) = k by omega] at this
  obtain ⟨t1, hv1, he1, hs1⟩ : ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        Below G.deg (x (p + ((4 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
        Below G.deg (x (p + ((6 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
        Below G.deg (x p) (x (p + ((2 : ℕ) : ZMod k))))).image tupleSet ∧
      t.size ≤ T + B + 1 := by
    have hL : cond (decide (outAt ε p 5))
        (∀ j : ℕ, j + 1 < 2 → ¬ inAt ε (p + ((2 : ℕ) : ZMod k)) j)
        (∀ j : ℕ, 1 ≤ j → j < 2 → ¬ outAt ε (p + ((2 : ℕ) : ZMod k)) (2 + j)) := by
      by_cases h5 : outAt ε p 5
      · rw [decide_eq_true h5]
        change ∀ j : ℕ, j + 1 < 2 → ¬ inAt ε (p + ((2 : ℕ) : ZMod k)) j
        intro j hj
        obtain rfl : j = 0 := by omega
        exact hsi 2 0 (hnin 2 o2)
      · rw [decide_eq_false h5]
        change ∀ j : ℕ, 1 ≤ j → j < 2 → ¬ outAt ε (p + ((2 : ℕ) : ZMod k)) (2 + j)
        intro j hj1 hj
        obtain rfl : j = 1 := by omega
        exact hso 2 (2 + 1) h5
    have hR : cond (decide (inAt ε p 6 ∨ inAt ε p 7))
        (∀ j : ℕ, 1 ≤ j → j < k - (2 + 2 + 3) →
          ¬ outAt ε (p + ((2 : ℕ) : ZMod k)) (2 + 2 + 3 + j))
        (∀ j : ℕ, j + 1 < 3 → ¬ inAt ε (p + ((2 : ℕ) : ZMod k)) (2 + 2 + j)) := by
      by_cases h67 : inAt ε p 6 ∨ inAt ε p 7
      · rw [decide_eq_true h67]
        change ∀ j : ℕ, 1 ≤ j → j < k - (2 + 2 + 3) →
          ¬ outAt ε (p + ((2 : ℕ) : ZMod k)) (2 + 2 + 3 + j)
        intro j hj1 hj
        obtain rfl : j = 1 := by omega
        exact hso 2 (2 + 2 + 3 + 1)
          (by rw [show 2 + (2 + 2 + 3 + 1) = 1 + k by omega]; exact hwo 1 n1)
      · rw [decide_eq_false h67]
        push Not at h67
        change ∀ j : ℕ, j + 1 < 3 → ¬ inAt ε (p + ((2 : ℕ) : ZMod k)) (2 + 2 + j)
        intro j hj
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
        · exact hsi 2 (2 + 2 + 0) h67.1
        · exact hsi 2 (2 + 2 + 1) h67.2
    obtain ⟨tc, hvc, hec, hsc⟩ := exists_top9_value G dom hdom hrel ε
      (p + ((2 : ℕ) : ZMod k)) (a := 2) (b := 2) (c := 3) (by norm_num) (by norm_num)
      (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by omega)
      (by norm_num) (by omega) f20 f21 f22 f23 _ _ hL hR
    rw [natCast_add_pos (s := 2) (t := 2) (u := 4) (by omega),
      natCast_add_pos (s := 2) (t := 2 + 2) (u := 6) (by omega),
      natCast_add_pos (s := 2) (t := 2 + 2 + 3) (u := 0) (by omega), Nat.cast_zero,
      add_zero] at hec
    by_cases hcor : outAt ε p 5 ∨ (inAt ε p 6 ∨ inAt ε p 7)
    · obtain ⟨tr, hvr, her, hsr⟩ := hra hcor
      have h46 : p + ((4 : ℕ) : ZMod k) ≠ p + ((6 : ℕ) : ZMod k) :=
        natCast_ne_of_lt (by omega) (by omega) (by omega) p
      obtain ⟨u, hvu, heu, hsu⟩ := exists_filter_split hA
        (fun x => Below G.deg (x (p + ((4 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
          Below G.deg (x (p + ((6 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
          Below G.deg (x p) (x (p + ((2 : ℕ) : ZMod k))))
        (fun x => Below G.deg (x (p + ((4 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
          Below G.deg (x (p + ((6 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
          Below G.deg (x p) (x (p + ((2 : ℕ) : ZMod k))) ∧
          (decide (outAt ε p 5) = true →
            Below G.deg (x (p + ((4 : ℕ) : ZMod k))) (x (p + ((6 : ℕ) : ZMod k)))) ∧
          (decide (inAt ε p 6 ∨ inAt ε p 7) = true →
            Below G.deg (x p) (x (p + ((6 : ℕ) : ZMod k)))))
        (res225a G.deg ε p)
        (fun x h => ⟨h.1, h.2.1, h.2.2.1⟩)
        (fun x h => by
          obtain ⟨h1, h2, h3, -⟩ := h
          exact ⟨h1, h2, h3⟩)
        (fun x hx h => by
          by_cases c5 : outAt ε p 5 → Below G.deg (x (p + ((4 : ℕ) : ZMod k)))
              (x (p + ((6 : ℕ) : ZMod k)))
          · by_cases c6 : (inAt ε p 6 ∨ inAt ε p 7) →
                Below G.deg (x p) (x (p + ((6 : ℕ) : ZMod k)))
            · exact Or.inl ⟨h.1, h.2.1, h.2.2, fun d => c5 (of_decide_eq_true d),
                fun d => c6 (of_decide_eq_true d)⟩
            · right
              push Not at c6
              unfold res225a
              exact ⟨h.1, h.2.1, h.2.2, Or.inr ⟨c6.1,
                (below_total G.deg (hdist x hx _ _ h06)).resolve_left c6.2⟩⟩
          · right
            push Not at c5
            unfold res225a
            exact ⟨h.1, h.2.1, h.2.2, Or.inl ⟨c5.1,
              (below_total G.deg (hdist x hx _ _ h46)).resolve_left c5.2⟩⟩)
        (fun x _ hR hS => by
          unfold res225a at hS
          obtain ⟨-, -, -, hS'⟩ := hS
          obtain ⟨-, -, -, r5, r6⟩ := hR
          rcases hS' with ⟨h5, hb⟩ | ⟨h6, hb⟩
          · exact below_asymm (r5 (decide_eq_true h5)) hb
          · exact below_asymm (r6 (decide_eq_true h6)) hb)
        hvc hvr hec her
      exact ⟨u, hvu, heu, by omega⟩
    · push Not at hcor
      refine ⟨tc, hvc, ?_, by omega⟩
      rw [hec]
      congr 1
      apply Finset.filter_congr
      intro x _
      constructor
      · rintro ⟨h1, h2, h3, -, -⟩
        exact ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, h2, h3, fun d => absurd (of_decide_eq_true d) hcor.1, fun d => ?_⟩
        rcases of_decide_eq_true d with h6 | h7
        · exact absurd h6 hcor.2.1
        · exact absurd h7 hcor.2.2
  -- the top at `p + 4`
  have f40 : FreeOn ε (p + ((4 : ℕ) : ZMod k)) 0 2 := by
    have := freeOn_shift hf4k
    exact this.mono (le_refl _) (by omega)
  have f41 : FreeOn ε (p + ((4 : ℕ) : ZMod k)) 2 (2 + 3) := by
    have := freeOn_shift hf4k
    exact this.mono (by norm_num) (by omega)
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
    exact hsi 4 (2 + 3 + 0)
      (by rw [show 4 + (2 + 3 + 0) = 0 + k by omega]; exact hwi 0 (hnin 0 o0))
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
      obtain ⟨tr, hvr, her, hsr⟩ := hrb h7
      obtain ⟨r, hvr', her', hsr'⟩ := exists_top_corner_value hA G.deg
        (fun x => Below G.deg (x (p + ((6 : ℕ) : ZMod k))) (x (p + ((4 : ℕ) : ZMod k))) ∧
          Below G.deg (x p) (x (p + ((4 : ℕ) : ZMod k))) ∧
          Below G.deg (x (p + ((2 : ℕ) : ZMod k))) (x (p + ((4 : ℕ) : ZMod k))))
        h06.symm hvc hvr
        (by
          rw [hec]
          congr 1
          apply Finset.filter_congr
          intro x _
          constructor
          · rintro ⟨h1, h2, h3, hl, -⟩
            exact ⟨⟨h1, h2, h3⟩, hl rfl⟩
          · rintro ⟨⟨h1, h2, h3⟩, hl⟩
            exact ⟨h1, h2, h3, fun _ => hl, hfalse _⟩)
        (by
          rw [her]
          congr 1
          apply Finset.filter_congr
          intro x _
          unfold res2223a
          exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩,
            fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩)
      exact ⟨r, hvr', her', by omega⟩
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
    have := freeOn_shift hf6k
    rwa [show k - 6 = 3 by omega] at this
  have f61 : FreeOn ε (p + ((6 : ℕ) : ZMod k)) 3 (3 + 2) := by
    have := freeOn_wrap hf0 (t := 6) (by omega)
    rwa [show 0 + (k - 6) = 3 by omega, show 2 + (k - 6) = 3 + 2 by omega] at this
  have f62 : FreeOn ε (p + ((6 : ℕ) : ZMod k)) (3 + 2) (3 + 2 + 2) := by
    have := freeOn_wrap hf1 (t := 6) (by omega)
    rwa [show 2 + (k - 6) = 3 + 2 by omega, show 4 + (k - 6) = 3 + 2 + 2 by omega] at this
  have f63 : FreeOn ε (p + ((6 : ℕ) : ZMod k)) (3 + 2 + 2) k := by
    have := freeOn_wrap (hf2.mono (le_refl _) (by norm_num) : FreeOn ε p 4 6) (t := 6) (by omega)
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

end CutValue

end BaseMonoidLattice
