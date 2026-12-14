/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.ThreeValleys10

/-!
# Three valleys over ten positions with windows three, three and four long

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`, here `N w^4`. A three-valley top's plan whose flags charge some halves at
their far ends values all the top's cycles given a value of the cycles the flags leave
(`exists_top9v_left_value`).

A class read from a valley `p` with windows three, three and four long (`Shape334`) joins each
valley by a diagonal to the offset five on with both halves five long. A half is charged at the
top when the window past its middle cut holds no tuple fat at the wrong end, else at its far end
when the window before that cut allows it; when neither does, the top has no plan. So the top at
`p` leaves nothing when the tuple at offset `4` is not fat at its first value alone, and otherwise
all its cycles when the one at offset `1` is fat at its second value alone, else those whose value
at `p + 5` ranks below the one at `p + 3` (`lo334a`); the top at `p + 6` mirrors it through the
tuples at offsets `1` and `4` (`lo334c`); and the top at `p + 3` leaves cycles through its left
half when the tuple at offset `7` is fat at its first value alone and through its right half when
the one at offset `8` is fat at its second value alone, all of them when the tuple at offset `4` or
`1` blocks the far end (`lo334b`). Given values of these leftovers the class has a value of its
cycles (`exists_shape334_res_value`), and so does every consistent class over ten positions read
from a wrap valley whose windows are three, three and four long in some order
(`exists_threeValley10_334_res_value`). Given instead a value of every `Shape334` reading's
cycles, so does every such class (`exists_threeValley10_334_value_of_shapes`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

variable {k : ℕ}

/-- A class over ten positions read from a valley `p` with free windows three, three and four
long: its exits at `p` and `p + 3`, the tuples at offsets `2` and `5` not fat at their first value
alone. -/
def Shape334 (ε : ZMod k → Bool × Bool) (p : ZMod k) : Prop :=
  FreeOn ε p 0 3 ∧ FreeOn ε p 3 6 ∧ FreeOn ε p 6 10 ∧ outAt ε p 0 ∧ outAt ε p 3 ∧
    ¬ outAt ε p 2 ∧ ¬ outAt ε p 5

section Leftovers

variable {V : Type*} [LinearOrder V]

/-- The cycles of a `Shape334` class with their top at `p` that its plan leaves when the tuple at
offset `4` is fat at its first value alone: all of them when the one at offset `1` is fat at its
second value alone, else those whose value at `p + 5` ranks below the one at `p + 3`. -/
def lo334a (ε : ZMod k → Bool × Bool) (deg : V → ℕ) (p : ZMod k) (x : ZMod k → V) : Prop :=
  Below deg (x (p + ((3 : ℕ) : ZMod k))) (x p) ∧ Below deg (x (p + ((6 : ℕ) : ZMod k))) (x p) ∧
    (inAt ε p 1 ∨ Below deg (x (p + ((5 : ℕ) : ZMod k))) (x (p + ((3 : ℕ) : ZMod k))))

instance (ε : ZMod k → Bool × Bool) (deg : V → ℕ) (p : ZMod k) :
    DecidablePred (lo334a ε deg p) := fun x => by
  unfold lo334a
  infer_instance

/-- The cycles of a `Shape334` class with their top at `p + 3` that its plan leaves: through its
left half when the tuple at offset `7` is fat at its first value alone, all of them when the one at
offset `4` is fat at its second value alone, else those whose value at `p + 8` ranks below the one
at `p + 6`; through its right half when the tuple at offset `8` is fat at its second value alone,
all of them when the one at offset `1` is fat at its first value alone, else those whose value at
`p + 8` ranks below the one at `p`. -/
def lo334b (ε : ZMod k → Bool × Bool) (deg : V → ℕ) (p : ZMod k) (x : ZMod k → V) : Prop :=
  Below deg (x (p + ((6 : ℕ) : ZMod k))) (x (p + ((3 : ℕ) : ZMod k))) ∧
    Below deg (x p) (x (p + ((3 : ℕ) : ZMod k))) ∧
    ((outAt ε p 7 ∧ (inAt ε p 4 ∨
        Below deg (x (p + ((8 : ℕ) : ZMod k))) (x (p + ((6 : ℕ) : ZMod k))))) ∨
      (inAt ε p 8 ∧ (outAt ε p 1 ∨ Below deg (x (p + ((8 : ℕ) : ZMod k))) (x p))))

instance (ε : ZMod k → Bool × Bool) (deg : V → ℕ) (p : ZMod k) :
    DecidablePred (lo334b ε deg p) := fun x => by
  unfold lo334b
  infer_instance

/-- The cycles of a `Shape334` class with their top at `p + 6` that its plan leaves when the tuple
at offset `1` is fat at its second value alone: all of them when the one at offset `4` is fat at
its first value alone, else those whose value at `p + 1` ranks below the one at `p + 3`. -/
def lo334c (ε : ZMod k → Bool × Bool) (deg : V → ℕ) (p : ZMod k) (x : ZMod k → V) : Prop :=
  Below deg (x p) (x (p + ((6 : ℕ) : ZMod k))) ∧
    Below deg (x (p + ((3 : ℕ) : ZMod k))) (x (p + ((6 : ℕ) : ZMod k))) ∧
    (outAt ε p 4 ∨ Below deg (x (p + ((1 : ℕ) : ZMod k))) (x (p + ((3 : ℕ) : ZMod k))))

instance (ε : ZMod k → Bool × Bool) (deg : V → ℕ) (p : ZMod k) :
    DecidablePred (lo334c ε deg p) := fun x => by
  unfold lo334c
  infer_instance

end Leftovers

variable {V : Type*} [LinearOrder V] [Fintype V] {w : ℕ} [NeZero k]

/-- A three-valley top's plan with flags `l2` and `r2`, given a value of size at most `B` of the
top's cycles that the flags' far-end ranks leave, values all the top's cycles at size at most
`topBound9v` plus `B + 1`. -/
theorem exists_top9v_left_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (ε : ZMod k → Bool × Bool) (q : ZMod k) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hm : a + b + c < k) (hMa : a ≤ 4) (hMb : b ≤ 4) (hMc : c ≤ 4) (hMd : k - (a + b + c) ≤ 4)
    (hL5 : a + b ≤ 5) (hR5 : k - (a + b) ≤ 5)
    (hf0 : FreeOn ε q 0 a) (hf1 : FreeOn ε q a (a + b)) (hf2 : FreeOn ε q (a + b) (a + b + c))
    (hf3 : FreeOn ε q (a + b + c) k) (l2 r2 : Bool)
    (hL : cond l2 (∀ j : ℕ, j + 1 < a → ¬ inAt ε q j)
      (∀ j : ℕ, 1 ≤ j → j < b → ¬ outAt ε q (a + j)))
    (hR : cond r2 (∀ j : ℕ, 1 ≤ j → j < k - (a + b + c) → ¬ outAt ε q (a + b + c + j))
      (∀ j : ℕ, j + 1 < c → ¬ inAt ε q (a + b + j)))
    (L : (ZMod k → V) → Prop) [DecidablePred L]
    (hLP : ∀ x, L x → Below G.deg (x (q + (a : ZMod k))) (x q) ∧
      Below G.deg (x (q + ((a + b + c : ℕ) : ZMod k))) (x q))
    (hLiff : ∀ x ∈ cycles dom (aloneSet G dom ε), Below G.deg (x (q + (a : ZMod k))) (x q) →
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
        Below G.deg (x (q + ((a + b + c : ℕ) : ZMod k))) (x q))).image tupleSet ∧
      t.size ≤ topBound9v k w (aloneSet G dom ε).card G.E.card + B + 1 := by
  classical
  have hA : ∀ e ∈ aloneSet G dom ε, dom e.2 = dom e.1 + 1 :=
    fun e he => hdom e (aloneSet_subset ε he)
  obtain ⟨tc, hvc, hec, hsc⟩ := exists_top9v_value G dom hdom hrel ε q ha hb hc hm hMa hMb hMc
    hMd hL5 hR5 hf0 hf1 hf2 hf3 l2 r2 hL hR
  obtain ⟨tr, hvr, her, hsr⟩ := hval
  obtain ⟨u, hvu, heu, hsu⟩ := exists_filter_split hA
    (fun x => Below G.deg (x (q + (a : ZMod k))) (x q) ∧
      Below G.deg (x (q + ((a + b + c : ℕ) : ZMod k))) (x q))
    (fun x => Below G.deg (x (q + (a : ZMod k))) (x q) ∧
      Below G.deg (x (q + ((a + b + c : ℕ) : ZMod k))) (x q) ∧
      (l2 = true → Below G.deg (x (q + (a : ZMod k))) (x (q + ((a + b : ℕ) : ZMod k)))) ∧
      (r2 = true → Below G.deg (x (q + ((a + b + c : ℕ) : ZMod k)))
        (x (q + ((a + b : ℕ) : ZMod k)))))
    L (fun x h => ⟨h.1, h.2.1⟩) hLP
    (fun x hx h => by
      by_cases hf : (l2 = true →
          Below G.deg (x (q + (a : ZMod k))) (x (q + ((a + b : ℕ) : ZMod k)))) ∧
          (r2 = true → Below G.deg (x (q + ((a + b + c : ℕ) : ZMod k)))
            (x (q + ((a + b : ℕ) : ZMod k))))
      · exact Or.inl ⟨h.1, h.2, hf.1, hf.2⟩
      · exact Or.inr ((hLiff x hx h.1 h.2).mpr hf))
    (fun x hx hR hS => (hLiff x hx hR.1 hR.2.1).mp hS ⟨hR.2.2.1, hR.2.2.2⟩)
    hvc hvr hec her
  exact ⟨u, hvu, heu, by omega⟩

/-- A `Shape334` class over ten positions, given values of size at most `B` of the leftovers of its
three tops, has a value of its cycles of size at most three per-top bounds plus `B + 1` each, plus
two. -/
theorem exists_shape334_res_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk10 : k = 10) (ε : ZMod k → Bool × Bool) (hc : Consistent ε) (p : ZMod k)
    (hs : Shape334 ε p) {B : ℕ}
    (hra : outAt ε p 4 → ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (lo334a ε G.deg p)).image tupleSet ∧
      t.size ≤ B)
    (hrb : outAt ε p 7 ∨ inAt ε p 8 → ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (lo334b ε G.deg p)).image tupleSet ∧
      t.size ≤ B)
    (hrc : inAt ε p 1 → ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (lo334c ε G.deg p)).image tupleSet ∧
      t.size ≤ B) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ 3 * (topBound9v k w (aloneSet G dom ε).card G.E.card + B + 1) + 2 := by
  classical
  obtain ⟨hf0, hf1, hf2, o0, o3, n2, n5⟩ := hs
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
        Below G.deg (x (p + ((3 : ℕ) : ZMod k))) (x p) ∧
        Below G.deg (x (p + ((6 : ℕ) : ZMod k))) (x p))).image tupleSet ∧
      t.size ≤ T + B + 1 := by
    have hR0 : cond false (∀ j : ℕ, 1 ≤ j → j < k - (3 + 2 + 1) →
        ¬ outAt ε p (3 + 2 + 1 + j)) (∀ j : ℕ, j + 1 < 1 → ¬ inAt ε p (3 + 2 + j)) := by
      change ∀ j : ℕ, j + 1 < 1 → ¬ inAt ε p (3 + 2 + j)
      intro j hj
      exact absurd hj (by omega)
    by_cases h4 : outAt ε p 4
    · by_cases h1 : inAt ε p 1
      · obtain ⟨tr, hvr, her, hsr⟩ := hra h4
        refine ⟨tr, hvr, ?_, by omega⟩
        rw [her]
        congr 1
        apply Finset.filter_congr
        intro x _
        unfold lo334a
        exact ⟨fun ⟨h1', h2', _⟩ => ⟨h1', h2'⟩, fun ⟨h1', h2'⟩ => ⟨h1', h2', Or.inl h1⟩⟩
      · obtain ⟨u, hvu, heu, hsu⟩ := exists_top9v_left_value G dom hdom hrel ε p (a := 3)
          (b := 2) (c := 1) (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
          (by norm_num) (by norm_num) (by omega) (by norm_num) (by omega) hf0
          (hf1.mono (le_refl _) (by norm_num)) (hf1.mono (by norm_num) (le_refl _)) hf2k true
          false
          (by
            change ∀ j : ℕ, j + 1 < 3 → ¬ inAt ε p j
            intro j hj
            rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
            · exact fun h => not_in_out_of_consistent hc p 0 ⟨h, o0⟩
            · exact h1)
          hR0 (lo334a ε G.deg p)
          (fun x h => by
            obtain ⟨h1', h2', -⟩ := h
            exact ⟨h1', h2'⟩)
          (fun x hx h1' h2' => by
            unfold lo334a
            constructor
            · rintro ⟨-, -, hor⟩ ⟨hl, -⟩
              rcases hor with h | h
              · exact h1 h
              · exact below_asymm (hl rfl) h
            · intro hn
              refine ⟨h1', h2', Or.inr (hnb x hx _ _ (hne 3 5 (by omega) (by omega)
                (by omega)) (fun h => hn ⟨fun _ => h, hfalse _⟩))⟩)
          (hra h4)
        exact ⟨u, hvu, heu, hsu⟩
    · obtain ⟨tc, hvc, hec, hsc⟩ := exists_top9v_value G dom hdom hrel ε p (a := 3) (b := 2)
        (c := 1) (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
        (by norm_num) (by norm_num) (by omega) (by norm_num) (by omega) hf0
        (hf1.mono (le_refl _) (by norm_num)) (hf1.mono (by norm_num) (le_refl _)) hf2k false
        false
        (by
          change ∀ j : ℕ, 1 ≤ j → j < 2 → ¬ outAt ε p (3 + j)
          intro j hj1 hj
          obtain rfl : j = 1 := by omega
          exact h4)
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
  -- the top at `p + 3`
  have h30 : FreeOn ε (p + ((3 : ℕ) : ZMod k)) 0 3 := freeOn_shift hf1
  have h31 : FreeOn ε (p + ((3 : ℕ) : ZMod k)) 3 7 := by
    have := freeOn_shift_by hf2k (t := 3) (by norm_num)
    rwa [show 6 - 3 = 3 by omega, show k - 3 = 7 by omega] at this
  have h33 : FreeOn ε (p + ((3 : ℕ) : ZMod k)) 7 k := by
    have := freeOn_wrap hf0 (t := 3) (by omega)
    rwa [show 0 + (k - 3) = 7 by omega, show 3 + (k - 3) = k by omega] at this
  have hP3 : ∀ x, lo334b ε G.deg p x →
      Below G.deg (x (p + ((3 : ℕ) : ZMod k) + ((3 : ℕ) : ZMod k))) (x (p + ((3 : ℕ) : ZMod k))) ∧
      Below G.deg (x (p + ((3 : ℕ) : ZMod k) + ((3 + 2 + 2 : ℕ) : ZMod k)))
        (x (p + ((3 : ℕ) : ZMod k))) := by
    intro x h
    rw [natCast_add_pos (s := 3) (t := 3) (u := 6) (by omega),
      natCast_add_pos (s := 3) (t := 3 + 2 + 2) (u := 0) (by omega), Nat.cast_zero, add_zero]
    obtain ⟨h1', h2', -⟩ := h
    exact ⟨h1', h2'⟩
  have hL3t : (∀ j : ℕ, j + 1 < 3 → ¬ inAt ε (p + ((3 : ℕ) : ZMod k)) j) ↔ ¬ inAt ε p 4 := by
    constructor
    · intro h h4
      exact h 1 (by norm_num) ((inAt_shift ε p 3 1).mpr h4)
    · intro h j hj
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · exact hsi 3 0 (fun h' => not_in_out_of_consistent hc p 3 ⟨h', o3⟩)
      · exact hsi 3 1 h
  have hR3t : ¬ outAt ε p 1 → ∀ j : ℕ, 1 ≤ j → j < k - (3 + 2 + 2) →
      ¬ outAt ε (p + ((3 : ℕ) : ZMod k)) (3 + 2 + 2 + j) := by
    intro h j hj1 hj
    rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
    · exact hso 3 (3 + 2 + 2 + 1)
        (by rw [show 3 + (3 + 2 + 2 + 1) = 1 + k by omega]; exact hwo 1 h)
    · exact hso 3 (3 + 2 + 2 + 2)
        (by rw [show 3 + (3 + 2 + 2 + 2) = 2 + k by omega]; exact hwo 2 n2)
  have hcast3 : ∀ x : ZMod k → V,
      x (p + ((3 : ℕ) : ZMod k) + ((3 : ℕ) : ZMod k)) = x (p + ((6 : ℕ) : ZMod k)) ∧
      x (p + ((3 : ℕ) : ZMod k) + ((3 + 2 : ℕ) : ZMod k)) = x (p + ((8 : ℕ) : ZMod k)) ∧
      x (p + ((3 : ℕ) : ZMod k) + ((3 + 2 + 2 : ℕ) : ZMod k)) = x p := by
    intro x
    refine ⟨by rw [natCast_add_pos (s := 3) (t := 3) (u := 6) (by omega)],
      by rw [natCast_add_pos (s := 3) (t := 3 + 2) (u := 8) (by omega)], ?_⟩
    rw [natCast_add_pos (s := 3) (t := 3 + 2 + 2) (u := 0) (by omega), Nat.cast_zero, add_zero]
  have h68 : p + ((8 : ℕ) : ZMod k) ≠ p + ((6 : ℕ) : ZMod k) :=
    hne 8 6 (by omega) (by omega) (by omega)
  have h80 : p + ((8 : ℕ) : ZMod k) ≠ p := (hne0 8 (by norm_num) (by omega)).symm
  obtain ⟨t1, hv1, he1, hs1⟩ : ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        Below G.deg (x (p + ((6 : ℕ) : ZMod k))) (x (p + ((3 : ℕ) : ZMod k))) ∧
        Below G.deg (x p) (x (p + ((3 : ℕ) : ZMod k))))).image tupleSet ∧
      t.size ≤ T + B + 1 := by
    have hdead : (outAt ε p 7 ∧ inAt ε p 4) ∨ (inAt ε p 8 ∧ outAt ε p 1) →
        ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
        t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
          Below G.deg (x (p + ((6 : ℕ) : ZMod k))) (x (p + ((3 : ℕ) : ZMod k))) ∧
          Below G.deg (x p) (x (p + ((3 : ℕ) : ZMod k))))).image tupleSet ∧
        t.size ≤ T + B + 1 := by
      intro hd
      obtain ⟨tr, hvr, her, hsr⟩ := hrb (hd.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
      refine ⟨tr, hvr, ?_, by omega⟩
      rw [her]
      congr 1
      apply Finset.filter_congr
      intro x _
      unfold lo334b
      constructor
      · rintro ⟨h1', h2', -⟩
        exact ⟨h1', h2'⟩
      · rintro ⟨h1', h2'⟩
        refine ⟨h1', h2', ?_⟩
        rcases hd with ⟨h7, h4⟩ | ⟨h8, h1⟩
        · exact Or.inl ⟨h7, Or.inl h4⟩
        · exact Or.inr ⟨h8, Or.inl h1⟩
    have hout : ∀ (u : FVal (V × V)), u.Valid (fun e : V × V => dom e.1) →
        u.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
          Below G.deg (x (p + ((3 : ℕ) : ZMod k) + ((3 : ℕ) : ZMod k)))
            (x (p + ((3 : ℕ) : ZMod k))) ∧
          Below G.deg (x (p + ((3 : ℕ) : ZMod k) + ((3 + 2 + 2 : ℕ) : ZMod k)))
            (x (p + ((3 : ℕ) : ZMod k))))).image tupleSet →
        u.size ≤ T + B + 1 → ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
        t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
          Below G.deg (x (p + ((6 : ℕ) : ZMod k))) (x (p + ((3 : ℕ) : ZMod k))) ∧
          Below G.deg (x p) (x (p + ((3 : ℕ) : ZMod k))))).image tupleSet ∧
        t.size ≤ T + B + 1 := by
      intro u hvu heu hsu
      rw [natCast_add_pos (s := 3) (t := 3) (u := 6) (by omega),
        natCast_add_pos (s := 3) (t := 3 + 2 + 2) (u := 0) (by omega), Nat.cast_zero,
        add_zero] at heu
      exact ⟨u, hvu, heu, hsu⟩
    by_cases h7 : outAt ε p 7
    · by_cases h4 : inAt ε p 4
      · exact hdead (Or.inl ⟨h7, h4⟩)
      · by_cases h8 : inAt ε p 8
        · by_cases h1 : outAt ε p 1
          · exact hdead (Or.inr ⟨h8, h1⟩)
          · -- both halves charged at their far ends
            obtain ⟨u, hvu, heu, hsu⟩ := exists_top9v_left_value G dom hdom hrel ε
              (p + ((3 : ℕ) : ZMod k)) (a := 3) (b := 2) (c := 2) (by norm_num) (by norm_num)
              (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by omega)
              (by norm_num) (by omega) h30 (h31.mono (le_refl _) (by norm_num))
              (h31.mono (by norm_num) (le_refl _)) h33 true true (hL3t.mpr h4)
              (hR3t h1) (lo334b ε G.deg p) hP3
              (fun x hx => by
                obtain ⟨c1, c2, c3⟩ := hcast3 x
                rw [c1, c2, c3]
                intro h1' h2'
                unfold lo334b
                constructor
                · rintro ⟨-, -, hor⟩ ⟨hl, hr⟩
                  rcases hor with ⟨-, h | h⟩ | ⟨-, h | h⟩
                  · exact h4 h
                  · exact below_asymm (hl rfl) h
                  · exact h1 h
                  · exact below_asymm (hr rfl) h
                · intro hn
                  refine ⟨h1', h2', ?_⟩
                  by_cases hb : Below G.deg (x (p + ((8 : ℕ) : ZMod k)))
                      (x (p + ((6 : ℕ) : ZMod k)))
                  · exact Or.inl ⟨h7, Or.inr hb⟩
                  · by_cases hb' : Below G.deg (x (p + ((8 : ℕ) : ZMod k))) (x p)
                    · exact Or.inr ⟨h8, Or.inr hb'⟩
                    · exact (hn ⟨fun _ => hnb x hx _ _ h68 hb,
                        fun _ => hnb x hx _ _ h80 hb'⟩).elim)
              (hrb (Or.inl h7))
            exact hout u hvu heu hsu
        · -- the left half charged at its far end
          obtain ⟨u, hvu, heu, hsu⟩ := exists_top9v_left_value G dom hdom hrel ε
            (p + ((3 : ℕ) : ZMod k)) (a := 3) (b := 2) (c := 2) (by norm_num) (by norm_num)
            (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by omega)
            (by norm_num) (by omega) h30 (h31.mono (le_refl _) (by norm_num))
            (h31.mono (by norm_num) (le_refl _)) h33 true false (hL3t.mpr h4)
            (by
              change ∀ j : ℕ, j + 1 < 2 → ¬ inAt ε (p + ((3 : ℕ) : ZMod k)) (3 + 2 + j)
              intro j hj
              obtain rfl : j = 0 := by omega
              exact hsi 3 (3 + 2 + 0) h8)
            (lo334b ε G.deg p) hP3
            (fun x hx => by
              obtain ⟨c1, c2, c3⟩ := hcast3 x
              rw [c1, c2, c3]
              intro h1' h2'
              unfold lo334b
              constructor
              · rintro ⟨-, -, hor⟩ ⟨hl, -⟩
                rcases hor with ⟨-, h | h⟩ | ⟨h, -⟩
                · exact h4 h
                · exact below_asymm (hl rfl) h
                · exact h8 h
              · intro hn
                exact ⟨h1', h2', Or.inl ⟨h7, Or.inr (hnb x hx _ _ h68.symm
                  (fun h => hn ⟨fun _ => h, hfalse _⟩))⟩⟩)
            (hrb (Or.inl h7))
          exact hout u hvu heu hsu
    · by_cases h8 : inAt ε p 8
      · by_cases h1 : outAt ε p 1
        · exact hdead (Or.inr ⟨h8, h1⟩)
        · -- the right half charged at its far end
          obtain ⟨u, hvu, heu, hsu⟩ := exists_top9v_left_value G dom hdom hrel ε
            (p + ((3 : ℕ) : ZMod k)) (a := 3) (b := 2) (c := 2) (by norm_num) (by norm_num)
            (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by omega)
            (by norm_num) (by omega) h30 (h31.mono (le_refl _) (by norm_num))
            (h31.mono (by norm_num) (le_refl _)) h33 false true
            (by
              change ∀ j : ℕ, 1 ≤ j → j < 2 → ¬ outAt ε (p + ((3 : ℕ) : ZMod k)) (3 + j)
              intro j hj1 hj
              obtain rfl : j = 1 := by omega
              exact hso 3 (3 + 1) h7)
            (hR3t h1) (lo334b ε G.deg p) hP3
            (fun x hx => by
              obtain ⟨c1, c2, c3⟩ := hcast3 x
              rw [c1, c2, c3]
              intro h1' h2'
              unfold lo334b
              constructor
              · rintro ⟨-, -, hor⟩ ⟨-, hr⟩
                rcases hor with ⟨h, -⟩ | ⟨-, h | h⟩
                · exact h7 h
                · exact h1 h
                · exact below_asymm (hr rfl) h
              · intro hn
                exact ⟨h1', h2', Or.inr ⟨h8, Or.inr (hnb x hx _ _ h80.symm
                  (fun h => hn ⟨hfalse _, fun _ => h⟩))⟩⟩)
            (hrb (Or.inr h8))
          exact hout u hvu heu hsu
      · -- both halves charged at the top
        obtain ⟨tc, hvc, hec, hsc⟩ := exists_top9v_value G dom hdom hrel ε
          (p + ((3 : ℕ) : ZMod k)) (a := 3) (b := 2) (c := 2) (by norm_num) (by norm_num)
          (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by omega)
          (by norm_num) (by omega) h30 (h31.mono (le_refl _) (by norm_num))
          (h31.mono (by norm_num) (le_refl _)) h33 false false
          (by
            change ∀ j : ℕ, 1 ≤ j → j < 2 → ¬ outAt ε (p + ((3 : ℕ) : ZMod k)) (3 + j)
            intro j hj1 hj
            obtain rfl : j = 1 := by omega
            exact hso 3 (3 + 1) h7)
          (by
            change ∀ j : ℕ, j + 1 < 2 → ¬ inAt ε (p + ((3 : ℕ) : ZMod k)) (3 + 2 + j)
            intro j hj
            obtain rfl : j = 0 := by omega
            exact hsi 3 (3 + 2 + 0) h8)
        refine hout tc hvc ?_ (by omega)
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
  have h60 : FreeOn ε (p + ((6 : ℕ) : ZMod k)) 0 4 := freeOn_shift hf2
  have h61 : FreeOn ε (p + ((6 : ℕ) : ZMod k)) 4 7 := by
    have := freeOn_wrap hf0 (t := 6) (by omega)
    rwa [show 0 + (k - 6) = 4 by omega, show 3 + (k - 6) = 7 by omega] at this
  have h63 : FreeOn ε (p + ((6 : ℕ) : ZMod k)) 7 k := by
    have := freeOn_wrap hf1 (t := 6) (by omega)
    rwa [show 3 + (k - 6) = 7 by omega, show 6 + (k - 6) = k by omega] at this
  have hL6 : cond false (∀ j : ℕ, j + 1 < 4 → ¬ inAt ε (p + ((6 : ℕ) : ZMod k)) j)
      (∀ j : ℕ, 1 ≤ j → j < 1 → ¬ outAt ε (p + ((6 : ℕ) : ZMod k)) (4 + j)) := by
    change ∀ j : ℕ, 1 ≤ j → j < 1 → ¬ outAt ε (p + ((6 : ℕ) : ZMod k)) (4 + j)
    intro j hj1 hj
    exact absurd hj (by omega)
  obtain ⟨t2, hv2, he2, hs2⟩ : ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        Below G.deg (x p) (x (p + ((6 : ℕ) : ZMod k))) ∧
        Below G.deg (x (p + ((3 : ℕ) : ZMod k))) (x (p + ((6 : ℕ) : ZMod k))))).image tupleSet ∧
      t.size ≤ T + B + 1 := by
    by_cases h1 : inAt ε p 1
    · by_cases h4 : outAt ε p 4
      · obtain ⟨tr, hvr, her, hsr⟩ := hrc h1
        refine ⟨tr, hvr, ?_, by omega⟩
        rw [her]
        congr 1
        apply Finset.filter_congr
        intro x _
        unfold lo334c
        exact ⟨fun ⟨h1', h2', _⟩ => ⟨h1', h2'⟩, fun ⟨h1', h2'⟩ => ⟨h1', h2', Or.inl h4⟩⟩
      · obtain ⟨u, hvu, heu, hsu⟩ := exists_top9v_left_value G dom hdom hrel ε
          (p + ((6 : ℕ) : ZMod k)) (a := 4) (b := 1) (c := 2) (by norm_num) (by norm_num)
          (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by omega)
          (by norm_num) (by omega) h60 (h61.mono (le_refl _) (by norm_num))
          (h61.mono (by norm_num) (le_refl _)) h63 false true hL6
          (by
            change ∀ j : ℕ, 1 ≤ j → j < k - (4 + 1 + 2) →
              ¬ outAt ε (p + ((6 : ℕ) : ZMod k)) (4 + 1 + 2 + j)
            intro j hj1 hj
            rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
            · exact hso 6 (4 + 1 + 2 + 1)
                (by rw [show 6 + (4 + 1 + 2 + 1) = 4 + k by omega]; exact hwo 4 h4)
            · exact hso 6 (4 + 1 + 2 + 2)
                (by rw [show 6 + (4 + 1 + 2 + 2) = 5 + k by omega]; exact hwo 5 n5))
          (lo334c ε G.deg p)
          (fun x h => by
            rw [natCast_add_pos (s := 6) (t := 4) (u := 0) (by omega),
              natCast_add_pos (s := 6) (t := 4 + 1 + 2) (u := 3) (by omega), Nat.cast_zero,
              add_zero]
            obtain ⟨h1', h2', -⟩ := h
            exact ⟨h1', h2'⟩)
          (fun x hx => by
            rw [natCast_add_pos (s := 6) (t := 4) (u := 0) (by omega),
              natCast_add_pos (s := 6) (t := 4 + 1) (u := 1) (by omega),
              natCast_add_pos (s := 6) (t := 4 + 1 + 2) (u := 3) (by omega), Nat.cast_zero,
              add_zero]
            intro h1' h2'
            unfold lo334c
            constructor
            · rintro ⟨-, -, hor⟩ ⟨-, hr⟩
              rcases hor with h | h
              · exact h4 h
              · exact below_asymm (hr rfl) h
            · intro hn
              exact ⟨h1', h2', Or.inr (hnb x hx _ _ (hne 3 1 (by omega) (by omega)
                (by omega)) (fun h => hn ⟨hfalse _, fun _ => h⟩))⟩)
          (hrc h1)
        rw [natCast_add_pos (s := 6) (t := 4) (u := 0) (by omega),
          natCast_add_pos (s := 6) (t := 4 + 1 + 2) (u := 3) (by omega), Nat.cast_zero,
          add_zero] at heu
        exact ⟨u, hvu, heu, hsu⟩
    · obtain ⟨tc, hvc, hec, hsc⟩ := exists_top9v_value G dom hdom hrel ε
        (p + ((6 : ℕ) : ZMod k)) (a := 4) (b := 1) (c := 2) (by norm_num) (by norm_num)
        (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by omega)
        (by norm_num) (by omega) h60 (h61.mono (le_refl _) (by norm_num))
        (h61.mono (by norm_num) (le_refl _)) h63 false false hL6
        (by
          change ∀ j : ℕ, j + 1 < 2 → ¬ inAt ε (p + ((6 : ℕ) : ZMod k)) (4 + 1 + j)
          intro j hj
          obtain rfl : j = 0 := by omega
          exact hsi 6 (4 + 1 + 0)
            (by rw [show 6 + (4 + 1 + 0) = 1 + k by omega]; exact hwi 1 h1))
      rw [natCast_add_pos (s := 6) (t := 4) (u := 0) (by omega),
        natCast_add_pos (s := 6) (t := 4 + 1 + 2) (u := 3) (by omega), Nat.cast_zero,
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
  have hne60 : p + ((6 : ℕ) : ZMod k) ≠ p := (hne0 6 (by norm_num) (by omega)).symm
  obtain ⟨t, hv, hex, hsz⟩ := exists_sum_tops hA G.deg (hne0 3 (by norm_num) (by omega))
    (hne 3 6 (by omega) (by omega) (by omega)) hne60 hv0 hv1 hv2 he0 he1 he2
  exact ⟨t, hv, hex, by omega⟩

/-- Over ten positions, a consistent alone class read from a wrap valley with two further valley
exits and no other, its windows three, three and four long in some order, given a value of size at
most `X` of the cycles of every `Shape334` reading, has a value of its cycles of size at most `X`:
rebased at the valley that starts its first three-long window after the four-long one it is a
`Shape334` class. -/
theorem exists_threeValley10_334_value_of_shapes (G : ChainGraph V (ZMod k) w)
    (dom : V → ZMod k) (hk10 : k = 10) (ε : ZMod k → Bool × Bool) (hc : Consistent ε)
    {q : ZMod k} (hw : WrapValley ε q) {b1 b2 : ℕ}
    (hb : (b1 = 3 ∧ b2 = 6) ∨ (b1 = 3 ∧ b2 = 7) ∨ (b1 = 4 ∧ b2 = 7))
    (hv1 : ValleyAt ε q b1) (hv2 : ValleyAt ε q b2)
    (hno : ∀ b : ℕ, 0 < b → b < k → b ≠ b1 → b ≠ b2 → ¬ ValleyAt ε q b) {X : ℕ}
    (hshape : ∀ p : ZMod k, Shape334 ε p → ∃ t : FVal (V × V),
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
  · -- windows three, three and four from `q`
    have hF0 : FreeOn ε q 0 3 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b h0 (by omega) (by omega) (by omega) hv)
    have hF1 : FreeOn ε q 3 6 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) (by omega) (by omega) (by omega) hv)
    have hF2 : FreeOn ε q 6 10 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) (by omega) (by omega) (by omega) hv)
    exact hshape q ⟨hF0, hF1, hF2, o0, o1, nb1, nb2⟩
  · -- windows three, four and three from `q`: the shape starts at `q + 7`
    have hF0 : FreeOn ε q 0 3 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b h0 (by omega) (by omega) (by omega) hv)
    have hF1 : FreeOn ε q 3 7 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) (by omega) (by omega) (by omega) hv)
    have hF2 : FreeOn ε q 7 k := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) hb (by omega) (by omega) hv)
    have f0 : FreeOn ε (q + ((7 : ℕ) : ZMod k)) 0 3 := by
      have := freeOn_shift hF2
      rwa [show k - 7 = 3 by omega] at this
    have f1 : FreeOn ε (q + ((7 : ℕ) : ZMod k)) 3 6 := by
      have := freeOn_wrap hF0 (t := 7) (by omega)
      rwa [show 0 + (k - 7) = 3 by omega, show 3 + (k - 7) = 6 by omega] at this
    have f2 : FreeOn ε (q + ((7 : ℕ) : ZMod k)) 6 10 := by
      have := freeOn_wrap hF1 (t := 7) (by omega)
      rwa [show 3 + (k - 7) = 6 by omega, show 7 + (k - 7) = 10 by omega] at this
    exact hshape (q + ((7 : ℕ) : ZMod k)) ⟨f0, f1, f2, (outAt_shift_wrap (by omega)).mpr o2,
      (outAt_shift_wrap (by omega)).mpr o0,
      fun h => nw (by rw [show k - 1 = 9 by omega]; exact (outAt_shift_wrap (by omega)).mp h),
      fun h => nb1 ((outAt_shift_wrap (by omega)).mp h)⟩
  · -- windows four, three and three from `q`: the shape starts at `q + 4`
    have hF0 : FreeOn ε q 0 4 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b h0 (by omega) (by omega) (by omega) hv)
    have hF1 : FreeOn ε q 4 7 := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) (by omega) (by omega) (by omega) hv)
    have hF2 : FreeOn ε q 7 k := freeOn_of_no_valley (fun b h0 hb hv =>
      hno b (by omega) hb (by omega) (by omega) hv)
    have f0 : FreeOn ε (q + ((4 : ℕ) : ZMod k)) 0 3 := freeOn_shift hF1
    have f1 : FreeOn ε (q + ((4 : ℕ) : ZMod k)) 3 6 := by
      have := freeOn_shift_by hF2 (t := 4) (by norm_num)
      rwa [show 7 - 4 = 3 by omega, show k - 4 = 6 by omega] at this
    have f2 : FreeOn ε (q + ((4 : ℕ) : ZMod k)) 6 10 := by
      have := freeOn_wrap hF0 (t := 4) (by omega)
      rwa [show 0 + (k - 4) = 6 by omega, show 4 + (k - 4) = 10 by omega] at this
    exact hshape (q + ((4 : ℕ) : ZMod k)) ⟨f0, f1, f2, (outAt_shift_wrap (by omega)).mpr o1,
      (outAt_shift_wrap (by omega)).mpr o2, fun h => nb2 ((outAt_shift_wrap (by omega)).mp h),
      fun h => nw (by rw [show k - 1 = 9 by omega]; exact (outAt_shift_wrap (by omega)).mp h)⟩

/-- Over ten positions, a consistent alone class read from a wrap valley with two further valley
exits and no other, its windows three, three and four long in some order, given values of size at
most `B` of the leftovers of every `Shape334` reading, has a value of its cycles of size at most
three per-top bounds plus `B + 1` each, plus two. -/
theorem exists_threeValley10_334_res_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk10 : k = 10) (ε : ZMod k → Bool × Bool) (hc : Consistent ε) {q : ZMod k}
    (hw : WrapValley ε q) {b1 b2 : ℕ}
    (hb : (b1 = 3 ∧ b2 = 6) ∨ (b1 = 3 ∧ b2 = 7) ∨ (b1 = 4 ∧ b2 = 7))
    (hv1 : ValleyAt ε q b1) (hv2 : ValleyAt ε q b2)
    (hno : ∀ b : ℕ, 0 < b → b < k → b ≠ b1 → b ≠ b2 → ¬ ValleyAt ε q b) {B : ℕ}
    (hra : ∀ p : ZMod k, Shape334 ε p → outAt ε p 4 → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (lo334a ε G.deg p)).image tupleSet ∧
      t.size ≤ B)
    (hrb : ∀ p : ZMod k, Shape334 ε p → outAt ε p 7 ∨ inAt ε p 8 → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (lo334b ε G.deg p)).image tupleSet ∧
      t.size ≤ B)
    (hrc : ∀ p : ZMod k, Shape334 ε p → inAt ε p 1 → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (lo334c ε G.deg p)).image tupleSet ∧
      t.size ≤ B) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ 3 * (topBound9v k w (aloneSet G dom ε).card G.E.card + B + 1) + 2 :=
  exists_threeValley10_334_value_of_shapes G dom hk10 ε hc hw hb hv1 hv2 hno
    (fun p hs => exists_shape334_res_value G dom hdom hrel hk10 ε hc p hs (hra p hs) (hrb p hs)
      (hrc p hs))

end CutValue

end BaseMonoidLattice
