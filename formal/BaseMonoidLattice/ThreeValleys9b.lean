/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.ThreeValleys9

/-!
# Three valleys over nine positions, windows two, three and four

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`, here `N w^4`. A class read from a valley `p` with free windows two, three and
four long (`Shape234`) or two, four and three long (`Shape243`), its exit at `p` and the tuple at
offset `1` not fat at its first value alone, has its three tops charged at the top except at two
corners. The top at `p` meets one when the tuple at offset `3` is fat at its first value alone, and
its first half is then charged at the far end, keeping its value at the second cut below the one at
`p + 2`. The top at `p + 2` meets one when the tuple at offset `7` is fat at its second value alone,
and its second half is then charged at the far end, keeping its value at `p` below the one at the
cut inside the last window. The cycles left are the residues (`res234a`, `res234b`, `res243a`,
`res243b`). Given values of them both shapes have values of their cycles
(`exists_shape234_res_value`, `exists_shape243_res_value`), and so does every consistent class over
nine positions read from a wrap valley with two further valley exits spaced two, three and four or
two, four and three around the cycle (`exists_threeValley9_res_value`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

variable {k : ℕ}

/-- A class over nine positions read from a valley `p` with free windows two, three and four long,
its exit at `p` and the tuple at offset `1` not fat at its first value alone. -/
def Shape234 (ε : ZMod k → Bool × Bool) (p : ZMod k) : Prop :=
  FreeOn ε p 0 2 ∧ FreeOn ε p 2 5 ∧ FreeOn ε p 5 9 ∧ outAt ε p 0 ∧ ¬ outAt ε p 1

/-- A class over nine positions read from a valley `p` with free windows two, four and three long,
its exit at `p` and the tuple at offset `1` not fat at its first value alone. -/
def Shape243 (ε : ZMod k → Bool × Bool) (p : ZMod k) : Prop :=
  FreeOn ε p 0 2 ∧ FreeOn ε p 2 6 ∧ FreeOn ε p 6 9 ∧ outAt ε p 0 ∧ ¬ outAt ε p 1

section Residues

variable {V : Type*} [LinearOrder V]

/-- The cycles of a `Shape234` class with their top at `p` whose value at `p + 4` ranks below the
one at `p + 2`. -/
def res234a (deg : V → ℕ) (p : ZMod k) (x : ZMod k → V) : Prop :=
  Below deg (x (p + ((2 : ℕ) : ZMod k))) (x p) ∧ Below deg (x (p + ((5 : ℕ) : ZMod k))) (x p) ∧
    Below deg (x (p + ((4 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k)))

instance (deg : V → ℕ) (p : ZMod k) : DecidablePred (res234a deg p) := fun x => by
  unfold res234a
  infer_instance

/-- The cycles of a `Shape234` class with their top at `p + 2` whose value at `p + 6` ranks below
the one at `p`. -/
def res234b (deg : V → ℕ) (p : ZMod k) (x : ZMod k → V) : Prop :=
  Below deg (x (p + ((5 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
    Below deg (x p) (x (p + ((2 : ℕ) : ZMod k))) ∧
    Below deg (x (p + ((6 : ℕ) : ZMod k))) (x p)

instance (deg : V → ℕ) (p : ZMod k) : DecidablePred (res234b deg p) := fun x => by
  unfold res234b
  infer_instance

/-- The cycles of a `Shape243` class with their top at `p` whose value at `p + 5` ranks below the
one at `p + 2`. -/
def res243a (deg : V → ℕ) (p : ZMod k) (x : ZMod k → V) : Prop :=
  Below deg (x (p + ((2 : ℕ) : ZMod k))) (x p) ∧ Below deg (x (p + ((6 : ℕ) : ZMod k))) (x p) ∧
    Below deg (x (p + ((5 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k)))

instance (deg : V → ℕ) (p : ZMod k) : DecidablePred (res243a deg p) := fun x => by
  unfold res243a
  infer_instance

/-- The cycles of a `Shape243` class with their top at `p + 2` whose value at `p + 7` ranks below
the one at `p`. -/
def res243b (deg : V → ℕ) (p : ZMod k) (x : ZMod k → V) : Prop :=
  Below deg (x (p + ((6 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
    Below deg (x p) (x (p + ((2 : ℕ) : ZMod k))) ∧
    Below deg (x (p + ((7 : ℕ) : ZMod k))) (x p)

instance (deg : V → ℕ) (p : ZMod k) : DecidablePred (res243b deg p) := fun x => by
  unfold res243b
  infer_instance

end Residues

variable {V : Type*} [LinearOrder V] [Fintype V] {w : ℕ} [NeZero k]

/-- A top's cycles, those whose value at `u` ranks below the one at `v` valued and the rest given,
have a value of size at most both sizes plus one. -/
theorem exists_top_corner_value {dom : V → ZMod k} {A : Finset (V × V)}
    (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) (deg : V → ℕ) (P : (ZMod k → V) → Prop)
    [DecidablePred P] {u v : ZMod k} (huv : u ≠ v) {s t : FVal (V × V)}
    (hvs : s.Valid (fun e : V × V => dom e.1)) (hvt : t.Valid (fun e : V × V => dom e.1))
    (hes : s.exp = ((cycles dom A).filter (fun x => P x ∧ Below deg (x u) (x v))).image tupleSet)
    (het : t.exp = ((cycles dom A).filter (fun x => P x ∧ Below deg (x v) (x u))).image tupleSet) :
    ∃ r : FVal (V × V), r.Valid (fun e : V × V => dom e.1) ∧
      r.exp = ((cycles dom A).filter P).image tupleSet ∧ r.size ≤ s.size + t.size + 1 := by
  classical
  have hdist : ∀ x ∈ cycles dom A, x u ≠ x v := by
    intro x hx h
    have hd := dom_of_mem_cycles hA hx
    exact huv ((hd u).symm.trans (by rw [h, hd v]))
  exact exists_filter_split hA P (fun x => P x ∧ Below deg (x u) (x v))
    (fun x => P x ∧ Below deg (x v) (x u)) (fun x h => h.1) (fun x h => h.1)
    (fun x hx h => (below_total deg (hdist x hx)).imp (fun h' => ⟨h, h'⟩) (fun h' => ⟨h, h'⟩))
    (fun x _ hR hS => below_asymm hR.2 hS.2) hvs hvt hes het

/-- A `Shape234` class over nine positions, given values of size at most `B` of its residues at
the corners it meets, has a value of its cycles of size at most three per-top bounds plus `B + 1`
each, plus two. -/
theorem exists_shape234_res_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk9 : k = 9) (ε : ZMod k → Bool × Bool) (hc : Consistent ε) (p : ZMod k)
    (hs : Shape234 ε p) {B : ℕ}
    (hra : outAt ε p 3 → ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (res234a G.deg p)).image tupleSet ∧
      t.size ≤ B)
    (hrb : inAt ε p 7 → ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (res234b G.deg p)).image tupleSet ∧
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
  have hf2k : FreeOn ε p 5 k := fun a b h1 h2 h3 => hf2 a b h1 h2 (by omega)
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
        Below G.deg (x (p + ((5 : ℕ) : ZMod k))) (x p))).image tupleSet ∧
      t.size ≤ T + B + 1 := by
    by_cases h3 : outAt ε p 3
    · obtain ⟨tc, hvc, hec, hsc⟩ := exists_top9v_value G dom hdom hrel ε p (a := 2) (b := 2)
        (c := 1) (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
        (by norm_num) (by norm_num) (by omega) (by norm_num) (by omega) hf0
        (hf1.mono (le_refl _) (by norm_num)) (hf1.mono (by norm_num) (le_refl _)) hf2k true false
        (by
          change ∀ j : ℕ, j + 1 < 2 → ¬ inAt ε p j
          intro j hj
          obtain rfl : j = 0 := by omega
          exact fun h => not_in_out_of_consistent hc p 0 ⟨h, o0⟩)
        (by
          change ∀ j : ℕ, j + 1 < 1 → ¬ inAt ε p (2 + 2 + j)
          intro j hj
          exact absurd hj (by omega))
      obtain ⟨tr, hvr, her, hsr⟩ := hra h3
      obtain ⟨r, hvr', her', hsr'⟩ := exists_top_corner_value hA G.deg
        (fun x => Below G.deg (x (p + ((2 : ℕ) : ZMod k))) (x p) ∧
          Below G.deg (x (p + ((5 : ℕ) : ZMod k))) (x p))
        (hne 2 4 (by omega) (by omega) (by omega)) hvc hvr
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
          unfold res234a
          exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩)
      exact ⟨r, hvr', her', by omega⟩
    · obtain ⟨tc, hvc, hec, hsc⟩ := exists_top9v_value G dom hdom hrel ε p (a := 2) (b := 2)
        (c := 1) (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
        (by norm_num) (by norm_num) (by omega) (by norm_num) (by omega) hf0
        (hf1.mono (le_refl _) (by norm_num)) (hf1.mono (by norm_num) (le_refl _)) hf2k false false
        (by
          change ∀ j : ℕ, 1 ≤ j → j < 2 → ¬ outAt ε p (2 + j)
          intro j hj1 hj
          obtain rfl : j = 1 := by omega
          exact h3)
        (by
          change ∀ j : ℕ, j + 1 < 1 → ¬ inAt ε p (2 + 2 + j)
          intro j hj
          exact absurd hj (by omega))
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
  have g0 : FreeOn ε (p + ((2 : ℕ) : ZMod k)) 0 3 := freeOn_shift hf1
  have g1 : FreeOn ε (p + ((2 : ℕ) : ZMod k)) 3 7 := by
    have := freeOn_shift_by hf2k (t := 2) (by norm_num)
    rwa [show 5 - 2 = 3 by omega, show k - 2 = 7 by omega] at this
  have g3 : FreeOn ε (p + ((2 : ℕ) : ZMod k)) 7 k := by
    have := freeOn_wrap hf0 (t := 2) (by omega)
    rwa [show 0 + (k - 2) = 7 by omega, show 2 + (k - 2) = k by omega] at this
  obtain ⟨t1, hv1, he1, hs1⟩ : ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        Below G.deg (x (p + ((5 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
        Below G.deg (x p) (x (p + ((2 : ℕ) : ZMod k))))).image tupleSet ∧
      t.size ≤ T + B + 1 := by
    by_cases h7 : inAt ε p 7
    · obtain ⟨tc, hvc, hec, hsc⟩ := exists_top9v_value G dom hdom hrel ε
        (p + ((2 : ℕ) : ZMod k)) (a := 3) (b := 1) (c := 3) (by norm_num) (by norm_num)
        (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by omega)
        (by norm_num) (by omega) g0 (g1.mono (le_refl _) (by norm_num))
        (g1.mono (by norm_num) (le_refl _)) g3 false true
        (by
          change ∀ j : ℕ, 1 ≤ j → j < 1 → ¬ outAt ε (p + ((2 : ℕ) : ZMod k)) (3 + j)
          intro j hj1 hj
          exact absurd hj (by omega))
        (by
          change ∀ j : ℕ, 1 ≤ j → j < k - (3 + 1 + 3) →
            ¬ outAt ε (p + ((2 : ℕ) : ZMod k)) (3 + 1 + 3 + j)
          intro j hj1 hj
          obtain rfl : j = 1 := by omega
          exact hso 2 (3 + 1 + 3 + 1)
            (by rw [show 2 + (3 + 1 + 3 + 1) = 1 + k by omega]; exact hwo 1 n1))
      rw [natCast_add_pos (s := 2) (t := 3) (u := 5) (by omega),
        natCast_add_pos (s := 2) (t := 3 + 1) (u := 6) (by omega),
        natCast_add_pos (s := 2) (t := 3 + 1 + 3) (u := 0) (by omega), Nat.cast_zero,
        add_zero] at hec
      obtain ⟨tr, hvr, her, hsr⟩ := hrb h7
      obtain ⟨r, hvr', her', hsr'⟩ := exists_top_corner_value hA G.deg
        (fun x => Below G.deg (x (p + ((5 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
          Below G.deg (x p) (x (p + ((2 : ℕ) : ZMod k))))
        (hne0 6 (by norm_num) (by omega)) hvc hvr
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
          unfold res234b
          exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩)
      exact ⟨r, hvr', her', by omega⟩
    · by_cases h6 : inAt ε p 6
      · have h6' : ¬ outAt ε p 6 := fun h => not_in_out_of_consistent hc p 6 ⟨h6, h⟩
        obtain ⟨tc, hvc, hec, hsc⟩ := exists_top9v_value G dom hdom hrel ε
          (p + ((2 : ℕ) : ZMod k)) (a := 3) (b := 2) (c := 2) (by norm_num) (by norm_num)
          (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by omega)
          (by norm_num) (by omega) g0 (g1.mono (le_refl _) (by norm_num))
          (g1.mono (by norm_num) (le_refl _)) g3 false false
          (by
            change ∀ j : ℕ, 1 ≤ j → j < 2 → ¬ outAt ε (p + ((2 : ℕ) : ZMod k)) (3 + j)
            intro j hj1 hj
            obtain rfl : j = 1 := by omega
            exact hso 2 (3 + 1) h6')
          (by
            change ∀ j : ℕ, j + 1 < 2 → ¬ inAt ε (p + ((2 : ℕ) : ZMod k)) (3 + 2 + j)
            intro j hj
            obtain rfl : j = 0 := by omega
            exact hsi 2 (3 + 2 + 0) h7)
        rw [natCast_add_pos (s := 2) (t := 3) (u := 5) (by omega),
          natCast_add_pos (s := 2) (t := 3 + 2 + 2) (u := 0) (by omega), Nat.cast_zero,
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
      · obtain ⟨tc, hvc, hec, hsc⟩ := exists_top9v_value G dom hdom hrel ε
          (p + ((2 : ℕ) : ZMod k)) (a := 3) (b := 1) (c := 3) (by norm_num) (by norm_num)
          (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by omega)
          (by norm_num) (by omega) g0 (g1.mono (le_refl _) (by norm_num))
          (g1.mono (by norm_num) (le_refl _)) g3 false false
          (by
            change ∀ j : ℕ, 1 ≤ j → j < 1 → ¬ outAt ε (p + ((2 : ℕ) : ZMod k)) (3 + j)
            intro j hj1 hj
            exact absurd hj (by omega))
          (by
            change ∀ j : ℕ, j + 1 < 3 → ¬ inAt ε (p + ((2 : ℕ) : ZMod k)) (3 + 1 + j)
            intro j hj
            rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
            · exact hsi 2 (3 + 1 + 0) h6
            · exact hsi 2 (3 + 1 + 1) h7)
        rw [natCast_add_pos (s := 2) (t := 3) (u := 5) (by omega),
          natCast_add_pos (s := 2) (t := 3 + 1 + 3) (u := 0) (by omega), Nat.cast_zero,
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
  -- the top at `p + 5`
  have k0 : FreeOn ε (p + ((5 : ℕ) : ZMod k)) 0 4 := by
    have := freeOn_shift hf2k
    rwa [show k - 5 = 4 by omega] at this
  have k1 : FreeOn ε (p + ((5 : ℕ) : ZMod k)) 4 6 := by
    have := freeOn_wrap hf0 (t := 5) (by omega)
    rwa [show 0 + (k - 5) = 4 by omega, show 2 + (k - 5) = 6 by omega] at this
  have k3 : FreeOn ε (p + ((5 : ℕ) : ZMod k)) 6 k := by
    have := freeOn_wrap hf1 (t := 5) (by omega)
    rwa [show 2 + (k - 5) = 6 by omega, show 5 + (k - 5) = k by omega] at this
  obtain ⟨t2, hv2, he2, hs2⟩ := exists_top9v_value G dom hdom hrel ε (p + ((5 : ℕ) : ZMod k))
    (a := 4) (b := 1) (c := 1) (by norm_num) (by norm_num) (by norm_num) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num) (by omega) k0
    (k1.mono (le_refl _) (by norm_num)) (k1.mono (by norm_num) (le_refl _)) k3 false false
    (by
      change ∀ j : ℕ, 1 ≤ j → j < 1 → ¬ outAt ε (p + ((5 : ℕ) : ZMod k)) (4 + j)
      intro j hj1 hj
      exact absurd hj (by omega))
    (by
      change ∀ j : ℕ, j + 1 < 1 → ¬ inAt ε (p + ((5 : ℕ) : ZMod k)) (4 + 1 + j)
      intro j hj
      exact absurd hj (by omega))
  rw [natCast_add_pos (s := 5) (t := 4) (u := 0) (by omega),
    natCast_add_pos (s := 5) (t := 4 + 1 + 1) (u := 2) (by omega), Nat.cast_zero,
    add_zero] at he2
  have he2' : t2.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
      Below G.deg (x p) (x (p + ((5 : ℕ) : ZMod k))) ∧
      Below G.deg (x (p + ((2 : ℕ) : ZMod k))) (x (p + ((5 : ℕ) : ZMod k))))).image tupleSet := by
    rw [he2]
    congr 1
    apply Finset.filter_congr
    intro x _
    constructor
    · rintro ⟨h1, h2, -, -⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, h2, hfalse _, hfalse _⟩
  have hne20 : p + ((5 : ℕ) : ZMod k) ≠ p := (hne0 5 (by norm_num) (by omega)).symm
  obtain ⟨t, hv, hex, hsz⟩ := exists_sum_tops hA G.deg (hne0 2 (by norm_num) (by omega))
    (hne 2 5 (by omega) (by omega) (by omega)) hne20 hv0 hv1 hv2 he0 he1 he2'
  exact ⟨t, hv, hex, by omega⟩

/-- A `Shape243` class over nine positions, given values of size at most `B` of its residues at
the corners it meets, has a value of its cycles of size at most three per-top bounds plus `B + 1`
each, plus two. -/
theorem exists_shape243_res_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk9 : k = 9) (ε : ZMod k → Bool × Bool) (hc : Consistent ε) (p : ZMod k)
    (hs : Shape243 ε p) {B : ℕ}
    (hra : outAt ε p 3 → ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (res243a G.deg p)).image tupleSet ∧
      t.size ≤ B)
    (hrb : inAt ε p 7 → ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (res243b G.deg p)).image tupleSet ∧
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
    by_cases h3 : outAt ε p 3
    · obtain ⟨tc, hvc, hec, hsc⟩ := exists_top9v_value G dom hdom hrel ε p (a := 2) (b := 3)
        (c := 1) (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
        (by norm_num) (by norm_num) (by omega) (by norm_num) (by omega) hf0
        (hf1.mono (le_refl _) (by norm_num)) (hf1.mono (by norm_num) (le_refl _)) hf2k true false
        (by
          change ∀ j : ℕ, j + 1 < 2 → ¬ inAt ε p j
          intro j hj
          obtain rfl : j = 0 := by omega
          exact fun h => not_in_out_of_consistent hc p 0 ⟨h, o0⟩)
        (by
          change ∀ j : ℕ, j + 1 < 1 → ¬ inAt ε p (2 + 3 + j)
          intro j hj
          exact absurd hj (by omega))
      obtain ⟨tr, hvr, her, hsr⟩ := hra h3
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
          unfold res243a
          exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩)
      exact ⟨r, hvr', her', by omega⟩
    · by_cases h4 : inAt ε p 4
      · have h4' : ¬ outAt ε p 4 := fun h => not_in_out_of_consistent hc p 4 ⟨h4, h⟩
        obtain ⟨tc, hvc, hec, hsc⟩ := exists_top9v_value G dom hdom hrel ε p (a := 2) (b := 3)
          (c := 1) (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
          (by norm_num) (by norm_num) (by omega) (by norm_num) (by omega) hf0
          (hf1.mono (le_refl _) (by norm_num)) (hf1.mono (by norm_num) (le_refl _)) hf2k
          false false
          (by
            change ∀ j : ℕ, 1 ≤ j → j < 3 → ¬ outAt ε p (2 + j)
            intro j hj1 hj
            rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
            · exact h3
            · exact h4')
          (by
            change ∀ j : ℕ, j + 1 < 1 → ¬ inAt ε p (2 + 3 + j)
            intro j hj
            exact absurd hj (by omega))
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
      · obtain ⟨tc, hvc, hec, hsc⟩ := exists_top9v_value G dom hdom hrel ε p (a := 2) (b := 2)
          (c := 2) (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
          (by norm_num) (by norm_num) (by omega) (by norm_num) (by omega) hf0
          (hf1.mono (le_refl _) (by norm_num)) (hf1.mono (by norm_num) (le_refl _)) hf2k
          false false
          (by
            change ∀ j : ℕ, 1 ≤ j → j < 2 → ¬ outAt ε p (2 + j)
            intro j hj1 hj
            obtain rfl : j = 1 := by omega
            exact h3)
          (by
            change ∀ j : ℕ, j + 1 < 2 → ¬ inAt ε p (2 + 2 + j)
            intro j hj
            obtain rfl : j = 0 := by omega
            exact h4)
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
  have g1 : FreeOn ε (p + ((2 : ℕ) : ZMod k)) 4 7 := by
    have := freeOn_shift_by hf2k (t := 2) (by norm_num)
    rwa [show 6 - 2 = 4 by omega, show k - 2 = 7 by omega] at this
  have g3 : FreeOn ε (p + ((2 : ℕ) : ZMod k)) 7 k := by
    have := freeOn_wrap hf0 (t := 2) (by omega)
    rwa [show 0 + (k - 2) = 7 by omega, show 2 + (k - 2) = k by omega] at this
  have hL2 : cond false (∀ j : ℕ, j + 1 < 4 → ¬ inAt ε (p + ((2 : ℕ) : ZMod k)) j)
      (∀ j : ℕ, 1 ≤ j → j < 1 → ¬ outAt ε (p + ((2 : ℕ) : ZMod k)) (4 + j)) := by
    change ∀ j : ℕ, 1 ≤ j → j < 1 → ¬ outAt ε (p + ((2 : ℕ) : ZMod k)) (4 + j)
    intro j hj1 hj
    exact absurd hj (by omega)
  obtain ⟨t1, hv1, he1, hs1⟩ : ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        Below G.deg (x (p + ((6 : ℕ) : ZMod k))) (x (p + ((2 : ℕ) : ZMod k))) ∧
        Below G.deg (x p) (x (p + ((2 : ℕ) : ZMod k))))).image tupleSet ∧
      t.size ≤ T + B + 1 := by
    by_cases h7 : inAt ε p 7
    · obtain ⟨tc, hvc, hec, hsc⟩ := exists_top9v_value G dom hdom hrel ε
        (p + ((2 : ℕ) : ZMod k)) (a := 4) (b := 1) (c := 2) (by norm_num) (by norm_num)
        (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by omega)
        (by norm_num) (by omega) g0 (g1.mono (le_refl _) (by norm_num))
        (g1.mono (by norm_num) (le_refl _)) g3 false true hL2
        (by
          change ∀ j : ℕ, 1 ≤ j → j < k - (4 + 1 + 2) →
            ¬ outAt ε (p + ((2 : ℕ) : ZMod k)) (4 + 1 + 2 + j)
          intro j hj1 hj
          obtain rfl : j = 1 := by omega
          exact hso 2 (4 + 1 + 2 + 1)
            (by rw [show 2 + (4 + 1 + 2 + 1) = 1 + k by omega]; exact hwo 1 n1))
      rw [natCast_add_pos (s := 2) (t := 4) (u := 6) (by omega),
        natCast_add_pos (s := 2) (t := 4 + 1) (u := 7) (by omega),
        natCast_add_pos (s := 2) (t := 4 + 1 + 2) (u := 0) (by omega), Nat.cast_zero,
        add_zero] at hec
      obtain ⟨tr, hvr, her, hsr⟩ := hrb h7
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
          unfold res243b
          exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩)
      exact ⟨r, hvr', her', by omega⟩
    · obtain ⟨tc, hvc, hec, hsc⟩ := exists_top9v_value G dom hdom hrel ε
        (p + ((2 : ℕ) : ZMod k)) (a := 4) (b := 1) (c := 2) (by norm_num) (by norm_num)
        (by norm_num) (by omega) (by norm_num) (by norm_num) (by norm_num) (by omega)
        (by norm_num) (by omega) g0 (g1.mono (le_refl _) (by norm_num))
        (g1.mono (by norm_num) (le_refl _)) g3 false false hL2
        (by
          change ∀ j : ℕ, j + 1 < 2 → ¬ inAt ε (p + ((2 : ℕ) : ZMod k)) (4 + 1 + j)
          intro j hj
          obtain rfl : j = 0 := by omega
          exact hsi 2 (4 + 1 + 0) h7)
      rw [natCast_add_pos (s := 2) (t := 4) (u := 6) (by omega),
        natCast_add_pos (s := 2) (t := 4 + 1 + 2) (u := 0) (by omega), Nat.cast_zero,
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
  have k0 : FreeOn ε (p + ((6 : ℕ) : ZMod k)) 0 3 := by
    have := freeOn_shift hf2k
    rwa [show k - 6 = 3 by omega] at this
  have k1 : FreeOn ε (p + ((6 : ℕ) : ZMod k)) 3 5 := by
    have := freeOn_wrap hf0 (t := 6) (by omega)
    rwa [show 0 + (k - 6) = 3 by omega, show 2 + (k - 6) = 5 by omega] at this
  have k3 : FreeOn ε (p + ((6 : ℕ) : ZMod k)) 5 k := by
    have := freeOn_wrap hf1 (t := 6) (by omega)
    rwa [show 2 + (k - 6) = 5 by omega, show 6 + (k - 6) = k by omega] at this
  obtain ⟨t2, hv2, he2, hs2⟩ := exists_top9v_value G dom hdom hrel ε (p + ((6 : ℕ) : ZMod k))
    (a := 3) (b := 1) (c := 1) (by norm_num) (by norm_num) (by norm_num) (by omega)
    (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num) (by omega) k0
    (k1.mono (le_refl _) (by norm_num)) (k1.mono (by norm_num) (le_refl _)) k3 false false
    (by
      change ∀ j : ℕ, 1 ≤ j → j < 1 → ¬ outAt ε (p + ((6 : ℕ) : ZMod k)) (3 + j)
      intro j hj1 hj
      exact absurd hj (by omega))
    (by
      change ∀ j : ℕ, j + 1 < 1 → ¬ inAt ε (p + ((6 : ℕ) : ZMod k)) (3 + 1 + j)
      intro j hj
      exact absurd hj (by omega))
  rw [natCast_add_pos (s := 6) (t := 3) (u := 0) (by omega),
    natCast_add_pos (s := 6) (t := 3 + 1 + 1) (u := 2) (by omega), Nat.cast_zero,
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
  have hne20 : p + ((6 : ℕ) : ZMod k) ≠ p := (hne0 6 (by norm_num) (by omega)).symm
  obtain ⟨t, hv, hex, hsz⟩ := exists_sum_tops hA G.deg (hne0 2 (by norm_num) (by omega))
    (hne 2 6 (by omega) (by omega) (by omega)) hne20 hv0 hv1 hv2 he0 he1 he2'
  exact ⟨t, hv, hex, by omega⟩

/-- Over nine positions, a consistent alone class read from a wrap valley with exactly two further
valley exits, every window at most four long, given values of size at most `X` of its cycles
whenever it is a `Shape234` or a `Shape243` class read from some valley, `X` at least the
three-three-three bound, has a value of its cycles of size at most `X`: its windows are three,
three and three long or, rebased at the valley that starts the shape, two, three and four or two,
four and three. -/
theorem exists_threeValley9_value_of_shapes (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk9 : k = 9) (ε : ZMod k → Bool × Bool) (hc : Consistent ε) {q : ZMod k}
    (hw : WrapValley ε q) {b1 b2 : ℕ} (hb1 : 0 < b1) (hb12 : b1 < b2) (hb2 : b2 < k)
    (hv1 : ValleyAt ε q b1) (hv2 : ValleyAt ε q b2)
    (hno : ∀ b : ℕ, 0 < b → b < k → b ≠ b1 → b ≠ b2 → ¬ ValleyAt ε q b)
    (h4a : b1 ≤ 4) (h4b : b2 - b1 ≤ 4) (h4c : k - b2 ≤ 4) {X : ℕ}
    (hX : 3 * topBound9v k w (aloneSet G dom ε).card G.E.card + 2 ≤ X)
    (h234 : ∀ p : ZMod k, Shape234 ε p → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧ t.size ≤ X)
    (h243 : ∀ p : ZMod k, Shape243 ε p → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧ t.size ≤ X) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧ t.size ≤ X := by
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
  have hcases : (b1 = 2 ∧ b2 = 5) ∨ (b1 = 2 ∧ b2 = 6) ∨ (b1 = 3 ∧ b2 = 5) ∨
      (b1 = 3 ∧ b2 = 6) ∨ (b1 = 3 ∧ b2 = 7) ∨ (b1 = 4 ∧ b2 = 6) ∨ (b1 = 4 ∧ b2 = 7) := by
    omega
  have hk : (9 : ℕ) = k := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- windows two, three and four from `q`
    exact h234 q ⟨hF0, hF1, by rw [hk]; exact hF2, o0, nb1⟩
  · -- windows two, four and three from `q`
    exact h243 q ⟨hF0, hF1, by rw [hk]; exact hF2, o0, nb1⟩
  · -- windows three, two and four: the shape two, four, three starts at `q + 3`
    have f0 : FreeOn ε (q + ((3 : ℕ) : ZMod k)) 0 2 := freeOn_shift hF1
    have f1 : FreeOn ε (q + ((3 : ℕ) : ZMod k)) 2 6 := by
      have := freeOn_shift_by hF2 (t := 3) (by norm_num)
      rwa [show 5 - 3 = 2 by omega, show k - 3 = 6 by omega] at this
    have f2 : FreeOn ε (q + ((3 : ℕ) : ZMod k)) 6 9 := by
      have := freeOn_wrap hF0 (t := 3) (by omega)
      rwa [show 0 + (k - 3) = 6 by omega, show 3 + (k - 3) = 9 by omega] at this
    exact h243 (q + ((3 : ℕ) : ZMod k)) ⟨f0, f1, f2, (outAt_shift_wrap (by omega)).mpr o1,
      fun h => nb2 ((outAt_shift_wrap (by omega)).mp h)⟩
  · -- windows three, three and three
    have hno' : ∀ b : ℕ, 0 < b → b < k → b ≠ 3 → b ≠ 6 → ¬ ValleyAt ε q b := hno
    obtain ⟨t, hv, he, hs⟩ := exists_threeValley9_333_value G dom hdom hrel hk9 ε hc hno'
    exact ⟨t, hv, he, by omega⟩
  · -- windows three, four and two: the shape two, three, four starts at `q + 7`
    have f0 : FreeOn ε (q + ((7 : ℕ) : ZMod k)) 0 2 := by
      have := freeOn_shift hF2
      rwa [show k - 7 = 2 by omega] at this
    have f1 : FreeOn ε (q + ((7 : ℕ) : ZMod k)) 2 5 := by
      have := freeOn_wrap hF0 (t := 7) (by omega)
      rwa [show 0 + (k - 7) = 2 by omega, show 3 + (k - 7) = 5 by omega] at this
    have f2 : FreeOn ε (q + ((7 : ℕ) : ZMod k)) 5 9 := by
      have := freeOn_wrap hF1 (t := 7) (by omega)
      rwa [show 3 + (k - 7) = 5 by omega, show 7 + (k - 7) = 9 by omega] at this
    exact h234 (q + ((7 : ℕ) : ZMod k)) ⟨f0, f1, f2, (outAt_shift_wrap (by omega)).mpr o2,
      fun h => nw (by rw [show k - 1 = 8 by omega]; exact (outAt_shift_wrap (by omega)).mp h)⟩
  · -- windows four, two and three: the shape two, three, four starts at `q + 4`
    have f0 : FreeOn ε (q + ((4 : ℕ) : ZMod k)) 0 2 := freeOn_shift hF1
    have f1 : FreeOn ε (q + ((4 : ℕ) : ZMod k)) 2 5 := by
      have := freeOn_shift_by hF2 (t := 4) (by norm_num)
      rwa [show 6 - 4 = 2 by omega, show k - 4 = 5 by omega] at this
    have f2 : FreeOn ε (q + ((4 : ℕ) : ZMod k)) 5 9 := by
      have := freeOn_wrap hF0 (t := 4) (by omega)
      rwa [show 0 + (k - 4) = 5 by omega, show 4 + (k - 4) = 9 by omega] at this
    exact h234 (q + ((4 : ℕ) : ZMod k)) ⟨f0, f1, f2, (outAt_shift_wrap (by omega)).mpr o1,
      fun h => nb2 ((outAt_shift_wrap (by omega)).mp h)⟩
  · -- windows four, three and two: the shape two, four, three starts at `q + 7`
    have f0 : FreeOn ε (q + ((7 : ℕ) : ZMod k)) 0 2 := by
      have := freeOn_shift hF2
      rwa [show k - 7 = 2 by omega] at this
    have f1 : FreeOn ε (q + ((7 : ℕ) : ZMod k)) 2 6 := by
      have := freeOn_wrap hF0 (t := 7) (by omega)
      rwa [show 0 + (k - 7) = 2 by omega, show 4 + (k - 7) = 6 by omega] at this
    have f2 : FreeOn ε (q + ((7 : ℕ) : ZMod k)) 6 9 := by
      have := freeOn_wrap hF1 (t := 7) (by omega)
      rwa [show 4 + (k - 7) = 6 by omega, show 7 + (k - 7) = 9 by omega] at this
    exact h243 (q + ((7 : ℕ) : ZMod k)) ⟨f0, f1, f2, (outAt_shift_wrap (by omega)).mpr o2,
      fun h => nw (by rw [show k - 1 = 8 by omega]; exact (outAt_shift_wrap (by omega)).mp h)⟩

/-- Over nine positions, a consistent alone class read from a wrap valley with exactly two further
valley exits, every window at most four long, given values of size at most `B` of the residues at
its corners, has a value of its cycles of size at most three per-top bounds plus `B + 1` each, plus
two: its windows are three, three and three long or, rebased at the valley that starts the shape,
two, three and four or two, four and three. -/
theorem exists_threeValley9_res_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk9 : k = 9) (ε : ZMod k → Bool × Bool) (hc : Consistent ε) {q : ZMod k}
    (hw : WrapValley ε q) {b1 b2 : ℕ} (hb1 : 0 < b1) (hb12 : b1 < b2) (hb2 : b2 < k)
    (hv1 : ValleyAt ε q b1) (hv2 : ValleyAt ε q b2)
    (hno : ∀ b : ℕ, 0 < b → b < k → b ≠ b1 → b ≠ b2 → ¬ ValleyAt ε q b)
    (h4a : b1 ≤ 4) (h4b : b2 - b1 ≤ 4) (h4c : k - b2 ≤ 4) {B : ℕ}
    (hra234 : ∀ p : ZMod k, Shape234 ε p → outAt ε p 3 → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (res234a G.deg p)).image tupleSet ∧
      t.size ≤ B)
    (hrb234 : ∀ p : ZMod k, Shape234 ε p → inAt ε p 7 → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (res234b G.deg p)).image tupleSet ∧
      t.size ≤ B)
    (hra243 : ∀ p : ZMod k, Shape243 ε p → outAt ε p 3 → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (res243a G.deg p)).image tupleSet ∧
      t.size ≤ B)
    (hrb243 : ∀ p : ZMod k, Shape243 ε p → inAt ε p 7 → ∃ t : FVal (V × V),
      t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (res243b G.deg p)).image tupleSet ∧
      t.size ≤ B) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ 3 * (topBound9v k w (aloneSet G dom ε).card G.E.card + B + 1) + 2 :=
  exists_threeValley9_value_of_shapes G dom hdom hrel hk9 ε hc hw hb1 hb12 hb2 hv1 hv2 hno h4a
    h4b h4c (by omega)
    (fun p hs => exists_shape234_res_value G dom hdom hrel hk9 ε hc p hs (hra234 p hs)
      (hrb234 p hs))
    (fun p hs => exists_shape243_res_value G dom hdom hrel hk9 ε hc p hs (hra243 p hs)
      (hrb243 p hs))

end CutValue

end BaseMonoidLattice
