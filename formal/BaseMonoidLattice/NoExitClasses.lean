/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.LinearValue

/-!
# Cycles with no exit, or no entry, meet the exponent

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`. A tuple set with no exit (no tuple leaving a value of degree at least `4 w` fat
there and thin at its second) is cut at `0` and `k / 2`; the two windows are `k / 2` and
`k - k / 2` long (`len_le_of_two_cuts`), and their arcs are counted forward from their first
tuple, at most `4 w` choices a step. So its cycles have a value of size at most
`(2 k + 14) 2 (4 w)^((k-1)/2) |A| + 2` (`exists_noExit_value`). With no entry the arcs are
counted backward from their last tuple to the same bound (`exists_noEntry_value`).

More generally a window may have a split offset: no entry before it and no exit after it. Its arc
sets are fixed by their tuple at the split and at most `T` choices a step either way
(`card_arcsFrom_le_peak`, by peeling the first tuple while the split is ahead and the last tuple
once it is reached), so with `T = 4 w` a window carries at most `(4 w)^(len - 1) |A|` arc sets
(`card_arcsOver_le_peak`), and a two-window plan with a split in each window gives a value of size
at most `2 k + 14` times their sum, plus two (`exists_peak_cut_value`).

A tuple set in which, read from some `q`, no entry comes before an exit has at most one valley: cut
at `q` and `q + k / 2`, whose windows are `k / 2` and `k - k / 2` long (`window_of_shift_cuts`),
and split each window at its first entry, its cycles have a value of size at most
`(2 k + 14) 2 (4 w)^((k-1)/2) |A| + 2` (`exists_oneValley_value`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

/-- A plan cutting at `0` and `k / 2` has windows at most `k - k / 2` long. -/
lemma len_le_of_two_cuts {k : ℕ} [NeZero k] (hk : 2 ≤ k) {m : ℕ} [NeZero m] (hm : m = 2)
    (P : CutPlan k m)
    (hP : ∀ i, i ∈ ({0, ((k / 2 : ℕ) : ZMod k)} : Finset (ZMod k)) ↔ ∃ t, P.c t = i)
    (s : ZMod m) : P.len s ≤ k - k / 2 := by
  subst hm
  have hpos := P.len_pos s
  have hle := P.len_le s
  have hmem : ∀ t, P.c t = 0 ∨ P.c t = ((k / 2 : ℕ) : ZMod k) := by
    intro t
    have := (hP (P.c t)).mpr ⟨t, rfl⟩
    rwa [Finset.mem_insert, Finset.mem_singleton] at this
  have hne : P.c s ≠ P.c (s + 1) := by
    intro h
    have := P.c_injective h
    have h1 : (1 : ZMod 2) ≠ 0 := by decide
    exact h1 (by simpa using congrArg (· - s) this.symm)
  have hnext := P.next s
  have hhk : k / 2 < k := by omega
  rcases hmem s with h0 | h0 <;> rcases hmem (s + 1) with h1 | h1
  · exact absurd (h0.trans h1.symm) hne
  · rw [h0, h1, zero_add, ZMod.natCast_eq_natCast_iff'] at hnext
    rw [Nat.mod_eq_of_lt hhk] at hnext
    rcases Nat.lt_or_ge (P.len s) k with hl | hl
    · rw [Nat.mod_eq_of_lt hl] at hnext
      omega
    · have : P.len s = k := by omega
      rw [this, Nat.mod_self] at hnext
      omega
  · rw [h0, h1, ← Nat.cast_add, ← Nat.cast_zero (R := ZMod k),
      ZMod.natCast_eq_natCast_iff', Nat.zero_mod] at hnext
    have hdvd : k ∣ k / 2 + P.len s := Nat.dvd_of_mod_eq_zero hnext
    obtain ⟨q, hq⟩ := hdvd
    rcases q with _ | _ | q
    · omega
    · omega
    · nlinarith
  · exact absurd (h0.trans h1.symm) hne

/-- A plan cutting at `q` and `q + k / 2` has its window at `q` exactly `k / 2` long and its window
at `q + k / 2` exactly `k - k / 2` long. -/
lemma window_of_shift_cuts {k : ℕ} [NeZero k] (hk : 2 ≤ k) {m : ℕ} [NeZero m] (hm : m = 2)
    (P : CutPlan k m) (q : ZMod k)
    (hP : ∀ i, i ∈ ({q, q + ((k / 2 : ℕ) : ZMod k)} : Finset (ZMod k)) ↔ ∃ t, P.c t = i)
    (s : ZMod m) : (P.c s = q ∧ P.len s = k / 2) ∨
      (P.c s = q + ((k / 2 : ℕ) : ZMod k) ∧ P.len s = k - k / 2) := by
  subst hm
  have hpos := P.len_pos s
  have hle := P.len_le s
  have hmem : ∀ t, P.c t = q ∨ P.c t = q + ((k / 2 : ℕ) : ZMod k) := by
    intro t
    have := (hP (P.c t)).mpr ⟨t, rfl⟩
    rwa [Finset.mem_insert, Finset.mem_singleton] at this
  have hne : P.c s ≠ P.c (s + 1) := by
    intro h
    have := P.c_injective h
    have h1 : (1 : ZMod 2) ≠ 0 := by decide
    exact h1 (by simpa using congrArg (· - s) this.symm)
  have hnext := P.next s
  have hhk : k / 2 < k := by omega
  rcases hmem s with h0 | h0 <;> rcases hmem (s + 1) with h1 | h1
  · exact absurd (h0.trans h1.symm) hne
  · left
    refine ⟨h0, ?_⟩
    rw [h0, h1, add_right_inj, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hhk] at hnext
    rcases Nat.lt_or_ge (P.len s) k with hl | hl
    · rw [Nat.mod_eq_of_lt hl] at hnext
      exact hnext
    · have : P.len s = k := by omega
      rw [this, Nat.mod_self] at hnext
      omega
  · right
    refine ⟨h0, ?_⟩
    rw [h0, h1, add_assoc, add_eq_left, ← Nat.cast_add, ← Nat.cast_zero (R := ZMod k),
      ZMod.natCast_eq_natCast_iff', Nat.zero_mod] at hnext
    obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero hnext
    rcases c with _ | _ | c
    · omega
    · omega
    · nlinarith
  · exact absurd (h0.trans h1.symm) hne

/-- A plan cutting at `q` and `q + d`, `0 < d < k`, has its window at `q` exactly `d` long and its
window at `q + d` exactly `k - d` long. -/
lemma window_of_cuts {k : ℕ} [NeZero k] {d : ℕ} (hd0 : 0 < d) (hdk : d < k) {m : ℕ} [NeZero m]
    (hm : m = 2) (P : CutPlan k m) (q : ZMod k)
    (hP : ∀ i, i ∈ ({q, q + (d : ZMod k)} : Finset (ZMod k)) ↔ ∃ t, P.c t = i)
    (s : ZMod m) : (P.c s = q ∧ P.len s = d) ∨ (P.c s = q + (d : ZMod k) ∧ P.len s = k - d) := by
  subst hm
  have hpos := P.len_pos s
  have hle := P.len_le s
  have hmem : ∀ t, P.c t = q ∨ P.c t = q + (d : ZMod k) := by
    intro t
    have := (hP (P.c t)).mpr ⟨t, rfl⟩
    rwa [Finset.mem_insert, Finset.mem_singleton] at this
  have hne : P.c s ≠ P.c (s + 1) := by
    intro h
    have := P.c_injective h
    have h1 : (1 : ZMod 2) ≠ 0 := by decide
    exact h1 (by simpa using congrArg (· - s) this.symm)
  have hnext := P.next s
  rcases hmem s with h0 | h0 <;> rcases hmem (s + 1) with h1 | h1
  · exact absurd (h0.trans h1.symm) hne
  · left
    refine ⟨h0, ?_⟩
    rw [h0, h1, add_right_inj, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hdk] at hnext
    rcases Nat.lt_or_ge (P.len s) k with hl | hl
    · rw [Nat.mod_eq_of_lt hl] at hnext
      exact hnext
    · have : P.len s = k := by omega
      rw [this, Nat.mod_self] at hnext
      omega
  · right
    refine ⟨h0, ?_⟩
    rw [h0, h1, add_assoc, add_eq_left, ← Nat.cast_add, ← Nat.cast_zero (R := ZMod k),
      ZMod.natCast_eq_natCast_iff', Nat.zero_mod] at hnext
    obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero hnext
    rcases c with _ | _ | c
    · omega
    · omega
    · nlinarith
  · exact absurd (h0.trans h1.symm) hne

/-- Arc sets with a split offset `j`: at most `T` tuples at each offset before `j` into a value and
at most `T` at each offset after it out of a value bound them by `T^(L-1) |A|`, the tuple at `j`
chosen freely. -/
theorem card_arcsFrom_le_peak {V : Type*} [DecidableEq V] {k : ℕ} [NeZero k] {dom : V → ZMod k}
    (A : Finset (V × V)) {T : ℕ} :
    ∀ (L j : ℕ) (i : ZMod k), 1 ≤ L → L ≤ k → j < L →
      (∀ r : ℕ, r < j → ∀ v,
        (A.filter (fun e => dom e.1 = i + (r : ZMod k) ∧ e.2 = v)).card ≤ T) →
      (∀ r : ℕ, j < r → r < L → ∀ v,
        (A.filter (fun e => dom e.1 = i + (r : ZMod k) ∧ e.1 = v)).card ≤ T) →
      (arcsFrom dom A i L).card ≤ T ^ (L - 1) * A.card
  | 0, _, _, h1, _, _, _, _ => absurd h1 (by omega)
  | 1, _, i, _, _, _, _, _ => by
      rw [pow_zero, one_mul]
      exact card_arcsFrom_one_le A i
  | L + 2, j, i, _, hLk, hj, hb, hf => by
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · subst h0
        have hstep := card_arcsFrom_succ_le_fwd A i (L := L + 1) (by omega) (by omega)
          (hf (L + 1) (by omega) (by omega))
        have hrest := card_arcsFrom_le_peak A (L + 1) 0 i (by omega) (by omega) (by omega)
          (fun r hr => absurd hr (by omega)) (fun r hr1 hr2 => hf r hr1 (by omega))
        calc (arcsFrom dom A i (L + 2)).card ≤ T * (arcsFrom dom A i (L + 1)).card := hstep
          _ ≤ T * (T ^ (L + 1 - 1) * A.card) := Nat.mul_le_mul_left _ hrest
          _ = T ^ (L + 2 - 1) * A.card := by
              rw [show L + 2 - 1 = (L + 1 - 1) + 1 by omega, pow_succ]
              ring
      · have h0 : ∀ v, (A.filter (fun e => dom e.1 = i ∧ e.2 = v)).card ≤ T := by
          intro v
          have := hb 0 hpos v
          simpa using this
        have hstep := card_arcsFrom_succ_le A i (L := L + 1) (by omega) (by omega) h0
        have hrest := card_arcsFrom_le_peak A (L + 1) (j - 1) (i + 1) (by omega) (by omega)
          (by omega)
          (fun r hr v => by
            have := hb (r + 1) (by omega) v
            rwa [show i + ((r + 1 : ℕ) : ZMod k) = i + 1 + (r : ZMod k) by push_cast; ring]
              at this)
          (fun r hr1 hr2 v => by
            have := hf (r + 1) (by omega) (by omega) v
            rwa [show i + ((r + 1 : ℕ) : ZMod k) = i + 1 + (r : ZMod k) by push_cast; ring]
              at this)
        calc (arcsFrom dom A i (L + 2)).card ≤ T * (arcsFrom dom A (i + 1) (L + 1)).card := hstep
          _ ≤ T * (T ^ (L + 1 - 1) * A.card) := Nat.mul_le_mul_left _ hrest
          _ = T ^ (L + 2 - 1) * A.card := by
              rw [show L + 2 - 1 = (L + 1 - 1) + 1 by omega, pow_succ]
              ring

variable {V : Type*} [LinearOrder V] [Fintype V] {k w : ℕ} [NeZero k]
variable {G : ChainGraph V (ZMod k) w} {dom : V → ZMod k} {A : Finset (V × V)}

omit [Fintype V] in
/-- A window with a split offset, no entry before it and no exit after it, carries at most
`(4 w)^(len - 1) |A|` arc sets. -/
lemma card_arcsOver_le_peak {m : ℕ} (P : CutPlan k m) (hAE : A ⊆ G.E) (s : ZMod m) {j : ℕ}
    (hj : j < P.len s)
    (hent : ∀ e ∈ A, ∀ r : ℕ, r < j → dom e.1 = P.c s + (r : ZMod k) → ¬ Entry G e)
    (hexit : ∀ e ∈ A, ∀ r : ℕ, j < r → r < P.len s → dom e.1 = P.c s + (r : ZMod k) →
      ¬ Exit G e) :
    (arcsOver dom P A s).card ≤ (4 * w) ^ (P.len s - 1) * A.card := by
  rw [arcsOver_eq]
  apply card_arcsFrom_le_peak A (P.len s) j (P.c s) (P.len_pos s) (P.len_le s) hj
  · intro r hr v
    have h := G.card_into_cheap_le (A.filter (fun e => dom e.1 = P.c s + (r : ZMod k)))
      ((Finset.filter_subset _ _).trans hAE)
      (fun e he => hent e (Finset.mem_filter.mp he).1 r hr (Finset.mem_filter.mp he).2) v
    rwa [Finset.filter_filter] at h
  · intro r hr1 hr2 v
    have h := G.card_out_cheap4_le (A.filter (fun e => dom e.1 = P.c s + (r : ZMod k)))
      ((Finset.filter_subset _ _).trans hAE)
      (fun e he => hexit e (Finset.mem_filter.mp he).1 r hr1 hr2 (Finset.mem_filter.mp he).2) v
    rwa [Finset.filter_filter] at h

omit [Fintype V] in
/-- Cut into two windows, each with a split offset (no entry before it, no exit after it), a tuple
set's cycles have a value of size at most `2 k + 14` times `(4 w)^(len - 1) |A|` summed over the
windows, plus two. -/
theorem exists_peak_cut_value [Fintype V] (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) (hAE : A ⊆ G.E)
    {m : ℕ} [NeZero m] (hm : m = 2) (P : CutPlan k m) (j : ZMod m → ℕ)
    (hj : ∀ s, j s < P.len s)
    (hent : ∀ s, ∀ e ∈ A, ∀ r : ℕ, r < j s → dom e.1 = P.c s + (r : ZMod k) → ¬ Entry G e)
    (hexit : ∀ s, ∀ e ∈ A, ∀ r : ℕ, j s < r → r < P.len s → dom e.1 = P.c s + (r : ZMod k) →
      ¬ Exit G e) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom A).image tupleSet ∧
      t.size ≤ (2 * k + 14) * ∑ s, (4 * w) ^ (P.len s - 1) * A.card + 2 := by
  obtain ⟨t, hv, he, hs⟩ := exists_two_cut_value hA hm P
  refine ⟨t, hv, he, hs.trans ?_⟩
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Finset.sum_le_sum (fun s _ =>
    card_arcsOver_le_peak P hAE s (hj s) (hent s) (hexit s)))) _

omit [Fintype V] in
/-- Cut at `q` and `q + d`, a tuple set whose every window has no entry before an exit (its
valleys at the two cuts) has a value of its cycles of size at most
`(2 k + 14) 2 (4 w)^(max d (k - d) - 1) |A| + 2`. -/
theorem exists_twoCut_value [Fintype V] (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1)
    (hAE : A ⊆ G.E) (q : ZMod k) {d : ℕ} (hd0 : 0 < d) (hdk : d < k)
    (hord : ∀ a b : ℕ, a < b → b < k → (b < d ∨ d ≤ a) → ∀ e ∈ A, ∀ e' ∈ A,
      dom e.1 = q + (a : ZMod k) → dom e'.1 = q + (b : ZMod k) → Entry G e → ¬ Exit G e') :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom A).image tupleSet ∧
      t.size ≤ (2 * k + 14) * (2 * ((4 * w) ^ (max d (k - d) - 1) * A.card)) + 2 := by
  classical
  have hqne : q ≠ q + (d : ZMod k) := by
    intro h
    have h' : (d : ZMod k) = 0 := by simpa using congrArg (· - q) h.symm
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact absurd (Nat.le_of_dvd hd0 h') (by omega)
  have hC : ({q, q + (d : ZMod k)} : Finset (ZMod k)).card = 2 := Finset.card_pair hqne
  have : NeZero ({q, q + (d : ZMod k)} : Finset (ZMod k)).card := ⟨by omega⟩
  obtain ⟨P, hP⟩ := exists_cutPlan ({q, q + (d : ZMod k)} : Finset (ZMod k))
  have hbase : ∀ s, ∃ b : ℕ, P.c s = q + (b : ZMod k) ∧ b + P.len s ≤ k ∧
      P.len s ≤ max d (k - d) ∧ (b = 0 ∧ P.len s = d ∨ b = d) := by
    intro s
    rcases window_of_cuts hd0 hdk hC P q hP s with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨0, by rw [h1, Nat.cast_zero, add_zero], by omega, by omega, Or.inl ⟨rfl, h2⟩⟩
    · exact ⟨d, h1, by omega, by omega, Or.inr rfl⟩
  choose base hbc hbk hbl hbw using hbase
  set S : ZMod ({q, q + (d : ZMod k)} : Finset (ZMod k)).card → Finset ℕ :=
    fun s => (Finset.range (P.len s)).filter
      (fun r => ∃ e ∈ A, dom e.1 = P.c s + (r : ZMod k) ∧ Entry G e) with hS
  set j : ZMod ({q, q + (d : ZMod k)} : Finset (ZMod k)).card → ℕ :=
    fun s => if h : (S s).Nonempty then (S s).min' h else P.len s - 1 with hjdef
  have hj : ∀ s, j s < P.len s := by
    intro s
    have hp := P.len_pos s
    by_cases h : (S s).Nonempty
    · have hm := (S s).min'_mem h
      simp only [hjdef, h, ↓reduceDIte]
      exact Finset.mem_range.mp (Finset.mem_filter.mp hm).1
    · simp only [hjdef, h, ↓reduceDIte]
      omega
  obtain ⟨t, hv, he, hs⟩ := exists_peak_cut_value hA hAE hC P j hj
    (fun s e heA r hr hpos hE => by
      have hrS : r ∈ S s := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by have := hj s; omega), e, heA, hpos, hE⟩
      have hle := (S s).min'_le r hrS
      simp only [hjdef, show (S s).Nonempty from ⟨r, hrS⟩, ↓reduceDIte] at hr
      omega)
    (fun s e' he'A r hr1 hr2 hpos hX => by
      by_cases hne : (S s).Nonempty
      · have hm := (S s).min'_mem hne
        obtain ⟨-, e, heA, hepos, hE⟩ := Finset.mem_filter.mp hm
        simp only [hjdef, hne, ↓reduceDIte] at hr1
        refine hord (base s + (S s).min' hne) (base s + r) (by omega)
          (by have := hbk s; omega) ?_ e heA e' he'A ?_ ?_ hE hX
        · rcases hbw s with ⟨h0, hl⟩ | h0
          · left
            omega
          · right
            omega
        · rw [hepos, hbc s]
          push_cast
          ring
        · rw [hpos, hbc s]
          push_cast
          ring
      · simp only [hjdef, hne, ↓reduceDIte] at hr1
        omega)
  refine ⟨t, hv, he, hs.trans ?_⟩
  have hwin : ∀ s, (4 * w) ^ (P.len s - 1) * A.card ≤
      (4 * w) ^ (max d (k - d) - 1) * A.card := by
    intro s
    rcases Nat.eq_zero_or_pos A.card with h0 | hpos
    · rw [h0, mul_zero, mul_zero]
    · obtain ⟨e, heA⟩ := Finset.card_pos.mp hpos
      have hw : 1 ≤ 4 * w := by
        have := (G.chainOf e).pos
        have := hAE heA
        omega
      have hlen := hbl s
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hw (by omega))
  have hsum : ∑ s, (4 * w) ^ (P.len s - 1) * A.card ≤
      2 * ((4 * w) ^ (max d (k - d) - 1) * A.card) := by
    calc ∑ s, (4 * w) ^ (P.len s - 1) * A.card
        ≤ ∑ _s : ZMod ({q, q + (d : ZMod k)} : Finset (ZMod k)).card,
            (4 * w) ^ (max d (k - d) - 1) * A.card := Finset.sum_le_sum (fun s _ => hwin s)
      _ = 2 * ((4 * w) ^ (max d (k - d) - 1) * A.card) := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, hC, smul_eq_mul]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hsum) _

omit [Fintype V] in
/-- A tuple set in which, read from `q`, no entry comes before an exit: its cycles have one valley
at most, and cut at `q` and `q + k / 2` with each window split at its first entry they have a value
of size at most `(2 k + 14) 2 (4 w)^((k-1)/2) |A| + 2`. -/
theorem exists_oneValley_value [Fintype V] (hk : 2 ≤ k) (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1)
    (hAE : A ⊆ G.E) (q : ZMod k)
    (hord : ∀ a b : ℕ, a < b → b < k → ∀ e ∈ A, ∀ e' ∈ A, dom e.1 = q + (a : ZMod k) →
      dom e'.1 = q + (b : ZMod k) → Entry G e → ¬ Exit G e') :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom A).image tupleSet ∧
      t.size ≤ (2 * k + 14) * (2 * ((4 * w) ^ ((k - 1) / 2) * A.card)) + 2 := by
  classical
  have hhalf : ((k / 2 : ℕ) : ZMod k) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  have hqne : q ≠ q + ((k / 2 : ℕ) : ZMod k) := by
    intro h
    exact hhalf (by simpa using congrArg (· - q) h.symm)
  have hC : ({q, q + ((k / 2 : ℕ) : ZMod k)} : Finset (ZMod k)).card = 2 :=
    Finset.card_pair hqne
  have : NeZero ({q, q + ((k / 2 : ℕ) : ZMod k)} : Finset (ZMod k)).card := ⟨by omega⟩
  obtain ⟨P, hP⟩ := exists_cutPlan ({q, q + ((k / 2 : ℕ) : ZMod k)} : Finset (ZMod k))
  -- each window's offset from `q`
  have hbase : ∀ s, ∃ b : ℕ, P.c s = q + (b : ZMod k) ∧ b + P.len s ≤ k ∧
      P.len s ≤ k - k / 2 := by
    intro s
    rcases window_of_shift_cuts hk hC P q hP s with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨0, by rw [h1, Nat.cast_zero, add_zero], by omega, by omega⟩
    · exact ⟨k / 2, h1, by omega, by omega⟩
  choose base hbc hbk hbl using hbase
  -- each window's split: its first entry, or its last offset
  set S : ZMod ({q, q + ((k / 2 : ℕ) : ZMod k)} : Finset (ZMod k)).card → Finset ℕ :=
    fun s => (Finset.range (P.len s)).filter
      (fun r => ∃ e ∈ A, dom e.1 = P.c s + (r : ZMod k) ∧ Entry G e) with hS
  set j : ZMod ({q, q + ((k / 2 : ℕ) : ZMod k)} : Finset (ZMod k)).card → ℕ :=
    fun s => if h : (S s).Nonempty then (S s).min' h else P.len s - 1 with hjdef
  have hj : ∀ s, j s < P.len s := by
    intro s
    have hp := P.len_pos s
    by_cases h : (S s).Nonempty
    · have hm := (S s).min'_mem h
      simp only [hjdef, h, ↓reduceDIte]
      exact Finset.mem_range.mp (Finset.mem_filter.mp hm).1
    · simp only [hjdef, h, ↓reduceDIte]
      omega
  obtain ⟨t, hv, he, hs⟩ := exists_peak_cut_value hA hAE hC P j hj
    (fun s e heA r hr hpos hE => by
      have hrS : r ∈ S s := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by have := hj s; omega), e, heA, hpos, hE⟩
      have hne : (S s).Nonempty := ⟨r, hrS⟩
      have hle := (S s).min'_le r hrS
      simp only [hjdef, hne, ↓reduceDIte] at hr
      omega)
    (fun s e' he'A r hr1 hr2 hpos hX => by
      by_cases hne : (S s).Nonempty
      · have hm := (S s).min'_mem hne
        obtain ⟨-, e, heA, hepos, hE⟩ := Finset.mem_filter.mp hm
        simp only [hjdef, hne, ↓reduceDIte] at hr1
        refine hord (base s + (S s).min' hne) (base s + r) (by omega) (by have := hbk s; omega)
          e heA e' he'A ?_ ?_ hE hX
        · rw [hepos, hbc s]
          push_cast
          ring
        · rw [hpos, hbc s]
          push_cast
          ring
      · simp only [hjdef, hne, ↓reduceDIte] at hr1
        omega)
  refine ⟨t, hv, he, hs.trans ?_⟩
  have hwin : ∀ s, (4 * w) ^ (P.len s - 1) * A.card ≤ (4 * w) ^ ((k - 1) / 2) * A.card := by
    intro s
    rcases Nat.eq_zero_or_pos A.card with h0 | hpos
    · rw [h0, mul_zero, mul_zero]
    · obtain ⟨e, heA⟩ := Finset.card_pos.mp hpos
      have hw : 1 ≤ 4 * w := by
        have := (G.chainOf e).pos
        have := hAE heA
        omega
      have hlen := hbl s
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hw (by omega))
  have hsum : ∑ s, (4 * w) ^ (P.len s - 1) * A.card ≤ 2 * ((4 * w) ^ ((k - 1) / 2) * A.card) := by
    calc ∑ s, (4 * w) ^ (P.len s - 1) * A.card
        ≤ ∑ _s : ZMod ({q, q + ((k / 2 : ℕ) : ZMod k)} : Finset (ZMod k)).card,
            (4 * w) ^ ((k - 1) / 2) * A.card := Finset.sum_le_sum (fun s _ => hwin s)
      _ = 2 * ((4 * w) ^ ((k - 1) / 2) * A.card) := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, hC, smul_eq_mul]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hsum) _

/-- The two-cut value at `0` and `k / 2` from a per-window arc bound of `(4 w)^(len - 1) |A|`. -/
lemma exists_half_cut_value (hk : 2 ≤ k) (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1)
    (hAE : A ⊆ G.E) (hb : ∀ {m : ℕ} [NeZero m] (P : CutPlan k m) (s : ZMod m),
      (arcsOver dom P A s).card ≤ (4 * w) ^ (P.len s - 1) * A.card) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom A).image tupleSet ∧
      t.size ≤ (2 * k + 14) * (2 * ((4 * w) ^ ((k - 1) / 2) * A.card)) + 2 := by
  classical
  have hhalf : ((k / 2 : ℕ) : ZMod k) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (by omega) h
    omega
  have hC : ({0, ((k / 2 : ℕ) : ZMod k)} : Finset (ZMod k)).card = 2 :=
    Finset.card_pair (Ne.symm hhalf)
  have : NeZero ({0, ((k / 2 : ℕ) : ZMod k)} : Finset (ZMod k)).card := ⟨by omega⟩
  obtain ⟨P, hP⟩ := exists_cutPlan ({0, ((k / 2 : ℕ) : ZMod k)} : Finset (ZMod k))
  obtain ⟨t, hv, he, hs⟩ := exists_two_cut_value hA hC P
  refine ⟨t, hv, he, hs.trans ?_⟩
  have hwin : ∀ s, (arcsOver dom P A s).card ≤ (4 * w) ^ ((k - 1) / 2) * A.card := by
    intro s
    refine (hb P s).trans ?_
    rcases Nat.eq_zero_or_pos A.card with h0 | hpos
    · rw [h0, mul_zero, mul_zero]
    · obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
      have hw : 1 ≤ 4 * w := by
        have := (G.chainOf e).pos
        have := hAE he
        omega
      have hlen := len_le_of_two_cuts hk hC P hP s
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hw (by omega))
  have hsum : ∑ s, (arcsOver dom P A s).card ≤ 2 * ((4 * w) ^ ((k - 1) / 2) * A.card) := by
    calc ∑ s, (arcsOver dom P A s).card
        ≤ ∑ _s : ZMod ({0, ((k / 2 : ℕ) : ZMod k)} : Finset (ZMod k)).card,
            (4 * w) ^ ((k - 1) / 2) * A.card := Finset.sum_le_sum (fun s _ => hwin s)
      _ = 2 * ((4 * w) ^ ((k - 1) / 2) * A.card) := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, hC, smul_eq_mul]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hsum) _

/-- With no exit among its tuples, a tuple set's cycles have a value of size at most
`(2 k + 14) 2 (4 w)^((k-1)/2) |A| + 2`. -/
theorem exists_noExit_value (hk : 2 ≤ k) (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1)
    (hAE : A ⊆ G.E) (hno : ∀ e ∈ A, ¬ Exit G e) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom A).image tupleSet ∧
      t.size ≤ (2 * k + 14) * (2 * ((4 * w) ^ ((k - 1) / 2) * A.card)) + 2 :=
  exists_half_cut_value hk hA hAE (fun P s => card_arcsOver_le_fwd P hAE hno s)

/-- With no entry among its tuples, a tuple set's cycles have a value of size at most
`(2 k + 14) 2 (4 w)^((k-1)/2) |A| + 2`. -/
theorem exists_noEntry_value (hk : 2 ≤ k) (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1)
    (hAE : A ⊆ G.E) (hno : ∀ e ∈ A, ¬ Entry G e) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom A).image tupleSet ∧
      t.size ≤ (2 * k + 14) * (2 * ((4 * w) ^ ((k - 1) / 2) * A.card)) + 2 :=
  exists_half_cut_value hk hA hAE
    (fun P s => card_arcsOver_le_bwd P hAE (fun e he hE => absurd hE (hno e he)) s)

end CutValue

end BaseMonoidLattice
