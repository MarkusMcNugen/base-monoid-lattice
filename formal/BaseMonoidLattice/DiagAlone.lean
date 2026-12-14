/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.FourValleys

/-!
# The diagonal value of an alone class cut four times

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`. Read an alone class from `q` and cut it at offsets `0`, `a`, `a + b` and
`a + b + c`. When the first window splits at `j0` and the last at `j3` (no tuple fat at its second
value alone before the split and none fat at its first value alone after it), the second window
holds no tuple fat at its first value alone after its first and the third none fat at its second
value alone before its last, every window is free, its arc sets number at most `(4 w)^M |A|` with
every window at most `M + 1` long, and the tuples out of each value at the second window's later
positions and into each value at the third window's earlier positions number at most `4 w`. The
diagonal value then values the cycles whose values at offsets `a` and `a + b + c` rank below their
value at `q` and whose values at `q` and `a + b` a filter keeps, at size
`O(k U + (4 w)^(b - 1) (16 w)^a |E| + (4 w)^(c - 1) (16 w)^(k - a - b - c) |E|)`,
`U = 4 (4 w)^M |A|` (`exists_diagAlone_value`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

variable {V : Type*} [LinearOrder V] [Fintype V] {k w : ℕ} [NeZero k]

/-- An alone class read from `q` and cut at offsets `0`, `a`, `a + b` and `a + b + c`, its first
and last windows split, its second window holding no tuple fat at its first value alone after its
first and its third none fat at its second value alone before its last: the cycles whose values at
offsets `a` and `a + b + c` rank below their value at `q` and whose values at `q` and `a + b` the
filter keeps have a value of size at most
`2 (U + 1 + 6 (4 w)^(b - 1) (16 w)^a 4 |E| + 2 (4 w)^(c - 1) (16 w)^(k - a - b - c) 4 |E|)` plus
`(2 k + 2) U`, `U = 4 (4 w)^M |A|`. -/
theorem exists_diagAlone_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (ε : ZMod k → Bool × Bool) (q : ZMod k) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hm : a + b + c < k) (F : V × V → Prop) [DecidablePred F] {M : ℕ} (hMa : a ≤ M + 1)
    (hMb : b ≤ M + 1) (hMc : c ≤ M + 1) (hMd : k - (a + b + c) ≤ M + 1)
    {j0 : ℕ} (hj0 : j0 < a) (hin0 : ∀ r : ℕ, r < j0 → ¬ inAt ε q r)
    (hout0 : ∀ r : ℕ, j0 < r → r < a → ¬ outAt ε q r)
    (hT1 : ∀ j : ℕ, 1 ≤ j → j < b → ¬ outAt ε q (a + j))
    (hT2 : ∀ j : ℕ, j + 1 < c → ¬ inAt ε q (a + b + j))
    {j3 : ℕ} (hj3 : j3 < k - (a + b + c))
    (hin3 : ∀ r : ℕ, r < j3 → ¬ inAt ε q (a + b + c + r))
    (hout3 : ∀ r : ℕ, j3 < r → r < k - (a + b + c) → ¬ outAt ε q (a + b + c + r)) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        Below G.deg (x (q + (a : ZMod k))) (x q) ∧
        Below G.deg (x (q + ((a + b + c : ℕ) : ZMod k))) (x q) ∧
        F (x q, x (q + ((a + b : ℕ) : ZMod k))))).image tupleSet ∧
      t.size ≤ 2 * (4 * ((4 * w) ^ M * (aloneSet G dom ε).card) + 1 +
        6 * ((4 * w) ^ (b - 1) * ((16 * w) ^ a * (4 * G.E.card))) +
        2 * ((4 * w) ^ (c - 1) * ((16 * w) ^ (k - (a + b + c)) * (4 * G.E.card)))) +
        (2 * k + 2) * (4 * ((4 * w) ^ M * (aloneSet G dom ε).card)) := by
  classical
  have hAE : aloneSet G dom ε ⊆ G.E := aloneSet_subset ε
  have hA : ∀ e ∈ aloneSet G dom ε, dom e.2 = dom e.1 + 1 := fun e he => hdom e (hAE he)
  set A := aloneSet G dom ε with hAdef
  set P := mirPlan q ha hb hc hm with hP
  have hc0 : P.c 0 = q := mirPlan_c0
  have hc1 : P.c 1 = q + (a : ZMod k) := mirPlan_c1
  have hc2 : P.c 2 = q + ((a + b : ℕ) : ZMod k) := mirPlan_c2
  have hc3 : P.c 3 = q + ((a + b + c : ℕ) : ZMod k) := mirPlan_c3
  have hn0 : P.len 0 = a := mirPlan_len0
  have hn1 : P.len 1 = b := mirPlan_len1
  have hn2 : P.len 2 = c := mirPlan_len2
  have hn3 : P.len 3 = k - (a + b + c) := mirPlan_len3
  have hc0' : P.c 0 = q + ((0 : ℕ) : ZMod k) := by
    rw [hc0, Nat.cast_zero, add_zero]
  -- the marks govern the tuples of the class
  have hnotOut : ∀ e ∈ A, ∀ o r : ℕ, dom e.1 = q + (o : ZMod k) + (r : ZMod k) →
      ¬ outAt ε q (o + r) → ¬ (G.FatOut e ∧ ¬ G.FatIn e) := fun e he _ _ hpos hno hfo =>
    hno ((mark_out_iff hpos).mp ((mem_aloneSet he).2.mp hfo))
  have hnotIn : ∀ e ∈ A, ∀ o r : ℕ, dom e.1 = q + (o : ZMod k) + (r : ZMod k) →
      ¬ inAt ε q (o + r) → ¬ (G.FatIn e ∧ ¬ G.FatOut e) := fun e he _ _ hpos hno hfi =>
    hno ((mark_in_iff hpos).mp ((mem_aloneSet he).1.mp hfi))
  -- a window at offset `o` splitting at `j` is free and bounds its arc sets
  have hpowM : ∀ x : ℕ, x ≤ M → (4 * w) ^ x * A.card ≤ (4 * w) ^ M * A.card := by
    intro x hx
    rcases Nat.eq_zero_or_pos A.card with h0 | hpos
    · simp [h0]
    · obtain ⟨e0, _⟩ := Finset.card_pos.mp hpos
      have hw : 1 ≤ 4 * w := by
        have := (G.chainOf e0).pos
        omega
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hw hx)
  have harc : ∀ (s : ZMod 4) (o l j : ℕ), P.c s = q + (o : ZMod k) → P.len s = l → j < l →
      l ≤ M + 1 → (∀ r : ℕ, r < j → ¬ inAt ε q (o + r)) →
      (∀ r : ℕ, j < r → r < l → ¬ outAt ε q (o + r)) →
      (arcsOver dom P A s).card ≤ (4 * w) ^ M * A.card := by
    intro s o l j hcs hn hj hl hin hout
    have h := card_arcsOver_le_peak (dom := dom) P hAE s (j := j) (by rw [hn]; exact hj)
      (fun e he r hr hpos hE => hnotIn e he o r (by rw [hpos, hcs]) (hin r hr)
        (fatInAlone_of_entry hE))
      (fun e he r hr1 hr2 hpos hX => hnotOut e he o r (by rw [hpos, hcs])
        (hout r hr1 (by rwa [hn] at hr2)) (fatOutAlone_of_exit hX))
    rw [hn] at h
    exact h.trans (hpowM _ (by omega))
  have hU : ∑ s', (arcsOver dom P A s').card ≤ 4 * ((4 * w) ^ M * A.card) := by
    have ha0 := harc 0 0 a j0 hc0' hn0 hj0 hMa (by simpa using hin0) (by simpa using hout0)
    have ha1 := harc 1 a b 0 hc1 hn1 hb hMb (fun r hr => absurd hr (Nat.not_lt_zero _))
      (fun r hr1 hr2 => hT1 r hr1 hr2)
    have ha2 := harc 2 (a + b) c (c - 1) hc2 hn2 (by omega) hMc
      (fun r hr => hT2 r (by omega)) (fun r hr1 hr2 => absurd hr2 (by omega))
    have ha3 := harc 3 (a + b + c) (k - (a + b + c)) j3 hc3 hn3 hj3 hMd hin3 hout3
    have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    omega
  have hT1' : ∀ j : ℕ, 1 ≤ j → j < P.len 1 → ∀ v,
      (A.filter (fun e => dom e.1 = P.c 1 + (j : ZMod k) ∧ e.1 = v)).card ≤ 4 * w := by
    intro j hj1 hj v
    have hff : A.filter (fun e => dom e.1 = P.c 1 + (j : ZMod k) ∧ e.1 = v) =
        (A.filter (fun e => dom e.1 = P.c 1 + (j : ZMod k))).filter (fun e => e.1 = v) := by
      rw [Finset.filter_filter]
    rw [hff]
    apply G.card_out_cheap4_le (A.filter (fun e => dom e.1 = P.c 1 + (j : ZMod k)))
      (fun e he => hAE (Finset.mem_filter.mp he).1)
    intro e he hX
    obtain ⟨heA, hpos⟩ := Finset.mem_filter.mp he
    rw [hc1] at hpos
    exact hnotOut e heA a j hpos (hT1 j hj1 (by rwa [hn1] at hj)) ⟨hX.2.1, hX.2.2⟩
  have hT2' : ∀ j : ℕ, j + 1 < P.len 2 → ∀ v,
      (A.filter (fun e => dom e.1 = P.c 2 + (j : ZMod k) ∧ e.2 = v)).card ≤ 4 * w := by
    intro j hj v
    have hff : A.filter (fun e => dom e.1 = P.c 2 + (j : ZMod k) ∧ e.2 = v) =
        (A.filter (fun e => dom e.1 = P.c 2 + (j : ZMod k))).filter (fun e => e.2 = v) := by
      rw [Finset.filter_filter]
    rw [hff]
    apply G.card_into_cheap_le (A.filter (fun e => dom e.1 = P.c 2 + (j : ZMod k)))
      (fun e he => hAE (Finset.mem_filter.mp he).1)
    intro e he hent
    obtain ⟨heA, hpos⟩ := Finset.mem_filter.mp he
    rw [hc2] at hpos
    exact hnotIn e heA (a + b) j hpos (hT2 j (by rwa [hn2] at hj)) ⟨hent.2.2, hent.2.1⟩
  obtain ⟨t, hv, hex, hsz⟩ := exists_diagTopF_value P F hA hAE hrel hU
    (s0 := j0) (by rw [hn0]; exact hj0)
    (fun e he r hr hpos => hnotIn e he 0 r (by rw [hpos, hc0']) (by simpa using hin0 r hr))
    (fun e he r hr1 hr2 hpos => hnotOut e he 0 r (by rw [hpos, hc0'])
      (by simpa using hout0 r hr1 (by rwa [hn0] at hr2)))
    (T1 := 4 * w) (by rw [hn1]; omega) hT1' (T2 := 4 * w) (by rw [hn2]; omega) hT2'
    (s3 := j3) (by rw [hn3]; exact hj3)
    (fun e he r hr hpos => hnotIn e he (a + b + c) r (by rw [hpos, hc3]) (hin3 r hr))
    (fun e he r hr1 hr2 hpos => hnotOut e he (a + b + c) r (by rw [hpos, hc3])
      (hout3 r hr1 (by rwa [hn3] at hr2)))
  refine ⟨t, hv, ?_, ?_⟩
  · rw [hex]
    congr 1
    apply Finset.filter_congr
    intro x _
    simp only [topQ, hc0, hc1, hc2, hc3, and_assoc]
  · rw [hn0, hn1, hn2, hn3] at hsz
    exact hsz

end CutValue

end BaseMonoidLattice
