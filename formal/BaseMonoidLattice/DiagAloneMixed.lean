/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.DiagSecond

/-!
# The alone diagonal value with each half charged at either end

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`. Kept center pairs whose center cycles a predicate keeps give, with the
two-step paths from positions `0` and `2` at most `B0` and `B2` and the arc sets over the windows
at most `U`, a value of the cycles whose cut values the predicate and a diagonal filter keep, of
size at most `2 (U + 1 + 6 B0 + 2 B2) + (2 k + 2) U` (`exists_diagCut_bound_value`).

Of the center pairs below the top, `mixE` keeps those from position `1` only when their first value
ranks below their second if `l2`, and those from position `2` only when their second value ranks
below their first if `r2`; its center cycles are those with their top at `0` and, as the flags ask,
their value at `1` or `3` below their value at `2` (`cycles_mixE`).

Read an alone class from `q` and cut it at offsets `0`, `a`, `a + b` and `a + b + c`, every window
split by its last tuple fat at its first value alone. The first half of the diagonal value is
charged at its top end when the second window holds no tuple fat at its first value alone after its
first, and at its far end, keeping the value at offset `a` below the one at `a + b`, when the first
window holds none fat at its second value alone before its last; the second half is charged at its
top end when the third window holds none fat at its second value alone before its last, and at its
far end, keeping the value at `a + b + c` below the one at `a + b`, when the last window holds none
fat at its first value alone after its first. The cycles whose values at `a` and `a + b + c` rank
below their value at `q`, with the kept far-end ranks, then have a value of size
`O(k U + w^(a + b - 1) |E| + w^(c + d - 1) |E|)`, `d = k - a - b - c`, `U = 4 (4 w)^M |A|`
(`exists_diagAloneMixed_value`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

section Mix

variable {V : Type*} [LinearOrder V] {E : Finset (V × V)} {κ : V → ZMod 4} {deg : V → ℕ}

/-- Of the center pairs below the top, those from position `1` kept only when their first value
ranks below their second if `l2`, and those from position `2` kept only when their second value
ranks below their first if `r2`. -/
def mixE (E : Finset (V × V)) (κ : V → ZMod 4) (deg : V → ℕ) (l2 r2 : Bool) :
    Finset (V × V) :=
  (topE E κ deg).filter (fun p => (l2 = true → κ p.1 = 1 → Below deg p.1 p.2) ∧
    (r2 = true → κ p.1 = 2 → Below deg p.2 p.1))

lemma mixE_subset_topE (l2 r2 : Bool) : mixE E κ deg l2 r2 ⊆ topE E κ deg :=
  Finset.filter_subset _ _

/-- The center cycles of the pairs `mixE` keeps are those with their top at `0` and, as the flags
ask, their value at `1` or `3` below their value at `2`. -/
lemma cycles_mixE [Fintype V] (hE : ∀ b ∈ E, κ b.2 = κ b.1 + 1) (l2 r2 : Bool) :
    cycles κ (mixE E κ deg l2 r2) = (cycles κ E).filter (fun c => topQ deg c ∧
      (l2 = true → Below deg (c 1) (c 2)) ∧ (r2 = true → Below deg (c 3) (c 2))) := by
  have hT : ∀ b ∈ topE E κ deg, κ b.2 = κ b.1 + 1 := fun b hb => hE b (topE_subset hb)
  have h12 : (1 : ZMod 4) + 1 = 2 := by decide
  have h23 : (2 : ZMod 4) + 1 = 3 := by decide
  have hstep : cycles κ (mixE E κ deg l2 r2) = (cycles κ (topE E κ deg)).filter
      (fun c => (l2 = true → Below deg (c 1) (c 2)) ∧ (r2 = true → Below deg (c 3) (c 2))) := by
    ext c
    rw [Finset.mem_filter]
    constructor
    · intro hc
      obtain ⟨_, h0, hall⟩ := Finset.mem_filter.mp hc
      have hcT : c ∈ cycles κ (topE E κ deg) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, fun i => mixE_subset_topE l2 r2 (hall i)⟩
      have hd := dom_of_mem_cycles hT hcT
      refine ⟨hcT, fun hl => ?_, fun hr => ?_⟩
      · have h := (Finset.mem_filter.mp (hall 1)).2.1 hl (hd 1)
        rw [h12] at h
        exact h
      · have h := (Finset.mem_filter.mp (hall 2)).2.2 hr (hd 2)
        rw [h23] at h
        exact h
    · rintro ⟨hcT, hl, hr⟩
      obtain ⟨_, h0, hall⟩ := Finset.mem_filter.mp hcT
      have hd := dom_of_mem_cycles hT hcT
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, fun i =>
        Finset.mem_filter.mpr ⟨hall i, fun hl' hi => ?_, fun hr' hi => ?_⟩⟩
      · have hi1 : i = 1 := (hd i).symm.trans hi
        subst hi1
        rw [h12]
        exact hl hl'
      · have hi2 : i = 2 := (hd i).symm.trans hi
        subst hi2
        rw [h23]
        exact hr hr'
  rw [hstep, cycles_topE hE, Finset.filter_filter]

end Mix

variable {V : Type*} [LinearOrder V] [Fintype V] {k w : ℕ} [NeZero k]

/-- Kept center pairs whose center cycles a predicate keeps give, with the two-step paths from
positions `0` and `2` at most `B0` and `B2` and the arc sets over the windows at most `U`, a value
of the cycles whose cut values the predicate and a diagonal filter keep, of size at most
`2 (U + 1 + 6 B0 + 2 B2) + (2 k + 2) U`. -/
theorem exists_diagCut_bound_value {dom : V → ZMod k} (P : CutPlan k 4) {A : Finset (V × V)}
    (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) (E' : Finset (V × V))
    (hE' : E' ⊆ centerE dom P A) (Q : (ZMod 4 → V) → Prop) [DecidablePred Q]
    (hQ : cycles (cdom dom P) E' = (cycles (cdom dom P) (centerE dom P A)).filter Q)
    (F : V × V → Prop) [DecidablePred F] {U B0 B2 : ℕ}
    (hU : ∑ s, (arcsOver dom P A s).card ≤ U)
    (hp0 : (pathsFrom E' (cdom dom P) 0).card ≤ B0)
    (hp2 : (pathsFrom E' (cdom dom P) 2).card ≤ B2) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom A).filter (fun x => Q (fun s => x (P.c s)) ∧
        F (x (P.c 0), x (P.c 2)))).image tupleSet ∧
      t.size ≤ 2 * (U + 1 + 6 * B0 + 2 * B2) + (2 * k + 2) * U := by
  obtain ⟨t, hv, hex, hsz⟩ := exists_diagCut_value P hA E' hE' Q hQ F
  refine ⟨t, hv, hex, hsz.trans ?_⟩
  have hcE : E'.card ≤ U := (Finset.card_le_card hE').trans ((card_centerE_le P hA).trans hU)
  have hD := card_diagPairs_le (E := E') (κ := cdom dom P)
  have h1 := Nat.mul_le_mul_left (2 * k + 2) hU
  have h2 : 2 * (E'.card + 1 + 4 * (diagPairs E' (cdom dom P)).card +
      2 * ((pathsFrom E' (cdom dom P) 0).card + (pathsFrom E' (cdom dom P) 2).card)) ≤
      2 * (U + 1 + 6 * B0 + 2 * B2) := by omega
  omega

/-- An alone class read from `q` and cut at offsets `0`, `a`, `a + b` and `a + b + c`, every window
split by its last tuple fat at its first value alone. The first half is charged at its far end if
`l2`, the first window holding no tuple fat at its second value alone before its last, and at its
top end otherwise, the second window holding none fat at its first value alone after its first; the
second half at its far end if `r2`, the last window holding none fat at its first value alone after
its first, and at its top end otherwise, the third window holding none fat at its second value alone
before its last. The cycles whose values at offsets `a` and `a + b + c` rank below their value at
`q`, whose value at `a` ranks below their value at `a + b` if `l2` and whose value at `a + b + c`
does if `r2`, and whose values at `q` and `a + b` the filter keeps, have a value of size at most
`2 (U + 1 + 6 B0 + 2 B2) + (2 k + 2) U`, `U = 4 (4 w)^M |A|`, `B0` and `B2` the charged halves'
bounds. -/
theorem exists_diagAloneMixed_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (ε : ZMod k → Bool × Bool) (q : ZMod k) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hm : a + b + c < k) (F : V × V → Prop) [DecidablePred F] {M : ℕ} (hMa : a ≤ M + 1)
    (hMb : b ≤ M + 1) (hMc : c ≤ M + 1) (hMd : k - (a + b + c) ≤ M + 1)
    {j0 : ℕ} (hj0 : j0 < a) (hin0 : ∀ r : ℕ, r < j0 → ¬ inAt ε q r)
    (hout0 : ∀ r : ℕ, j0 < r → r < a → ¬ outAt ε q r)
    {j1 : ℕ} (hj1 : j1 < b) (hin1 : ∀ r : ℕ, r < j1 → ¬ inAt ε q (a + r))
    (hout1 : ∀ r : ℕ, j1 < r → r < b → ¬ outAt ε q (a + r))
    {j2 : ℕ} (hj2 : j2 < c) (hin2 : ∀ r : ℕ, r < j2 → ¬ inAt ε q (a + b + r))
    (hout2 : ∀ r : ℕ, j2 < r → r < c → ¬ outAt ε q (a + b + r))
    {j3 : ℕ} (hj3 : j3 < k - (a + b + c))
    (hin3 : ∀ r : ℕ, r < j3 → ¬ inAt ε q (a + b + c + r))
    (hout3 : ∀ r : ℕ, j3 < r → r < k - (a + b + c) → ¬ outAt ε q (a + b + c + r))
    (l2 r2 : Bool)
    (hL : cond l2 (∀ j : ℕ, j + 1 < a → ¬ inAt ε q j)
      (∀ j : ℕ, 1 ≤ j → j < b → ¬ outAt ε q (a + j)))
    (hR : cond r2 (∀ j : ℕ, 1 ≤ j → j < k - (a + b + c) → ¬ outAt ε q (a + b + c + j))
      (∀ j : ℕ, j + 1 < c → ¬ inAt ε q (a + b + j))) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        Below G.deg (x (q + (a : ZMod k))) (x q) ∧
        Below G.deg (x (q + ((a + b + c : ℕ) : ZMod k))) (x q) ∧
        (l2 = true → Below G.deg (x (q + (a : ZMod k))) (x (q + ((a + b : ℕ) : ZMod k)))) ∧
        (r2 = true → Below G.deg (x (q + ((a + b + c : ℕ) : ZMod k)))
          (x (q + ((a + b : ℕ) : ZMod k)))) ∧
        F (x q, x (q + ((a + b : ℕ) : ZMod k))))).image tupleSet ∧
      t.size ≤ 2 * (4 * ((4 * w) ^ M * (aloneSet G dom ε).card) + 1 +
        6 * cond l2 ((4 * w) ^ (a - 1) * ((16 * w) ^ b * (4 * G.E.card)))
          ((4 * w) ^ (b - 1) * ((16 * w) ^ a * (4 * G.E.card))) +
        2 * cond r2 ((4 * w) ^ (k - (a + b + c) - 1) * ((16 * w) ^ c * (4 * G.E.card)))
          ((4 * w) ^ (c - 1) * ((16 * w) ^ (k - (a + b + c)) * (4 * G.E.card)))) +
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
    have ha1 := harc 1 a b j1 hc1 hn1 hj1 hMb hin1 hout1
    have ha2 := harc 2 (a + b) c j2 hc2 hn2 hj2 hMc hin2 hout2
    have ha3 := harc 3 (a + b + c) (k - (a + b + c)) j3 hc3 hn3 hj3 hMd hin3 hout3
    have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    omega
  -- a window's split, in the tuple form Lemma A takes
  have hsplitIn : ∀ (s : ZMod 4) (o j : ℕ), P.c s = q + (o : ZMod k) →
      (∀ r : ℕ, r < j → ¬ inAt ε q (o + r)) →
      ∀ e ∈ A, ∀ r : ℕ, r < j → dom e.1 = P.c s + (r : ZMod k) →
        ¬ (G.FatIn e ∧ ¬ G.FatOut e) :=
    fun _ o _ hcs hin e he r hr hpos => hnotIn e he o r (by rw [hpos, hcs]) (hin r hr)
  have hsplitOut : ∀ (s : ZMod 4) (o j l : ℕ), P.c s = q + (o : ZMod k) → P.len s = l →
      (∀ r : ℕ, j < r → r < l → ¬ outAt ε q (o + r)) →
      ∀ e ∈ A, ∀ r : ℕ, j < r → r < P.len s → dom e.1 = P.c s + (r : ZMod k) →
        ¬ (G.FatOut e ∧ ¬ G.FatIn e) :=
    fun _ o _ _ hcs hn hout e he r hr1 hr2 hpos =>
      hnotOut e he o r (by rw [hpos, hcs]) (hout r hr1 (by rwa [hn] at hr2))
  -- the tuples out of and into each value at a position the marks keep cheap
  have hcntOut : ∀ (s : ZMod 4) (o j : ℕ), P.c s = q + (o : ZMod k) → ¬ outAt ε q (o + j) →
      ∀ v, (A.filter (fun e => dom e.1 = P.c s + (j : ZMod k) ∧ e.1 = v)).card ≤ 4 * w := by
    intro s o j hcs hno v
    have hff : A.filter (fun e => dom e.1 = P.c s + (j : ZMod k) ∧ e.1 = v) =
        (A.filter (fun e => dom e.1 = P.c s + (j : ZMod k))).filter (fun e => e.1 = v) := by
      rw [Finset.filter_filter]
    rw [hff]
    apply G.card_out_cheap4_le (A.filter (fun e => dom e.1 = P.c s + (j : ZMod k)))
      (fun e he => hAE (Finset.mem_filter.mp he).1)
    intro e he hX
    obtain ⟨heA, hpos⟩ := Finset.mem_filter.mp he
    rw [hcs] at hpos
    exact hnotOut e heA o j hpos hno ⟨hX.2.1, hX.2.2⟩
  have hcntIn : ∀ (s : ZMod 4) (o j : ℕ), P.c s = q + (o : ZMod k) → ¬ inAt ε q (o + j) →
      ∀ v, (A.filter (fun e => dom e.1 = P.c s + (j : ZMod k) ∧ e.2 = v)).card ≤ 4 * w := by
    intro s o j hcs hno v
    have hff : A.filter (fun e => dom e.1 = P.c s + (j : ZMod k) ∧ e.2 = v) =
        (A.filter (fun e => dom e.1 = P.c s + (j : ZMod k))).filter (fun e => e.2 = v) := by
      rw [Finset.filter_filter]
    rw [hff]
    apply G.card_into_cheap_le (A.filter (fun e => dom e.1 = P.c s + (j : ZMod k)))
      (fun e he => hAE (Finset.mem_filter.mp he).1)
    intro e he hent
    obtain ⟨heA, hpos⟩ := Finset.mem_filter.mp he
    rw [hcs] at hpos
    exact hnotIn e heA o j hpos hno ⟨hent.2.2, hent.2.1⟩
  -- the kept center pairs
  have hE0 : ∀ x ∈ centerE dom P A, cdom dom P x.2 = cdom dom P x.1 + 1 :=
    fun x hx => cdom_centerE hA hx
  have hmixT := mixE_subset_topE (E := centerE dom P A) (κ := cdom dom P) (deg := G.deg) l2 r2
  have hmix0 : mixE (centerE dom P A) (cdom dom P) G.deg l2 r2 ⊆ centerE dom P A :=
    hmixT.trans topE_subset
  -- the first half charged at its chosen end
  have hp0 : (pathsFrom (mixE (centerE dom P A) (cdom dom P) G.deg l2 r2) (cdom dom P) 0).card ≤
      cond l2 ((4 * w) ^ (a - 1) * ((16 * w) ^ b * (4 * G.E.card)))
        ((4 * w) ^ (b - 1) * ((16 * w) ^ a * (4 * G.E.card))) := by
    cases l2 with
    | false =>
      have hL' : ∀ j : ℕ, 1 ≤ j → j < b → ¬ outAt ε q (a + j) := hL
      have h := card_pathsFrom_zero_le P hA hAE hrel (T := 4 * w) (by omega)
        (fun j hj1 hj v => hcntOut 1 a j hc1 (hL' j hj1 (by rwa [hn1] at hj)) v)
        (s := j0) (by rw [hn0]; exact hj0)
        (hsplitIn 0 0 j0 hc0' (by simpa using hin0))
        (hsplitOut 0 0 j0 a hc0' hn0 (by simpa using hout0))
      rw [hn0, hn1] at h
      exact (Finset.card_le_card (mono_pathsFrom hmixT 0)).trans h
    | true =>
      have hL' : ∀ j : ℕ, j + 1 < a → ¬ inAt ε q j := hL
      have h := card_pathsFrom_zero_le_by_second P hA hAE hrel (T := 4 * w) (by omega)
        (fun j hj v => hcntIn 0 0 j hc0' (by simpa using hL' j (by rwa [hn0] at hj)) v)
        (s := j1) (by rw [hn1]; exact hj1)
        (hsplitIn 1 a j1 hc1 hin1) (hsplitOut 1 a j1 b hc1 hn1 hout1)
        _ hmix0 (fun p hp h1 => (Finset.mem_filter.mp hp).2.1 rfl h1)
      rw [hn0, hn1] at h
      exact h
  -- the second half charged at its chosen end
  have hp2 : (pathsFrom (mixE (centerE dom P A) (cdom dom P) G.deg l2 r2) (cdom dom P) 2).card ≤
      cond r2 ((4 * w) ^ (k - (a + b + c) - 1) * ((16 * w) ^ c * (4 * G.E.card)))
        ((4 * w) ^ (c - 1) * ((16 * w) ^ (k - (a + b + c)) * (4 * G.E.card))) := by
    cases r2 with
    | false =>
      have hR' : ∀ j : ℕ, j + 1 < c → ¬ inAt ε q (a + b + j) := hR
      have h := card_pathsFrom_two_le P hA hAE hrel (T := 4 * w) (by omega)
        (fun j hj v => hcntIn 2 (a + b) j hc2 (hR' j (by rwa [hn2] at hj)) v)
        (s := j3) (by rw [hn3]; exact hj3)
        (hsplitIn 3 (a + b + c) j3 hc3 hin3)
        (hsplitOut 3 (a + b + c) j3 (k - (a + b + c)) hc3 hn3 hout3)
      rw [hn2, hn3] at h
      exact (Finset.card_le_card (mono_pathsFrom hmixT 2)).trans h
    | true =>
      have hR' : ∀ j : ℕ, 1 ≤ j → j < k - (a + b + c) → ¬ outAt ε q (a + b + c + j) := hR
      have h := card_pathsFrom_two_le_by_first P hA hAE hrel (T := 4 * w) (by omega)
        (fun j hj1 hj v => hcntOut 3 (a + b + c) j hc3 (hR' j hj1 (by rwa [hn3] at hj)) v)
        (s := j2) (by rw [hn2]; exact hj2)
        (hsplitIn 2 (a + b) j2 hc2 hin2) (hsplitOut 2 (a + b) j2 c hc2 hn2 hout2)
        _ hmix0 (fun p hp h2 => (Finset.mem_filter.mp hp).2.2 rfl h2)
      rw [hn2, hn3] at h
      exact h
  obtain ⟨t, hv, hex, hsz⟩ := exists_diagCut_bound_value P hA
    (mixE (centerE dom P A) (cdom dom P) G.deg l2 r2) hmix0 _ (cycles_mixE hE0 l2 r2) F hU hp0
    hp2
  refine ⟨t, hv, ?_, hsz⟩
  rw [hex]
  congr 1
  apply Finset.filter_congr
  intro x _
  simp only [topQ, hc0, hc1, hc2, hc3, and_assoc]

end CutValue

end BaseMonoidLattice
