/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.RunTypeOne
public import BaseMonoidLattice.TypedPlanTop

/-!
# The cycles of a run topped at its far valley

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`, here `N w^4`. A `Shape2233` class read from `p` has free windows `[0, 2)`,
`[2, 4)`, `[4, 7)` and `[7, 10)`. Under any rank with the charge facts of the plan cut at `p + 7`,
`p`, `p + 2` and `p + 4` (`farPlan10`), the cycles whose values at `p` and `p + 4` rank below their
value at `p + 7`, and whose arc sets over `[0, 2)` and `[2, 4)` satisfy any two predicates, have a
value of size `chargedBound k w 4 3 T |A|`, which is `O(w^4 (T + N))` (`exists_runFarTop_value`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

variable {V : Type*} [LinearOrder V] [Fintype V] {k w : ℕ} [NeZero k]

/-- The plan cut at `p + 7`, `p`, `p + 2` and `p + 4`. -/
noncomputable def farPlan10 (hk10 : k = 10) (p : ZMod k) : CutPlan k 4 :=
  mirPlan (p + 7) (show (0 : ℕ) < 3 by norm_num) (show (0 : ℕ) < 2 by norm_num)
    (show (0 : ℕ) < 2 by norm_num) (by omega)

/-- The cuts and lengths of the plan cut at `p + 7`. -/
lemma farPlan10_facts (hk10 : k = 10) (p : ZMod k) :
    (farPlan10 hk10 p).c 0 = p + 7 ∧ (farPlan10 hk10 p).c 1 = p ∧
    (farPlan10 hk10 p).c 2 = p + 2 ∧ (farPlan10 hk10 p).c 3 = p + 4 ∧
    (farPlan10 hk10 p).len 0 = 3 ∧ (farPlan10 hk10 p).len 1 = 2 ∧
    (farPlan10 hk10 p).len 2 = 2 ∧ (farPlan10 hk10 p).len 3 = 3 := by
  have h10 : ((10 : ℕ) : ZMod k) = 0 := by
    subst hk10
    exact ZMod.natCast_self 10
  push_cast at h10
  refine ⟨mirPlan_c0, ?_, ?_, ?_, mirPlan_len0, mirPlan_len1, mirPlan_len2, ?_⟩
  · rw [farPlan10, mirPlan_c1]
    push_cast
    linear_combination h10
  · rw [farPlan10, mirPlan_c2]
    push_cast
    linear_combination h10
  · rw [farPlan10, mirPlan_c3]
    push_cast
    linear_combination h10
  · rw [farPlan10, mirPlan_len3]
    omega

omit [LinearOrder V] [Fintype V] [NeZero k] in
/-- A window at offset `o` from `p` of length `l` free from `o` to `o + l`. -/
lemma freeOn_of_window {ε : ZMod k → Bool × Bool} {p : ZMod k} {P : CutPlan k 4} {t : ZMod 4}
    {o l : ℕ} (hc : P.c t = p + (o : ZMod k)) (hl : P.len t = l) (hf : FreeOn ε p o (o + l)) :
    ∃ o' : ℕ, P.c t = p + (o' : ZMod k) ∧ FreeOn ε p o' (o' + P.len t) := by
  refine ⟨o, hc, ?_⟩
  rw [hl]
  exact hf

/-- The plan cut at `p + 7` has free windows in a `Shape2233` class, at most three long, and each
half of its diagonal runs five positions. -/
lemma farPlan10_free (hk10 : k = 10) {ε : ZMod k → Bool × Bool} {p : ZMod k}
    (hs : Shape2233 ε p) :
    (∀ t, ∃ o : ℕ, (farPlan10 hk10 p).c t = p + (o : ZMod k) ∧
      FreeOn ε p o (o + (farPlan10 hk10 p).len t)) ∧
    (∀ t, (farPlan10 hk10 p).len t ≤ 3) ∧
    (farPlan10 hk10 p).len 0 + (farPlan10 hk10 p).len 1 ≤ 4 + 1 ∧
    (farPlan10 hk10 p).len 3 + (farPlan10 hk10 p).len 2 ≤ 4 + 1 := by
  obtain ⟨hf0, hf1, hf2, hf3, -, -⟩ := hs
  obtain ⟨hc0, hc1, hc2, hc3, hl0, hl1, hl2, hl3⟩ := farPlan10_facts hk10 p
  refine ⟨fun t => ?_, fun t => ?_, by omega, by omega⟩
  · fin_cases t
    · exact freeOn_of_window (o := 7) (hc0.trans (by norm_num)) hl0 hf3
    · exact freeOn_of_window (o := 0) (hc1.trans (by simp)) hl1 hf0
    · exact freeOn_of_window (o := 2) (hc2.trans (by norm_num)) hl2 hf1
    · exact freeOn_of_window (o := 4) (hc3.trans (by norm_num)) hl3 hf2
  · fin_cases t
    · exact hl0.le
    · exact hl1.le.trans (by norm_num)
    · exact hl2.le.trans (by norm_num)
    · exact hl3.le

open Classical in
/-- Under any rank with the charge facts of a plan with free windows at most three long, each half
of its diagonal running five positions, the cycles whose values at the plan's cuts `b` and `d` rank
below their value at its cut `a`, and whose arc sets over a run plan's windows `0` and `1`, read
over the plan's windows `tL` and `tR`, satisfy `ψL` and `ψR`, have a value of size at most
`chargedBound k w 4 3 T |A|`. -/
theorem exists_runTop_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (ε : ZMod k → Bool × Bool) (R Q : CutPlan k 4) (q : ZMod k)
    (hfree : ∀ t, ∃ o : ℕ, Q.c t = q + (o : ZMod k) ∧ FreeOn ε q o (o + Q.len t))
    (hlen : ∀ t, Q.len t ≤ 3) (he0 : Q.len 0 + Q.len 1 ≤ 4 + 1)
    (he3 : Q.len 3 + Q.len 2 ≤ 4 + 1) {a b d : ZMod k} (hc0 : Q.c 0 = a) (hc1 : Q.c 1 = b)
    (hc3 : Q.c 3 = d) {tL tR : ZMod 4} (hwL : Q.window tL = R.window 0)
    (hwR : Q.window tR = R.window 1) (ψL ψR : Finset (V × V) → Prop) (τ : V → ℕ) {T : ℕ}
    (hT : ∀ X : Finset V, ∑ v ∈ X, τ v ≤ T)
    (hout_div : ∀ v, (outOf (winPairs dom Q (aloneSet G dom ε) 1) v).card /
      w ^ (Q.len 1 - 1) ≤ τ v)
    (hin_div : ∀ v, (inTo (winPairs dom Q (aloneSet G dom ε) 2) v).card /
      w ^ (Q.len 2 - 1) ≤ τ v) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        (Below τ (x b) (x a) ∧ Below τ (x d) (x a)) ∧
          ψL (arcOf dom R x 0) ∧ ψR (arcOf dom R x 1))).image tupleSet ∧
      t.size ≤ chargedBound k w 4 3 T (aloneSet G dom ε).card := by
  subst hc0 hc1 hc3
  obtain ⟨t, hv, hex, hsz⟩ := exists_planTopF_rank G dom hdom hrel ε Q q hfree hlen he0 he3
    (fun s X => (s = tL → ψL X) ∧ (s = tR → ψR X)) τ hT hout_div hin_div (fun _ => True)
  refine ⟨t, hv, ?_, hsz⟩
  rw [hex]
  congr 1
  apply Finset.filter_congr
  intro x _
  have haL : arcOf dom Q x tL = arcOf dom R x 0 := arcOf_congr hwL x
  have haR : arcOf dom Q x tR = arcOf dom R x 1 := arcOf_congr hwR x
  constructor
  · rintro ⟨⟨h1, h3, -⟩, hall⟩
    refine ⟨⟨h1, h3⟩, ?_, ?_⟩
    · have h := (hall tL).1 rfl
      rwa [haL] at h
    · have h := (hall tR).2 rfl
      rwa [haR] at h
  · rintro ⟨⟨h1, h3⟩, hL, hR⟩
    refine ⟨⟨h1, h3, trivial⟩, fun s => ⟨fun hs => ?_, fun hs => ?_⟩⟩
    · rw [hs, haL]
      exact hL
    · rw [hs, haR]
      exact hR

open Classical in
/-- The cycles of a `Shape2233` class read from `p` whose values at `p` and `p + 4` rank below
their value at `p + 7`, and whose arc sets over `[0, 2)` and `[2, 4)` satisfy `ψL` and `ψR`, have a
value of size at most `chargedBound k w 4 3 T |A|` under any rank with the far plan's charge facts.
-/
theorem exists_runFarTop_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk10 : k = 10) (ε : ZMod k → Bool × Bool) (p : ZMod k) (hs : Shape2233 ε p)
    (ψL ψR : Finset (V × V) → Prop) (τ : V → ℕ) {T : ℕ}
    (hT : ∀ X : Finset V, ∑ v ∈ X, τ v ≤ T)
    (hout_div : ∀ v, (outOf (winPairs dom (farPlan10 hk10 p) (aloneSet G dom ε) 1) v).card /
      w ^ ((farPlan10 hk10 p).len 1 - 1) ≤ τ v)
    (hin_div : ∀ v, (inTo (winPairs dom (farPlan10 hk10 p) (aloneSet G dom ε) 2) v).card /
      w ^ ((farPlan10 hk10 p).len 2 - 1) ≤ τ v) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        (Below τ (x p) (x (p + 7)) ∧ Below τ (x (p + 4)) (x (p + 7))) ∧
          ψL (arcOf dom (runPlan10 hk10 p) x 0) ∧ ψR (arcOf dom (runPlan10 hk10 p) x 1))).image
        tupleSet ∧
      t.size ≤ chargedBound k w 4 3 T (aloneSet G dom ε).card := by
  obtain ⟨hfree, hlen, he0, he3⟩ := farPlan10_free hk10 hs
  obtain ⟨hR0, hR1, hRl0, hRl1, -⟩ := runPlans_facts hk10 p
  obtain ⟨hc0, hc1, hc2, hc3, -, hl1, hl2, -⟩ := farPlan10_facts hk10 p
  have hw1 : (farPlan10 hk10 p).window 1 = (runPlan10 hk10 p).window 0 :=
    window_eq_of (hc1.trans hR0.symm) (hl1.trans hRl0.symm)
  have hw2 : (farPlan10 hk10 p).window 2 = (runPlan10 hk10 p).window 1 :=
    window_eq_of (by rw [hc2, hR1]; norm_num) (hl2.trans hRl1.symm)
  exact exists_runTop_value G dom hdom hrel ε (runPlan10 hk10 p) (farPlan10 hk10 p) p hfree hlen
    he0 he3 hc0 hc1 hc3 hw1 hw2 ψL ψR τ hT hout_div hin_div

end CutValue

end BaseMonoidLattice
