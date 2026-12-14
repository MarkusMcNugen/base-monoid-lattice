/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.RunTypes
public import BaseMonoidLattice.RunValleys10

/-!
# The cycles of a run whose middle valley is a product hub

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`, here `N w^4`. A `Shape2233` class read from a valley `p` is cut at `p`,
`p + 2`, `p + 4` and `p + 7` (`runPlan10`). A cycle is of type one when its arc set over `[0, 2)`
is left-fat and its arc set over `[2, 4)` right-fat (`TypeOne`): its value `b` at `p + 2` meets at
least two values at `p` and at least two at `p + 4` in the classes of chains and run labels of those
arc sets. Cut at `p + 2`, `p + 4`, `p + 7` and `p`, with diagonal `(p + 2, p + 7)`, the two-step
paths from `p + 2` number at most twice the classes, `2 (16 w)^2`, per pair from `p + 4` to `p + 7`,
since each value at `p + 4` meets at most two right-fat starts per class (`card_rfat_starts_le`),
and the two-step paths from `p + 7` likewise at most `2 (16 w)^2` per pair from `p + 7` to `p`. So
the type-one cycles have a value of size `O(w^4 N)` with no rank filter
(`exists_typeOne_value`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

variable {V : Type*} [LinearOrder V] [Fintype V] {k w : ℕ} [NeZero k]

/-- The reference plan of a run read from `p` over ten positions: cuts at `p`, `p + 2`, `p + 4` and
`p + 7`. -/
noncomputable def runPlan10 (hk10 : k = 10) (p : ZMod k) : CutPlan k 4 :=
  mirPlan p (show (0 : ℕ) < 2 by norm_num) (show (0 : ℕ) < 2 by norm_num)
    (show (0 : ℕ) < 3 by norm_num) (by omega)

/-- The plan cut at `p + 2`, `p + 4`, `p + 7` and `p`. -/
noncomputable def hubPlan10 (hk10 : k = 10) (p : ZMod k) : CutPlan k 4 :=
  mirPlan (p + 2) (show (0 : ℕ) < 2 by norm_num) (show (0 : ℕ) < 3 by norm_num)
    (show (0 : ℕ) < 3 by norm_num) (by omega)

/-- A run's cycle of type one: its arc set over `[0, 2)` is left-fat and its arc set over `[2, 4)`
right-fat. -/
def TypeOne (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k) (A : Finset (V × V))
    (R : CutPlan k 4) (x : ZMod k → V) : Prop :=
  LFat G dom R A (runLabel G) 0 (arcOf dom R x 0) ∧ RFat G dom R A (runLabel G) 1 (arcOf dom R x 1)

/-- The size bound of the type-one value. -/
def typeOneBound (k w n : ℕ) : ℕ :=
  2 * (4 * ((4 * w) ^ 2 * n) + 1 + 6 * (2 * (16 * w) ^ 2 * ((4 * w) ^ 2 * n)) +
    2 * (2 * (16 * w) ^ 2 * ((4 * w) ^ 2 * n))) + (2 * k + 2) * (4 * ((4 * w) ^ 2 * n))

omit [LinearOrder V] [Fintype V] [NeZero k] in
/-- Two plans with one window at the same positions between the same cuts have the same arc sets
over it. -/
lemma arcSets_congr {dom : V → ZMod k} {A : Finset (V × V)} {P P' : CutPlan k 4} {t t' : ZMod 4}
    (hw : P.window t = P'.window t') (hc : P.c t = P'.c t') (hc' : P.c (t + 1) = P'.c (t' + 1))
    (u u' : V) : arcSets dom P A t u u' = arcSets dom P' A t' u u' := by
  classical
  ext X
  rw [mem_arcSets, mem_arcSets]
  unfold IsArcFrom
  rw [hw, hc, hc']

omit [Fintype V] in
/-- A cycle's arc sets over windows at the same positions are equal. -/
lemma arcOf_congr {dom : V → ZMod k} {P P' : CutPlan k 4} {t t' : ZMod 4}
    (hw : P.window t = P'.window t') (x : ZMod k → V) : arcOf dom P x t = arcOf dom P' x t' := by
  unfold arcOf
  rw [hw]

omit [LinearOrder V] [Fintype V] [NeZero k] in
/-- A window is determined by its cut and its length. -/
lemma window_eq_of {P P' : CutPlan k 4} {t t' : ZMod 4} (hc : P.c t = P'.c t')
    (hl : P.len t = P'.len t') : P.window t = P'.window t' := by
  unfold CutPlan.window
  rw [hc, hl]

/-- The cuts and lengths of the two plans of a run over ten positions, and the windows they share:
the hub plan's window `0` is the reference plan's window `1`, and its window `3` the reference
plan's window `0`. -/
lemma runPlans_facts (hk10 : k = 10) (p : ZMod k) :
    (runPlan10 hk10 p).c 0 = p ∧ (runPlan10 hk10 p).c 1 = p + ((2 : ℕ) : ZMod k) ∧
    (runPlan10 hk10 p).len 0 = 2 ∧ (runPlan10 hk10 p).len 1 = 2 ∧
    (hubPlan10 hk10 p).c 0 = p + ((2 : ℕ) : ZMod k) ∧
    (hubPlan10 hk10 p).c 1 = p + ((4 : ℕ) : ZMod k) ∧
    (hubPlan10 hk10 p).c 2 = p + ((7 : ℕ) : ZMod k) ∧
    (hubPlan10 hk10 p).c 3 = p + ((0 : ℕ) : ZMod k) ∧
    (hubPlan10 hk10 p).len 0 = 2 ∧ (hubPlan10 hk10 p).len 1 = 3 ∧
    (hubPlan10 hk10 p).len 2 = 3 ∧ (hubPlan10 hk10 p).len 3 = 2 ∧
    (runPlan10 hk10 p).c 2 = p + ((4 : ℕ) : ZMod k) := by
  have h10 : ((10 : ℕ) : ZMod k) = 0 := by
    subst hk10
    exact ZMod.natCast_self 10
  refine ⟨mirPlan_c0, mirPlan_c1, mirPlan_len0, mirPlan_len1, ?_, ?_, ?_, ?_, mirPlan_len0,
    mirPlan_len1, mirPlan_len2, ?_, ?_⟩
  · rw [hubPlan10, mirPlan_c0]
    push_cast
    ring
  · rw [hubPlan10, mirPlan_c1]
    push_cast
    ring
  · rw [hubPlan10, mirPlan_c2]
    push_cast
    ring
  · rw [hubPlan10, mirPlan_c3]
    push_cast at h10 ⊢
    linear_combination h10
  · rw [hubPlan10, mirPlan_len3]
    omega
  · rw [runPlan10, mirPlan_c2]

open Classical in
/-- The type-one cycles of a `Shape2233` class over ten positions have a value of size at most
`typeOneBound`, which is `O(w^4 N)`: cut at `p + 2`, `p + 4`, `p + 7` and `p`, each value at
`p + 4` or `p` meets at most two product hubs per class of chains and run labels. -/
theorem exists_typeOne_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk10 : k = 10) (ε : ZMod k → Bool × Bool) (p : ZMod k) (hs : Shape2233 ε p) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter
        (TypeOne G dom (aloneSet G dom ε) (runPlan10 hk10 p))).image tupleSet ∧
      t.size ≤ typeOneBound k w (aloneSet G dom ε).card := by
  classical
  obtain ⟨hf0, hf1, hf2, hf3, -, -⟩ := hs
  set A := aloneSet G dom ε with hAdef
  have hAE : A ⊆ G.E := aloneSet_subset ε
  have hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1 := fun e he => hdom e (hAE he)
  set R := runPlan10 hk10 p with hRdef
  set Q := hubPlan10 hk10 p with hQdef
  obtain ⟨hR0, hR1, hRl0, hRl1, hQ0, hQ1, hQ2, hQ3, hQl0, hQl1, hQl2, hQl3, hR2⟩ :=
    runPlans_facts hk10 p
  have h2 : ((2 : ℕ) : ZMod k) = 2 := by norm_num
  -- the shared windows
  have hw0 : Q.window 0 = R.window 1 := window_eq_of (hQ0.trans hR1.symm) (hQl0.trans hRl1.symm)
  have hw3 : Q.window 3 = R.window 0 := window_eq_of (by rw [hQ3, hR0]; simp)
    (hQl3.trans hRl0.symm)
  have hs0 : ∀ u u', arcSets dom Q A 0 u u' = arcSets dom R A 1 u u' :=
    arcSets_congr hw0 (hQ0.trans hR1.symm) (by rw [show (0 : ZMod 4) + 1 = 1 by decide,
      show (1 : ZMod 4) + 1 = 2 by decide, hQ1, hR2])
  have hs3 : ∀ u u', arcSets dom Q A 3 u u' = arcSets dom R A 0 u u' :=
    arcSets_congr hw3 (by rw [hQ3, hR0]; simp) (by rw [show (3 : ZMod 4) + 1 = 0 by decide,
      show (0 : ZMod 4) + 1 = 1 by decide, hQ0, hR1])
  -- the classes of chains and run labels over the two windows of the run are chains
  have hC1 : ∀ σ, IsChain' (chainClass G dom R A (runLabel G) 1 σ) := fun σ =>
    isChain_chainClass_runLabel G dom hrel ε R 1 p 2 hR1 (by rw [hRl1]; exact hf1) σ
  have hC0 : ∀ σ, IsChain' (chainClass G dom R A (runLabel G) 0 σ) := fun σ =>
    isChain_chainClass_runLabel G dom hrel ε R 0 p 0 (by rw [hR0]; simp)
      (by rw [hRl0]; exact hf0) σ
  -- the arc predicates and the kept pairs
  set φ : ZMod 4 → Finset (V × V) → Prop := fun t X =>
    (t = 0 → RFat G dom R A (runLabel G) 1 X) ∧ (t = 3 → LFat G dom R A (runLabel G) 0 X)
    with hφ
  set E' := centerF dom Q A φ with hE'
  have hE : ∀ b ∈ E', cdom dom Q b.2 = cdom dom Q b.1 + 1 := fun b hb => cdom_centerF hA hb
  have hcard16 : Fintype.card (Fin 2 → Fin w × (Bool × Bool × Bool × Bool)) = (16 * w) ^ 2 := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    simp
    ring
  -- arc sets over each window
  have harcs : ∀ s : ZMod 4, (arcsOver dom Q A s).card ≤ (4 * w) ^ 2 * A.card := by
    intro s
    have hle : ∀ (o L : ℕ), Q.c s = p + (o : ZMod k) → Q.len s = L → L ≤ 3 →
        FreeOn ε p o (o + L) → (arcsOver dom Q A s).card ≤ (4 * w) ^ 2 * A.card := by
      intro o L hcs hl hL3 hf
      have h := card_arcsOver_le_of_freeOn_exp G dom ε Q s p o hcs (by rw [hl]; exact hf)
      refine h.trans ?_
      rcases Nat.eq_zero_or_pos A.card with h0 | hApos
      · calc (4 * w) ^ (Q.len s - 1) * (aloneSet G dom ε).card
            = (4 * w) ^ (Q.len s - 1) * A.card := rfl
          _ = 0 := by rw [h0, mul_zero]
          _ ≤ _ := Nat.zero_le _
      · obtain ⟨e0, -⟩ := Finset.card_pos.mp hApos
        have hw : 1 ≤ 4 * w := by
          have := (G.chainOf e0).pos
          omega
        rw [hl]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hw (by omega))
    fin_cases s
    · exact hle 2 2 hQ0 hQl0 (by norm_num) hf1
    · exact hle 4 3 hQ1 hQl1 (by norm_num) hf2
    · exact hle 7 3 hQ2 hQl2 (by norm_num) hf3
    · exact hle 0 2 hQ3 hQl3 (by norm_num) hf0
  have hU : ∑ s, (arcsOver dom Q A s).card ≤ 4 * ((4 * w) ^ 2 * A.card) := by
    calc ∑ s, (arcsOver dom Q A s).card ≤ ∑ _s : ZMod 4, (4 * w) ^ 2 * A.card :=
          Finset.sum_le_sum fun s _ => harcs s
      _ = 4 * ((4 * w) ^ 2 * A.card) := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  -- the pairs kept over a window number at most its arc sets
  have hpairs : ∀ s : ZMod 4, (E'.filter (fun q => cdom dom Q q.1 = s)).card ≤
      (4 * w) ^ 2 * A.card := by
    intro s
    refine (Finset.card_le_card ?_).trans ((card_winPairs_le Q hA s).trans (harcs s))
    intro q hq
    obtain ⟨hqE, hqs⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨centerF_subset hqE, hqs⟩
  -- a kept pair over a window comes from a kept arc set over that window
  have hkept : ∀ q ∈ E', ∃ X ∈ arcSets dom Q A (cdom dom Q q.1) q.1 q.2,
      φ (cdom dom Q q.1) X := by
    intro q hq
    obtain ⟨t, X, hX⟩ := mem_centerF.mp hq
    obtain ⟨hXa, hXφ⟩ := mem_arcSetsF.mp hX
    have ht : cdom dom Q q.1 = t := cdom_eq (dom_of_isArcFrom hA hXa).1.symm
    rw [ht]
    exact ⟨X, mem_arcSets.mpr hXa, hXφ⟩
  -- two-step paths from the hub
  have hp0 : (pathsFrom E' (cdom dom Q) 0).card ≤ 2 * (16 * w) ^ 2 * ((4 * w) ^ 2 * A.card) := by
    have hin : ∀ q ∈ E'.filter (fun q => cdom dom Q q.1 = 0 + 1),
        (inTo E' q.1).card ≤ 2 * (16 * w) ^ 2 := by
      intro q hq
      obtain ⟨-, hq1⟩ := Finset.mem_filter.mp hq
      have hsub : (inTo E' q.1).image Prod.fst ⊆ Finset.univ.filter
          (fun b => ∃ Y ∈ arcSets dom R A 1 b q.1, RFat G dom R A (runLabel G) 1 Y) := by
        intro b hb
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨hrE, hr2⟩ := mem_inTo.mp hr
        have hr0 : cdom dom Q r.1 = 0 := by
          have h := hE r hrE
          rw [hr2, hq1] at h
          have h' : cdom dom Q r.1 = 0 + 1 - 1 := by rw [h]; ring
          simpa using h'
        obtain ⟨Y, hY, hYφ⟩ := hkept r hrE
        rw [hr0] at hY hYφ
        rw [hs0, hr2] at hY
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Y, hY, hYφ.1 rfl⟩
      have hinj : Set.InjOn Prod.fst (inTo E' q.1 : Set (V × V)) := by
        intro r hr r' hr' h
        exact Prod.ext h ((mem_inTo.mp hr).2.trans (mem_inTo.mp hr').2.symm)
      calc (inTo E' q.1).card = ((inTo E' q.1).image Prod.fst).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ _ := Finset.card_le_card hsub
        _ ≤ 2 * Fintype.card (Fin (R.len 1) → Fin w × (Bool × Bool × Bool × Bool)) :=
            card_rfat_starts_le hC1 q.1
        _ = 2 * (16 * w) ^ 2 := by rw [hRl1, hcard16]
    calc (pathsFrom E' (cdom dom Q) 0).card
        ≤ ∑ q ∈ E'.filter (fun q => cdom dom Q q.1 = 0 + 1), (inTo E' q.1).card :=
          card_pathsFrom_le_sum_prev E' (cdom dom Q) 0 hE
      _ ≤ ∑ _q ∈ E'.filter (fun q => cdom dom Q q.1 = 0 + 1), 2 * (16 * w) ^ 2 :=
          Finset.sum_le_sum hin
      _ = (E'.filter (fun q => cdom dom Q q.1 = 0 + 1)).card * (2 * (16 * w) ^ 2) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (4 * w) ^ 2 * A.card * (2 * (16 * w) ^ 2) :=
          Nat.mul_le_mul_right _ (hpairs (0 + 1))
      _ = 2 * (16 * w) ^ 2 * ((4 * w) ^ 2 * A.card) := by ring
  -- two-step paths from the far cut into the hub
  have hp2 : (pathsFrom E' (cdom dom Q) 2).card ≤ 2 * (16 * w) ^ 2 * ((4 * w) ^ 2 * A.card) := by
    have hout : ∀ q ∈ E'.filter (fun q => cdom dom Q q.1 = 2),
        (outOf E' q.2).card ≤ 2 * (16 * w) ^ 2 := by
      intro q hq
      obtain ⟨hqE, hq2⟩ := Finset.mem_filter.mp hq
      have hq3 : cdom dom Q q.2 = 3 := by rw [hE q hqE, hq2]; decide
      have hsub : (outOf E' q.2).image Prod.snd ⊆ Finset.univ.filter
          (fun b => ∃ X ∈ arcSets dom R A 0 q.2 b, LFat G dom R A (runLabel G) 0 X) := by
        intro b hb
        obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨hrE, hr1⟩ := mem_outOf.mp hr
        obtain ⟨X, hX, hXφ⟩ := hkept r hrE
        rw [hr1, hq3] at hX hXφ
        rw [hs3] at hX
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, X, hX, hXφ.2 rfl⟩
      have hinj : Set.InjOn Prod.snd (outOf E' q.2 : Set (V × V)) := by
        intro r hr r' hr' h
        exact Prod.ext ((mem_outOf.mp hr).2.trans (mem_outOf.mp hr').2.symm) h
      calc (outOf E' q.2).card = ((outOf E' q.2).image Prod.snd).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ _ := Finset.card_le_card hsub
        _ ≤ 2 * Fintype.card (Fin (R.len 0) → Fin w × (Bool × Bool × Bool × Bool)) :=
            card_lfat_ends_le hC0 q.2
        _ = 2 * (16 * w) ^ 2 := by rw [hRl0, hcard16]
    calc (pathsFrom E' (cdom dom Q) 2).card
        ≤ ∑ q ∈ E'.filter (fun q => cdom dom Q q.1 = 2), (outOf E' q.2).card :=
          card_pathsFrom_le_sum E' (cdom dom Q) 2
      _ ≤ ∑ _q ∈ E'.filter (fun q => cdom dom Q q.1 = 2), 2 * (16 * w) ^ 2 :=
          Finset.sum_le_sum hout
      _ = (E'.filter (fun q => cdom dom Q q.1 = 2)).card * (2 * (16 * w) ^ 2) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (4 * w) ^ 2 * A.card * (2 * (16 * w) ^ 2) := Nat.mul_le_mul_right _ (hpairs 2)
      _ = 2 * (16 * w) ^ 2 * ((4 * w) ^ 2 * A.card) := by ring
  obtain ⟨t, hv, hex, hsz⟩ := exists_diagCut_bound_valueF Q φ hA E' subset_rfl
    (fun _ => True) (Finset.filter_true_of_mem (fun _ _ => trivial)).symm (fun _ => True)
    hU hp0 hp2
  refine ⟨t, hv, ?_, hsz⟩
  rw [hex]
  congr 1
  apply Finset.filter_congr
  intro x _
  have ha0 : arcOf dom Q x 0 = arcOf dom R x 1 := arcOf_congr hw0 x
  have ha3 : arcOf dom Q x 3 = arcOf dom R x 0 := arcOf_congr hw3 x
  constructor
  · rintro ⟨-, hall⟩
    have h0 := (hall 0).1 rfl
    have h3 := (hall 3).2 rfl
    rw [ha0] at h0
    rw [ha3] at h3
    exact ⟨h3, h0⟩
  · rintro ⟨hL, hR⟩
    refine ⟨⟨trivial, trivial⟩, fun s => ⟨fun hs0' => ?_, fun hs3' => ?_⟩⟩
    · rw [hs0', ha0]
      exact hR
    · rw [hs3', ha3]
      exact hL

end CutValue

end BaseMonoidLattice
