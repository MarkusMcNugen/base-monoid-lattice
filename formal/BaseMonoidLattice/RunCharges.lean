/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.RunCompound
public import BaseMonoidLattice.RunTypes

/-!
# Charges of a top over a glued window

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`. The starts of arc sets into a value that are not left-fat number at most one
per class of chains and run labels (`card_lthin_starts_le`), and the ends of arc sets out of a value
that are not right-fat likewise (`card_rthin_ends_le`); so the middles of glued arc sets that are
not left-fat, or not right-fat, number at most one per class per arc set over the other window
(`sum_card_midSet_le_left`, `sum_card_midSet_le_right`). Pairs joined through a middle by run arc
sets that are not both fat lie in the thin compositions of their classes, where Lemma A bounds the
smaller of two ranks (`sum_min_le_of_typeTwo`). With a one-position window beside the glued one,
the two-step paths across it number at most that bound (`card_pathsFrom_two_glued_le`,
`card_pathsFrom_zero_glued_le`); over free windows on the other side, the plan-top charge bounds
them (`card_pathsFrom_top_le`, `card_pathsFrom_top_three_le`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

/-- A sum over a union of finite sets is at most the sum of the sums over them. -/
lemma sum_biUnion_le_sum {ι β : Type*} [DecidableEq β] (s : Finset ι) (g : ι → Finset β)
    (f : β → ℕ) : ∑ q ∈ s.biUnion g, f q ≤ ∑ i ∈ s, ∑ q ∈ g i, f q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hi]
      have h := Finset.sum_union_inter (s₁ := g i) (s₂ := s.biUnion g) (f := f)
      omega

section Thin

variable {V : Type*} [LinearOrder V] [Fintype V] {k w : ℕ} {β : Type*}

omit [Fintype V] in
/-- An arc set over a window follows some sequence of chains and labels. -/
lemma exists_follows (G : ChainGraph V (ZMod k) w) {dom : V → ZMod k} {m : ℕ} {P : CutPlan k m}
    {A : Finset (V × V)} (lab : V × V → β) {t : ZMod m} {Z : Finset (V × V)}
    (hZ : IsArcSet dom A (P.window t) Z) : ∃ σ, Follows G dom P lab t σ Z := by
  classical
  have hpick : ∀ r : Fin (P.len t), ∃ e ∈ Z, dom e.1 = P.c t + ((r : ℕ) : ZMod k) := by
    intro r
    obtain ⟨e, ⟨he, hed⟩, _⟩ := hZ.2.1 _ (P.mem_window.mpr ⟨r, r.isLt, rfl⟩)
    exact ⟨e, he, hed⟩
  refine ⟨fun r => (G.chainOf (hpick r).choose, lab (hpick r).choose), fun e he r hr hed => ?_⟩
  obtain ⟨hc, hcd⟩ := (hpick ⟨r, hr⟩).choose_spec
  rw [injOn_dom_of_isArcSet hZ he hc (hed.trans hcd.symm)]

open Classical in
/-- The starts of arc sets into `b` that are not left-fat number at most one per class: in the
class such an arc set follows, `b` meets only its start. -/
theorem card_lthin_starts_le (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k) {m : ℕ}
    (P : CutPlan k m) (A : Finset (V × V)) (lab : V × V → β) [Fintype β] (t : ZMod m) (b : V) :
    (Finset.univ.filter (fun a => ∃ X ∈ arcSets dom P A t a b,
      ¬ LFat G dom P A lab t X)).card ≤ Fintype.card (Fin (P.len t) → Fin w × β) := by
  set H : (Fin (P.len t) → Fin w × β) → Finset V := fun σ =>
    ((chainClass G dom P A lab t σ).filter
      (fun e => e.2 = b ∧ fanIn (chainClass G dom P A lab t σ) b ≤ 1)).image Prod.fst with hH
  have hsub : Finset.univ.filter (fun a => ∃ X ∈ arcSets dom P A t a b,
      ¬ LFat G dom P A lab t X) ⊆ Finset.univ.biUnion H := by
    intro a ha
    obtain ⟨X, hX, hnot⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨σ, hf⟩ := exists_follows G lab (mem_arcSets.mp hX).1
    have hfan : fanIn (chainClass G dom P A lab t σ) b ≤ 1 := by
      by_contra h
      exact hnot ⟨σ, b, hf, endsAt_of_isArcFrom (mem_arcSets.mp hX), by omega⟩
    exact Finset.mem_biUnion.mpr ⟨σ, Finset.mem_univ _, Finset.mem_image.mpr
      ⟨(a, b), Finset.mem_filter.mpr ⟨mem_chainClass_of_follows hX hf, rfl, hfan⟩, rfl⟩⟩
  have hHc : ∀ σ, (H σ).card ≤ 1 := by
    intro σ
    refine Finset.card_image_le.trans ?_
    by_cases hfan : fanIn (chainClass G dom P A lab t σ) b ≤ 1
    · refine (Finset.card_le_card fun e he => ?_).trans hfan
      obtain ⟨heC, he2, -⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨heC, he2⟩
    · rw [Finset.filter_false_of_mem (fun e _ h => hfan h.2), Finset.card_empty]
      omega
  calc _ ≤ (Finset.univ.biUnion H).card := Finset.card_le_card hsub
    _ ≤ ∑ σ, (H σ).card := Finset.card_biUnion_le
    _ ≤ ∑ _σ : Fin (P.len t) → Fin w × β, 1 := Finset.sum_le_sum (fun σ _ => hHc σ)
    _ = Fintype.card (Fin (P.len t) → Fin w × β) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]

open Classical in
/-- The ends of arc sets out of `b` that are not right-fat number at most one per class: in the
class such an arc set follows, `b` meets only its end. -/
theorem card_rthin_ends_le (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k) {m : ℕ}
    (P : CutPlan k m) (A : Finset (V × V)) (lab : V × V → β) [Fintype β] (t : ZMod m) (b : V) :
    (Finset.univ.filter (fun s => ∃ Y ∈ arcSets dom P A t b s,
      ¬ RFat G dom P A lab t Y)).card ≤ Fintype.card (Fin (P.len t) → Fin w × β) := by
  set H : (Fin (P.len t) → Fin w × β) → Finset V := fun σ =>
    ((chainClass G dom P A lab t σ).filter
      (fun e => e.1 = b ∧ fanOut (chainClass G dom P A lab t σ) b ≤ 1)).image Prod.snd with hH
  have hsub : Finset.univ.filter (fun s => ∃ Y ∈ arcSets dom P A t b s,
      ¬ RFat G dom P A lab t Y) ⊆ Finset.univ.biUnion H := by
    intro s hs
    obtain ⟨Y, hY, hnot⟩ := (Finset.mem_filter.mp hs).2
    obtain ⟨σ, hf⟩ := exists_follows G lab (mem_arcSets.mp hY).1
    have hfan : fanOut (chainClass G dom P A lab t σ) b ≤ 1 := by
      by_contra h
      exact hnot ⟨σ, b, hf, startsAt_of_isArcFrom (mem_arcSets.mp hY), by omega⟩
    exact Finset.mem_biUnion.mpr ⟨σ, Finset.mem_univ _, Finset.mem_image.mpr
      ⟨(b, s), Finset.mem_filter.mpr ⟨mem_chainClass_of_follows hY hf, rfl, hfan⟩, rfl⟩⟩
  have hHc : ∀ σ, (H σ).card ≤ 1 := by
    intro σ
    refine Finset.card_image_le.trans ?_
    by_cases hfan : fanOut (chainClass G dom P A lab t σ) b ≤ 1
    · refine (Finset.card_le_card fun e he => ?_).trans hfan
      obtain ⟨heC, he1, -⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨heC, he1⟩
    · rw [Finset.filter_false_of_mem (fun e _ h => hfan h.2), Finset.card_empty]
      omega
  calc _ ≤ (Finset.univ.biUnion H).card := Finset.card_le_card hsub
    _ ≤ ∑ σ, (H σ).card := Finset.card_biUnion_le
    _ ≤ ∑ _σ : Fin (P.len t) → Fin w × β, 1 := Finset.sum_le_sum (fun σ _ => hHc σ)
    _ = Fintype.card (Fin (P.len t) → Fin w × β) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]

/-- Lemma A over the thin compositions of the classes: pairs joined through a middle by arc sets
over windows `t` and `t + 1` that are not both fat sum the smaller of two ranks to at most twice the
ranks' bound per pair of classes. -/
theorem sum_min_le_of_typeTwo (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k) {m : ℕ}
    (P : CutPlan k m) (A : Finset (V × V)) (lab : V × V → β) [Fintype β] {t : ZMod m}
    (hC0 : ∀ σ, IsChain' (chainClass G dom P A lab t σ))
    (hC1 : ∀ σ, IsChain' (chainClass G dom P A lab (t + 1) σ)) (S : Finset (V × V))
    (hS : ∀ q ∈ S, ∃ b X Y, X ∈ arcSets dom P A t q.1 b ∧ Y ∈ arcSets dom P A (t + 1) b q.2 ∧
      ¬ (LFat G dom P A lab t X ∧ RFat G dom P A lab (t + 1) Y))
    (τ : V → ℕ) {T : ℕ} (hT : ∀ X : Finset V, ∑ v ∈ X, τ v ≤ T) :
    ∑ q ∈ S, min (τ q.1) (τ q.2) ≤ Fintype.card (Fin (P.len t) → Fin w × β) *
      Fintype.card (Fin (P.len (t + 1)) → Fin w × β) * (2 * T) := by
  classical
  set U := (Finset.univ : Finset ((Fin (P.len t) → Fin w × β) ×
    (Fin (P.len (t + 1)) → Fin w × β))).biUnion
    (fun στ => compThin (chainClass G dom P A lab t στ.1)
      (chainClass G dom P A lab (t + 1) στ.2)) with hU
  have hsub : S ⊆ U := by
    intro q hq
    obtain ⟨b, X, Y, hX, hY, hnot⟩ := hS q hq
    obtain ⟨σ, σ', hq'⟩ := mem_compThin_of_not_fat hX hY hnot
    exact Finset.mem_biUnion.mpr ⟨(σ, σ'), Finset.mem_univ _, hq'⟩
  calc ∑ q ∈ S, min (τ q.1) (τ q.2) ≤ ∑ q ∈ U, min (τ q.1) (τ q.2) :=
        Finset.sum_le_sum_of_subset hsub
    _ ≤ ∑ στ ∈ (Finset.univ : Finset ((Fin (P.len t) → Fin w × β) ×
          (Fin (P.len (t + 1)) → Fin w × β))),
          ∑ q ∈ compThin (chainClass G dom P A lab t στ.1)
            (chainClass G dom P A lab (t + 1) στ.2), min (τ q.1) (τ q.2) :=
        sum_biUnion_le_sum _ _ _
    _ ≤ ∑ _στ ∈ (Finset.univ : Finset ((Fin (P.len t) → Fin w × β) ×
          (Fin (P.len (t + 1)) → Fin w × β))), 2 * T := by
        refine Finset.sum_le_sum fun στ _ => ?_
        refine (sum_min_compThin_le (hC0 στ.1) (hC1 στ.2) τ τ).trans ?_
        have h1 := hT ((compThin (chainClass G dom P A lab t στ.1)
          (chainClass G dom P A lab (t + 1) στ.2)).image Prod.fst)
        have h2 := hT ((compThin (chainClass G dom P A lab t στ.1)
          (chainClass G dom P A lab (t + 1) στ.2)).image Prod.snd)
        omega
    _ = Fintype.card (Fin (P.len t) → Fin w × β) *
          Fintype.card (Fin (P.len (t + 1)) → Fin w × β) * (2 * T) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, smul_eq_mul]

end Thin

section Mid

variable {V : Type*} [LinearOrder V] [Fintype V] {k : ℕ} {dom : V → ZMod k}
  {A : Finset (V × V)} {φR : ZMod 4 → Finset (V × V) → Prop} [∀ t, DecidablePred (φR t)]

/-- With at most `M` starts joined to each middle by a kept arc set over window `0`, the middles
over all pairs number at most `M` per arc set over window `1`. -/
theorem sum_card_midSet_le_left (R : CutPlan k 4) {M : ℕ}
    (hM : ∀ b, (Finset.univ.filter (fun a => (arcSetsF dom R A φR 0 a b).Nonempty)).card ≤ M) :
    ∑ q : V × V, (midSet dom A R φR q.1 q.2).card ≤ M * (arcsOver dom R A 1).card := by
  classical
  set W1 := Finset.univ.filter (fun bs : V × V => (arcSetsF dom R A φR 1 bs.1 bs.2).Nonempty)
    with hW1
  have hW1c : W1.card ≤ (arcsOver dom R A 1).card := by
    calc W1.card = ∑ _bs ∈ W1, 1 := Finset.card_eq_sum_ones _
      _ ≤ ∑ bs ∈ W1, (arcSets dom R A 1 bs.1 bs.2).card := Finset.sum_le_sum fun bs hbs => by
          obtain ⟨X, hX⟩ := (Finset.mem_filter.mp hbs).2
          exact Finset.card_pos.mpr ⟨X, mem_arcSets.mpr (mem_arcSetsF.mp hX).1⟩
      _ ≤ (arcsOver dom R A 1).card := sum_card_arcSets_window_le R 1 W1
  rw [← Finset.card_sigma]
  calc (Finset.univ.sigma (fun q : V × V => midSet dom A R φR q.1 q.2)).card
      ≤ (W1.biUnion (fun bs => (Finset.univ.filter
          (fun a => (arcSetsF dom R A φR 0 a bs.1).Nonempty)).image
            (fun a => (⟨(a, bs.2), bs.1⟩ : (_ : V × V) × V)))).card := by
        apply Finset.card_le_card
        rintro ⟨q, b⟩ hqb
        obtain ⟨h0, h1⟩ := mem_midSet.mp (Finset.mem_sigma.mp hqb).2
        exact Finset.mem_biUnion.mpr ⟨(b, q.2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
          Finset.mem_image.mpr ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩, rfl⟩⟩
    _ ≤ ∑ bs ∈ W1, ((Finset.univ.filter
          (fun a => (arcSetsF dom R A φR 0 a bs.1).Nonempty)).image
            (fun a => (⟨(a, bs.2), bs.1⟩ : (_ : V × V) × V))).card := Finset.card_biUnion_le
    _ ≤ ∑ _bs ∈ W1, M := Finset.sum_le_sum fun bs _ => Finset.card_image_le.trans (hM bs.1)
    _ = M * W1.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ M * (arcsOver dom R A 1).card := Nat.mul_le_mul_left _ hW1c

/-- With at most `M` ends joined to each middle by a kept arc set over window `1`, the middles over
all pairs number at most `M` per arc set over window `0`. -/
theorem sum_card_midSet_le_right (R : CutPlan k 4) {M : ℕ}
    (hM : ∀ b, (Finset.univ.filter (fun s => (arcSetsF dom R A φR 1 b s).Nonempty)).card ≤ M) :
    ∑ q : V × V, (midSet dom A R φR q.1 q.2).card ≤ M * (arcsOver dom R A 0).card := by
  classical
  set W0 := Finset.univ.filter (fun ab : V × V => (arcSetsF dom R A φR 0 ab.1 ab.2).Nonempty)
    with hW0
  have hW0c : W0.card ≤ (arcsOver dom R A 0).card := by
    calc W0.card = ∑ _ab ∈ W0, 1 := Finset.card_eq_sum_ones _
      _ ≤ ∑ ab ∈ W0, (arcSets dom R A 0 ab.1 ab.2).card := Finset.sum_le_sum fun ab hab => by
          obtain ⟨X, hX⟩ := (Finset.mem_filter.mp hab).2
          exact Finset.card_pos.mpr ⟨X, mem_arcSets.mpr (mem_arcSetsF.mp hX).1⟩
      _ ≤ (arcsOver dom R A 0).card := sum_card_arcSets_window_le R 0 W0
  rw [← Finset.card_sigma]
  calc (Finset.univ.sigma (fun q : V × V => midSet dom A R φR q.1 q.2)).card
      ≤ (W0.biUnion (fun ab => (Finset.univ.filter
          (fun s => (arcSetsF dom R A φR 1 ab.2 s).Nonempty)).image
            (fun s => (⟨(ab.1, s), ab.2⟩ : (_ : V × V) × V)))).card := by
        apply Finset.card_le_card
        rintro ⟨q, b⟩ hqb
        obtain ⟨h0, h1⟩ := mem_midSet.mp (Finset.mem_sigma.mp hqb).2
        exact Finset.mem_biUnion.mpr ⟨(q.1, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩,
          Finset.mem_image.mpr ⟨q.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩⟩
    _ ≤ ∑ ab ∈ W0, ((Finset.univ.filter
          (fun s => (arcSetsF dom R A φR 1 ab.2 s).Nonempty)).image
            (fun s => (⟨(ab.1, s), ab.2⟩ : (_ : V × V) × V))).card := Finset.card_biUnion_le
    _ ≤ ∑ _ab ∈ W0, M := Finset.sum_le_sum fun ab _ => Finset.card_image_le.trans (hM ab.2)
    _ = M * W0.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ M * (arcsOver dom R A 0).card := Nat.mul_le_mul_left _ hW0c

end Mid

section Glued

variable {V : Type*} [LinearOrder V] [Fintype V] {k w : ℕ} [NeZero k]

omit [LinearOrder V] [Fintype V] [NeZero k] in
/-- An arc set over a window one position long is the tuple from its start to its end. -/
lemma mem_of_isArcFrom_len_one {dom : V → ZMod k} {A : Finset (V × V)} {m : ℕ}
    {P : CutPlan k m} {t : ZMod m} (hl : P.len t = 1) {u u' : V} {X : Finset (V × V)}
    (hX : IsArcFrom dom P A t u u' X) : (u, u') ∈ A := by
  obtain ⟨e, he, hed, he1⟩ := hX.2.1
  obtain ⟨f, hf, hfd, hf2⟩ := hX.2.2
  have hn := P.next t
  rw [hl, Nat.cast_one] at hn
  have h1 : dom e.1 + 1 = dom f.1 + 1 := by rw [hed, hn, hfd]
  have hef : e = f := injOn_dom_of_isArcSet hX.1 he hf (add_right_cancel h1)
  have hue : (u, u') = e := by
    rw [← he1, ← hf2, hef]
  rw [hue]
  exact hX.1.1 he

omit [NeZero k] in
/-- The two-step paths into a top across a one-position window `2` beside a glued window `3`, under
a rank at least the degree, number at most twice the rank's bound per pair of classes of the run
windows: each pair over the glued window is joined through a middle by run arc sets that are not
both fat. -/
theorem card_pathsFrom_two_glued_le (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (A : Finset (V × V)) (hAE : A ⊆ G.E)
    (P R : CutPlan k 4) (hc : P.c 3 = R.c 0) (hl : P.len 3 = R.len 0 + R.len 1)
    (hP2 : P.len 2 = 1) (φR : ZMod 4 → Finset (V × V) → Prop) [∀ t, DecidablePred (φR t)]
    (hψ : ∀ X Y, φR 0 X → φR 1 Y →
      ¬ (LFat G dom R A (runLabel G) 0 X ∧ RFat G dom R A (runLabel G) (0 + 1) Y))
    (hC0 : ∀ σ, IsChain' (chainClass G dom R A (runLabel G) 0 σ))
    (hC1 : ∀ σ, IsChain' (chainClass G dom R A (runLabel G) (0 + 1) σ))
    (τ : V → ℕ) {T : ℕ} (hT : ∀ X : Finset V, ∑ v ∈ X, τ v ≤ T)
    (hτ : ∀ v, G.deg v ≤ τ v) :
    (pathsFrom (topE (centerF dom P A (compPred dom R 3 φR)) (cdom dom P) τ)
      (cdom dom P) 2).card ≤
      Fintype.card (Fin (R.len 0) → Fin w × (Bool × Bool × Bool × Bool)) *
        Fintype.card (Fin (R.len (0 + 1)) → Fin w × (Bool × Bool × Bool × Bool)) * (2 * T) := by
  classical
  have hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1 := fun e he => hdom e (hAE he)
  set C := centerF dom P A (compPred dom R 3 φR) with hC
  set E' := topE C (cdom dom P) τ with hE'
  have hE'C : E' ⊆ C := topE_subset
  have hκ : ∀ b ∈ E', cdom dom P b.2 = cdom dom P b.1 + 1 := fun b hb => cdom_centerF hA (hE'C hb)
  have h23 : (2 : ZMod 4) + 1 = 3 := by decide
  have h01 : (0 : ZMod 4) + 1 = 1 := by decide
  have hsum := card_pathsFrom_le_sum_prev E' (cdom dom P) 2 hκ
  rw [h23] at hsum
  set S := E'.filter (fun q => cdom dom P q.1 = 3) with hS
  have hmin : ∀ q ∈ S, (inTo E' q.1).card ≤ min (τ q.1) (τ q.2) := by
    intro q hq
    obtain ⟨hqE, hq3⟩ := Finset.mem_filter.mp hq
    have hle : τ q.1 ≤ τ q.2 := by
      rcases (Finset.mem_filter.mp hqE).2.2 hq3 with h | ⟨h, -⟩ <;> omega
    have hin : (inTo E' q.1).card ≤ G.indeg q.1 := by
      apply Finset.card_le_card
      intro r hr
      obtain ⟨hrE, hr2⟩ := mem_inTo.mp hr
      obtain ⟨t', ht'⟩ := mem_centerF.mp (hE'C hrE)
      have hct : cdom dom P r.1 = t' := cdom_of_arcSetsF_nonempty hA ht'
      have hr1 : cdom dom P r.1 = 2 := by
        have h := hκ r hrE
        rw [hr2, hq3] at h
        have h' : cdom dom P r.1 = 3 - 1 := by rw [h]; ring
        rw [h']
        decide
      obtain ⟨X, hX⟩ := ht'
      rw [← hct, hr1] at hX
      exact Finset.mem_filter.mpr ⟨hAE (mem_of_isArcFrom_len_one hP2 (mem_arcSetsF.mp hX).1),
        hr2⟩
    have hdeg : G.indeg q.1 ≤ G.deg q.1 := Nat.le_add_left _ _
    exact le_min ((hin.trans hdeg).trans (hτ q.1)) (((hin.trans hdeg).trans (hτ q.1)).trans hle)
  have hS2 : ∀ q ∈ S, ∃ b X Y, X ∈ arcSets dom R A 0 q.1 b ∧
      Y ∈ arcSets dom R A (0 + 1) b q.2 ∧
      ¬ (LFat G dom R A (runLabel G) 0 X ∧ RFat G dom R A (runLabel G) (0 + 1) Y) := by
    intro q hq
    obtain ⟨hqE, hq3⟩ := Finset.mem_filter.mp hq
    obtain ⟨t', ht'⟩ := mem_centerF.mp (hE'C hqE)
    rw [← cdom_of_arcSetsF_nonempty hA ht', hq3] at ht'
    obtain ⟨Z, hZ⟩ := ht'
    rw [← exp_glueVal hA hc hl q, glueVal, FVal.mem_exp_sumOver] at hZ
    obtain ⟨b, hb, hZb⟩ := hZ
    obtain ⟨X, hX, Y, hY, -⟩ := (mem_exp_glueTerm hA hb).mp hZb
    refine ⟨b, X, Y, mem_arcSets.mpr (mem_arcSetsF.mp hX).1, ?_,
      hψ X Y (mem_arcSetsF.mp hX).2 (mem_arcSetsF.mp hY).2⟩
    rw [h01]
    exact mem_arcSets.mpr (mem_arcSetsF.mp hY).1
  calc (pathsFrom E' (cdom dom P) 2).card ≤ ∑ q ∈ S, (inTo E' q.1).card := hsum
    _ ≤ ∑ q ∈ S, min (τ q.1) (τ q.2) := Finset.sum_le_sum hmin
    _ ≤ _ := sum_min_le_of_typeTwo G dom R A (runLabel G) hC0 hC1 S hS2 τ hT

omit [NeZero k] in
/-- The two-step paths from a top across a glued window `0` and a one-position window `1`, under a
rank at least the degree, number at most twice the rank's bound per pair of classes of the run
windows. -/
theorem card_pathsFrom_zero_glued_le (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (A : Finset (V × V)) (hAE : A ⊆ G.E)
    (P R : CutPlan k 4) (hc : P.c 0 = R.c 0) (hl : P.len 0 = R.len 0 + R.len 1)
    (hP1 : P.len 1 = 1) (φR : ZMod 4 → Finset (V × V) → Prop) [∀ t, DecidablePred (φR t)]
    (hψ : ∀ X Y, φR 0 X → φR 1 Y →
      ¬ (LFat G dom R A (runLabel G) 0 X ∧ RFat G dom R A (runLabel G) (0 + 1) Y))
    (hC0 : ∀ σ, IsChain' (chainClass G dom R A (runLabel G) 0 σ))
    (hC1 : ∀ σ, IsChain' (chainClass G dom R A (runLabel G) (0 + 1) σ))
    (τ : V → ℕ) {T : ℕ} (hT : ∀ X : Finset V, ∑ v ∈ X, τ v ≤ T)
    (hτ : ∀ v, G.deg v ≤ τ v) :
    (pathsFrom (topE (centerF dom P A (compPred dom R 0 φR)) (cdom dom P) τ)
      (cdom dom P) 0).card ≤
      Fintype.card (Fin (R.len 0) → Fin w × (Bool × Bool × Bool × Bool)) *
        Fintype.card (Fin (R.len (0 + 1)) → Fin w × (Bool × Bool × Bool × Bool)) * (2 * T) := by
  classical
  have hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1 := fun e he => hdom e (hAE he)
  set C := centerF dom P A (compPred dom R 0 φR) with hC
  set E' := topE C (cdom dom P) τ with hE'
  have hE'C : E' ⊆ C := topE_subset
  have hκ : ∀ b ∈ E', cdom dom P b.2 = cdom dom P b.1 + 1 := fun b hb => cdom_centerF hA (hE'C hb)
  have h01 : (0 : ZMod 4) + 1 = 1 := by decide
  have hsum := card_pathsFrom_le_sum E' (cdom dom P) 0
  set S := E'.filter (fun q => cdom dom P q.1 = 0) with hS
  have hmin : ∀ q ∈ S, (outOf E' q.2).card ≤ min (τ q.1) (τ q.2) := by
    intro q hq
    obtain ⟨hqE, hq0⟩ := Finset.mem_filter.mp hq
    have hle : τ q.2 ≤ τ q.1 := by
      rcases (Finset.mem_filter.mp hqE).2.1 hq0 with h | ⟨h, -⟩ <;> omega
    have hout : (outOf E' q.2).card ≤ G.outdeg q.2 := by
      apply Finset.card_le_card
      intro r hr
      obtain ⟨hrE, hr1⟩ := mem_outOf.mp hr
      obtain ⟨t', ht'⟩ := mem_centerF.mp (hE'C hrE)
      have hct : cdom dom P r.1 = t' := cdom_of_arcSetsF_nonempty hA ht'
      have hr1' : cdom dom P r.1 = 1 := by
        rw [hr1, hκ q hqE, hq0, h01]
      obtain ⟨X, hX⟩ := ht'
      rw [← hct, hr1'] at hX
      exact Finset.mem_filter.mpr ⟨hAE (mem_of_isArcFrom_len_one hP1 (mem_arcSetsF.mp hX).1),
        hr1⟩
    have hdeg : G.outdeg q.2 ≤ G.deg q.2 := Nat.le_add_right _ _
    exact le_min (((hout.trans hdeg).trans (hτ q.2)).trans hle) ((hout.trans hdeg).trans (hτ q.2))
  have hS2 : ∀ q ∈ S, ∃ b X Y, X ∈ arcSets dom R A 0 q.1 b ∧
      Y ∈ arcSets dom R A (0 + 1) b q.2 ∧
      ¬ (LFat G dom R A (runLabel G) 0 X ∧ RFat G dom R A (runLabel G) (0 + 1) Y) := by
    intro q hq
    obtain ⟨hqE, hq0⟩ := Finset.mem_filter.mp hq
    obtain ⟨t', ht'⟩ := mem_centerF.mp (hE'C hqE)
    rw [← cdom_of_arcSetsF_nonempty hA ht', hq0] at ht'
    obtain ⟨Z, hZ⟩ := ht'
    rw [← exp_glueVal hA hc hl q, glueVal, FVal.mem_exp_sumOver] at hZ
    obtain ⟨b, hb, hZb⟩ := hZ
    obtain ⟨X, hX, Y, hY, -⟩ := (mem_exp_glueTerm hA hb).mp hZb
    refine ⟨b, X, Y, mem_arcSets.mpr (mem_arcSetsF.mp hX).1, ?_,
      hψ X Y (mem_arcSetsF.mp hX).2 (mem_arcSetsF.mp hY).2⟩
    rw [h01]
    exact mem_arcSets.mpr (mem_arcSetsF.mp hY).1
  calc (pathsFrom E' (cdom dom P) 0).card ≤ ∑ q ∈ S, (outOf E' q.2).card := hsum
    _ ≤ ∑ q ∈ S, min (τ q.1) (τ q.2) := Finset.sum_le_sum hmin
    _ ≤ _ := sum_min_le_of_typeTwo G dom R A (runLabel G) hC0 hC1 S hS2 τ hT

end Glued

section Peak

variable {V : Type*} [LinearOrder V] [Fintype V] {k w : ℕ} [NeZero k]

/-- The two-step paths from a top at cut `0` through kept pairs below it, over a free window `0` and
a free window `1` whose pairs out, divided by `w` to its length less one, are at most a rank
summing to at most `T`, number at most `16^L 4^(L - 1) w^e (T + 2 |A|)`. -/
theorem card_pathsFrom_top_le (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (ε : ZMod k → Bool × Bool) (Q : CutPlan k 4) (q : ZMod k) {o0 o1 : ℕ}
    (hc0 : Q.c 0 = q + (o0 : ZMod k)) (hf0 : FreeOn ε q o0 (o0 + Q.len 0))
    (hc1 : Q.c 1 = q + (o1 : ZMod k)) (hf1 : FreeOn ε q o1 (o1 + Q.len 1))
    {L e : ℕ} (hl0 : Q.len 0 ≤ L) (hl1 : Q.len 1 ≤ L) (he : Q.len 0 + Q.len 1 ≤ e + 1)
    (τ : V → ℕ) {T : ℕ} (hT : ∀ X : Finset V, ∑ v ∈ X, τ v ≤ T)
    (hout_div : ∀ v, (outOf (winPairs dom Q (aloneSet G dom ε) 1) v).card /
      w ^ (Q.len 1 - 1) ≤ τ v)
    (E' : Finset (V × V)) (hE'C : E' ⊆ centerE dom Q (aloneSet G dom ε))
    (hbelow : ∀ x ∈ E', cdom dom Q x.1 = 0 → Below τ x.2 x.1) :
    (pathsFrom E' (cdom dom Q) 0).card ≤ 16 ^ L * 4 ^ (L - 1) *
      (w ^ e * (T + (aloneSet G dom ε).card + (aloneSet G dom ε).card)) := by
  classical
  have hAE : aloneSet G dom ε ⊆ G.E := aloneSet_subset ε
  have hA : ∀ e ∈ aloneSet G dom ε, dom e.2 = dom e.1 + 1 := fun e he => hdom e (hAE he)
  have harc1 := card_arcsOver_le_of_freeOn_exp G dom ε Q 1 q o1 hc1 hf1
  set A := aloneSet G dom ε with hAdef
  have hκ : ∀ b ∈ centerE dom Q A, cdom dom Q b.2 = cdom dom Q b.1 + 1 :=
    fun b hb => cdom_centerE hA hb
  have hpos0 := Q.len_pos 0
  have hpos1 := Q.len_pos 1
  obtain ⟨s, hs0, hs1, hin, hout⟩ := exists_mark_split (by omega) hf0
  have hin0 : ∀ e ∈ A, ∀ r : ℕ, r < s - o0 → dom e.1 = Q.c 0 + (r : ZMod k) →
      ¬ (G.FatIn e ∧ ¬ G.FatOut e) := by
    intro e he r hr hpos' hfi
    have hd : dom e.1 = q + (o0 : ZMod k) + (r : ZMod k) := by rw [hpos', hc0]
    exact hin (o0 + r) (by omega) (by omega) ((mark_in_iff hd).mp ((mem_aloneSet he).1.mp hfi))
  have hout0 : ∀ e ∈ A, ∀ r : ℕ, s - o0 < r → r < Q.len 0 → dom e.1 = Q.c 0 + (r : ZMod k) →
      ¬ (G.FatOut e ∧ ¬ G.FatIn e) := by
    intro e he r hr1 hr2 hpos' hfo
    have hd : dom e.1 = q + (o0 : ZMod k) + (r : ZMod k) := by rw [hpos', hc0]
    exact hout (o0 + r) (by omega) (by omega)
      ((mark_out_iff hd).mp ((mem_aloneSet he).2.mp hfo))
  have hbelow' : ∀ x ∈ E', cdom dom Q x.1 = 0 →
      (outOf (winPairs dom Q A 1) x.2).card ≤ w ^ (Q.len 1 - 1) * (τ x.1 + 1) := by
    intro x hx hx0
    have hw : 0 < w := (G.chainOf x).pos
    have hle : τ x.2 ≤ τ x.1 := by
      rcases hbelow x hx hx0 with h | ⟨h, -⟩ <;> omega
    have hD : 0 < w ^ (Q.len 1 - 1) := pow_pos hw _
    have hlt := Nat.lt_mul_div_succ (outOf (winPairs dom Q A 1) x.2).card hD
    have hdiv := hout_div x.2
    calc (outOf (winPairs dom Q A 1) x.2).card
        ≤ w ^ (Q.len 1 - 1) *
            ((outOf (winPairs dom Q A 1) x.2).card / w ^ (Q.len 1 - 1) + 1) := hlt.le
      _ ≤ w ^ (Q.len 1 - 1) * (τ x.1 + 1) := Nat.mul_le_mul_left _ (by omega)
  have hdeg : ∀ x ∈ E', cdom dom Q x.1 = 0 →
      (outOf E' x.2).card ≤ (outOf (winPairs dom Q A 1) x.2).card := by
    intro x hx hx0
    apply Finset.card_le_card
    intro r hr
    obtain ⟨hrE', hr1⟩ := mem_outOf.mp hr
    refine mem_outOf.mpr ⟨Finset.mem_filter.mpr ⟨hE'C hrE', ?_⟩, hr1⟩
    rw [hr1, hκ x (hE'C hx), hx0, zero_add]
  have h := card_pathsFrom_le_of_peak_wt Q hA hrel hAE E' hE'C (s := s - o0) (by omega) hin0 hout0
    (fun v => w ^ (Q.len 1 - 1) * (τ v + 1)) (fun v => (outOf (winPairs dom Q A 1) v).card)
    hbelow' hdeg
  have hX : ((E'.filter (fun x => cdom dom Q x.1 = 0)).image Prod.fst).card ≤ A.card := by
    refine (Finset.card_le_card fun v hv => ?_).trans
      (Finset.card_image_le (s := A) (f := Prod.fst))
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    exact fst_mem_of_centerE (hE'C (Finset.mem_filter.mp hx).1)
  have hs1' : ∑ v ∈ (E'.filter (fun x => cdom dom Q x.1 = 0)).image Prod.fst,
      w ^ (Q.len 1 - 1) * (τ v + 1) ≤ w ^ (Q.len 1 - 1) * (T + A.card) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (hT _) hX)
  have hs2 : ∑ v ∈ (E'.filter (fun x => cdom dom Q x.1 = 0)).image Prod.snd,
      (outOf (winPairs dom Q A 1) v).card ≤ (4 * w) ^ (Q.len 1 - 1) * A.card := by
    rw [sum_card_outOf_eq]
    exact (Finset.card_filter_le _ _).trans ((card_winPairs_le Q hA 1).trans harc1)
  calc (pathsFrom E' (cdom dom Q) 0).card
      ≤ (16 * w) ^ Q.len 0 * (w ^ (Q.len 1 - 1) * (T + A.card) +
          (4 * w) ^ (Q.len 1 - 1) * A.card) :=
        h.trans (Nat.mul_le_mul_left _ (Nat.add_le_add hs1' hs2))
    _ ≤ 16 ^ L * 4 ^ (L - 1) * (w ^ e * (T + A.card + A.card)) :=
        pow_charge_le_L (by omega) (by omega) (by omega) (by omega)

/-- The two-step paths from cut `2` into a top at cut `0` through kept pairs below it, over a free
window `3` and a free window `2` whose pairs in, divided by `w` to its length less one, are at most
a rank summing to at most `T`, number at most `16^L 4^(L - 1) w^e (T + 2 |A|)`. -/
theorem card_pathsFrom_top_three_le (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (ε : ZMod k → Bool × Bool) (Q : CutPlan k 4) (q : ZMod k) {o3 o2 : ℕ}
    (hc3 : Q.c 3 = q + (o3 : ZMod k)) (hf3 : FreeOn ε q o3 (o3 + Q.len 3))
    (hc2 : Q.c 2 = q + (o2 : ZMod k)) (hf2 : FreeOn ε q o2 (o2 + Q.len 2))
    {L e : ℕ} (hl3 : Q.len 3 ≤ L) (hl2 : Q.len 2 ≤ L) (he : Q.len 3 + Q.len 2 ≤ e + 1)
    (τ : V → ℕ) {T : ℕ} (hT : ∀ X : Finset V, ∑ v ∈ X, τ v ≤ T)
    (hin_div : ∀ v, (inTo (winPairs dom Q (aloneSet G dom ε) 2) v).card /
      w ^ (Q.len 2 - 1) ≤ τ v)
    (E' : Finset (V × V)) (hE'C : E' ⊆ centerE dom Q (aloneSet G dom ε))
    (habove : ∀ x ∈ E', cdom dom Q x.1 = 3 → Below τ x.1 x.2) :
    (pathsFrom E' (cdom dom Q) 2).card ≤ 16 ^ L * 4 ^ (L - 1) *
      (w ^ e * (T + (aloneSet G dom ε).card + (aloneSet G dom ε).card)) := by
  classical
  have hAE : aloneSet G dom ε ⊆ G.E := aloneSet_subset ε
  have hA : ∀ e ∈ aloneSet G dom ε, dom e.2 = dom e.1 + 1 := fun e he => hdom e (hAE he)
  have harc2 := card_arcsOver_le_of_freeOn_exp G dom ε Q 2 q o2 hc2 hf2
  set A := aloneSet G dom ε with hAdef
  have hκ : ∀ b ∈ centerE dom Q A, cdom dom Q b.2 = cdom dom Q b.1 + 1 :=
    fun b hb => cdom_centerE hA hb
  have hpos3 := Q.len_pos 3
  have hpos2 := Q.len_pos 2
  obtain ⟨s, hs0, hs1, hin, hout⟩ := exists_mark_split (by omega) hf3
  have hin3 : ∀ e ∈ A, ∀ r : ℕ, r < s - o3 → dom e.1 = Q.c 3 + (r : ZMod k) →
      ¬ (G.FatIn e ∧ ¬ G.FatOut e) := by
    intro e he r hr hpos' hfi
    have hd : dom e.1 = q + (o3 : ZMod k) + (r : ZMod k) := by rw [hpos', hc3]
    exact hin (o3 + r) (by omega) (by omega) ((mark_in_iff hd).mp ((mem_aloneSet he).1.mp hfi))
  have hout3 : ∀ e ∈ A, ∀ r : ℕ, s - o3 < r → r < Q.len 3 → dom e.1 = Q.c 3 + (r : ZMod k) →
      ¬ (G.FatOut e ∧ ¬ G.FatIn e) := by
    intro e he r hr1 hr2 hpos' hfo
    have hd : dom e.1 = q + (o3 : ZMod k) + (r : ZMod k) := by rw [hpos', hc3]
    exact hout (o3 + r) (by omega) (by omega)
      ((mark_out_iff hd).mp ((mem_aloneSet he).2.mp hfo))
  have habove' : ∀ x ∈ E', cdom dom Q x.1 = 3 →
      (inTo (winPairs dom Q A 2) x.1).card ≤ w ^ (Q.len 2 - 1) * (τ x.2 + 1) := by
    intro x hx hx3
    have hw : 0 < w := (G.chainOf x).pos
    have hle : τ x.1 ≤ τ x.2 := by
      rcases habove x hx hx3 with h | ⟨h, -⟩ <;> omega
    have hD : 0 < w ^ (Q.len 2 - 1) := pow_pos hw _
    have hlt := Nat.lt_mul_div_succ (inTo (winPairs dom Q A 2) x.1).card hD
    have hdiv := hin_div x.1
    calc (inTo (winPairs dom Q A 2) x.1).card
        ≤ w ^ (Q.len 2 - 1) *
            ((inTo (winPairs dom Q A 2) x.1).card / w ^ (Q.len 2 - 1) + 1) := hlt.le
      _ ≤ w ^ (Q.len 2 - 1) * (τ x.2 + 1) := Nat.mul_le_mul_left _ (by omega)
  have hdeg : ∀ x ∈ E', cdom dom Q x.1 = 3 →
      (inTo E' x.1).card ≤ (inTo (winPairs dom Q A 2) x.1).card := by
    intro x hx hx3
    apply Finset.card_le_card
    intro r hr
    obtain ⟨hrE', hr2⟩ := mem_inTo.mp hr
    refine mem_inTo.mpr ⟨Finset.mem_filter.mpr ⟨hE'C hrE', ?_⟩, hr2⟩
    have h' := hκ r (hE'C hrE')
    rw [hr2, hx3] at h'
    rw [eq_sub_of_add_eq h'.symm]
    decide
  have h := card_pathsFrom_le_of_peak_wt_three Q hA hrel hAE E' hE'C (s := s - o3) (by omega)
    hin3 hout3 (fun v => (inTo (winPairs dom Q A 2) v).card)
    (fun v => w ^ (Q.len 2 - 1) * (τ v + 1)) habove' hdeg
  have hX : ((E'.filter (fun x => cdom dom Q x.1 = 3)).image Prod.snd).card ≤ A.card := by
    refine (Finset.card_le_card fun v hv => ?_).trans
      (Finset.card_image_le (s := A) (f := Prod.snd))
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    exact snd_mem_of_centerE (hE'C (Finset.mem_filter.mp hx).1)
  have hs1' : ∑ v ∈ (E'.filter (fun x => cdom dom Q x.1 = 3)).image Prod.fst,
      (inTo (winPairs dom Q A 2) v).card ≤ (4 * w) ^ (Q.len 2 - 1) * A.card := by
    rw [sum_card_inTo_eq]
    exact (Finset.card_filter_le _ _).trans ((card_winPairs_le Q hA 2).trans harc2)
  have hs2 : ∑ v ∈ (E'.filter (fun x => cdom dom Q x.1 = 3)).image Prod.snd,
      w ^ (Q.len 2 - 1) * (τ v + 1) ≤ w ^ (Q.len 2 - 1) * (T + A.card) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add (hT _) hX)
  calc (pathsFrom E' (cdom dom Q) 2).card
      ≤ (16 * w) ^ Q.len 3 * (w ^ (Q.len 2 - 1) * (T + A.card) +
          (4 * w) ^ (Q.len 2 - 1) * A.card) :=
        h.trans (Nat.mul_le_mul_left _ ((Nat.add_le_add hs1' hs2).trans_eq (add_comm _ _)))
    _ ≤ 16 ^ L * 4 ^ (L - 1) * (w ^ e * (T + A.card + A.card)) :=
        pow_charge_le_L (by omega) (by omega) (by omega) (by omega)

end Peak

end CutValue

end BaseMonoidLattice
