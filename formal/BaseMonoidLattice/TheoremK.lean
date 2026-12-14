/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.TheoremLM

/-!
# Theorem K (wedge phase, first two steps)

`docs/MULTI_BASE_LATTICE.md`, appendix. A wedge `(x, a, b)` is a value `x`
with one in-chain `a` and one out-chain `b`; its local degree is the
length of `x`'s in-run in `a` plus that of its out-run in `b`. The wedge
phase takes the high wedges, local degree at least `τ`, in non-increasing
local degree, given by a position `wpos`; a wedge is done once taken. A
high wedge `(x, a, b)` walks from `x` along `b` to each `u` of `x`'s run
there, paying that run, and from `u` on along each chain `c` whose wedge
`(u, b, c)` is not done, paying `u`'s run in `c`. Indexed by its first
tuple `(x, u)`, the cost of both steps over all high wedges is

  `∑ (x, u) ∈ E, ∑ a, [(x, a, b) high] (1 + ∑ c, [(u, b, c) not done] |run_c(u)|)`

with `b` the chain of `(x, u)`. Theorem K: with `τ ≥ 2` it is at most
`w N + 4 w^2 N`. A wedge not done at `u` has local degree at most the
walker's, and so does `u`'s run in its out-chain. The first and last
walkers of `u`'s in-run in `b` pay `u`'s out-degree, once per chain `a`:
`2 w^2 N`. Any other walker has `u` as its only value in `b` (Lemma B),
so its local degree is its run in `a` plus one, at most twice that run:
`2 w^2 N`.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

variable {V : Type*} [LinearOrder V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

/-- `x`'s out-run in chain `b`. -/
def outRun (x : V) (b : Fin w) : Finset V :=
  (G.E.filter (fun e => e.1 = x ∧ G.chainOf e = b)).image Prod.snd

/-- `x`'s in-run in chain `a`. -/
def inRun (x : V) (a : Fin w) : Finset V :=
  (G.E.filter (fun e => e.2 = x ∧ G.chainOf e = a)).image Prod.fst

lemma mem_outRun {x y : V} {b : Fin w} :
    y ∈ G.outRun x b ↔ (x, y) ∈ G.E ∧ G.chainOf (x, y) = b := by
  unfold outRun
  rw [Finset.mem_image]
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨heE, he1, hec⟩ := Finset.mem_filter.mp he
    have hx : (x, e.2) = e := Prod.ext he1.symm rfl
    rw [hx]
    exact ⟨heE, hec⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(x, y), Finset.mem_filter.mpr ⟨h1, rfl, h2⟩, rfl⟩

lemma mem_inRun {x y : V} {a : Fin w} :
    y ∈ G.inRun x a ↔ (y, x) ∈ G.E ∧ G.chainOf (y, x) = a := by
  unfold inRun
  rw [Finset.mem_image]
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨heE, he2, hec⟩ := Finset.mem_filter.mp he
    have hx : (e.1, x) = e := Prod.ext rfl he2.symm
    rw [hx]
    exact ⟨heE, hec⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(y, x), Finset.mem_filter.mpr ⟨h1, rfl, h2⟩, rfl⟩

/-- The local degree of the wedge `(x, a, b)`. -/
def localDeg (x : V) (a b : Fin w) : ℕ := (G.inRun x a).card + (G.outRun x b).card

lemma sum_card_outRun (x : V) : ∑ b, (G.outRun x b).card = G.outdeg x := by
  classical
  have h : ∀ b, (G.outRun x b).card = (G.E.filter (fun e => e.1 = x ∧ G.chainOf e = b)).card := by
    intro b
    unfold outRun
    apply Finset.card_image_of_injOn
    intro e he e' he' h
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2.1
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp he')).2.1
    exact Prod.ext (h1.trans h2.symm) h
  simp only [h]
  unfold outdeg
  rw [Finset.card_eq_sum_card_fiberwise (f := G.chainOf) (s := G.E.filter (fun e => e.1 = x))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.filter_filter]

lemma sum_card_inRun (x : V) : ∑ a, (G.inRun x a).card = G.indeg x := by
  classical
  have h : ∀ a, (G.inRun x a).card = (G.E.filter (fun e => e.2 = x ∧ G.chainOf e = a)).card := by
    intro a
    unfold inRun
    apply Finset.card_image_of_injOn
    intro e he e' he' h
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2.1
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp he')).2.1
    exact Prod.ext h (h1.trans h2.symm)
  simp only [h]
  unfold indeg
  rw [Finset.card_eq_sum_card_fiberwise (f := G.chainOf) (s := G.E.filter (fun e => e.2 = x))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.filter_filter]

variable [Fintype V]

omit [LinearOrder V] in
/-- A function of a value and a chain, summed over both, is `w` times its
sum over values when it ignores the chain. -/
lemma sum_value_chain (f : V → ℕ) : ∑ p : V × Fin w, f p.1 = w * ∑ x, f x := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [Finset.mul_sum]

omit [Fintype V] in
/-- Theorem K: the tuples the wedge phase's walks pay for in their first
two steps number at most `w N + 4 w^2 N`. -/
theorem theoremK [Finite V] (τ : ℕ) (hτ : 2 ≤ τ) (wpos : V × Fin w × Fin w → ℕ)
    (hwinj : Function.Injective wpos)
    (hwL : ∀ W1 W2 : V × Fin w × Fin w, τ ≤ G.localDeg W1.1 W1.2.1 W1.2.2 →
      τ ≤ G.localDeg W2.1 W2.2.1 W2.2.2 → wpos W1 < wpos W2 →
      G.localDeg W2.1 W2.2.1 W2.2.2 ≤ G.localDeg W1.1 W1.2.1 W1.2.2)
    (hloop : ∀ e ∈ G.E, e.1 ≠ e.2) :
    ∑ e ∈ G.E, ∑ a, (if τ ≤ G.localDeg e.1 a (G.chainOf e) then
      1 + ∑ c, (if τ ≤ G.localDeg e.2 (G.chainOf e) c ∧
          wpos (e.2, G.chainOf e, c) < wpos (e.1, a, G.chainOf e)
        then 0 else (G.outRun e.2 c).card)
      else 0) ≤ w * G.E.card + 4 * w ^ 2 * G.E.card := by
  classical
  have := Fintype.ofFinite V
  -- a wedge not done at `u` has local degree at most the walker's
  have hclaim : ∀ e ∈ G.E, ∀ a c, τ ≤ G.localDeg e.1 a (G.chainOf e) →
      ¬ (τ ≤ G.localDeg e.2 (G.chainOf e) c ∧
        wpos (e.2, G.chainOf e, c) < wpos (e.1, a, G.chainOf e)) →
      (G.outRun e.2 c).card ≤ G.localDeg e.1 a (G.chainOf e) := by
    intro e he a c hhigh hnd
    have hle : (G.outRun e.2 c).card ≤ G.localDeg e.2 (G.chainOf e) c := Nat.le_add_left _ _
    by_cases hh : τ ≤ G.localDeg e.2 (G.chainOf e) c
    · have hnlt : ¬ wpos (e.2, G.chainOf e, c) < wpos (e.1, a, G.chainOf e) :=
        fun h => hnd ⟨hh, h⟩
      have hne : (e.2, G.chainOf e, c) ≠ (e.1, a, G.chainOf e) := by
        intro heq
        exact hloop e he (Prod.mk.inj heq).1.symm
      have hlt : wpos (e.1, a, G.chainOf e) < wpos (e.2, G.chainOf e, c) :=
        lt_of_le_of_ne (not_lt.mp hnlt) (fun h => hne (hwinj h).symm)
      exact le_trans hle (hwL (e.1, a, G.chainOf e) (e.2, G.chainOf e, c) hhigh hh hlt)
    · omega
  obtain ⟨End, hEnd⟩ : ∃ End : V × V → Prop, ∀ e, End e ↔
      ((∀ x' ∈ G.inRun e.2 (G.chainOf e), e.1 ≤ x') ∨
        (∀ x' ∈ G.inRun e.2 (G.chainOf e), x' ≤ e.1)) := ⟨_, fun _ => Iff.rfl⟩
  -- a middle walker has `u` as its only value in `b`
  have hsingle : ∀ e ∈ G.E, ¬ End e → ∀ y', (e.1, y') ∈ G.E →
      G.chainOf (e.1, y') = G.chainOf e → y' = e.2 := by
    intro e he hE y' hy' hc
    rw [hEnd] at hE
    have h1 : ∃ x1 ∈ G.inRun e.2 (G.chainOf e), x1 < e.1 := by
      by_contra hno
      apply hE
      left
      intro x' hx'
      by_contra hlt
      exact hno ⟨x', hx', not_le.mp hlt⟩
    have h2 : ∃ x2 ∈ G.inRun e.2 (G.chainOf e), e.1 < x2 := by
      by_contra hno
      apply hE
      right
      intro x' hx'
      by_contra hlt
      exact hno ⟨x', hx', not_le.mp hlt⟩
    obtain ⟨x1, hx1, hlt1⟩ := h1
    obtain ⟨x2, hx2, hlt2⟩ := h2
    obtain ⟨hx1E, hx1c⟩ := G.mem_inRun.mp hx1
    obtain ⟨hx2E, hx2c⟩ := G.mem_inRun.mp hx2
    have hC := G.isChain (G.rel e) (G.chainOf e)
    have p1 : (x1, e.2) ∈ G.cls (G.rel e) (G.chainOf e) :=
      G.mem_cls.mpr ⟨hx1E, G.rel_in _ hx1E _ he rfl, hx1c⟩
    have p2 : (x2, e.2) ∈ G.cls (G.rel e) (G.chainOf e) :=
      G.mem_cls.mpr ⟨hx2E, G.rel_in _ hx2E _ he rfl, hx2c⟩
    have p3 : (e.1, y') ∈ G.cls (G.rel e) (G.chainOf e) :=
      G.mem_cls.mpr ⟨hy', G.rel_out _ hy' _ he rfl, hc⟩
    exact inside_run_single hC p1 p2 hlt1 hlt2 p3
  have hrun1 : ∀ e ∈ G.E, ¬ End e → (G.outRun e.1 (G.chainOf e)).card = 1 := by
    intro e he hE
    rw [Finset.card_eq_one]
    refine ⟨e.2, ?_⟩
    ext y
    rw [G.mem_outRun, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      exact hsingle e he hE y h1 h2
    · rintro rfl
      exact ⟨he, rfl⟩
  -- the bound for one first tuple and one in-chain
  have hpt : ∀ e ∈ G.E, ∀ a, (if τ ≤ G.localDeg e.1 a (G.chainOf e) then
      1 + ∑ c, (if τ ≤ G.localDeg e.2 (G.chainOf e) c ∧
          wpos (e.2, G.chainOf e, c) < wpos (e.1, a, G.chainOf e)
        then 0 else (G.outRun e.2 c).card)
      else 0) ≤ 1 + (if End e then G.outdeg e.2 else 0)
        + (if End e then 0 else 2 * w * (G.inRun e.1 a).card) := by
    intro e he a
    by_cases hhigh : τ ≤ G.localDeg e.1 a (G.chainOf e)
    · simp only [hhigh, ↓reduceIte]
      by_cases hE : End e
      · simp only [hE, ↓reduceIte]
        have hsum : ∑ c, (if τ ≤ G.localDeg e.2 (G.chainOf e) c ∧
            wpos (e.2, G.chainOf e, c) < wpos (e.1, a, G.chainOf e)
            then 0 else (G.outRun e.2 c).card) ≤ G.outdeg e.2 := by
          calc _ ≤ ∑ c, (G.outRun e.2 c).card := by
                apply Finset.sum_le_sum
                intro c _
                split_ifs
                · exact Nat.zero_le _
                · exact le_refl _
            _ = G.outdeg e.2 := G.sum_card_outRun e.2
        omega
      · simp only [hE, ↓reduceIte]
        have hsum : ∑ c, (if τ ≤ G.localDeg e.2 (G.chainOf e) c ∧
            wpos (e.2, G.chainOf e, c) < wpos (e.1, a, G.chainOf e)
            then 0 else (G.outRun e.2 c).card) ≤ w * G.localDeg e.1 a (G.chainOf e) := by
          calc _ ≤ ∑ _c : Fin w, G.localDeg e.1 a (G.chainOf e) := by
                apply Finset.sum_le_sum
                intro c _
                split_ifs with hd
                · exact Nat.zero_le _
                · exact hclaim e he a c hhigh hd
            _ = w * G.localDeg e.1 a (G.chainOf e) := by simp
        have hL : G.localDeg e.1 a (G.chainOf e) = (G.inRun e.1 a).card + 1 := by
          unfold localDeg
          rw [hrun1 e he hE]
        rw [hL] at hsum hhigh
        have hk : 1 ≤ (G.inRun e.1 a).card := by omega
        have hw := Nat.mul_le_mul_left w hk
        have h2 : w * ((G.inRun e.1 a).card + 1) ≤ 2 * w * (G.inRun e.1 a).card := by
          nlinarith [hw]
        omega
    · simp only [hhigh, ↓reduceIte]
      omega
  have hpe : ∀ e ∈ G.E, ∑ a, (if τ ≤ G.localDeg e.1 a (G.chainOf e) then
      1 + ∑ c, (if τ ≤ G.localDeg e.2 (G.chainOf e) c ∧
          wpos (e.2, G.chainOf e, c) < wpos (e.1, a, G.chainOf e)
        then 0 else (G.outRun e.2 c).card)
      else 0) ≤ w + w * (if End e then G.outdeg e.2 else 0)
        + (if End e then 0 else 2 * w * G.indeg e.1) := by
    intro e he
    calc _ ≤ ∑ a : Fin w, (1 + (if End e then G.outdeg e.2 else 0)
          + (if End e then 0 else 2 * w * (G.inRun e.1 a).card)) :=
          Finset.sum_le_sum (fun a _ => hpt e he a)
      _ = w + w * (if End e then G.outdeg e.2 else 0)
          + (if End e then 0 else 2 * w * G.indeg e.1) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
            Nat.mul_one]
          by_cases hE : End e
          · simp only [hE, ↓reduceIte, Finset.sum_const_zero]
          · simp only [hE, ↓reduceIte]
            rw [← Finset.mul_sum, G.sum_card_inRun]
  -- the ends: at most two per value and in-chain
  have hEnds : ∑ e ∈ G.E, (if End e then G.outdeg e.2 else 0) ≤ 2 * (w * G.E.card) := by
    rw [← Finset.sum_filter]
    calc ∑ e ∈ G.E.filter End, G.outdeg e.2
        = ∑ e ∈ G.E.filter End, (fun p : V × Fin w => G.outdeg p.1) (e.2, G.chainOf e) := rfl
      _ ≤ 2 * ∑ p : V × Fin w, G.outdeg p.1 := by
          refine sum_comp_le_of_fibers (G.E.filter End) (fun e => (e.2, G.chainOf e))
            (fun p => G.outdeg p.1) 2 ?_
          intro p
          refine le_trans ?_ (card_least_or_greatest_le_two (G.inRun p.1 p.2))
          apply Finset.card_le_card_of_injOn (fun e : V × V => e.1)
          · intro e he
            have he' := Finset.mem_coe.mp he
            obtain ⟨he1, hep⟩ := Finset.mem_filter.mp he'
            obtain ⟨heE, hE⟩ := Finset.mem_filter.mp he1
            have hE' := (hEnd e).mp hE
            subst hep
            exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨G.mem_inRun.mpr ⟨heE, rfl⟩, hE'⟩)
          · intro e he e' he' hee
            have hp := (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2
            have hp' := (Finset.mem_filter.mp (Finset.mem_coe.mp he')).2
            have h2 : e.2 = e'.2 := (Prod.mk.inj (hp.trans hp'.symm)).1
            exact Prod.ext hee h2
      _ = 2 * (w * G.E.card) := by rw [sum_value_chain, G.sum_outdeg]
  -- the middles: one tuple per value and out-chain
  have hMids : ∑ e ∈ G.E, (if End e then 0 else 2 * w * G.indeg e.1)
      ≤ 1 * (w * (2 * w * G.E.card)) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, Nat.zero_add]
    calc ∑ e ∈ G.E.filter (fun e => ¬ End e), 2 * w * G.indeg e.1
        = ∑ e ∈ G.E.filter (fun e => ¬ End e),
            (fun p : V × Fin w => 2 * w * G.indeg p.1) (e.1, G.chainOf e) := rfl
      _ ≤ 1 * ∑ p : V × Fin w, 2 * w * G.indeg p.1 := by
          refine sum_comp_le_of_fibers (G.E.filter (fun e => ¬ End e))
            (fun e => (e.1, G.chainOf e)) (fun p => 2 * w * G.indeg p.1) 1 ?_
          intro p
          apply Finset.card_le_one.mpr
          intro e he e' he'
          obtain ⟨he1, hep⟩ := Finset.mem_filter.mp he
          obtain ⟨heE, hE⟩ := Finset.mem_filter.mp he1
          obtain ⟨he1', hep'⟩ := Finset.mem_filter.mp he'
          obtain ⟨heE', _⟩ := Finset.mem_filter.mp he1'
          have hpp := hep.trans hep'.symm
          have h1 : e.1 = e'.1 := (Prod.mk.inj hpp).1
          have hc : G.chainOf e = G.chainOf e' := (Prod.mk.inj hpp).2
          have hy := hsingle e heE hE e'.2 (by rw [h1]; exact heE')
            (by rw [h1]; exact hc.symm)
          exact Prod.ext h1 hy.symm
      _ = 1 * (w * (2 * w * G.E.card)) := by
          rw [Fintype.sum_prod_type]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          rw [← Finset.mul_sum, ← Finset.mul_sum, G.sum_indeg]
  calc ∑ e ∈ G.E, ∑ a, (if τ ≤ G.localDeg e.1 a (G.chainOf e) then
        1 + ∑ c, (if τ ≤ G.localDeg e.2 (G.chainOf e) c ∧
            wpos (e.2, G.chainOf e, c) < wpos (e.1, a, G.chainOf e)
          then 0 else (G.outRun e.2 c).card)
        else 0)
      ≤ ∑ e ∈ G.E, (w + w * (if End e then G.outdeg e.2 else 0)
          + (if End e then 0 else 2 * w * G.indeg e.1)) := Finset.sum_le_sum hpe
    _ = w * G.E.card + w * ∑ e ∈ G.E, (if End e then G.outdeg e.2 else 0)
          + ∑ e ∈ G.E, (if End e then 0 else 2 * w * G.indeg e.1) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
          ← Finset.mul_sum, Nat.mul_comm G.E.card w]
    _ ≤ w * G.E.card + w * (2 * (w * G.E.card)) + 1 * (w * (2 * w * G.E.card)) := by
        have := Nat.mul_le_mul_left w hEnds
        omega
    _ = w * G.E.card + 4 * w ^ 2 * G.E.card := by ring

end ChainGraph

end BaseMonoidLattice
