/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.LinearValue
public import BaseMonoidLattice.O4Reach

/-!
# The ends of arcs over a window with a labeled split form few chains

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`. Label every tuple from a finite set. A window splits at offset `s` when every
tuple before `s` is the only one of its chain and label into its second value and every tuple after
`s` the only one of its chain and label out of its first. Two arc sets over such a window whose
tuples share a chain and a label at every position are ordered at every position once their tuples
at the split are (`le_of_split`): backward from the split a smaller second value orders two tuples
within their chain and an equal one names one tuple, and forward likewise from the first value. So
the ends of the arc sets whose tuples follow one sequence of chains and labels form a chain
(`chainClass`, `isChain_chainClass`), every pair of ends lies in one of the `(w * #labels)^len`
classes (`mem_chainClass`), and Lemma A weighted bounds the sum over pairs of ends of the smaller
of two weights by `(w * #labels)^len` times the weights' sums (`sum_min_le_of_split`). A tuple thin
at an end is the only one of its chain there (`eq_of_not_fatIn`, `eq_of_not_fatOut`), so a split
where the tuples before `s` are thin at their second values and those after `s` at their first,
under the one-point label, gives the bound `w^len` (`sum_min_le_of_thin_split`).

A tuple fat at its first value is the first or the last of its chain's tuples into its second
value, since with tuples of that run on both sides one of them would be incomparable with its other
tuple out of its first value (`runLabel_in_of_fatOut`); likewise a tuple fat at its second value is
the first or the last of those out of its first (`runLabel_out_of_fatIn`). Labeling every
tuple by those four facts (`runLabel`), a tuple not fat at its second value alone is the only one
of its chain and label into that value (`eq_of_runLabel_in`), and one not fat at its first value
alone the only one out of it (`eq_of_runLabel_out`). So a window with no tuple fat at its second
value alone before `s` and none fat at its first value alone after it gives the bound `(16 w)^len`
(`sum_min_le_of_peak`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

variable {V : Type*} [LinearOrder V] {k w : ℕ} [NeZero k]
variable {G : ChainGraph V (ZMod k) w} {dom : V → ZMod k} {m : ℕ} {P : CutPlan k m}
variable {A : Finset (V × V)} {β : Type*}

omit [NeZero k] in
/-- Two arc sets over a window, their tuples sharing a chain and a label at every position and
ordered at a split, are ordered at every position: before the split a tuple is the only one of
its chain and label into its second value, after it the only one out of its first. -/
lemma le_of_split (lab : V × V → β) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1) (hAE : A ⊆ G.E)
    {t : ZMod m} {s : ℕ} (hs : s < P.len t)
    (hin : ∀ e ∈ A, ∀ e' ∈ A, ∀ r : ℕ, r < s → dom e.1 = P.c t + (r : ZMod k) →
      dom e'.1 = dom e.1 → e'.2 = e.2 → G.chainOf e' = G.chainOf e → lab e' = lab e → e' = e)
    (hout : ∀ e ∈ A, ∀ e' ∈ A, ∀ r : ℕ, s < r → r < P.len t → dom e.1 = P.c t + (r : ZMod k) →
      dom e'.1 = dom e.1 → e'.1 = e.1 → G.chainOf e' = G.chainOf e → lab e' = lab e → e' = e)
    {X X' : Finset (V × V)} (hX : IsArcSet dom A (P.window t) X)
    (hX' : IsArcSet dom A (P.window t) X')
    (hch : ∀ e ∈ X, ∀ e' ∈ X', dom e'.1 = dom e.1 →
      G.chainOf e' = G.chainOf e ∧ lab e' = lab e)
    (hsplit : ∀ e ∈ X, ∀ e' ∈ X', dom e.1 = P.c t + (s : ZMod k) → dom e'.1 = dom e.1 →
      e.1 ≤ e'.1 ∧ e.2 ≤ e'.2) :
    ∀ r : ℕ, r < P.len t → ∀ e ∈ X, ∀ e' ∈ X', dom e.1 = P.c t + (r : ZMod k) →
      dom e'.1 = dom e.1 → e.1 ≤ e'.1 ∧ e.2 ≤ e'.2 := by
  have hcomp : ∀ e ∈ X, ∀ e' ∈ X', dom e'.1 = dom e.1 → Comparable e e' := by
    intro e he e' he' hd
    have heE := hAE (hX.1 he)
    have he'E := hAE (hX'.1 he')
    have hr : G.rel e' = G.rel e := by rw [hrel _ he'E, hrel _ heE, hd]
    exact G.isChain (G.rel e) (G.chainOf e) e (G.mem_cls.mpr ⟨heE, rfl, rfl⟩) e'
      (G.mem_cls.mpr ⟨he'E, hr, (hch e he e' he' hd).1⟩)
  have hback : ∀ d : ℕ, d ≤ s → ∀ e ∈ X, ∀ e' ∈ X', dom e.1 = P.c t + ((s - d : ℕ) : ZMod k) →
      dom e'.1 = dom e.1 → e.1 ≤ e'.1 ∧ e.2 ≤ e'.2 := by
    intro d
    induction d with
    | zero =>
        intro _ e he e' he' hed he'd
        exact hsplit e he e' he' (by simpa using hed) he'd
    | succ d ih =>
        intro hd e he e' he' hed he'd
        have hcast : ((s - d : ℕ) : ZMod k) = ((s - (d + 1) : ℕ) : ZMod k) + 1 := by
          rw [← Nat.cast_succ]
          congr 1
          omega
        have hnext : dom e.1 + 1 ∈ P.window t := by
          refine P.mem_window.mpr ⟨s - d, by omega, ?_⟩
          rw [hed, hcast, add_assoc]
        obtain ⟨f, ⟨hf, hfd⟩, _⟩ := hX.2.1 _ hnext
        obtain ⟨f', ⟨hf', hf'd⟩, _⟩ := hX'.2.1 _ hnext
        have hfe : f.1 = e.2 := hX.2.2.2 e he f hf hfd
        have hf'e : f'.1 = e'.2 := hX'.2.2.2 e' he' f' hf' (by rw [hf'd, he'd])
        have hfpos : dom f.1 = P.c t + ((s - d : ℕ) : ZMod k) := by
          rw [hfd, hed, hcast, add_assoc]
        have h2 : e.2 ≤ e'.2 := by
          have := (ih (by omega) f hf f' hf' hfpos (hf'd.trans hfd.symm)).1
          rwa [hfe, hf'e] at this
        refine ⟨?_, h2⟩
        rcases hcomp e he e' he' he'd with ⟨h1, _⟩ | ⟨_, h2'⟩
        · exact h1
        · obtain ⟨hc, hl⟩ := hch e he e' he' he'd
          have heq : e' = e := hin e (hX.1 he) e' (hX'.1 he') (s - (d + 1)) (by omega) hed
            he'd (le_antisymm h2' h2) hc hl
          exact (congrArg Prod.fst heq).symm.le
  have hfwd : ∀ d : ℕ, s + d < P.len t → ∀ e ∈ X, ∀ e' ∈ X',
      dom e.1 = P.c t + ((s + d : ℕ) : ZMod k) → dom e'.1 = dom e.1 →
        e.1 ≤ e'.1 ∧ e.2 ≤ e'.2 := by
    intro d
    induction d with
    | zero =>
        intro _ e he e' he' hed he'd
        exact hsplit e he e' he' (by simpa using hed) he'd
    | succ d ih =>
        intro hd e he e' he' hed he'd
        have hcast : ((s + (d + 1) : ℕ) : ZMod k) = ((s + d : ℕ) : ZMod k) + 1 := by
          push_cast
          ring
        have hprev : dom e.1 - 1 ∈ P.window t := by
          refine P.mem_window.mpr ⟨s + d, by omega, ?_⟩
          rw [hed, hcast]
          ring
        obtain ⟨f, ⟨hf, hfd⟩, _⟩ := hX.2.1 _ hprev
        obtain ⟨f', ⟨hf', hf'd⟩, _⟩ := hX'.2.1 _ hprev
        have hef : e.1 = f.2 := hX.2.2.2 f hf e he (by rw [hfd]; ring)
        have he'f' : e'.1 = f'.2 := hX'.2.2.2 f' hf' e' he' (by rw [hf'd, he'd]; ring)
        have hfpos : dom f.1 = P.c t + ((s + d : ℕ) : ZMod k) := by
          rw [hfd, hed, hcast]
          ring
        have h1 : e.1 ≤ e'.1 := by
          have := (ih (by omega) f hf f' hf' hfpos (hf'd.trans hfd.symm)).2
          rwa [← hef, ← he'f'] at this
        refine ⟨h1, ?_⟩
        rcases hcomp e he e' he' he'd with ⟨_, h2⟩ | ⟨h1', _⟩
        · exact h2
        · obtain ⟨hc, hl⟩ := hch e he e' he' he'd
          have heq : e' = e := hout e (hX.1 he) e' (hX'.1 he') (s + (d + 1)) (by omega) hd hed
            he'd (le_antisymm h1' h1) hc hl
          exact (congrArg Prod.snd heq).symm.le
  intro r hr e he e' he' hed he'd
  rcases le_or_gt r s with hrs | hrs
  · exact hback (s - r) (by omega) e he e' he' (by rw [hed]; congr 2; omega) he'd
  · exact hfwd (r - s) (by omega) e he e' he' (by rw [hed]; congr 2; omega) he'd

omit [NeZero k] in
/-- A tuple thin at its second value is the only one of its chain into that value. -/
lemma eq_of_not_fatIn {e e' : V × V} (h : ¬ G.FatIn e) (he' : e' ∈ G.E) (h2 : e'.2 = e.2)
    (hc : G.chainOf e' = G.chainOf e) : e' = e := by
  by_contra hne
  exact h ⟨e', he', h2, fun h1 => hne (Prod.ext h1 h2), hc⟩

omit [NeZero k] in
/-- A tuple thin at its first value is the only one of its chain out of that value. -/
lemma eq_of_not_fatOut {e e' : V × V} (h : ¬ G.FatOut e) (he' : e' ∈ G.E) (h1 : e'.1 = e.1)
    (hc : G.chainOf e' = G.chainOf e) : e' = e := by
  by_contra hne
  exact h ⟨e', he', h1, fun h2 => hne (Prod.ext h1 h2), hc⟩

variable (G) in
open Classical in
/-- A tuple's place in its runs: whether it is the first or the last of the tuples of its relation
and chain into its second value, and the first or the last of those out of its first value. -/
noncomputable def runLabel (e : V × V) : Bool × Bool × Bool × Bool :=
  (decide (∀ f ∈ G.E, G.rel f = G.rel e → G.chainOf f = G.chainOf e → f.2 = e.2 → e.1 ≤ f.1),
    decide (∀ f ∈ G.E, G.rel f = G.rel e → G.chainOf f = G.chainOf e → f.2 = e.2 → f.1 ≤ e.1),
    decide (∀ f ∈ G.E, G.rel f = G.rel e → G.chainOf f = G.chainOf e → f.1 = e.1 → e.2 ≤ f.2),
    decide (∀ f ∈ G.E, G.rel f = G.rel e → G.chainOf f = G.chainOf e → f.1 = e.1 → f.2 ≤ e.2))

omit [NeZero k] in
/-- A tuple fat at its first value is the first or the last of the tuples of its chain into its
second value: a tuple of the run on either side of it is incomparable with its other out-tuple. -/
lemma runLabel_in_of_fatOut {e : V × V} (he : e ∈ G.E) (hf : G.FatOut e) :
    (runLabel G e).1 = true ∨ (runLabel G e).2.1 = true := by
  obtain ⟨e', he', h1, h2, hc⟩ := hf
  have hr' : G.rel e' = G.rel e := (G.rel_out e he e' he' h1.symm).symm
  have hcomp : ∀ f ∈ G.E, G.rel f = G.rel e → G.chainOf f = G.chainOf e → Comparable f e' :=
    fun f hf hfr hfc => G.isChain (G.rel e) (G.chainOf e) f (G.mem_cls.mpr ⟨hf, hfr, hfc⟩) e'
      (G.mem_cls.mpr ⟨he', hr', hc⟩)
  by_cases hfirst : ∀ f ∈ G.E, G.rel f = G.rel e → G.chainOf f = G.chainOf e → f.2 = e.2 →
      e.1 ≤ f.1
  · left
    simp only [runLabel, decide_eq_true_eq]
    exact hfirst
  by_cases hlast : ∀ f ∈ G.E, G.rel f = G.rel e → G.chainOf f = G.chainOf e → f.2 = e.2 →
      f.1 ≤ e.1
  · right
    simp only [runLabel, decide_eq_true_eq]
    exact hlast
  exfalso
  push Not at hfirst hlast
  obtain ⟨f1, hf1, hf1r, hf1c, hf1v, hf1lt⟩ := hfirst
  obtain ⟨f2, hf2, hf2r, hf2c, hf2v, hf2lt⟩ := hlast
  rcases lt_or_gt_of_ne h2 with hv | hv
  · rcases hcomp f1 hf1 hf1r hf1c with ⟨_, h⟩ | ⟨h, _⟩
    · rw [hf1v] at h
      exact absurd h (not_le.mpr hv)
    · rw [h1] at h
      exact absurd h (not_le.mpr hf1lt)
  · rcases hcomp f2 hf2 hf2r hf2c with ⟨h, _⟩ | ⟨_, h⟩
    · rw [h1] at h
      exact absurd h (not_le.mpr hf2lt)
    · rw [hf2v] at h
      exact absurd h (not_le.mpr hv)

omit [NeZero k] in
/-- A tuple fat at its second value is the first or the last of the tuples of its chain out of its
first value. -/
lemma runLabel_out_of_fatIn {e : V × V} (he : e ∈ G.E) (hf : G.FatIn e) :
    (runLabel G e).2.2.1 = true ∨ (runLabel G e).2.2.2 = true := by
  obtain ⟨e', he', h2, h1, hc⟩ := hf
  have hr' : G.rel e' = G.rel e := (G.rel_in e he e' he' h2.symm).symm
  have hcomp : ∀ f ∈ G.E, G.rel f = G.rel e → G.chainOf f = G.chainOf e → Comparable f e' :=
    fun f hf hfr hfc => G.isChain (G.rel e) (G.chainOf e) f (G.mem_cls.mpr ⟨hf, hfr, hfc⟩) e'
      (G.mem_cls.mpr ⟨he', hr', hc⟩)
  by_cases hfirst : ∀ f ∈ G.E, G.rel f = G.rel e → G.chainOf f = G.chainOf e → f.1 = e.1 →
      e.2 ≤ f.2
  · left
    simp only [runLabel, decide_eq_true_eq]
    exact hfirst
  by_cases hlast : ∀ f ∈ G.E, G.rel f = G.rel e → G.chainOf f = G.chainOf e → f.1 = e.1 →
      f.2 ≤ e.2
  · right
    simp only [runLabel, decide_eq_true_eq]
    exact hlast
  exfalso
  push Not at hfirst hlast
  obtain ⟨f1, hf1, hf1r, hf1c, hf1u, hf1lt⟩ := hfirst
  obtain ⟨f2, hf2, hf2r, hf2c, hf2u, hf2lt⟩ := hlast
  rcases lt_or_gt_of_ne h1 with hu | hu
  · rcases hcomp f1 hf1 hf1r hf1c with ⟨h, _⟩ | ⟨_, h⟩
    · rw [hf1u] at h
      exact absurd h (not_le.mpr hu)
    · rw [h2] at h
      exact absurd h (not_le.mpr hf1lt)
  · rcases hcomp f2 hf2 hf2r hf2c with ⟨_, h⟩ | ⟨h, _⟩
    · rw [h2] at h
      exact absurd h (not_le.mpr hf2lt)
    · rw [hf2u] at h
      exact absurd h (not_le.mpr hu)

omit [NeZero k] in
/-- A tuple not fat at its second value alone is the only one of its chain and run label into that
value. -/
lemma eq_of_runLabel_in {e e' : V × V} (he : e ∈ G.E) (hbad : ¬ (G.FatIn e ∧ ¬ G.FatOut e))
    (he' : e' ∈ G.E) (h2 : e'.2 = e.2) (hc : G.chainOf e' = G.chainOf e)
    (hl : runLabel G e' = runLabel G e) : e' = e := by
  by_cases hfi : G.FatIn e
  · have hr : G.rel e' = G.rel e := (G.rel_in e he e' he' h2.symm).symm
    rcases runLabel_in_of_fatOut he (not_not.mp (fun h => hbad ⟨hfi, h⟩)) with h | h
    · have h' : (runLabel G e').1 = true := by rw [hl]; exact h
      simp only [runLabel, decide_eq_true_eq] at h h'
      exact Prod.ext (le_antisymm (h' e he hr.symm hc.symm h2.symm) (h e' he' hr hc h2)) h2
    · have h' : (runLabel G e').2.1 = true := by rw [hl]; exact h
      simp only [runLabel, decide_eq_true_eq] at h h'
      exact Prod.ext (le_antisymm (h e' he' hr hc h2) (h' e he hr.symm hc.symm h2.symm)) h2
  · exact eq_of_not_fatIn hfi he' h2 hc

omit [NeZero k] in
/-- A tuple not fat at its first value alone is the only one of its chain and run label out of that
value. -/
lemma eq_of_runLabel_out {e e' : V × V} (he : e ∈ G.E) (hbad : ¬ (G.FatOut e ∧ ¬ G.FatIn e))
    (he' : e' ∈ G.E) (h1 : e'.1 = e.1) (hc : G.chainOf e' = G.chainOf e)
    (hl : runLabel G e' = runLabel G e) : e' = e := by
  by_cases hfo : G.FatOut e
  · have hr : G.rel e' = G.rel e := (G.rel_out e he e' he' h1.symm).symm
    rcases runLabel_out_of_fatIn he (not_not.mp (fun h => hbad ⟨hfo, h⟩)) with h | h
    · have h' : (runLabel G e').2.2.1 = true := by rw [hl]; exact h
      simp only [runLabel, decide_eq_true_eq] at h h'
      exact Prod.ext h1 (le_antisymm (h' e he hr.symm hc.symm h1.symm) (h e' he' hr hc h1))
    · have h' : (runLabel G e').2.2.2 = true := by rw [hl]; exact h
      simp only [runLabel, decide_eq_true_eq] at h h'
      exact Prod.ext h1 (le_antisymm (h e' he' hr hc h1) (h' e he hr.symm hc.symm h1.symm))
  · exact eq_of_not_fatOut hfo he' h1 hc

variable [Fintype V]

variable (G dom P A) in
open Classical in
/-- The pairs of ends of the arc sets over window `t` whose tuple at each offset `r` lies in the
chain and carries the label named by `σ r`. -/
noncomputable def chainClass (lab : V × V → β) (t : ZMod m) (σ : Fin (P.len t) → Fin w × β) :
    Finset (V × V) :=
  Finset.univ.filter (fun b => ∃ X ∈ arcSets dom P A t b.1 b.2,
    ∀ e ∈ X, ∀ (r : ℕ) (hr : r < P.len t), dom e.1 = P.c t + (r : ZMod k) →
      (G.chainOf e, lab e) = σ ⟨r, hr⟩)

omit [LinearOrder V] [NeZero k] [Fintype V] in
/-- An arc set over a window has its first tuple at the window's cut and its last before the next
cut. -/
lemma first_last_of_isArcFrom {t : ZMod m} {u u' : V} {X : Finset (V × V)}
    (hX : IsArcFrom dom P A t u u' X) :
    (∃ e ∈ X, dom e.1 = P.c t + ((0 : ℕ) : ZMod k) ∧ e.1 = u) ∧
      ∃ e ∈ X, dom e.1 = P.c t + ((P.len t - 1 : ℕ) : ZMod k) ∧ e.2 = u' := by
  obtain ⟨e, he, hed, he1⟩ := hX.2.1
  obtain ⟨e', he', he'd, he'2⟩ := hX.2.2
  refine ⟨⟨e, he, by rw [hed, Nat.cast_zero, add_zero], he1⟩, e', he', ?_, he'2⟩
  have h1 : 1 ≤ P.len t := P.len_pos t
  have hnext := P.next t
  rw [Nat.cast_sub h1, Nat.cast_one]
  rw [← he'd] at hnext
  calc dom e'.1 = dom e'.1 + 1 - 1 := by ring
    _ = P.c t + (P.len t : ZMod k) - 1 := by rw [hnext]
    _ = P.c t + ((P.len t : ZMod k) - 1) := by ring

omit [NeZero k] in
/-- The ends of the arc sets following one sequence of chains and labels over a split window form
a chain. -/
theorem isChain_chainClass (lab : V × V → β) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hAE : A ⊆ G.E) {t : ZMod m} {s : ℕ} (hs : s < P.len t)
    (hin : ∀ e ∈ A, ∀ e' ∈ A, ∀ r : ℕ, r < s → dom e.1 = P.c t + (r : ZMod k) →
      dom e'.1 = dom e.1 → e'.2 = e.2 → G.chainOf e' = G.chainOf e → lab e' = lab e → e' = e)
    (hout : ∀ e ∈ A, ∀ e' ∈ A, ∀ r : ℕ, s < r → r < P.len t → dom e.1 = P.c t + (r : ZMod k) →
      dom e'.1 = dom e.1 → e'.1 = e.1 → G.chainOf e' = G.chainOf e → lab e' = lab e → e' = e)
    (σ : Fin (P.len t) → Fin w × β) : IsChain' (chainClass G dom P A lab t σ) := by
  classical
  intro b hb b' hb'
  obtain ⟨X, hX, hXσ⟩ := (Finset.mem_filter.mp hb).2
  obtain ⟨X', hX', hX'σ⟩ := (Finset.mem_filter.mp hb').2
  have hXa := mem_arcSets.mp hX
  have hX'a := mem_arcSets.mp hX'
  have hch : ∀ (Y Y' : Finset (V × V)),
      (∀ e ∈ Y, ∀ (r : ℕ) (hr : r < P.len t), dom e.1 = P.c t + (r : ZMod k) →
        (G.chainOf e, lab e) = σ ⟨r, hr⟩) →
      (∀ e ∈ Y', ∀ (r : ℕ) (hr : r < P.len t), dom e.1 = P.c t + (r : ZMod k) →
        (G.chainOf e, lab e) = σ ⟨r, hr⟩) →
      IsArcSet dom A (P.window t) Y →
      ∀ e ∈ Y, ∀ e' ∈ Y', dom e'.1 = dom e.1 → G.chainOf e' = G.chainOf e ∧ lab e' = lab e := by
    intro Y Y' hY hY' hYa e he e' he' hd
    obtain ⟨r, hr, hre⟩ := P.mem_window.mp (hYa.2.2.1 e he)
    exact Prod.ext_iff.mp
      ((hY' e' he' r hr (hd.trans hre.symm)).trans (hY e he r hr hre.symm).symm)
  have hsmem : P.c t + (s : ZMod k) ∈ P.window t := P.mem_window.mpr ⟨s, hs, rfl⟩
  obtain ⟨es, ⟨hes, hesd⟩, _⟩ := hXa.1.2.1 _ hsmem
  obtain ⟨es', ⟨hes', hes'd⟩, _⟩ := hX'a.1.2.1 _ hsmem
  have hcomp : Comparable es es' := by
    have heE := hAE (hXa.1.1 hes)
    have he'E := hAE (hX'a.1.1 hes')
    have hd : dom es'.1 = dom es.1 := hes'd.trans hesd.symm
    have hr : G.rel es' = G.rel es := by rw [hrel _ he'E, hrel _ heE, hd]
    exact G.isChain (G.rel es) (G.chainOf es) es (G.mem_cls.mpr ⟨heE, rfl, rfl⟩) es'
      (G.mem_cls.mpr ⟨he'E, hr, (hch X X' hXσ hX'σ hXa.1 es hes es' hes' hd).1⟩)
  have hends : ∀ (Y Y' : Finset (V × V)) (c c' : V × V),
      IsArcFrom dom P A t c.1 c.2 Y → IsArcFrom dom P A t c'.1 c'.2 Y' →
      (∀ e ∈ Y, ∀ e' ∈ Y', dom e'.1 = dom e.1 → G.chainOf e' = G.chainOf e ∧ lab e' = lab e) →
      (∀ e ∈ Y, ∀ e' ∈ Y', dom e.1 = P.c t + (s : ZMod k) → dom e'.1 = dom e.1 →
        e.1 ≤ e'.1 ∧ e.2 ≤ e'.2) →
      c.1 ≤ c'.1 ∧ c.2 ≤ c'.2 := by
    intro Y Y' c c' hY hY' hch' hsp
    have hall := le_of_split lab hrel hAE hs hin hout hY.1 hY'.1 hch' hsp
    obtain ⟨⟨f, hf, hfd, hf1⟩, ⟨g, hg, hgd, hg2⟩⟩ := first_last_of_isArcFrom hY
    obtain ⟨⟨f', hf', hf'd, hf'1⟩, ⟨g', hg', hg'd, hg'2⟩⟩ := first_last_of_isArcFrom hY'
    have hlen := P.len_pos t
    refine ⟨?_, ?_⟩
    · rw [← hf1, ← hf'1]
      exact (hall 0 hlen f hf f' hf' hfd (hf'd.trans hfd.symm)).1
    · rw [← hg2, ← hg'2]
      exact (hall (P.len t - 1) (by omega) g hg g' hg' hgd (hg'd.trans hgd.symm)).2
  rcases hcomp with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    refine hends X X' b b' hXa hX'a (hch X X' hXσ hX'σ hXa.1) ?_
    intro e he e' he' hed he'd
    have h1e : e = es := injOn_dom_of_isArcSet hXa.1 he hes (hed.trans hesd.symm)
    have h1e' : e' = es' :=
      injOn_dom_of_isArcSet hX'a.1 he' hes' ((he'd.trans hed).trans hes'd.symm)
    rw [h1e, h1e']
    exact ⟨h1, h2⟩
  · right
    refine hends X' X b' b hX'a hXa (hch X' X hX'σ hXσ hX'a.1) ?_
    intro e he e' he' hed he'd
    have h1e : e = es' := injOn_dom_of_isArcSet hX'a.1 he hes' (hed.trans hes'd.symm)
    have h1e' : e' = es :=
      injOn_dom_of_isArcSet hXa.1 he' hes ((he'd.trans hed).trans hesd.symm)
    rw [h1e, h1e']
    exact ⟨h1, h2⟩

omit [NeZero k] in
/-- Every pair of ends of an arc set over a window lies in the class of its tuples' chains and
labels. -/
theorem mem_chainClass (lab : V × V → β) {t : ZMod m} {b : V × V}
    (hb : (arcSets dom P A t b.1 b.2).Nonempty) :
    ∃ σ : Fin (P.len t) → Fin w × β, b ∈ chainClass G dom P A lab t σ := by
  classical
  obtain ⟨X, hX⟩ := hb
  have hXa := mem_arcSets.mp hX
  have hex : ∀ r : Fin (P.len t), ∃ e ∈ X, dom e.1 = P.c t + ((r : ℕ) : ZMod k) := by
    intro r
    obtain ⟨e, ⟨he, hed⟩, _⟩ := hXa.1.2.1 _ (P.mem_window.mpr ⟨r, r.isLt, rfl⟩)
    exact ⟨e, he, hed⟩
  refine ⟨fun r => (G.chainOf (hex r).choose, lab (hex r).choose),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, X, hX, fun e he r hr hed => ?_⟩⟩
  obtain ⟨hc, hcd⟩ := (hex ⟨r, hr⟩).choose_spec
  rw [injOn_dom_of_isArcSet hXa.1 he hc (hed.trans hcd.symm)]

omit [NeZero k] [Fintype V] in
/-- Lemma A weighted over the pairs of ends of arc sets over a split window: the sum of the smaller
of two weights is at most `(w * #labels)^len` times their sums. -/
theorem sum_min_le_of_split [Finite V] [Fintype β] (lab : V × V → β)
    (hrel : ∀ e ∈ G.E, G.rel e = dom e.1) (hAE : A ⊆ G.E) {t : ZMod m} {s : ℕ}
    (hs : s < P.len t)
    (hin : ∀ e ∈ A, ∀ e' ∈ A, ∀ r : ℕ, r < s → dom e.1 = P.c t + (r : ZMod k) →
      dom e'.1 = dom e.1 → e'.2 = e.2 → G.chainOf e' = G.chainOf e → lab e' = lab e → e' = e)
    (hout : ∀ e ∈ A, ∀ e' ∈ A, ∀ r : ℕ, s < r → r < P.len t → dom e.1 = P.c t + (r : ZMod k) →
      dom e'.1 = dom e.1 → e'.1 = e.1 → G.chainOf e' = G.chainOf e → lab e' = lab e → e' = e)
    (C : Finset (V × V)) (hC : ∀ b ∈ C, (arcSets dom P A t b.1 b.2).Nonempty) (f g : V → ℕ) :
    ∑ b ∈ C, min (f b.1) (g b.2) ≤ (w * Fintype.card β) ^ P.len t *
      (∑ x ∈ C.image Prod.fst, f x + ∑ y ∈ C.image Prod.snd, g y) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  set e := Fintype.equivFin (Fin (P.len t) → Fin w × β) with he
  have hK : Fintype.card (Fin (P.len t) → Fin w × β) = (w * Fintype.card β) ^ P.len t := by
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hcover : C ⊆ Finset.univ.biUnion (fun i => chainClass G dom P A lab t (e.symm i)) := by
    intro b hb
    obtain ⟨σ, hσ⟩ := mem_chainClass (G := G) lab (hC b hb)
    refine Finset.mem_biUnion.mpr ⟨e σ, Finset.mem_univ _, ?_⟩
    rw [Equiv.symm_apply_apply]
    exact hσ
  have h := BaseMonoidLattice.sum_min_le C (fun i => chainClass G dom P A lab t (e.symm i)) hcover
    (fun i => isChain_chainClass lab hrel hAE hs hin hout _) f g
  rwa [hK] at h

omit [NeZero k] [Fintype V] in
/-- Lemma A weighted over the pairs of ends of arc sets over a window with a thin split: the sum of
the smaller of two weights is at most `w^len` times their sums. -/
theorem sum_min_le_of_thin_split [Finite V] (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hAE : A ⊆ G.E) {t : ZMod m} {s : ℕ} (hs : s < P.len t)
    (hin : ∀ e ∈ A, ∀ r : ℕ, r < s → dom e.1 = P.c t + (r : ZMod k) → ¬ G.FatIn e)
    (hout : ∀ e ∈ A, ∀ r : ℕ, s < r → r < P.len t → dom e.1 = P.c t + (r : ZMod k) →
      ¬ G.FatOut e)
    (C : Finset (V × V)) (hC : ∀ b ∈ C, (arcSets dom P A t b.1 b.2).Nonempty) (f g : V → ℕ) :
    ∑ b ∈ C, min (f b.1) (g b.2) ≤
      w ^ P.len t * (∑ x ∈ C.image Prod.fst, f x + ∑ y ∈ C.image Prod.snd, g y) := by
  have h := sum_min_le_of_split (fun _ => ()) hrel hAE hs
    (fun e he e' he' r hr hpos _ h2 hc _ =>
      eq_of_not_fatIn (hin e he r hr hpos) (hAE he') h2 hc)
    (fun e he e' he' r hr1 hr2 hpos _ h1 hc _ =>
      eq_of_not_fatOut (hout e he r hr1 hr2 hpos) (hAE he') h1 hc) C hC f g
  rwa [Fintype.card_unit, mul_one] at h

omit [NeZero k] [Fintype V] in
/-- Lemma A weighted over the pairs of ends of arc sets over a window with no tuple fat at its
second value alone before offset `s` and none fat at its first value alone after it: under the run
labels the sum of the smaller of two weights is at most `(16 w)^len` times their sums. -/
theorem sum_min_le_of_peak [Finite V] (hrel : ∀ e ∈ G.E, G.rel e = dom e.1) (hAE : A ⊆ G.E)
    {t : ZMod m} {s : ℕ} (hs : s < P.len t)
    (hin : ∀ e ∈ A, ∀ r : ℕ, r < s → dom e.1 = P.c t + (r : ZMod k) →
      ¬ (G.FatIn e ∧ ¬ G.FatOut e))
    (hout : ∀ e ∈ A, ∀ r : ℕ, s < r → r < P.len t → dom e.1 = P.c t + (r : ZMod k) →
      ¬ (G.FatOut e ∧ ¬ G.FatIn e))
    (C : Finset (V × V)) (hC : ∀ b ∈ C, (arcSets dom P A t b.1 b.2).Nonempty) (f g : V → ℕ) :
    ∑ b ∈ C, min (f b.1) (g b.2) ≤
      (16 * w) ^ P.len t * (∑ x ∈ C.image Prod.fst, f x + ∑ y ∈ C.image Prod.snd, g y) := by
  have h := sum_min_le_of_split (runLabel G) hrel hAE hs
    (fun e he e' he' r hr hpos _ h2 hc hl =>
      eq_of_runLabel_in (hAE he) (hin e he r hr hpos) (hAE he') h2 hc hl)
    (fun e he e' he' r hr1 hr2 hpos _ h1 hc hl =>
      eq_of_runLabel_out (hAE he) (hout e he r hr1 hr2 hpos) (hAE he') h1 hc hl) C hC f g
  have hcard : Fintype.card (Bool × Bool × Bool × Bool) = 16 := by simp
  rwa [hcard, mul_comm w 16] at h

end CutValue

end BaseMonoidLattice
