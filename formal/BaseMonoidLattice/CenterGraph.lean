/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.CutPlans
public import BaseMonoidLattice.CutArcs
public import BaseMonoidLattice.ForwardCheap

/-!
# Ranks in runs

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values. A tuple's
in-run is the tuples into its second value in its chain and relation (`tupleRun`); its rank counts
the run's tuples below it (`rankLo`) or above it (`rankHi`). Within one run either rank names the
tuple (`eq_of_rankLo`, `eq_of_rankHi`). A tuple that does not enter a heavy value thin at its first
value
and fat at its second sits fewer than `4 w` places from one end of its run (`rank_lt`): into a
light value every rank is below its degree; into a heavy one the tuple is the run's only member, or,
fat at its first value, the run's first or last (Lemma B). Into each value such tuples number at
most `4 w` (`card_into_cheap_le`), and out of each value the tuples that do not leave a heavy value
fat there and thin at their second likewise (`card_out_cheap4_le`).

A tuple's selector is its chain with its capped rank from one end of its in-run (`selOf`); two such
tuples into one value at one relation with one selector are the same tuple (`eq_of_selOf`). An arc
over a window follows a pattern: its last tuple's chain and each earlier tuple's selector (`Pat`,
`HasPat`, `exists_hasPat`). Two arcs over one window with one pattern, all of whose tuples but the
last are cheap that way, are ordered at every position once their last tuples are
(`le_of_hasPat`): a strictly smaller second value orders the tuples within their chain, an equal one
names one tuple. So the center pairs over one window with one least pattern code form a chain
(`pats`, `patCode`, `exists_pat_of_mem`, `centerE_isChain`), and the center pairs are a chain graph
over the windows whose width depends only on `k` and `w` (`centerGraph`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

variable {V : Type*} [LinearOrder V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

/-- The tuples of `e`'s in-run: into its second value, in its chain and its relation. -/
def tupleRun (e : V × V) : Finset (V × V) :=
  G.E.filter (fun f => f.2 = e.2 ∧ G.chainOf f = G.chainOf e ∧ G.rel f = G.rel e)

/-- The tuples of `e`'s in-run below it. -/
def rankLo (e : V × V) : ℕ := ((G.tupleRun e).filter (fun f => f.1 < e.1)).card

/-- The tuples of `e`'s in-run above it. -/
def rankHi (e : V × V) : ℕ := ((G.tupleRun e).filter (fun f => e.1 < f.1)).card

lemma mem_tupleRun {e f : V × V} :
    f ∈ G.tupleRun e ↔ f ∈ G.E ∧ f.2 = e.2 ∧ G.chainOf f = G.chainOf e ∧ G.rel f = G.rel e := by
  unfold tupleRun
  rw [Finset.mem_filter]

/-- Two tuples of one in-run with the same count below them are the same tuple. -/
lemma eq_of_rankLo {e f : V × V} (he : e ∈ G.E) (hf : f ∈ G.E) (h2 : f.2 = e.2)
    (hc : G.chainOf f = G.chainOf e) (hr : G.rel f = G.rel e) (hrank : G.rankLo e = G.rankLo f) :
    e = f := by
  have hrun : G.tupleRun f = G.tupleRun e := by
    ext g
    rw [G.mem_tupleRun, G.mem_tupleRun, h2, hc, hr]
  have key : ∀ a b : V × V, a ∈ G.E → b ∈ G.E → b.2 = a.2 → G.chainOf b = G.chainOf a →
      G.rel b = G.rel a → G.tupleRun b = G.tupleRun a → a.1 < b.1 → G.rankLo a < G.rankLo b := by
    intro a b ha hb hb2 hbc hbr hrun' hab
    unfold rankLo
    rw [hrun']
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨a, ?_, ?_⟩
    · intro g hg
      rw [Finset.mem_filter] at hg ⊢
      exact ⟨hg.1, hg.2.trans hab⟩
    · rw [Finset.mem_filter, G.mem_tupleRun]
      exact ⟨⟨ha, rfl, rfl, rfl⟩, hab⟩
    · rw [Finset.mem_filter]
      exact fun h => lt_irrefl _ h.2
  rcases lt_trichotomy e.1 f.1 with hlt | heq | hgt
  · exact absurd hrank (Nat.ne_of_lt (key e f he hf h2 hc hr hrun hlt))
  · exact Prod.ext heq h2.symm
  · exact absurd hrank.symm (Nat.ne_of_lt (key f e hf he h2.symm hc.symm hr.symm hrun.symm hgt))

/-- Two tuples of one in-run with the same count above them are the same tuple. -/
lemma eq_of_rankHi {e f : V × V} (he : e ∈ G.E) (hf : f ∈ G.E) (h2 : f.2 = e.2)
    (hc : G.chainOf f = G.chainOf e) (hr : G.rel f = G.rel e) (hrank : G.rankHi e = G.rankHi f) :
    e = f := by
  have hrun : G.tupleRun f = G.tupleRun e := by
    ext g
    rw [G.mem_tupleRun, G.mem_tupleRun, h2, hc, hr]
  have key : ∀ a b : V × V, a ∈ G.E → b ∈ G.E → b.2 = a.2 → G.chainOf b = G.chainOf a →
      G.rel b = G.rel a → G.tupleRun b = G.tupleRun a → a.1 < b.1 → G.rankHi b < G.rankHi a := by
    intro a b ha hb hb2 hbc hbr hrun' hab
    unfold rankHi
    rw [hrun']
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨b, ?_, ?_⟩
    · intro g hg
      rw [Finset.mem_filter] at hg ⊢
      exact ⟨hg.1, hab.trans hg.2⟩
    · rw [Finset.mem_filter, G.mem_tupleRun]
      exact ⟨⟨hb, hb2, hbc, hbr⟩, hab⟩
    · rw [Finset.mem_filter]
      exact fun h => lt_irrefl _ h.2
  rcases lt_trichotomy e.1 f.1 with hlt | heq | hgt
  · exact absurd hrank.symm (Nat.ne_of_lt (key e f he hf h2 hc hr hrun hlt))
  · exact Prod.ext heq h2.symm
  · exact absurd hrank (Nat.ne_of_lt (key f e hf he h2.symm hc.symm hr.symm hrun.symm hgt))

/-- A tuple that does not enter a heavy value thin at its first value and fat at its second lies
fewer than `4 w` places from one end of its in-run. -/
lemma rank_lt {e : V × V} (he : e ∈ G.E)
    (hcheap : ¬ (4 * w ≤ G.deg e.2 ∧ ¬ G.FatOut e ∧ G.FatIn e)) :
    G.rankLo e < 4 * w ∨ G.rankHi e < 4 * w := by
  have hw : 0 < w := Fin.pos (G.chainOf e)
  by_cases hlight : G.deg e.2 < 4 * w
  · left
    calc G.rankLo e ≤ (G.E.filter (fun f => f.2 = e.2)).card := by
          unfold rankLo
          apply Finset.card_le_card
          intro f hf
          rw [Finset.mem_filter, G.mem_tupleRun] at hf
          rw [Finset.mem_filter]
          exact ⟨hf.1.1, hf.1.2.1⟩
      _ = G.indeg e.2 := rfl
      _ ≤ G.deg e.2 := Nat.le_add_left _ _
      _ < 4 * w := hlight
  · have hnot : G.FatOut e ∨ ¬ G.FatIn e := by
      by_contra h
      push Not at h
      exact hcheap ⟨not_lt.mp hlight, h.1, h.2⟩
    rcases hnot with hfo | hfi
    · by_contra hboth
      push Not at hboth
      have hlo : 0 < G.rankLo e := by omega
      have hhi : 0 < G.rankHi e := by omega
      obtain ⟨a, ha⟩ := Finset.card_pos.mp hlo
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hhi
      rw [Finset.mem_filter, G.mem_tupleRun] at ha hb
      obtain ⟨e', he'E, he'1, he'2, he'c⟩ := hfo
      have hcls : ∀ f ∈ G.E, G.rel f = G.rel e → G.chainOf f = G.chainOf e →
          f ∈ G.cls (G.rel e) (G.chainOf e) := fun f hf hr hc => G.mem_cls.mpr ⟨hf, hr, hc⟩
      have hac := hcls a ha.1.1 ha.1.2.2.2 ha.1.2.2.1
      have hbc := hcls b hb.1.1 hb.1.2.2.2 hb.1.2.2.1
      have hec := hcls e he rfl rfl
      have he'c' := hcls e' he'E (G.rel_out e' he'E e he he'1) he'c
      have h1 : (a.1, e.2) ∈ G.cls (G.rel e) (G.chainOf e) := by
        rw [← ha.1.2.1]
        exact hac
      have h2 : (b.1, e.2) ∈ G.cls (G.rel e) (G.chainOf e) := by
        rw [← hb.1.2.1]
        exact hbc
      have h3 : (e.1, e'.2) ∈ G.cls (G.rel e) (G.chainOf e) := by
        rw [← he'1]
        exact he'c'
      have hsame := inside_run_single (G.isChain (G.rel e) (G.chainOf e)) h1 h2 ha.2 hb.2 h3
      exact he'2 hsame
    · left
      have h0 : G.rankLo e = 0 := by
        unfold rankLo
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro f hf hlt
        rw [G.mem_tupleRun] at hf
        exact hfi ⟨f, hf.1, hf.2.1, ne_of_lt hlt, hf.2.2.1⟩
      omega

/-- Into each value, the tuples of a set that do not enter it heavy, thin at their first value and
fat at their second number at most `4 w`. -/
lemma card_into_cheap_le (S : Finset (V × V)) (hS : S ⊆ G.E)
    (hcheap : ∀ e ∈ S, ¬ (4 * w ≤ G.deg e.2 ∧ ¬ G.FatOut e ∧ G.FatIn e)) (v : V) :
    (S.filter (fun e => e.2 = v)).card ≤ 4 * w := by
  by_cases hlight : G.deg v < 4 * w
  · calc (S.filter (fun e => e.2 = v)).card ≤ (G.E.filter (fun e => e.2 = v)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ hS)
      _ = G.indeg v := rfl
      _ ≤ G.deg v := Nat.le_add_left _ _
      _ ≤ 4 * w := hlight.le
  · calc (S.filter (fun e => e.2 = v)).card
        ≤ (G.reverse.cheapT.filter (fun e => e.1 = v)).card := by
          apply Finset.card_le_card_of_injOn Prod.swap
          · intro e he
            have he' := Finset.mem_filter.mp (Finset.mem_coe.mp he)
            apply Finset.mem_coe.mpr
            rw [Finset.mem_filter, G.mem_reverse_cheapT]
            refine ⟨⟨by simpa using hS he'.1, ?_⟩, by simpa using he'.2⟩
            simp only [Prod.swap_swap]
            by_contra h
            push Not at h
            exact hcheap e he'.1 ⟨by rw [he'.2]; exact not_lt.mp hlight, h.2, h.1⟩
          · intro a _ b _ h
            exact Prod.swap_injective h
      _ ≤ 2 * w := G.reverse.card_out_cheap_le v
      _ ≤ 4 * w := by omega

/-- Out of each value, the tuples of a set that do not leave it heavy, fat at their first value and
thin at their second number at most `4 w`. -/
lemma card_out_cheap4_le (S : Finset (V × V)) (hS : S ⊆ G.E)
    (hcheap : ∀ e ∈ S, ¬ (4 * w ≤ G.deg e.1 ∧ G.FatOut e ∧ ¬ G.FatIn e)) (v : V) :
    (S.filter (fun e => e.1 = v)).card ≤ 4 * w := by
  by_cases hlight : G.deg v < 4 * w
  · calc (S.filter (fun e => e.1 = v)).card ≤ (G.E.filter (fun e => e.1 = v)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ hS)
      _ = G.outdeg v := rfl
      _ ≤ G.deg v := Nat.le_add_right _ _
      _ ≤ 4 * w := hlight.le
  · calc (S.filter (fun e => e.1 = v)).card ≤ (G.cheapT.filter (fun e => e.1 = v)).card := by
          apply Finset.card_le_card
          intro e he
          have he' := Finset.mem_filter.mp he
          rw [Finset.mem_filter, G.mem_cheapT]
          refine ⟨⟨hS he'.1, ?_⟩, he'.2⟩
          by_contra h
          push Not at h
          exact hcheap e he'.1 ⟨by rw [he'.2]; exact not_lt.mp hlight, h.1, h.2⟩
      _ ≤ 2 * w := G.card_out_cheap_le v
      _ ≤ 4 * w := by omega

/-- A tuple's selector: its chain, the end of its in-run it is counted from, and its rank there
(capped at `4 w`). -/
def selOf (e : V × V) : Fin (w + 1) × Bool × Fin (4 * w + 1) :=
  ((G.chainOf e).castSucc, decide (G.rankLo e < 4 * w),
    ⟨if G.rankLo e < 4 * w then G.rankLo e else min (G.rankHi e) (4 * w), by
      split_ifs <;> omega⟩)

/-- Two tuples into one value at one relation, not entering a heavy value thin at their first value
and fat at their second, with one selector, are the same tuple. -/
lemma eq_of_selOf {e f : V × V} (he : e ∈ G.E) (hf : f ∈ G.E) (h2 : f.2 = e.2)
    (hr : G.rel f = G.rel e) (hce : ¬ (4 * w ≤ G.deg e.2 ∧ ¬ G.FatOut e ∧ G.FatIn e))
    (hcf : ¬ (4 * w ≤ G.deg f.2 ∧ ¬ G.FatOut f ∧ G.FatIn f)) (hs : G.selOf e = G.selOf f) :
    e = f := by
  have hc : G.chainOf f = G.chainOf e :=
    (Fin.castSucc_injective _ (congrArg Prod.fst hs)).symm
  have hside := congrArg (fun s => s.2.1) hs
  have hrank := congrArg (fun s => (s.2.2 : ℕ)) hs
  simp only [selOf] at hside hrank
  by_cases hlo : G.rankLo e < 4 * w
  · have hlo' : G.rankLo f < 4 * w := by simpa [hlo] using hside
    simp only [hlo, hlo', ↓reduceIte] at hrank
    exact G.eq_of_rankLo he hf h2 hc hr hrank
  · have hlo' : ¬ G.rankLo f < 4 * w := by simpa [hlo] using hside
    simp only [hlo, hlo', ↓reduceIte] at hrank
    have hhi := (G.rank_lt he hce).resolve_left hlo
    have hhi' := (G.rank_lt hf hcf).resolve_left hlo'
    rw [min_eq_left hhi.le, min_eq_left hhi'.le] at hrank
    exact G.eq_of_rankHi he hf h2 hc hr hrank

end ChainGraph

namespace CutValue

variable {V : Type*} [LinearOrder V] {k w : ℕ} (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
variable {m : ℕ} (P : CutPlan k m)

/-- The patterns of arcs: a chain for the last tuple and a selector for each earlier offset. -/
abbrev Pat (k w : ℕ) := Fin (w + 1) × (Fin k → Fin (w + 1) × Bool × Fin (4 * w + 1))

/-- `X` follows pattern `p` over window `t`: its last tuple's chain is `p.1`, and its tuple at each
earlier offset `j` has selector `p.2 j`. -/
def HasPat (t : ZMod m) (X : Finset (V × V)) (p : Pat k w) : Prop :=
  (∀ e ∈ X, dom e.1 + 1 = P.c (t + 1) → (G.chainOf e).castSucc = p.1) ∧
    ∀ j : Fin k, ∀ e ∈ X, j.val + 1 < P.len t → dom e.1 = P.c t + (j.val : ZMod k) →
      G.selOf e = p.2 j

variable {G dom P}

/-- Every arc set follows some pattern. -/
lemma exists_hasPat {A X : Finset (V × V)} {t : ZMod m} (hX : IsArcSet dom A (P.window t) X) :
    ∃ p : Pat k w, HasPat G dom P t X p := by
  classical
  have hinj := injOn_dom_of_isArcSet hX
  refine ⟨(if h : ∃ e ∈ X, dom e.1 + 1 = P.c (t + 1) then (G.chainOf h.choose).castSucc else 0,
    fun j => if h : ∃ e ∈ X, j.val + 1 < P.len t ∧ dom e.1 = P.c t + (j.val : ZMod k)
      then G.selOf h.choose else (0, false, 0)), ?_, ?_⟩
  · intro e he hed
    have hex : ∃ e ∈ X, dom e.1 + 1 = P.c (t + 1) := ⟨e, he, hed⟩
    rw [dite_eq_left hex]
    obtain ⟨hc, hcd⟩ := hex.choose_spec
    rw [hinj hc he (add_right_cancel (hcd.trans hed.symm))]
  · intro j e he hj hed
    have hex : ∃ e ∈ X, j.val + 1 < P.len t ∧ dom e.1 = P.c t + (j.val : ZMod k) :=
      ⟨e, he, hj, hed⟩
    simp only
    rw [dite_eq_left hex]
    obtain ⟨hc, _, hcd⟩ := hex.choose_spec
    rw [hinj hc he (hcd.trans hed.symm)]

/-- Two arcs over one window with one pattern, whose last tuples are ordered, have their tuples
ordered at every position: a strictly smaller second value orders the tuples within their chain,
and an equal one with one selector is the same tuple. -/
lemma le_of_hasPat [NeZero k] (hrel : ∀ e ∈ G.E, G.rel e = dom e.1) {A X X' : Finset (V × V)}
    (hAE : A ⊆ G.E) {t : ZMod m} (hX : IsArcSet dom A (P.window t) X)
    (hX' : IsArcSet dom A (P.window t) X') {p : Pat k w} (hp : HasPat G dom P t X p)
    (hp' : HasPat G dom P t X' p)
    (hcheap : ∀ e ∈ A, dom e.1 ∈ P.window t → dom e.1 + 1 ≠ P.c (t + 1) →
      ¬ (4 * w ≤ G.deg e.2 ∧ ¬ G.FatOut e ∧ G.FatIn e))
    (hlast : ∀ e ∈ X, ∀ e' ∈ X', dom e.1 + 1 = P.c (t + 1) → dom e'.1 = dom e.1 →
      e.1 ≤ e'.1 ∧ e.2 ≤ e'.2) :
    ∀ d, d < P.len t → ∀ e ∈ X, ∀ e' ∈ X',
      dom e.1 = P.c t + ((P.len t - 1 - d : ℕ) : ZMod k) → dom e'.1 = dom e.1 →
        e.1 ≤ e'.1 ∧ e.2 ≤ e'.2 := by
  have hL := P.len_pos t
  intro d
  induction d with
  | zero =>
      intro _ e he e' he' hed he'd
      apply hlast e he e' he' _ he'd
      rw [hed, ← P.next t, Nat.sub_zero, add_assoc, ← Nat.cast_succ]
      congr 2
      omega
  | succ d ih =>
      intro hd e he e' he' hed he'd
      have hi1 : dom e.1 + 1 ∈ P.window t := by
        refine P.mem_window.mpr ⟨P.len t - 1 - d, by omega, ?_⟩
        rw [hed, add_assoc, ← Nat.cast_succ]
        congr 2
        omega
      obtain ⟨f, ⟨hf, hfd⟩, _⟩ := hX.2.1 _ hi1
      obtain ⟨f', ⟨hf', hf'd⟩, _⟩ := hX'.2.1 _ hi1
      have hfe : f.1 = e.2 := hX.2.2.2 e he f hf hfd
      have hf'e : f'.1 = e'.2 := hX'.2.2.2 e' he' f' hf' (by rw [hf'd, he'd])
      have hfpos : dom f.1 = P.c t + ((P.len t - 1 - d : ℕ) : ZMod k) := by
        rw [hfd, hed, add_assoc, ← Nat.cast_succ]
        congr 2
        omega
      have h2 : e.2 ≤ e'.2 := by
        have := (ih (by omega) f hf f' hf' hfpos (hf'd.trans hfd.symm)).1
        rwa [hfe, hf'e] at this
      refine ⟨?_, h2⟩
      have heA := hX.1 he
      have he'A := hX'.1 he'
      have hwin : dom e.1 ∈ P.window t := hX.2.2.1 e he
      have hne : dom e.1 + 1 ≠ P.c (t + 1) := by
        have hpos : dom e.1 + 1 = P.c t + ((P.len t - 1 - d : ℕ) : ZMod k) := by
          rw [hed, add_assoc, ← Nat.cast_succ]
          congr 2
          omega
        rw [hpos]
        exact P.not_cut_of_lt (by omega) (by omega)
      have hce := hcheap e heA hwin hne
      have hce' := hcheap e' he'A (he'd ▸ hwin) (he'd ▸ hne)
      have hlk := P.len_le t
      have hsel : G.selOf e = G.selOf e' := by
        set j : Fin k := ⟨P.len t - 1 - (d + 1), by omega⟩ with hj
        have hjv : j.val + 1 < P.len t := by simp only [hj]; omega
        have hje : dom e.1 = P.c t + (j.val : ZMod k) := hed
        rw [hp.2 j e he hjv hje, hp'.2 j e' he' hjv (he'd.trans hje)]
      have hEe := hAE heA
      have hEe' := hAE he'A
      have hrr : G.rel e' = G.rel e := by rw [hrel e' hEe', hrel e hEe, he'd]
      rcases h2.lt_or_eq with hlt | heq
      · have hc : G.chainOf e' = G.chainOf e :=
          (Fin.castSucc_injective _ (congrArg Prod.fst hsel)).symm
        have hmem : ∀ f ∈ G.E, G.rel f = G.rel e → G.chainOf f = G.chainOf e →
            f ∈ G.cls (G.rel e) (G.chainOf e) := fun f hf hr hc => G.mem_cls.mpr ⟨hf, hr, hc⟩
        rcases G.isChain (G.rel e) (G.chainOf e) e (hmem e hEe rfl rfl) e'
            (hmem e' hEe' hrr hc) with h | h
        · exact h.1
        · exact absurd h.2 (not_le.mpr hlt)
      · exact le_of_eq (congrArg Prod.fst
          (G.eq_of_selOf hEe hEe' heq.symm hrr hce hce' hsel))

variable (G dom P) [Fintype V] (A : Finset (V × V))

open Classical in
/-- The patterns of a center pair's arcs. -/
noncomputable def pats (b : V × V) : Finset (Pat k w) :=
  Finset.univ.filter (fun p => ∃ X ∈ arcSets dom P A (cdom dom P b.1) b.1 b.2,
    HasPat G dom P (cdom dom P b.1) X p)

/-- A center pair's chain: the least code of its arcs' patterns. -/
noncomputable def patCode (b : V × V) : Fin (Fintype.card (Pat k w)) :=
  if h : (pats G dom P A b).Nonempty then
    ((pats G dom P A b).image (Fintype.equivFin (Pat k w))).min' (h.image _)
  else ⟨0, Fintype.card_pos⟩

variable {G dom P A}

/-- A center pair's chain is the code of one of its arcs' patterns. -/
lemma exists_pat_of_mem (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) {b : V × V}
    (hb : b ∈ centerE dom P A) :
    ∃ X ∈ arcSets dom P A (cdom dom P b.1) b.1 b.2, ∃ p : Pat k w,
      HasPat G dom P (cdom dom P b.1) X p ∧ patCode G dom P A b = Fintype.equivFin _ p := by
  classical
  have hne : (pats G dom P A b).Nonempty := by
    obtain ⟨t, X, hX⟩ := mem_centerE.mp hb
    have hXa := mem_arcSets.mp hX
    have ht : cdom dom P b.1 = t := cdom_eq (dom_of_isArcFrom hA hXa).1.symm
    obtain ⟨p, hp⟩ := exists_hasPat (G := G) hXa.1
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, X, ?_, ?_⟩⟩
    · rw [ht]
      exact hX
    · rw [ht]
      exact hp
  have hmin := Finset.min'_mem ((pats G dom P A b).image (Fintype.equivFin (Pat k w)))
    (hne.image _)
  obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp hmin
  obtain ⟨X, hX, hXp⟩ := (Finset.mem_filter.mp hp).2
  refine ⟨X, hX, p, hXp, ?_⟩
  unfold patCode
  rw [dite_eq_left hne, hpe]

/-- Center pairs over one window with one chain code are comparable. -/
lemma centerE_isChain [NeZero k] (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1)
    (hrel : ∀ e ∈ G.E, G.rel e = dom e.1) (hAE : A ⊆ G.E)
    (hcheap : ∀ e ∈ A, (∀ t, dom e.1 + 1 ≠ P.c t) →
      ¬ (4 * w ≤ G.deg e.2 ∧ ¬ G.FatOut e ∧ G.FatIn e))
    (r : ZMod m) (c : Fin (Fintype.card (Pat k w))) :
    IsChain' ((centerE dom P A).filter
      (fun b => cdom dom P b.1 = r ∧ patCode G dom P A b = c)) := by
  intro b hb b' hb'
  obtain ⟨hbE, hbr, hbc⟩ := Finset.mem_filter.mp hb
  obtain ⟨hb'E, hb'r, hb'c⟩ := Finset.mem_filter.mp hb'
  obtain ⟨X, hX, p, hXp, hcode⟩ := exists_pat_of_mem (G := G) hA hbE
  obtain ⟨X', hX', p', hX'p, hcode'⟩ := exists_pat_of_mem (G := G) hA hb'E
  have hpp : p = p' := (Fintype.equivFin _).injective
    (hcode.symm.trans (hbc.trans (hb'c.symm.trans hcode')))
  subst hpp
  rw [hbr] at hX hXp
  rw [hb'r] at hX' hX'p
  have hXa := mem_arcSets.mp hX
  have hX'a := mem_arcSets.mp hX'
  have hch : ∀ e ∈ A, dom e.1 ∈ P.window r → dom e.1 + 1 ≠ P.c (r + 1) →
      ¬ (4 * w ≤ G.deg e.2 ∧ ¬ G.FatOut e ∧ G.FatIn e) := by
    intro e he hw hne
    apply hcheap e he
    intro t' ht'
    obtain ⟨q, hq, hqe⟩ := P.mem_window.mp hw
    by_cases hq1 : q + 1 < P.len r
    · exact P.not_cut_of_lt (t := r) (t' := t') (r := q + 1) (by omega) hq1
        (by rw [Nat.cast_succ, ← add_assoc, hqe]; exact ht')
    · have hql : q + 1 = P.len r := by omega
      apply hne
      rw [← hqe, ← P.next r, ← hql, Nat.cast_succ, add_assoc]
  obtain ⟨eL, heL, heLd, heL2⟩ := hXa.2.2
  obtain ⟨e'L, he'L, he'Ld, he'L2⟩ := hX'a.2.2
  obtain ⟨e0, he0, he0d, he01⟩ := hXa.2.1
  obtain ⟨e'0, he'0, he'0d, he'01⟩ := hX'a.2.1
  have hLd : dom e'L.1 = dom eL.1 := add_right_cancel (he'Ld.trans heLd.symm)
  have hcL : G.chainOf e'L = G.chainOf eL := Fin.castSucc_injective _
    ((hX'p.1 e'L he'L he'Ld).trans (hXp.1 eL heL heLd).symm)
  have hEL := hAE (hXa.1.1 heL)
  have hE'L := hAE (hX'a.1.1 he'L)
  have hrL : G.rel e'L = G.rel eL := by rw [hrel _ hE'L, hrel _ hEL, hLd]
  have hlen := P.len_pos r
  have h0pos : ∀ f : V × V, dom f.1 = P.c r →
      dom f.1 = P.c r + ((P.len r - 1 - (P.len r - 1) : ℕ) : ZMod k) := by
    intro f hf
    rw [hf, Nat.sub_self, Nat.cast_zero, add_zero]
  have hlast_of : ∀ (Y Y' : Finset (V × V)) (fL f'L : V × V),
      IsArcSet dom A (P.window r) Y → IsArcSet dom A (P.window r) Y' → fL ∈ Y → f'L ∈ Y' →
      dom fL.1 + 1 = P.c (r + 1) → dom f'L.1 = dom fL.1 → fL.1 ≤ f'L.1 ∧ fL.2 ≤ f'L.2 →
      ∀ e ∈ Y, ∀ e' ∈ Y', dom e.1 + 1 = P.c (r + 1) → dom e'.1 = dom e.1 →
        e.1 ≤ e'.1 ∧ e.2 ≤ e'.2 := by
    intro Y Y' fL f'L hY hY' hfL hf'L hfLd hf'Ld hle e he e' he' hed he'd
    have h1 : e = fL := injOn_dom_of_isArcSet hY he hfL (add_right_cancel (hed.trans hfLd.symm))
    have h2 : e' = f'L := injOn_dom_of_isArcSet hY' he' hf'L
      (by
        change dom e'.1 = dom f'L.1
        rw [he'd, hf'Ld]
        exact add_right_cancel (hed.trans hfLd.symm))
    rw [h1, h2]
    exact hle
  have hmem : ∀ f ∈ G.E, G.rel f = G.rel eL → G.chainOf f = G.chainOf eL →
      f ∈ G.cls (G.rel eL) (G.chainOf eL) := fun f hf hr hc => G.mem_cls.mpr ⟨hf, hr, hc⟩
  rcases G.isChain (G.rel eL) (G.chainOf eL) eL (hmem eL hEL rfl rfl) e'L
      (hmem e'L hE'L hrL hcL) with h | h
  · have hprop := le_of_hasPat hrel hAE hXa.1 hX'a.1 hXp hX'p hch
      (hlast_of X X' eL e'L hXa.1 hX'a.1 heL he'L heLd hLd h)
    left
    refine ⟨?_, ?_⟩
    · have := hprop (P.len r - 1) (by omega) e0 he0 e'0 he'0 (h0pos e0 he0d)
        (he'0d.trans he0d.symm)
      rw [← he01, ← he'01]
      exact this.1
    · rw [← heL2, ← he'L2]
      exact h.2
  · have hprop := le_of_hasPat hrel hAE hX'a.1 hXa.1 hX'p hXp hch
      (hlast_of X' X e'L eL hX'a.1 hXa.1 he'L heL he'Ld hLd.symm h)
    right
    refine ⟨?_, ?_⟩
    · have := hprop (P.len r - 1) (by omega) e'0 he'0 e0 he0 (h0pos e'0 he'0d)
        (he0d.trans he'0d.symm)
      rw [← he01, ← he'01]
      exact this.1
    · rw [← heL2, ← he'L2]
      exact h.2

/-- The center pairs as a chain graph over the windows: relation the first value's window, chain
the least pattern code of the pair's arcs. -/
noncomputable def centerGraph [NeZero k] (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1)
    (hrel : ∀ e ∈ G.E, G.rel e = dom e.1) (hAE : A ⊆ G.E)
    (hcheap : ∀ e ∈ A, (∀ t, dom e.1 + 1 ≠ P.c t) →
      ¬ (4 * w ≤ G.deg e.2 ∧ ¬ G.FatOut e ∧ G.FatIn e)) :
    ChainGraph V (ZMod m) (Fintype.card (Pat k w)) where
  E := centerE dom P A
  rel b := cdom dom P b.1
  chainOf b := patCode G dom P A b
  isChain r c := centerE_isChain hA hrel hAE hcheap r c
  rel_out e _ e' _ h := by simp only [h]
  rel_in e he e' he' h := by
    have h1 := cdom_centerE hA he
    have h2 := cdom_centerE hA he'
    rw [h] at h1
    exact add_right_cancel (h1.symm.trans h2)
  pass := centerE dom P A
  pass_subset := Finset.Subset.refl _

end CutValue

end BaseMonoidLattice
