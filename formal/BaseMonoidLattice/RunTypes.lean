/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.HubTypes
public import BaseMonoidLattice.TypedDiag
public import BaseMonoidLattice.PlanRank

/-!
# Product hubs between two windows

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`. Over a window, an arc set follows a sequence of chains and labels when its
tuple at each offset lies in that chain and carries that label (`Follows`); its ends then lie in the
sequence's chain class (`mem_chainClass_of_follows`), and it follows exactly one sequence
(`follows_unique`). An arc set ending at `b` is left-fat when `b` meets at least two starts in its
class (`LFat`), and one starting at `b` is right-fat when `b` meets at least two ends in its class
(`RFat`). When every class is a chain, the starts of right-fat arc sets into one value number at
most two per class (`card_rfat_starts_le`), and the ends of left-fat arc sets out of one value at
most two per class (`card_lfat_ends_le`). Two arc sets over consecutive windows meeting at `b`, not
both fat, join their outer ends in the thin composition of their classes
(`mem_compThin_of_not_fat`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

variable {V : Type*} [LinearOrder V] {k w : ℕ} {β : Type*}
variable (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k) {m : ℕ} (P : CutPlan k m)
  (A : Finset (V × V)) (lab : V × V → β)

/-- An arc set over window `t` whose tuple at each offset `r` lies in the chain and carries the
label named by `σ r`. -/
def Follows (t : ZMod m) (σ : Fin (P.len t) → Fin w × β) (X : Finset (V × V)) : Prop :=
  ∀ e ∈ X, ∀ (r : ℕ) (hr : r < P.len t), dom e.1 = P.c t + (r : ZMod k) →
    (G.chainOf e, lab e) = σ ⟨r, hr⟩

/-- A set of tuples whose tuple before the next cut ends at `b`. -/
def EndsAt (t : ZMod m) (b : V) (X : Finset (V × V)) : Prop :=
  ∃ e ∈ X, dom e.1 + 1 = P.c (t + 1) ∧ e.2 = b

/-- A set of tuples whose tuple at the cut starts at `b`. -/
def StartsAt (t : ZMod m) (b : V) (X : Finset (V × V)) : Prop :=
  ∃ e ∈ X, dom e.1 = P.c t ∧ e.1 = b

variable [Fintype V]

/-- An arc set over window `t` ending at a value that meets at least two starts in its class. -/
def LFat (t : ZMod m) (X : Finset (V × V)) : Prop :=
  ∃ σ b, Follows G dom P lab t σ X ∧ EndsAt dom P t b X ∧
    2 ≤ fanIn (chainClass G dom P A lab t σ) b

/-- An arc set over window `t` starting at a value that meets at least two ends in its class. -/
def RFat (t : ZMod m) (X : Finset (V × V)) : Prop :=
  ∃ σ b, Follows G dom P lab t σ X ∧ StartsAt dom P t b X ∧
    2 ≤ fanOut (chainClass G dom P A lab t σ) b

variable {G dom P A lab}

omit [LinearOrder V] [Fintype V] in
/-- An arc set from `u` to `u'` ends at `u'`. -/
lemma endsAt_of_isArcFrom {t : ZMod m} {u u' : V} {X : Finset (V × V)}
    (hX : IsArcFrom dom P A t u u' X) : EndsAt dom P t u' X :=
  hX.2.2

omit [LinearOrder V] [Fintype V] in
/-- An arc set from `u` to `u'` starts at `u`. -/
lemma startsAt_of_isArcFrom {t : ZMod m} {u u' : V} {X : Finset (V × V)}
    (hX : IsArcFrom dom P A t u u' X) : StartsAt dom P t u X :=
  hX.2.1

omit [LinearOrder V] [Fintype V] in
/-- An arc set ends at one value. -/
lemma eq_of_endsAt {t : ZMod m} {u u' b : V} {X : Finset (V × V)}
    (hX : IsArcFrom dom P A t u u' X) (hb : EndsAt dom P t b X) : b = u' := by
  obtain ⟨e, he, hed, he2⟩ := hb
  obtain ⟨f, hf, hfd, hf2⟩ := hX.2.2
  have hef : e = f := injOn_dom_of_isArcSet hX.1 he hf (add_right_cancel (hed.trans hfd.symm))
  rw [← he2, ← hf2, hef]

omit [LinearOrder V] [Fintype V] in
/-- An arc set starts at one value. -/
lemma eq_of_startsAt {t : ZMod m} {u u' b : V} {X : Finset (V × V)}
    (hX : IsArcFrom dom P A t u u' X) (hb : StartsAt dom P t b X) : b = u := by
  obtain ⟨e, he, hed, he1⟩ := hb
  obtain ⟨f, hf, hfd, hf1⟩ := hX.2.1
  have hef : e = f := injOn_dom_of_isArcSet hX.1 he hf (hed.trans hfd.symm)
  rw [← he1, ← hf1, hef]

/-- The ends of an arc set following a sequence lie in that sequence's chain class. -/
lemma mem_chainClass_of_follows {t : ZMod m} {σ : Fin (P.len t) → Fin w × β} {u u' : V}
    {X : Finset (V × V)} (hX : X ∈ arcSets dom P A t u u') (hf : Follows G dom P lab t σ X) :
    (u, u') ∈ chainClass G dom P A lab t σ := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, X, hX, hf⟩

omit [Fintype V] in
/-- An arc set follows at most one sequence of chains and labels. -/
lemma follows_unique {t : ZMod m} {σ σ' : Fin (P.len t) → Fin w × β} {X : Finset (V × V)}
    (hX : IsArcSet dom A (P.window t) X) (hf : Follows G dom P lab t σ X)
    (hf' : Follows G dom P lab t σ' X) : σ = σ' := by
  funext r
  obtain ⟨e, ⟨he, hed⟩, _⟩ := hX.2.1 _ (P.mem_window.mpr ⟨r, r.isLt, rfl⟩)
  exact (hf e he r r.isLt hed).symm.trans (hf' e he r r.isLt hed)

open Classical in
/-- With every class a chain, the starts of right-fat arc sets into one value number at most two
per class. -/
theorem card_rfat_starts_le [Fintype β] {t : ZMod m}
    (hC : ∀ σ, IsChain' (chainClass G dom P A lab t σ)) (s : V) :
    (Finset.univ.filter (fun b => ∃ Y ∈ arcSets dom P A t b s, RFat G dom P A lab t Y)).card ≤
      2 * Fintype.card (Fin (P.len t) → Fin w × β) := by
  classical
  set H : (Fin (P.len t) → Fin w × β) → Finset V := fun σ =>
    ((chainClass G dom P A lab t σ).filter
      (fun e => e.2 = s ∧ 2 ≤ fanOut (chainClass G dom P A lab t σ) e.1)).image Prod.fst
    with hH
  have hsub : Finset.univ.filter (fun b => ∃ Y ∈ arcSets dom P A t b s, RFat G dom P A lab t Y) ⊆
      Finset.univ.biUnion H := by
    intro b hb
    obtain ⟨Y, hY, σ, b', hf, hst, hfo⟩ := (Finset.mem_filter.mp hb).2
    rw [eq_of_startsAt (mem_arcSets.mp hY) hst] at hfo
    refine Finset.mem_biUnion.mpr ⟨σ, Finset.mem_univ _, Finset.mem_image.mpr
      ⟨(b, s), Finset.mem_filter.mpr ⟨mem_chainClass_of_follows hY hf, rfl, hfo⟩, rfl⟩⟩
  calc _ ≤ (Finset.univ.biUnion H).card := Finset.card_le_card hsub
    _ ≤ ∑ σ, (H σ).card := Finset.card_biUnion_le
    _ ≤ ∑ _σ : Fin (P.len t) → Fin w × β, 2 :=
        Finset.sum_le_sum (fun σ _ => card_hubsInto_le (hC σ) s)
    _ = 2 * Fintype.card (Fin (P.len t) → Fin w × β) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

open Classical in
/-- With every class a chain, the ends of left-fat arc sets out of one value number at most two
per class. -/
theorem card_lfat_ends_le [Fintype β] {t : ZMod m}
    (hC : ∀ σ, IsChain' (chainClass G dom P A lab t σ)) (a : V) :
    (Finset.univ.filter (fun b => ∃ X ∈ arcSets dom P A t a b, LFat G dom P A lab t X)).card ≤
      2 * Fintype.card (Fin (P.len t) → Fin w × β) := by
  classical
  set H : (Fin (P.len t) → Fin w × β) → Finset V := fun σ =>
    ((chainClass G dom P A lab t σ).filter
      (fun e => e.1 = a ∧ 2 ≤ fanIn (chainClass G dom P A lab t σ) e.2)).image Prod.snd
    with hH
  have hsub : Finset.univ.filter (fun b => ∃ X ∈ arcSets dom P A t a b, LFat G dom P A lab t X) ⊆
      Finset.univ.biUnion H := by
    intro b hb
    obtain ⟨X, hX, σ, b', hf, hen, hfi⟩ := (Finset.mem_filter.mp hb).2
    rw [eq_of_endsAt (mem_arcSets.mp hX) hen] at hfi
    refine Finset.mem_biUnion.mpr ⟨σ, Finset.mem_univ _, Finset.mem_image.mpr
      ⟨(a, b), Finset.mem_filter.mpr ⟨mem_chainClass_of_follows hX hf, rfl, hfi⟩, rfl⟩⟩
  calc _ ≤ (Finset.univ.biUnion H).card := Finset.card_le_card hsub
    _ ≤ ∑ σ, (H σ).card := Finset.card_biUnion_le
    _ ≤ ∑ _σ : Fin (P.len t) → Fin w × β, 2 :=
        Finset.sum_le_sum (fun σ _ => card_hubsOf_le (hC σ) a)
    _ = 2 * Fintype.card (Fin (P.len t) → Fin w × β) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- Arc sets over consecutive windows meeting at `b`, not left-fat and right-fat together, join
their outer ends in the thin composition of their classes. -/
theorem mem_compThin_of_not_fat {t : ZMod m} {a b s : V} {X Y : Finset (V × V)}
    (hX : X ∈ arcSets dom P A t a b) (hY : Y ∈ arcSets dom P A (t + 1) b s)
    (hnot : ¬ (LFat G dom P A lab t X ∧ RFat G dom P A lab (t + 1) Y)) :
    ∃ σ τ, (a, s) ∈ compThin (chainClass G dom P A lab t σ)
      (chainClass G dom P A lab (t + 1) τ) := by
  classical
  have hXa := mem_arcSets.mp hX
  have hYa := mem_arcSets.mp hY
  have hex : ∀ (t' : ZMod m) (Z : Finset (V × V)), IsArcSet dom A (P.window t') Z →
      ∃ σ : Fin (P.len t') → Fin w × β, Follows G dom P lab t' σ Z := by
    intro t' Z hZ
    have hpick : ∀ r : Fin (P.len t'), ∃ e ∈ Z, dom e.1 = P.c t' + ((r : ℕ) : ZMod k) := by
      intro r
      obtain ⟨e, ⟨he, hed⟩, _⟩ := hZ.2.1 _ (P.mem_window.mpr ⟨r, r.isLt, rfl⟩)
      exact ⟨e, he, hed⟩
    refine ⟨fun r => (G.chainOf (hpick r).choose, lab (hpick r).choose), fun e he r hr hed => ?_⟩
    obtain ⟨hc, hcd⟩ := (hpick ⟨r, hr⟩).choose_spec
    rw [injOn_dom_of_isArcSet hZ he hc (hed.trans hcd.symm)]
  obtain ⟨σ, hσ⟩ := hex t X hXa.1
  obtain ⟨τ, hτ⟩ := hex (t + 1) Y hYa.1
  refine ⟨σ, τ, mem_compThin.mpr ⟨b, mem_chainClass_of_follows hX hσ,
    mem_chainClass_of_follows hY hτ, ?_⟩⟩
  by_contra hfat
  push Not at hfat
  exact hnot ⟨⟨σ, b, hσ, endsAt_of_isArcFrom hXa, hfat.1⟩,
    ⟨τ, b, hτ, startsAt_of_isArcFrom hYa, hfat.2⟩⟩

/-- Over a free window of an alone class, every class of chains and run labels is a chain: the
window splits where no tuple before is fat at its second value alone and none after at its first,
and run labels make such tuples the only ones of their chain at their thin end. -/
theorem isChain_chainClass_runLabel (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hrel : ∀ e ∈ G.E, G.rel e = dom e.1) (ε : ZMod k → Bool × Bool) (P : CutPlan k m)
    (t : ZMod m) (q : ZMod k) (o : ℕ) (hcs : P.c t = q + (o : ZMod k))
    (hf : FreeOn ε q o (o + P.len t))
    (σ : Fin (P.len t) → Fin w × (Bool × Bool × Bool × Bool)) :
    IsChain' (chainClass G dom P (aloneSet G dom ε) (runLabel G) t σ) := by
  have hAE : aloneSet G dom ε ⊆ G.E := aloneSet_subset ε
  have hpos := P.len_pos t
  obtain ⟨s, hs0, hs1, hin, hout⟩ := exists_mark_split (by omega) hf
  refine isChain_chainClass (runLabel G) hrel hAE (s := s - o) (by omega) ?_ ?_ σ
  · intro e he e' he' r hr hpos' _ h2 hc hl
    have hd : dom e.1 = q + (o : ZMod k) + (r : ZMod k) := by rw [hpos', hcs]
    refine eq_of_runLabel_in (hAE he) (fun hfi => ?_) (hAE he') h2 hc hl
    exact hin (o + r) (by omega) (by omega) ((mark_in_iff hd).mp ((mem_aloneSet he).1.mp hfi))
  · intro e he e' he' r hr1 hr2 hpos' _ h1 hc hl
    have hd : dom e.1 = q + (o : ZMod k) + (r : ZMod k) := by rw [hpos', hcs]
    refine eq_of_runLabel_out (hAE he) (fun hfo => ?_) (hAE he') h1 hc hl
    exact hout (o + r) (by omega) (by omega) ((mark_out_iff hd).mp ((mem_aloneSet he).2.mp hfo))

end CutValue

end BaseMonoidLattice
