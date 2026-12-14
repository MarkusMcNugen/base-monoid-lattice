/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.KeyedHeads
public import BaseMonoidLattice.PropositionO

/-!
# O1: the shared wedge phase

`docs/MULTI_BASE_LATTICE.md`, O1: the wedge phase that stores each half by content
(`hybrid_value share_halves` of `tools/multi_base/multi_base_hexagon_hybrid.py`).

* Heads. A wedge with a product pays, for each half, one reference to a stored head or the head in
  full, never more than the head (`sharedHeads_le`); over the high wedges the heads cost at most
  `4 (w N + 4 w^2 N)` whatever is shared (`shared_heads_le`), by Theorem K and Theorem K read
  backward.
* Interior walkers. A wedge whose out-run in its chain is the one value `u` has as second level
  `u`'s out-tuples in the chains still allowed there (`mem_wf2_single`), at most `u`'s out-degree
  (`card_wf2_single_le`). For one in-chain the sets still allowed at a value shrink as its wedges
  are done, at most `w + 1` of them over all turns (`card_allowedIn_le`).
* Continuations. When a value's wedges of equal local degree are taken in one order of their
  out-chains, the same for every in-chain (the checker's), the done sets at the value are closed
  downward in one order of its out-chains, so the sets still allowed there are nested over all its
  in-chains and turns, at most `w + 1` (`card_allowedSets_le`), and second levels stored once per
  value and allowed set total at most `(w + 1) N` tuples (`sum_stored_le`).
* Third steps. Lemma A on each pair of chains and each relation bounds a step's predecessors from
  `U`, summed over a set `M` of states, by `w |U| + w |M|` (`sum_fpreds_le`).
* Products and references. With merged products a meeting value is one product unless one of its
  chain pairs is done, and then one per pair not done (`mergedProducts`): at least the meeting
  values, at most the products, and exactly the meeting values when no pair of them is done
  (`card_meetVals_le_merged`, `merged_le_card_products`, `merged_eq_of_noSplit`). A half's states
  grouped by meeting value are one node per meeting value (`needF_image_fst`, `needB_image_fst`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

variable {V : Type*} [LinearOrder V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

/-- What a shared phase pays for a wedge's heads: nothing without a product, and otherwise for
each half one reference to a stored head or the head in full. -/
def sharedHeads (D : Finset (V × Fin w × Fin w)) (q : V × Fin w × Fin w) (sF sB : Prop)
    [Decidable sF] [Decidable sB] : ℕ :=
  if (G.products D q).card = 0 then 0 else
    (if sF then 1 else G.headF D q) + (if sB then 1 else G.headB D q)

/-- The high wedges: local degree at least `τ`. -/
def highW [Fintype V] (τ : ℕ) : Finset (V × Fin w × Fin w) :=
  Finset.univ.filter (fun q : V × Fin w × Fin w => τ ≤ G.localDeg q.1 q.2.1 q.2.2)

/-- The wedges done at a wedge's turn: the high wedges before it. -/
def doneAt [Fintype V] (τ : ℕ) (wpos : V × Fin w × Fin w → ℕ) (q : V × Fin w × Fin w) :
    Finset (V × Fin w × Fin w) :=
  (G.highW τ).filter (fun W => wpos W < wpos q)

/-- The out-chains a walk entering `u` by chain `b` may leave it by once the wedges of `D` are
done (`continuations`): those with a tuple out of `u` whose wedge `(u, b, c)` is not done. -/
def contAllowed (D : Finset (V × Fin w × Fin w)) (u : V) (b : Fin w) : Finset (Fin w) :=
  Finset.univ.filter (fun c => (G.outRun u c).Nonempty ∧ (u, b, c) ∉ D)

/-- The sets of chains still allowed at a value, over every in-chain and the turn of every high
wedge. -/
def allowedSets [Fintype V] (τ : ℕ) (wpos : V × Fin w × Fin w → ℕ) (u : V) :
    Finset (Finset (Fin w)) :=
  ((Finset.univ : Finset (Fin w)) ×ˢ G.highW τ).image
    (fun p => G.contAllowed (G.doneAt τ wpos p.2) u p.1)

/-- The pairs of a state of `M` and a predecessor of it from `U` in a forward step. -/
def predPairs (D : Finset (V × Fin w × Fin w)) (U M : Finset (V × Fin w)) :
    Finset ((V × Fin w) × (V × Fin w)) :=
  (U ×ˢ M).filter (fun p => (p.1.1, p.2.1) ∈ G.E ∧ G.chainOf (p.1.1, p.2.1) = p.2.2 ∧
    (p.1.1, p.1.2, p.2.2) ∉ D)

/-- The values of the states of `U` in chain `c` with an out-tuple in relation `r`. -/
def outClass (U : Finset (V × Fin w)) (c : Fin w) (r : ι) : Finset V :=
  (statesOf U c).filter (fun v => ∃ e ∈ G.E, e.1 = v ∧ G.rel e = r)

/-- The values of the states of `M` in chain `c` with an in-tuple in relation `r`. -/
def inClass (M : Finset (V × Fin w)) (c : Fin w) (r : ι) : Finset V :=
  (statesOf M c).filter (fun v => ∃ e ∈ G.E, e.2 = v ∧ G.rel e = r)

/-- A meeting value of a wedge is split when one of its chain pairs is done. -/
def Split (D : Finset (V × Fin w × Fin w)) (q : V × Fin w × Fin w) (z : V) : Prop :=
  ∃ f ∈ G.wf3 D q, ∃ b ∈ G.wb3 D q, f.1 = z ∧ b.1 = z ∧ (z, f.2, b.2) ∈ D

/-- A wedge's products with merged products (`meet`'s merge): one for each meeting value not
split, and one for each chain pair not done at a split one. -/
noncomputable def mergedProducts (D : Finset (V × Fin w × Fin w)) (q : V × Fin w × Fin w) : ℕ := by
  classical
  exact ∑ z ∈ G.meetVals D q,
    if G.Split D q z then ((G.products D q).filter (fun p => p.1 = z)).card else 1

variable {G}

section Heads

/-- A wedge with a product has a state on each half's first level. -/
lemma wf1_wb1_nonempty {D : Finset (V × Fin w × Fin w)} {q : V × Fin w × Fin w}
    (hp : (G.products D q).Nonempty) : (G.wf1 q).Nonempty ∧ (G.wb1 q).Nonempty := by
  obtain ⟨p, hp⟩ := hp
  unfold products at hp
  obtain ⟨⟨f, b⟩, hfb, -⟩ := Finset.mem_image.mp hp
  obtain ⟨hf, hb⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hfb).1
  obtain ⟨s, hs, -⟩ := mem_fstep.mp hf
  obtain ⟨s', hs', -⟩ := mem_fstep.mp hs
  obtain ⟨t, ht, -⟩ := mem_bstep.mp hb
  obtain ⟨t', ht', -⟩ := mem_bstep.mp ht
  exact ⟨⟨s', hs'⟩, ⟨t', ht'⟩⟩

lemma one_le_headF {D : Finset (V × Fin w × Fin w)} {q : V × Fin w × Fin w}
    (h : (G.wf1 q).Nonempty) : 1 ≤ G.headF D q := by
  have := Finset.card_pos.mpr h
  unfold headF
  omega

lemma one_le_headB {D : Finset (V × Fin w × Fin w)} {q : V × Fin w × Fin w}
    (h : (G.wb1 q).Nonempty) : 1 ≤ G.headB D q := by
  have := Finset.card_pos.mpr h
  unfold headB
  omega

/-- Sharing never costs a wedge more than its two heads in full. -/
lemma sharedHeads_le (D : Finset (V × Fin w × Fin w)) (q : V × Fin w × Fin w) (sF sB : Prop)
    [Decidable sF] [Decidable sB] : G.sharedHeads D q sF sB ≤ G.headF D q + G.headB D q := by
  unfold sharedHeads
  by_cases h0 : (G.products D q).card = 0
  · simp only [h0, ↓reduceIte, zero_le]
  · obtain ⟨h1, h2⟩ := wf1_wb1_nonempty (Finset.card_pos.mp (Nat.pos_of_ne_zero h0))
    have hF := one_le_headF (D := D) h1
    have hB := one_le_headB (D := D) h2
    simp only [h0, ↓reduceIte]
    split_ifs <;> omega

variable (G) in
/-- O1's heads, whatever is shared: over the high wedges, each with the high wedges before it
done, a shared phase pays at most `4 (w N + 4 w^2 N)` for its heads. -/
theorem shared_heads_le [Fintype V] (τ : ℕ) (hτ : 2 ≤ τ) (wpos : V × Fin w × Fin w → ℕ)
    (hwinj : Function.Injective wpos)
    (hwL : ∀ W1 W2 : V × Fin w × Fin w, τ ≤ G.localDeg W1.1 W1.2.1 W1.2.2 →
      τ ≤ G.localDeg W2.1 W2.2.1 W2.2.2 → wpos W1 < wpos W2 →
      G.localDeg W2.1 W2.2.1 W2.2.2 ≤ G.localDeg W1.1 W1.2.1 W1.2.2)
    (hloop : ∀ e ∈ G.E, e.1 ≠ e.2) (sF sB : V × Fin w × Fin w → Prop)
    [DecidablePred sF] [DecidablePred sB] :
    ∑ q ∈ G.highW τ, G.sharedHeads (G.doneAt τ wpos q) q (sF q) (sB q) ≤
      4 * (w * G.E.card + 4 * w ^ 2 * G.E.card) := by
  have h1 : ∑ q ∈ G.highW τ, G.headF (G.doneAt τ wpos q) q ≤
      2 * (w * G.E.card + 4 * w ^ 2 * G.E.card) := G.sum_headF_le τ hτ wpos hwinj hwL hloop
  have h2 : ∑ q ∈ G.highW τ, G.headB (G.doneAt τ wpos q) q ≤
      2 * (w * G.E.card + 4 * w ^ 2 * G.E.card) := G.sum_headB_le τ hτ wpos hwinj hwL hloop
  have h3 : ∑ q ∈ G.highW τ, G.sharedHeads (G.doneAt τ wpos q) q (sF q) (sB q) ≤
      ∑ q ∈ G.highW τ, (G.headF (G.doneAt τ wpos q) q + G.headB (G.doneAt τ wpos q) q) :=
    Finset.sum_le_sum (fun q _ => sharedHeads_le _ q _ _)
  rw [Finset.sum_add_distrib] at h3
  omega

end Heads

section Walkers

/-- An interior walker of `u`, a wedge whose out-run in its chain is the one value `u`, has as
second level `u`'s out-tuples in the chains still allowed there. -/
lemma mem_wf2_single {D : Finset (V × Fin w × Fin w)} {q : V × Fin w × Fin w} {u : V}
    (hrun : G.outRun q.1 q.2.2 = {u}) {y : V} {c : Fin w} :
    (y, c) ∈ G.wf2 D q ↔ (u, y) ∈ G.E ∧ G.chainOf (u, y) = c ∧ (u, q.2.2, c) ∉ D := by
  unfold wf2
  rw [mem_fstep]
  constructor
  · rintro ⟨s, hs, h1, h2, h3⟩
    unfold wf1 at hs
    rw [hrun] at hs
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hs
    obtain rfl := Finset.mem_singleton.mp hu'
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨(u, q.2.2), ?_, h1, h2, h3⟩
    unfold wf1
    rw [hrun]
    exact Finset.mem_image.mpr ⟨u, Finset.mem_singleton_self u, rfl⟩

/-- An interior walker's second level costs at most `u`'s out-degree. -/
lemma card_wf2_single_le {D : Finset (V × Fin w × Fin w)} {q : V × Fin w × Fin w} {u : V}
    (hrun : G.outRun q.1 q.2.2 = {u}) : (G.wf2 D q).card ≤ G.outdeg u := by
  have hsub : G.wf2 D q ⊆
      (G.E.filter (fun e => e.1 = u)).image (fun e => (e.2, G.chainOf e)) := by
    rintro ⟨y, c⟩ h
    obtain ⟨h1, h2, -⟩ := (mem_wf2_single hrun).mp h
    exact Finset.mem_image.mpr ⟨(u, y), Finset.mem_filter.mpr ⟨h1, rfl⟩, Prod.ext rfl h2⟩
  calc (G.wf2 D q).card ≤ _ := Finset.card_le_card hsub
    _ ≤ (G.E.filter (fun e => e.1 = u)).card := Finset.card_image_le
    _ = G.outdeg u := rfl

lemma allowed_anti {D D' : Finset (V × Fin w × Fin w)} (h : D ⊆ D') (u : V) (b : Fin w) :
    G.contAllowed D' u b ⊆ G.contAllowed D u b := by
  intro c hc
  obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hc
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, fun h3 => h2 (h h3)⟩

lemma doneAt_mono [Fintype V] (τ : ℕ) (wpos : V × Fin w × Fin w → ℕ)
    {q q' : V × Fin w × Fin w} (h : wpos q ≤ wpos q') :
    G.doneAt τ wpos q ⊆ G.doneAt τ wpos q' := by
  intro W hW
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hW
  exact Finset.mem_filter.mpr ⟨h1, lt_of_lt_of_le h2 h⟩

/-- Nested sets of chains number at most `w + 1`. -/
lemma card_nested_le {F : Finset (Finset (Fin w))}
    (hF : ∀ S ∈ F, ∀ T ∈ F, S ⊆ T ∨ T ⊆ S) : F.card ≤ w + 1 := by
  have hinj : Set.InjOn Finset.card (F : Set (Finset (Fin w))) := by
    intro S hS T hT h
    rcases hF S hS T hT with h1 | h1
    · exact Finset.eq_of_subset_of_card_le h1 (le_of_eq h.symm)
    · exact (Finset.eq_of_subset_of_card_le h1 (le_of_eq h)).symm
  rw [← Finset.card_image_of_injOn hinj]
  calc (F.image Finset.card).card ≤ (Finset.range (w + 1)).card := by
        apply Finset.card_le_card
        intro n hn
        obtain ⟨S, -, rfl⟩ := Finset.mem_image.mp hn
        have := Finset.card_le_univ S
        rw [Fintype.card_fin] at this
        exact Finset.mem_range.mpr (by omega)
    _ = w + 1 := Finset.card_range _

/-- For one in-chain the sets still allowed at a value shrink as its wedges are done: over the
turns of any wedges, at most `w + 1` of them. -/
theorem card_allowedIn_le [Fintype V] (τ : ℕ) (wpos : V × Fin w × Fin w → ℕ) (u : V)
    (b : Fin w) (Q : Finset (V × Fin w × Fin w)) :
    (Q.image (fun q => G.contAllowed (G.doneAt τ wpos q) u b)).card ≤ w + 1 := by
  apply card_nested_le
  intro S hS T hT
  obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hS
  obtain ⟨q', -, rfl⟩ := Finset.mem_image.mp hT
  rcases le_total (wpos q) (wpos q') with h | h
  · exact Or.inr (allowed_anti (doneAt_mono τ wpos h) u b)
  · exact Or.inl (allowed_anti (doneAt_mono τ wpos h) u b)

end Walkers

section Continuations

variable [Fintype V] (τ : ℕ) (wpos : V × Fin w × Fin w → ℕ)
  (hwinj : Function.Injective wpos)
  (hwL : ∀ W1 W2 : V × Fin w × Fin w, τ ≤ G.localDeg W1.1 W1.2.1 W1.2.2 →
    τ ≤ G.localDeg W2.1 W2.2.1 W2.2.2 → wpos W1 < wpos W2 →
    G.localDeg W2.1 W2.2.1 W2.2.2 ≤ G.localDeg W1.1 W1.2.1 W1.2.2)
  (htie : ∀ (u : V) (b c c' : Fin w), τ ≤ G.localDeg u b c →
    G.localDeg u b c = G.localDeg u b c' → c < c' → wpos (u, b, c) < wpos (u, b, c'))

include hwinj hwL htie in
/-- A done set at a value is closed downward in the order of its out-chains by longer out-run
first, then lower index. -/
lemma doneAt_down {u : V} (b : Fin w) (q : V × Fin w × Fin w) {c c' : Fin w}
    (hcc : (G.outRun u c').card < (G.outRun u c).card ∨
      ((G.outRun u c).card = (G.outRun u c').card ∧ c < c'))
    (hc' : (u, b, c') ∈ G.doneAt τ wpos q) : (u, b, c) ∈ G.doneAt τ wpos q := by
  obtain ⟨hhigh', hlt'⟩ := Finset.mem_filter.mp hc'
  have hh' : τ ≤ G.localDeg u b c' := (Finset.mem_filter.mp hhigh').2
  have hle : G.localDeg u b c' ≤ G.localDeg u b c := by
    unfold localDeg
    rcases hcc with h | ⟨h, -⟩ <;> omega
  have hh : τ ≤ G.localDeg u b c := le_trans hh' hle
  have hlt : wpos (u, b, c) < wpos (u, b, c') := by
    rcases hcc with h | ⟨h, hlc⟩
    · have hgt : G.localDeg u b c' < G.localDeg u b c := by
        unfold localDeg
        omega
      rcases lt_trichotomy (wpos (u, b, c)) (wpos (u, b, c')) with h1 | h1 | h1
      · exact h1
      · have hc : c = c' := (Prod.mk.inj (Prod.mk.inj (hwinj h1)).2).2
        subst hc
        omega
      · have h4 : G.localDeg u b c ≤ G.localDeg u b c' := hwL (u, b, c') (u, b, c) hh' hh h1
        omega
    · exact htie u b c c' hh (by unfold localDeg; omega) hlc
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩,
    lt_trans hlt hlt'⟩

include hwinj hwL htie in
/-- When a value's wedges of equal local degree are taken in one order of their out-chains, the
same for every in-chain (the checker's), the sets still allowed at the value are nested over all
its in-chains and turns: at most `w + 1` of them. -/
theorem card_allowedSets_le (u : V) : (G.allowedSets τ wpos u).card ≤ w + 1 := by
  have htri : ∀ c c' : Fin w, c ≠ c' →
      ((G.outRun u c').card < (G.outRun u c).card ∨
        ((G.outRun u c).card = (G.outRun u c').card ∧ c < c')) ∨
      ((G.outRun u c).card < (G.outRun u c').card ∨
        ((G.outRun u c').card = (G.outRun u c).card ∧ c' < c)) := by
    intro c c' hne
    rcases lt_trichotomy (G.outRun u c).card (G.outRun u c').card with h | h | h
    · exact Or.inr (Or.inl h)
    · rcases lt_or_gt_of_ne hne with h' | h'
      · exact Or.inl (Or.inr ⟨h, h'⟩)
      · exact Or.inr (Or.inr ⟨h.symm, h'⟩)
    · exact Or.inl (Or.inl h)
  have hnest : ∀ (b : Fin w) (q : V × Fin w × Fin w) (b' : Fin w) (q' : V × Fin w × Fin w),
      (∀ c, (u, b, c) ∈ G.doneAt τ wpos q → (u, b', c) ∈ G.doneAt τ wpos q') ∨
      (∀ c, (u, b', c) ∈ G.doneAt τ wpos q' → (u, b, c) ∈ G.doneAt τ wpos q) := by
    intro b q b' q'
    by_contra hcon
    rw [not_or, not_forall, not_forall] at hcon
    obtain ⟨⟨c, hc⟩, ⟨c', hc'⟩⟩ := hcon
    rw [not_imp] at hc hc'
    obtain ⟨hc1, hc2⟩ := hc
    obtain ⟨hc1', hc2'⟩ := hc'
    by_cases hcc : c = c'
    · subst hcc
      exact hc2 hc1'
    · rcases htri c c' hcc with h | h
      · exact hc2 (doneAt_down τ wpos hwinj hwL htie b' q' h hc1')
      · exact hc2' (doneAt_down τ wpos hwinj hwL htie b q h hc1)
  apply card_nested_le
  intro S hS T hT
  obtain ⟨⟨b, q⟩, -, rfl⟩ := Finset.mem_image.mp hS
  obtain ⟨⟨b', q'⟩, -, rfl⟩ := Finset.mem_image.mp hT
  rcases hnest b q b' q' with h | h
  · right
    intro c hc
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, fun h3 => h2 (h c h3)⟩
  · left
    intro c hc
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, fun h3 => h2 (h c h3)⟩

include hwinj hwL htie in
/-- Second levels stored once per value and set of chains still allowed there total at most
`(w + 1) N` tuples. -/
theorem sum_stored_le :
    ∑ u, ∑ S ∈ G.allowedSets τ wpos u, ∑ c ∈ S, (G.outRun u c).card ≤
      (w + 1) * G.E.card := by
  have h1 : ∀ u, ∑ S ∈ G.allowedSets τ wpos u, ∑ c ∈ S, (G.outRun u c).card ≤
      (w + 1) * G.outdeg u := by
    intro u
    calc ∑ S ∈ G.allowedSets τ wpos u, ∑ c ∈ S, (G.outRun u c).card
        ≤ ∑ S ∈ G.allowedSets τ wpos u, G.outdeg u := by
          apply Finset.sum_le_sum
          intro S _
          rw [← G.sum_card_outRun u]
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ S)
      _ = (G.allowedSets τ wpos u).card * G.outdeg u := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (w + 1) * G.outdeg u :=
          Nat.mul_le_mul_right _ (card_allowedSets_le τ wpos hwinj hwL htie u)
  calc ∑ u, ∑ S ∈ G.allowedSets τ wpos u, ∑ c ∈ S, (G.outRun u c).card
      ≤ ∑ u, (w + 1) * G.outdeg u := Finset.sum_le_sum (fun u _ => h1 u)
    _ = (w + 1) * G.E.card := by rw [← Finset.mul_sum, G.sum_outdeg]

end Continuations

section ThirdSteps

lemma mem_predPairs {D : Finset (V × Fin w × Fin w)} {U M : Finset (V × Fin w)}
    {p : (V × Fin w) × (V × Fin w)} :
    p ∈ G.predPairs D U M ↔ (p.1 ∈ U ∧ p.2 ∈ M) ∧ (p.1.1, p.2.1) ∈ G.E ∧
      G.chainOf (p.1.1, p.2.1) = p.2.2 ∧ (p.1.1, p.1.2, p.2.2) ∉ D := by
  unfold predPairs
  rw [Finset.mem_filter, Finset.mem_product]

/-- A step's predecessors from `U`, summed over `M`, are its predecessor pairs. -/
lemma sum_fpreds_eq (D : Finset (V × Fin w × Fin w)) (U M : Finset (V × Fin w)) :
    ∑ s ∈ M, G.fpreds D U s = (G.predPairs D U M).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := M)
    (fun p hp => (mem_predPairs.mp hp).1.2)]
  refine Finset.sum_congr rfl (fun s hs => ?_)
  unfold fpreds
  refine Finset.card_bij (fun t _ => (t, s)) (fun t ht => ?_)
    (fun t _ t' _ h => (Prod.mk.inj h).1) (fun p hp => ?_)
  · obtain ⟨htU, h1, h2, h3⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨mem_predPairs.mpr ⟨⟨htU, hs⟩, h1, h2, h3⟩, rfl⟩
  · obtain ⟨hpP, hps⟩ := Finset.mem_filter.mp hp
    obtain ⟨⟨hU, -⟩, h1, h2, h3⟩ := mem_predPairs.mp hpP
    refine ⟨p.1, Finset.mem_filter.mpr ⟨hU, ?_⟩, Prod.ext rfl hps.symm⟩
    rw [← hps]
    exact ⟨h1, h2, h3⟩

/-- A value's out-tuples share a relation, so the out-classes of one chain's values over the
relations are at most its values. -/
lemma sum_card_outClass_le (U : Finset (V × Fin w)) (c : Fin w) :
    ∑ r ∈ G.E.image G.rel, (G.outClass U c r).card ≤ (statesOf U c).card := by
  classical
  unfold outClass
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  calc _ ≤ ∑ v ∈ statesOf U c, 1 := by
        apply Finset.sum_le_sum
        intro v _
        rw [← Finset.card_filter]
        apply Finset.card_le_one.mpr
        intro r hr r' hr'
        obtain ⟨-, e, he, he1, her⟩ := Finset.mem_filter.mp hr
        obtain ⟨-, e', he', he1', her'⟩ := Finset.mem_filter.mp hr'
        rw [← her, ← her']
        exact G.rel_out e he e' he' (he1.trans he1'.symm)
    _ = (statesOf U c).card := by rw [Finset.sum_const, smul_eq_mul, mul_one]

/-- A value's in-tuples share a relation, so the in-classes of one chain's values over the
relations are at most its values. -/
lemma sum_card_inClass_le (M : Finset (V × Fin w)) (c : Fin w) :
    ∑ r ∈ G.E.image G.rel, (G.inClass M c r).card ≤ (statesOf M c).card := by
  classical
  unfold inClass
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  calc _ ≤ ∑ v ∈ statesOf M c, 1 := by
        apply Finset.sum_le_sum
        intro v _
        rw [← Finset.card_filter]
        apply Finset.card_le_one.mpr
        intro r hr r' hr'
        obtain ⟨-, e, he, he2, her⟩ := Finset.mem_filter.mp hr
        obtain ⟨-, e', he', he2', her'⟩ := Finset.mem_filter.mp hr'
        rw [← her, ← her']
        exact G.rel_in e he e' he' (he2.trans he2'.symm)
    _ = (statesOf M c).card := by rw [Finset.sum_const, smul_eq_mul, mul_one]

variable (G) in
/-- Lemma A on each pair of chains and each relation: a step's predecessors from `U`, summed over
a set `M` of states, are at most `w |U| + w |M|`. -/
theorem sum_fpreds_le (D : Finset (V × Fin w × Fin w)) (U M : Finset (V × Fin w)) :
    ∑ s ∈ M, G.fpreds D U s ≤ w * U.card + w * M.card := by
  classical
  let K : Finset ((Fin w × Fin w) × ι) := (Finset.univ : Finset (Fin w × Fin w)) ×ˢ G.E.image G.rel
  let F : (Fin w × Fin w) × ι → Finset ((V × Fin w) × (V × Fin w)) := fun k =>
    (G.predPairs D U M).filter (fun p => p.1.2 = k.1.1 ∧ p.2.2 = k.1.2 ∧
      G.rel (p.1.1, p.2.1) = k.2)
  have hcover : G.predPairs D U M ⊆ K.biUnion F := by
    intro p hp
    have hE := (mem_predPairs.mp hp).2.1
    exact Finset.mem_biUnion.mpr ⟨((p.1.2, p.2.2), G.rel (p.1.1, p.2.1)),
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hE⟩,
      Finset.mem_filter.mpr ⟨hp, rfl, rfl, rfl⟩⟩
  have hcls : ∀ k, (F k).card ≤ (G.outClass U k.1.1 k.2).card + (G.inClass M k.1.2 k.2).card := by
    intro k
    have hinj : Set.InjOn (fun p : (V × Fin w) × (V × Fin w) => (p.1.1, p.2.1)) (F k) := by
      intro p hp p' hp' h
      obtain ⟨-, hc, hc', -⟩ := Finset.mem_filter.mp hp
      obtain ⟨-, hd, hd', -⟩ := Finset.mem_filter.mp hp'
      exact Prod.ext (Prod.ext (Prod.mk.inj h).1 (hc.trans hd.symm))
        (Prod.ext (Prod.mk.inj h).2 (hc'.trans hd'.symm))
    have hle := chain_card_le (G.outClass U k.1.1 k.2) (G.inClass M k.1.2 k.2)
      ((F k).image (fun p => (p.1.1, p.2.1)))
      (by
        intro a ha
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨hpP, hc, hc', hr⟩ := Finset.mem_filter.mp hp
        obtain ⟨⟨hU, hM⟩, hE, -, -⟩ := mem_predPairs.mp hpP
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p.1, Finset.mem_filter.mpr ⟨hU, hc⟩,
            rfl⟩, ⟨_, hE, rfl, hr⟩⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p.2, Finset.mem_filter.mpr ⟨hM, hc'⟩,
            rfl⟩, ⟨_, hE, rfl, hr⟩⟩)
      (by
        intro a ha b hb
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hb
        obtain ⟨hpP, -, hc', hr⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpP', -, hd', hr'⟩ := Finset.mem_filter.mp hp'
        obtain ⟨-, hE, hch, -⟩ := mem_predPairs.mp hpP
        obtain ⟨-, hE', hch', -⟩ := mem_predPairs.mp hpP'
        exact G.isChain k.2 k.1.2 _ (Finset.mem_filter.mpr ⟨hE, hr, hch.trans hc'⟩) _
          (Finset.mem_filter.mpr ⟨hE', hr', hch'.trans hd'⟩))
    rw [Finset.card_image_of_injOn hinj] at hle
    omega
  have h1 : ∑ k ∈ K, (G.outClass U k.1.1 k.2).card ≤ w * U.card := by
    rw [Finset.sum_product, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← Finset.mul_sum, ← sum_card_statesOf U]
    exact Nat.mul_le_mul_left _ (Finset.sum_le_sum (fun c _ => sum_card_outClass_le U c))
  have h2 : ∑ k ∈ K, (G.inClass M k.1.2 k.2).card ≤ w * M.card := by
    rw [Finset.sum_product, Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← sum_card_statesOf M]
    exact Nat.mul_le_mul_left _ (Finset.sum_le_sum (fun c _ => sum_card_inClass_le M c))
  calc ∑ s ∈ M, G.fpreds D U s = (G.predPairs D U M).card := sum_fpreds_eq D U M
    _ ≤ (K.biUnion F).card := Finset.card_le_card hcover
    _ ≤ ∑ k ∈ K, (F k).card := Finset.card_biUnion_le
    _ ≤ ∑ k ∈ K, ((G.outClass U k.1.1 k.2).card + (G.inClass M k.1.2 k.2).card) :=
        Finset.sum_le_sum (fun k _ => hcls k)
    _ ≤ w * U.card + w * M.card := by
        rw [Finset.sum_add_distrib]
        omega

end ThirdSteps

section Products

/-- With merged products a wedge pays at least one product for each meeting value. -/
lemma card_meetVals_le_merged (D : Finset (V × Fin w × Fin w)) (q : V × Fin w × Fin w) :
    (G.meetVals D q).card ≤ G.mergedProducts D q := by
  classical
  unfold mergedProducts
  rw [Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro z hz
  split_ifs
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.one_le_card.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
  · exact le_refl 1

/-- With merged products a wedge pays at most its chain-pair products. -/
lemma merged_le_card_products (D : Finset (V × Fin w × Fin w)) (q : V × Fin w × Fin w) :
    G.mergedProducts D q ≤ (G.products D q).card := by
  classical
  unfold mergedProducts
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := G.meetVals D q)
    (fun p hp => Finset.mem_image_of_mem _ hp)]
  apply Finset.sum_le_sum
  intro z hz
  split_ifs
  · exact le_refl _
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.one_le_card.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩

/-- With merged products and no done pair at its meeting values, a wedge pays exactly one product
for each meeting value. -/
lemma merged_eq_of_noSplit (D : Finset (V × Fin w × Fin w)) (q : V × Fin w × Fin w)
    (h : ∀ z ∈ G.meetVals D q, ¬ G.Split D q z) :
    G.mergedProducts D q = (G.meetVals D q).card := by
  classical
  unfold mergedProducts
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_congr rfl (fun z hz => ite_eq_right (h z hz))

/-- The values of the forward states a product needs are the meeting values: grouped by meeting
value, a half's states are one node per meeting value. -/
lemma needF_image_fst (D : Finset (V × Fin w × Fin w)) (q : V × Fin w × Fin w) :
    (G.needF D q).image Prod.fst = G.meetVals D q := by
  ext z
  rw [Finset.mem_image]
  unfold meetVals
  rw [Finset.mem_image]
  constructor
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨hf3, b, hb, hbf, hD⟩ := Finset.mem_filter.mp hf
    have hb' : (f.1, b.2) ∈ G.wb3 D q := by
      rw [← hbf]
      exact hb
    exact ⟨(f.1, f.2, b.2), mem_products hf3 hb' hD, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    unfold products at hp
    obtain ⟨pp, hpp, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hpp1, heq, hD⟩ := Finset.mem_filter.mp hpp
    obtain ⟨hf, hb⟩ := Finset.mem_product.mp hpp1
    exact ⟨pp.1, Finset.mem_filter.mpr ⟨hf, pp.2, hb, heq.symm, hD⟩, rfl⟩

/-- The values of the backward states a product needs are the meeting values. -/
lemma needB_image_fst (D : Finset (V × Fin w × Fin w)) (q : V × Fin w × Fin w) :
    (G.needB D q).image Prod.fst = G.meetVals D q := by
  ext z
  rw [Finset.mem_image]
  unfold meetVals
  rw [Finset.mem_image]
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨hb3, f, hf, hfb, hD⟩ := Finset.mem_filter.mp hb
    have hf' : (b.1, f.2) ∈ G.wf3 D q := by
      rw [← hfb]
      exact hf
    exact ⟨(b.1, f.2, b.2), mem_products hf' hb3 hD, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    unfold products at hp
    obtain ⟨pp, hpp, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hpp1, heq, hD⟩ := Finset.mem_filter.mp hpp
    obtain ⟨hf, hb⟩ := Finset.mem_product.mp hpp1
    refine ⟨pp.2, Finset.mem_filter.mpr ⟨hb, pp.1, hf, heq, ?_⟩, heq.symm⟩
    rw [← heq]
    exact hD

end Products

end ChainGraph

end BaseMonoidLattice
