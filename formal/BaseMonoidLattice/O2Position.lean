/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.O5Cuts

/-!
# O2: the start-keyed value's rest starts by position

`docs/MULTI_BASE_LATTICE.md`, O2. In one chain of `R5` a value `v`'s rest start, the `x5` whose
tuple `(x5, v)` is thin at `v` and fat at `x5`, is unique and monotone along `X0`: a step function
constant on each rest start's run. Two rest starts' spans in one chain are disjoint, so a position
lies inside at most one span per chain and a run begins inside at most `w - 1` spans of the other
chains. Taken by position, ignoring processing order, a family of convex sets of positions cuts out
a new pattern only where one of them begins or ends: at most `2 |A|` nonempty patterns for `|A|`
sets. Over the meeting values, each reaching the runs of the rest starts it reaches, the patterns
number at most `2 w (w N)`.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

section Patterns

variable {ι P : Type*} [DecidableEq ι] [LinearOrder P] (A : Finset ι) (mem : ι → P → Prop)
  [∀ i u, Decidable (mem i u)] (U : Finset P)

/-- The members of `A` holding the position `u`. -/
def patternAt (u : P) : Finset ι := A.filter (fun i => mem i u)

/-- The members of `A` begun by `u`: holding a position of `U` at or before `u`. -/
def begunAt (u : P) : Finset ι := A.filter (fun i => ∃ u' ∈ U, u' ≤ u ∧ mem i u')

/-- The members of `A` ended by `u`: begun, and not holding `u`. -/
def endedAt (u : P) : Finset ι := (begunAt A mem U u).filter (fun i => ¬ mem i u)

/-- A position's index along `U`: the members begun plus the members ended. -/
def sweepIndex (u : P) : ℕ := (begunAt A mem U u).card + (endedAt A mem U u).card

variable {A mem U}

omit [DecidableEq ι] in
lemma begunAt_mono {u v : P} (h : u ≤ v) : begunAt A mem U u ⊆ begunAt A mem U v := by
  intro i hi
  obtain ⟨hA, u', hu', hle, hm⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hA, u', hu', le_trans hle h, hm⟩

omit [DecidableEq ι] in
lemma endedAt_mono (hconv : ∀ i u1 u2 u, mem i u1 → mem i u2 → u1 ≤ u → u ≤ u2 → mem i u)
    {u v : P} (h : u ≤ v) : endedAt A mem U u ⊆ endedAt A mem U v := by
  intro i hi
  obtain ⟨hb, hnot⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_filter.mpr ⟨begunAt_mono h hb, fun hv => hnot ?_⟩
  obtain ⟨_, u', _, hle, hm⟩ := Finset.mem_filter.mp hb
  exact hconv i u' v u hm hv hle h

omit [DecidableEq ι] in
/-- At a position of `U` the pattern is the members begun and not ended. -/
lemma mem_patternAt_iff {u : P} (hu : u ∈ U) (i : ι) :
    i ∈ patternAt A mem u ↔ i ∈ begunAt A mem U u ∧ i ∉ endedAt A mem U u := by
  constructor
  · intro h
    obtain ⟨hA, hm⟩ := Finset.mem_filter.mp h
    exact ⟨Finset.mem_filter.mpr ⟨hA, u, hu, le_refl u, hm⟩,
      fun he => (Finset.mem_filter.mp he).2 hm⟩
  · rintro ⟨hb, hne⟩
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).1, ?_⟩
    by_contra hm
    exact hne (Finset.mem_filter.mpr ⟨hb, hm⟩)

omit [DecidableEq ι] in
/-- The index grows along the positions. -/
lemma sweepIndex_mono (hconv : ∀ i u1 u2 u, mem i u1 → mem i u2 → u1 ≤ u → u ≤ u2 → mem i u)
    {u v : P} (h : u ≤ v) : sweepIndex A mem U u ≤ sweepIndex A mem U v := by
  unfold sweepIndex
  exact Nat.add_le_add (Finset.card_le_card (begunAt_mono h))
    (Finset.card_le_card (endedAt_mono hconv h))

omit [DecidableEq ι] in
/-- The index is at most `2 |A|`. -/
lemma sweepIndex_le (u : P) : sweepIndex A mem U u ≤ 2 * A.card := by
  unfold sweepIndex
  have h1 : (begunAt A mem U u).card ≤ A.card := Finset.card_filter_le _ _
  have h2 : (endedAt A mem U u).card ≤ (begunAt A mem U u).card := Finset.card_filter_le _ _
  omega

omit [DecidableEq ι] in
/-- Two positions of `U` with the same index hold the same pattern. -/
lemma patternAt_eq_of_sweepIndex_eq
    (hconv : ∀ i u1 u2 u, mem i u1 → mem i u2 → u1 ≤ u → u ≤ u2 → mem i u) {u v : P}
    (hu : u ∈ U) (hv : v ∈ U) (h : sweepIndex A mem U u = sweepIndex A mem U v) :
    patternAt A mem u = patternAt A mem v := by
  wlog huv : u ≤ v generalizing u v
  · exact (this hv hu h.symm ((le_total u v).resolve_left huv)).symm
  unfold sweepIndex at h
  have h1 := begunAt_mono (A := A) (mem := mem) (U := U) huv
  have h2 := endedAt_mono (A := A) (U := U) hconv huv
  have hc1 := Finset.card_le_card h1
  have hc2 := Finset.card_le_card h2
  have e1 := Finset.eq_of_subset_of_card_le h1 (by omega)
  have e2 := Finset.eq_of_subset_of_card_le h2 (by omega)
  ext i
  rw [mem_patternAt_iff (A := A) (mem := mem) hu, mem_patternAt_iff (A := A) (mem := mem) hv,
    e1, e2]

variable (A mem U)

/-- Patterns by position: when every member's positions are convex, the nonempty patterns over
`U` number at most `2 |A|`, since the pattern changes only where a member begins or ends. -/
theorem card_patterns_le
    (hconv : ∀ i u1 u2 u, mem i u1 → mem i u2 → u1 ≤ u → u ≤ u2 → mem i u) :
    ((U.image (patternAt A mem)).filter (fun p => p.Nonempty)).card ≤ 2 * A.card := by
  classical
  have hdet : ∀ u ∈ U, ∀ v ∈ U, sweepIndex A mem U u = sweepIndex A mem U v →
      patternAt A mem u = patternAt A mem v :=
    fun u hu v hv h => patternAt_eq_of_sweepIndex_eq hconv hu hv h
  have hfilt : (U.image (patternAt A mem)).filter (fun p => p.Nonempty) =
      ((U.filter (fun u => (patternAt A mem u).Nonempty)).image
        (fun u => (sweepIndex A mem U u, patternAt A mem u))).image Prod.snd := by
    rw [Finset.filter_image, Finset.image_image]
    rfl
  have hinj : Set.InjOn Prod.fst
      ((((U.filter (fun u => (patternAt A mem u).Nonempty)).image
        (fun u => (sweepIndex A mem U u, patternAt A mem u))) : Finset (ℕ × Finset ι)) :
          Set (ℕ × Finset ι)) := by
    intro a ha b hb hab
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    exact Prod.ext hab (hdet u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 hab)
  have hsub : ((U.filter (fun u => (patternAt A mem u).Nonempty)).image
      (fun u => (sweepIndex A mem U u, patternAt A mem u))).image Prod.fst ⊆
      Finset.Icc 1 (2 * A.card) := by
    intro n hn
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨huU, i, hi⟩ := Finset.mem_filter.mp hu
    have hb : i ∈ begunAt A mem U u := ((mem_patternAt_iff (A := A) (mem := mem) huU i).mp hi).1
    have h1 := Finset.card_pos.mpr ⟨i, hb⟩
    have h2 : (begunAt A mem U u).card ≤ A.card := Finset.card_filter_le _ _
    have h3 : (endedAt A mem U u).card ≤ (begunAt A mem U u).card := Finset.card_filter_le _ _
    rw [Finset.mem_Icc]
    change 1 ≤ sweepIndex A mem U u ∧ sweepIndex A mem U u ≤ 2 * A.card
    unfold sweepIndex
    constructor <;> omega
  calc ((U.image (patternAt A mem)).filter (fun p => p.Nonempty)).card
      = (((U.filter (fun u => (patternAt A mem u).Nonempty)).image
          (fun u => (sweepIndex A mem U u, patternAt A mem u))).image Prod.snd).card := by
        rw [hfilt]
    _ ≤ ((U.filter (fun u => (patternAt A mem u).Nonempty)).image
          (fun u => (sweepIndex A mem U u, patternAt A mem u))).card := Finset.card_image_le
    _ = (((U.filter (fun u => (patternAt A mem u).Nonempty)).image
          (fun u => (sweepIndex A mem U u, patternAt A mem u))).image Prod.fst).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc 1 (2 * A.card)).card := Finset.card_le_card hsub
    _ = 2 * A.card := by simp

/-- Patterns by position with the empty pattern: at most `2 |A| + 1`. -/
theorem card_patterns_all_le
    (hconv : ∀ i u1 u2 u, mem i u1 → mem i u2 → u1 ≤ u → u ≤ u2 → mem i u) :
    (U.image (patternAt A mem)).card ≤ 2 * A.card + 1 := by
  classical
  have h1 := card_patterns_le A mem U hconv
  have h2 : ((U.image (patternAt A mem)).filter (fun p => ¬ p.Nonempty)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    rw [Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hp).2,
      Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp hq).2]
  have h3 := Finset.card_filter_add_card_filter_not (s := U.image (patternAt A mem))
    (fun p => p.Nonempty)
  omega

end Patterns

section RestStarts

variable {β γ : Type*} [LinearOrder β] [LinearOrder γ]

/-- The run of the rest start `x5` in the chain `C`: the values `v` with `(x5, v)` in `C`, thin at
`v` (no other tuple of `C` enters `v`) and fat at `x5` (`x5` has another tuple in `C`). -/
def restRun (C : Finset (β × γ)) (x5 : β) : Finset γ :=
  (C.filter (fun p => p.1 = x5 ∧ (∀ q ∈ C, q.2 = p.2 → q.1 = x5) ∧
    ∃ q ∈ C, q.1 = x5 ∧ q.2 ≠ p.2)).image Prod.snd

lemma mem_restRun {C : Finset (β × γ)} {x5 : β} {v : γ} :
    v ∈ restRun C x5 ↔ (x5, v) ∈ C ∧ (∀ q ∈ C, q.2 = v → q.1 = x5) ∧
      ∃ q ∈ C, q.1 = x5 ∧ q.2 ≠ v := by
  unfold restRun
  rw [Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨hpC, hp1, hp2, hp3⟩ := Finset.mem_filter.mp hp
    have hpe : (x5, p.2) = p := Prod.ext hp1.symm rfl
    rw [hpe]
    exact ⟨hpC, hp2, hp3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(x5, v), Finset.mem_filter.mpr ⟨h1, rfl, h2, h3⟩, rfl⟩

/-- A value has at most one rest start in a chain. -/
lemma restRun_unique {C : Finset (β × γ)} {x5 x5' : β} {v : γ} (h : v ∈ restRun C x5)
    (h' : v ∈ restRun C x5') : x5' = x5 :=
  (mem_restRun.mp h).2.1 (x5', v) (mem_restRun.mp h').1 rfl

/-- Along `X0` the rest start in a chain is monotone: a step function, constant on each run. -/
lemma restRun_mono {C : Finset (β × γ)} (hC : IsChain' C) {x5 x5' : β} {v v' : γ}
    (h : v ∈ restRun C x5) (h' : v' ∈ restRun C x5') (hv : v ≤ v') : x5 ≤ x5' := by
  rcases hv.lt_or_eq with hlt | heq
  · exact in_run_le hC (mem_restRun.mp h).1 (mem_restRun.mp h').1 hlt
  · subst heq
    exact le_of_eq (restRun_unique h' h)

/-- `u` lies inside the span of `x5`'s run in `C`: between two values of the run. -/
def InSpan (C : Finset (β × γ)) (x5 : β) (u : γ) : Prop :=
  ∃ v1 ∈ restRun C x5, ∃ v2 ∈ restRun C x5, v1 ≤ u ∧ u ≤ v2

instance instDecidableInSpan (C : Finset (β × γ)) (x5 : β) (u : γ) :
    Decidable (InSpan C x5 u) := by
  unfold InSpan
  infer_instance

/-- A span is convex. -/
lemma inSpan_conv {C : Finset (β × γ)} {x5 : β} {u1 u2 u : γ} (h1 : InSpan C x5 u1)
    (h2 : InSpan C x5 u2) (hlo : u1 ≤ u) (hhi : u ≤ u2) : InSpan C x5 u := by
  obtain ⟨v1, hv1, _, _, hle1, _⟩ := h1
  obtain ⟨_, _, v2, hv2, _, hle2⟩ := h2
  exact ⟨v1, hv1, v2, hv2, le_trans hle1 hlo, le_trans hhi hle2⟩

/-- Two rest starts' spans in one chain are disjoint. -/
lemma inSpan_unique {C : Finset (β × γ)} (hC : IsChain' C) {x5 x5' : β} {u : γ}
    (h : InSpan C x5 u) (h' : InSpan C x5' u) : x5' = x5 := by
  obtain ⟨v1, hv1, v2, hv2, h1, h2⟩ := h
  obtain ⟨v1', hv1', v2', hv2', h1', h2'⟩ := h'
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : v2' ≤ v1 := run_le hC (mem_restRun.mp hv2').1 (mem_restRun.mp hv1).1 hlt
    have heq : v2' = v1 := le_antisymm hle (le_trans h1 h2')
    rw [heq] at hv2'
    exact hne (restRun_unique hv1 hv2')
  · have hle : v2 ≤ v1' := run_le hC (mem_restRun.mp hv2).1 (mem_restRun.mp hv1').1 hgt
    have heq : v2 = v1' := le_antisymm hle (le_trans h1' h2)
    rw [heq] at hv2
    exact hne (restRun_unique hv2 hv1')

/-- A position lies inside the spans of at most `w` rest starts over `w` chains, one per
chain. -/
theorem card_spans_at_le {w : ℕ} (C : Fin w → Finset (β × γ)) (hC : ∀ b, IsChain' (C b))
    (X : Finset β) (u : γ) :
    ((Finset.univ ×ˢ X).filter (fun p : Fin w × β => InSpan (C p.1) p.2 u)).card ≤ w := by
  calc ((Finset.univ ×ˢ X).filter (fun p : Fin w × β => InSpan (C p.1) p.2 u)).card
      ≤ (Finset.univ : Finset (Fin w)).card := by
        apply Finset.card_le_card_of_injOn Prod.fst
        · intro p _
          exact Finset.mem_coe.mpr (Finset.mem_univ _)
        · intro p hp p' hp' h
          have hp1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
          have hp2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp')).2
          rw [← h] at hp2
          exact Prod.ext h (inSpan_unique (hC p.1) hp1 hp2).symm
    _ = w := by simp

/-- A run of chain `b0` begins inside at most `w - 1` spans of the other chains; so does any
position. -/
theorem card_other_spans_at_le {w : ℕ} (C : Fin w → Finset (β × γ)) (hC : ∀ b, IsChain' (C b))
    (X : Finset β) (b0 : Fin w) (u : γ) :
    (((Finset.univ.filter (· ≠ b0)) ×ˢ X).filter
      (fun p : Fin w × β => InSpan (C p.1) p.2 u)).card ≤ w - 1 := by
  calc (((Finset.univ.filter (· ≠ b0)) ×ˢ X).filter
        (fun p : Fin w × β => InSpan (C p.1) p.2 u)).card
      ≤ (Finset.univ.filter (· ≠ b0)).card := by
        apply Finset.card_le_card_of_injOn Prod.fst
        · intro p hp
          exact Finset.mem_coe.mpr
            (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).1).1
        · intro p hp p' hp' h
          have hp1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
          have hp2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp')).2
          rw [← h] at hp2
          exact Prod.ext h (inSpan_unique (hC p.1) hp1 hp2).symm
    _ = w - 1 := by
        rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          Fintype.card_fin]

end RestStarts

namespace ChainGraph

variable {V : Type*} [LinearOrder V] [Fintype V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

/-- O2's patterns by position: each meeting value `z` reaches the runs of its rest starts over
the chains `C` of `R5`, and along `X0`, ignoring processing order, those runs cut out at most twice
as many nonempty patterns as there are runs; over all meeting values, at most `2 w (w N)`. -/
theorem sum_patterns_le (C : Fin w → Finset (V × V)) :
    ∑ z, ((Finset.univ.image (patternAt ((Finset.univ ×ˢ Finset.univ).filter
      (fun p : Fin w × V => z ∈ G.Zrest p.2)) (fun p u => InSpan (C p.1) p.2 u))).filter
        (fun s => s.Nonempty)).card ≤ 2 * (w * (w * G.E.card)) := by
  classical
  have hZ : ∀ x5, ∑ z : V, (if z ∈ G.Zrest x5 then 1 else 0) = (G.Zrest x5).card := by
    intro x5
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.card_eq_sum_ones]
  have hcount : ∑ z, ((Finset.univ ×ˢ Finset.univ).filter
      (fun p : Fin w × V => z ∈ G.Zrest p.2)).card = w * ∑ x5, (G.Zrest x5).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm, Finset.sum_product]
    simp only [hZ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hpat : ∀ z : V, ((Finset.univ.image (patternAt ((Finset.univ ×ˢ Finset.univ).filter
      (fun p : Fin w × V => z ∈ G.Zrest p.2)) (fun p u => InSpan (C p.1) p.2 u))).filter
        (fun s => s.Nonempty)).card ≤ 2 * ((Finset.univ ×ˢ Finset.univ).filter
          (fun p : Fin w × V => z ∈ G.Zrest p.2)).card := fun z =>
    card_patterns_le ((Finset.univ ×ˢ Finset.univ).filter
      (fun p : Fin w × V => z ∈ G.Zrest p.2)) (fun p u => InSpan (C p.1) p.2 u) Finset.univ
      (fun _ _ _ _ h1 h2 hlo hhi => inSpan_conv h1 h2 hlo hhi)
  have hsum := Finset.sum_le_sum (fun z (_ : z ∈ Finset.univ) => hpat z)
  rw [← Finset.mul_sum, hcount] at hsum
  have hZN := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left w G.sum_card_Zrest_le)
  exact le_trans hsum hZN

end ChainGraph

end BaseMonoidLattice
