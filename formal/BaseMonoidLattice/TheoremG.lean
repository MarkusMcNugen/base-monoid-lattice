/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.Reverse

/-!
# Theorem G (thin starts) and Theorem I

`docs/MULTI_BASE_LATTICE.md`, appendix. `S(v)` holds `v`'s live backward
tuples thin at `v`, at most one per chain. For a set `Z v` of values (the
meeting values of `v`'s fat-forward product), `r(v, x4)` counts the live
tuples from `Z v` into `x4`. Theorem G: over the values `x4` behind
`S(v)`, the `r(v, x4)` sum to at most `w` times the sum of `|B2(v)|` plus
`2 w D N`, with `D` bounding the in-degree of every thin backward start;
so at most `5 w^2 N + 2 w D N`. Light `x4`, with `r ≤ w`, lie in `B2(v)`;
a heavy `x4` has more than `w` live in-tuples, so it is unprocessed
(Lemma C) and `r(v, x4) ≤ d(x4) ≤ d(v)`, and the heavy `x4` number at
most `w D`. The mirror holds for thin forward starts.

Theorem I: the live tuples from `v`'s meeting values into `B2(v)` lie in
one relation, so Lemma A bounds them by `w (|M(v)| + |B2(v)|)`; summed,
at most `4 w^3 N + 5 w^2 N`.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

variable {V : Type*} [LinearOrder V] [Fintype V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

/-- `S(v)`: `v`'s live backward tuples thin at `v`. -/
noncomputable def thinIn (pos : V → ℕ) (v : V) : Finset (V × V) := by
  classical
  exact (G.live pos v).filter (fun e => e.2 = v ∧ ¬ G.FatIn e)

omit [Fintype V] in
lemma mem_thinIn {pos : V → ℕ} {v : V} {e : V × V} :
    e ∈ G.thinIn pos v ↔ e ∈ G.live pos v ∧ e.2 = v ∧ ¬ G.FatIn e := by
  classical
  unfold thinIn
  rw [Finset.mem_filter]

omit [Fintype V] in
/-- At most one thin backward start per chain. -/
lemma card_thinIn_le (pos : V → ℕ) (v : V) : (G.thinIn pos v).card ≤ w := by
  calc (G.thinIn pos v).card ≤ (Finset.univ : Finset (Fin w)).card := by
        apply Finset.card_le_card_of_injOn G.chainOf (fun _ _ => Finset.mem_univ _)
        intro a ha b hb hab
        obtain ⟨_, ha2, haF⟩ := G.mem_thinIn.mp (Finset.mem_coe.mp ha)
        obtain ⟨hbL, hb2, _⟩ := G.mem_thinIn.mp (Finset.mem_coe.mp hb)
        by_contra hne
        apply haF
        refine ⟨b, G.live_subset pos v hbL, hb2.trans ha2.symm, ?_, hab.symm⟩
        intro h1
        exact hne (Prod.ext h1.symm (ha2.trans hb2.symm))
    _ = w := by simp

/-- The values behind `S(v)`: live in-neighbours of `v`'s thin backward
starts. -/
noncomputable def behindThin (pos : V → ℕ) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun x4 => ∃ e ∈ G.thinIn pos v, (x4, e.1) ∈ G.live pos v)

lemma mem_behindThin {pos : V → ℕ} {v x4 : V} :
    x4 ∈ G.behindThin pos v ↔ ∃ e ∈ G.thinIn pos v, (x4, e.1) ∈ G.live pos v := by
  classical
  unfold behindThin
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- `r(v, x4)`: the live tuples from the values of `Z` into `x4`. -/
noncomputable def rcount (pos : V → ℕ) (v : V) (Z : Finset V) (x4 : V) : ℕ :=
  (Z.filter (fun z => (z, x4) ∈ G.live pos v)).card

omit [Fintype V] in
lemma rcount_le (pos : V → ℕ) (v : V) (Z : Finset V) (x4 : V) :
    G.rcount pos v Z x4 ≤ ((G.live pos v).filter (fun e => e.2 = x4)).card := by
  apply Finset.card_le_card_of_injOn (fun z => (z, x4))
  · intro z hz
    exact Finset.mem_coe.mpr
      (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2, rfl⟩)
  · intro a _ b _ hab
    exact (Prod.mk.inj hab).1

/-- Theorem G (thin starts). -/
theorem theoremG (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u)
    (D : ℕ) (hD : ∀ v, ∀ e ∈ G.thinIn pos v, G.indeg e.1 ≤ D) (Z : V → Finset V) :
    ∑ v, ∑ x4 ∈ G.behindThin pos v, G.rcount pos v (Z v) x4
      ≤ w * ∑ v, (G.B2 pos v).card + 2 * w * D * G.E.card := by
  classical
  have hv : ∀ v, ∑ x4 ∈ G.behindThin pos v, G.rcount pos v (Z v) x4
      ≤ w * (G.B2 pos v).card + w * D * G.deg v := by
    intro v
    have hterm : ∀ x4 ∈ G.behindThin pos v, G.rcount pos v (Z v) x4
        ≤ if G.rcount pos v (Z v) x4 ≤ w then w else G.deg v := by
      intro x4 _
      split_ifs with hlight
      · exact hlight
      · have hlive := G.rcount_le pos v (Z v) x4
        have hnot : ¬ pos x4 < pos v := by
          intro hlt
          have := G.lemmaC_in (G.live pos v) (G.live_subset pos v) x4
            (fun t ht => G.not_fat_of_live ht hlt)
          omega
        have hdx : G.deg x4 ≤ G.deg v := by
          rcases lt_or_eq_of_le (not_lt.mp hnot) with h | h
          · exact hdeg v x4 h
          · rw [hpos h]
        have hin : ((G.live pos v).filter (fun e => e.2 = x4)).card ≤ G.indeg x4 :=
          Finset.card_le_card (Finset.filter_subset_filter _ (G.live_subset pos v))
        have hid : G.indeg x4 ≤ G.deg x4 := Nat.le_add_left _ _
        omega
    have hheavy : ((G.behindThin pos v).filter
        (fun x4 => ¬ G.rcount pos v (Z v) x4 ≤ w)).card ≤ w * D := by
      calc ((G.behindThin pos v).filter (fun x4 => ¬ G.rcount pos v (Z v) x4 ≤ w)).card
          ≤ (G.behindThin pos v).card := Finset.card_filter_le _ _
        _ ≤ ((G.thinIn pos v).biUnion
              (fun e => (G.E.filter (fun t => t.2 = e.1)).image Prod.fst)).card := by
            apply Finset.card_le_card
            intro x4 hx4
            obtain ⟨e, he, hx4e⟩ := G.mem_behindThin.mp hx4
            exact Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_image.mpr
              ⟨(x4, e.1), Finset.mem_filter.mpr ⟨G.live_subset pos v hx4e, rfl⟩, rfl⟩⟩
        _ ≤ ∑ e ∈ G.thinIn pos v, ((G.E.filter (fun t => t.2 = e.1)).image Prod.fst).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ e ∈ G.thinIn pos v, G.indeg e.1 :=
            Finset.sum_le_sum (fun e _ => Finset.card_image_le)
        _ ≤ ∑ _e ∈ G.thinIn pos v, D := Finset.sum_le_sum (fun e he => hD v e he)
        _ = (G.thinIn pos v).card * D := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ w * D := Nat.mul_le_mul_right _ (G.card_thinIn_le pos v)
    have hlight : ((G.behindThin pos v).filter
        (fun x4 => G.rcount pos v (Z v) x4 ≤ w)).card ≤ (G.B2 pos v).card := by
      apply Finset.card_le_card
      intro x4 hx4
      obtain ⟨e, he, hx4e⟩ := G.mem_behindThin.mp (Finset.mem_filter.mp hx4).1
      obtain ⟨heL, he2, _⟩ := G.mem_thinIn.mp he
      apply G.mem_B2.mpr
      refine ⟨e.1, hx4e, ?_⟩
      have hee : (e.1, v) = e := Prod.ext rfl he2.symm
      rw [hee]
      exact heL
    calc ∑ x4 ∈ G.behindThin pos v, G.rcount pos v (Z v) x4
        ≤ ∑ x4 ∈ G.behindThin pos v, (if G.rcount pos v (Z v) x4 ≤ w then w else G.deg v) :=
          Finset.sum_le_sum hterm
      _ = ∑ _x4 ∈ (G.behindThin pos v).filter (fun x4 => G.rcount pos v (Z v) x4 ≤ w), w
          + ∑ _x4 ∈ (G.behindThin pos v).filter
              (fun x4 => ¬ G.rcount pos v (Z v) x4 ≤ w), G.deg v :=
          Finset.sum_ite _ _
      _ = ((G.behindThin pos v).filter (fun x4 => G.rcount pos v (Z v) x4 ≤ w)).card * w
          + ((G.behindThin pos v).filter
              (fun x4 => ¬ G.rcount pos v (Z v) x4 ≤ w)).card * G.deg v := by
          rw [Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
      _ ≤ (G.B2 pos v).card * w + w * D * G.deg v :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hlight) (Nat.mul_le_mul_right _ hheavy)
      _ = w * (G.B2 pos v).card + w * D * G.deg v := by ring
  calc ∑ v, ∑ x4 ∈ G.behindThin pos v, G.rcount pos v (Z v) x4
      ≤ ∑ v, (w * (G.B2 pos v).card + w * D * G.deg v) := Finset.sum_le_sum (fun v _ => hv v)
    _ = w * ∑ v, (G.B2 pos v).card + w * D * ∑ v, G.deg v := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ = w * ∑ v, (G.B2 pos v).card + 2 * w * D * G.E.card := by
        rw [G.sum_deg]
        ring

/-- Theorem G with Lemma D: at most `5 w^2 N + 2 w D N`. -/
theorem theoremG_bound [Finite ι] (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u) (hloop : ∀ e ∈ G.E, e.1 ≠ e.2)
    (D : ℕ) (hD : ∀ v, ∀ e ∈ G.thinIn pos v, G.indeg e.1 ≤ D) (Z : V → Finset V) :
    ∑ v, ∑ x4 ∈ G.behindThin pos v, G.rcount pos v (Z v) x4
      ≤ 5 * w ^ 2 * G.E.card + 2 * w * D * G.E.card := by
  calc ∑ v, ∑ x4 ∈ G.behindThin pos v, G.rcount pos v (Z v) x4
      ≤ w * ∑ v, (G.B2 pos v).card + 2 * w * D * G.E.card := G.theoremG pos hpos hdeg D hD Z
    _ ≤ w * (5 * w * G.E.card) + 2 * w * D * G.E.card :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (G.lemmaD pos hpos hdeg hloop)) _
    _ = 5 * w ^ 2 * G.E.card + 2 * w * D * G.E.card := by ring

/-- `v`'s live forward tuples thin at `v`. -/
noncomputable def thinOut (pos : V → ℕ) (v : V) : Finset (V × V) := by
  classical
  exact (G.live pos v).filter (fun e => e.1 = v ∧ ¬ G.FatOut e)

omit [Fintype V] in
lemma mem_thinOut {pos : V → ℕ} {v : V} {e : V × V} :
    e ∈ G.thinOut pos v ↔ e ∈ G.live pos v ∧ e.1 = v ∧ ¬ G.FatOut e := by
  classical
  unfold thinOut
  rw [Finset.mem_filter]

/-- The values ahead of `v`'s thin forward starts. -/
noncomputable def aheadThin (pos : V → ℕ) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun y2 => ∃ e ∈ G.thinOut pos v, (e.2, y2) ∈ G.live pos v)

lemma mem_aheadThin {pos : V → ℕ} {v y2 : V} :
    y2 ∈ G.aheadThin pos v ↔ ∃ e ∈ G.thinOut pos v, (e.2, y2) ∈ G.live pos v := by
  classical
  unfold aheadThin
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- The live tuples from `y2` into the values of `Z`. -/
noncomputable def rcountOut (pos : V → ℕ) (v : V) (Z : Finset V) (y2 : V) : ℕ :=
  (Z.filter (fun z => (y2, z) ∈ G.live pos v)).card

omit [Fintype V] in
lemma reverse_thinIn_iff {pos : V → ℕ} {v : V} {e : V × V} :
    e ∈ G.reverse.thinIn pos v ↔ e.swap ∈ G.thinOut pos v := by
  rw [G.reverse.mem_thinIn, G.mem_thinOut, G.mem_reverse_live, G.reverse_fatIn]
  rfl

lemma reverse_behindThin (pos : V → ℕ) (v : V) :
    G.reverse.behindThin pos v = G.aheadThin pos v := by
  ext y2
  rw [G.reverse.mem_behindThin, G.mem_aheadThin]
  constructor
  · rintro ⟨e, he, h⟩
    exact ⟨e.swap, G.reverse_thinIn_iff.mp he, G.mem_reverse_live.mp h⟩
  · rintro ⟨e, he, h⟩
    refine ⟨e.swap, G.reverse_thinIn_iff.mpr (by rwa [Prod.swap_swap]), ?_⟩
    exact G.mem_reverse_live.mpr h

omit [Fintype V] in
lemma reverse_rcount (pos : V → ℕ) (v : V) (Z : Finset V) (y2 : V) :
    G.reverse.rcount pos v Z y2 = G.rcountOut pos v Z y2 := by
  unfold rcount rcountOut
  congr 1
  apply Finset.filter_congr
  intro z _
  exact G.mem_reverse_live

lemma reverse_B2 (pos : V → ℕ) (v : V) : G.reverse.B2 pos v = G.F2 pos v := by
  ext x
  rw [G.reverse.mem_B2, G.mem_F2]
  constructor
  · rintro ⟨x5, h1, h2⟩
    exact ⟨x5, G.mem_reverse_live.mp h2, G.mem_reverse_live.mp h1⟩
  · rintro ⟨y1, h1, h2⟩
    exact ⟨y1, G.mem_reverse_live.mpr h2, G.mem_reverse_live.mpr h1⟩

/-- Theorem G's mirror for thin forward starts. -/
theorem theoremG_forward (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u)
    (D : ℕ) (hD : ∀ v, ∀ e ∈ G.thinOut pos v, G.outdeg e.2 ≤ D) (Z : V → Finset V) :
    ∑ v, ∑ y2 ∈ G.aheadThin pos v, G.rcountOut pos v (Z v) y2
      ≤ w * ∑ v, (G.F2 pos v).card + 2 * w * D * G.E.card := by
  have hdeg' : ∀ u v, pos u < pos v → G.reverse.deg v ≤ G.reverse.deg u := by
    intro u v h
    rw [G.reverse_deg, G.reverse_deg]
    exact hdeg u v h
  have hD' : ∀ v, ∀ e ∈ G.reverse.thinIn pos v, G.reverse.indeg e.1 ≤ D := by
    intro v e he
    rw [G.reverse_indeg]
    exact hD v e.swap (G.reverse_thinIn_iff.mp he)
  have h := G.reverse.theoremG pos hpos hdeg' D hD' Z
  simp only [G.reverse_behindThin, G.reverse_rcount, G.reverse_B2, G.reverse_E_card] at h
  exact h

/-- The mirror with Lemma D: at most `5 w^2 N + 2 w D N`. -/
theorem theoremG_forward_bound [Finite ι] (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u) (hloop : ∀ e ∈ G.E, e.1 ≠ e.2)
    (D : ℕ) (hD : ∀ v, ∀ e ∈ G.thinOut pos v, G.outdeg e.2 ≤ D) (Z : V → Finset V) :
    ∑ v, ∑ y2 ∈ G.aheadThin pos v, G.rcountOut pos v (Z v) y2
      ≤ 5 * w ^ 2 * G.E.card + 2 * w * D * G.E.card := by
  calc ∑ v, ∑ y2 ∈ G.aheadThin pos v, G.rcountOut pos v (Z v) y2
      ≤ w * ∑ v, (G.F2 pos v).card + 2 * w * D * G.E.card :=
        G.theoremG_forward pos hpos hdeg D hD Z
    _ ≤ w * (5 * w * G.E.card) + 2 * w * D * G.E.card :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (G.lemmaD_forward pos hpos hdeg hloop)) _
    _ = 5 * w ^ 2 * G.E.card + 2 * w * D * G.E.card := by ring

end ChainGraph

namespace ChainGraph

variable {V : Type*} [LinearOrder V] [Fintype V] {w : ℕ}
variable (G : ChainGraph V (ZMod 6) w)

/-- `M(v)`: the meeting values of `v`'s fat-forward product. -/
noncomputable def meet (pos : V → ℕ) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun z => ∃ y2 ∈ G.FF2 pos v, (y2, z) ∈ G.live pos v)

lemma mem_meet {pos : V → ℕ} {v z : V} :
    z ∈ G.meet pos v ↔ ∃ y2 ∈ G.FF2 pos v, (y2, z) ∈ G.live pos v := by
  classical
  unfold meet
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- A meeting value lies three domains after `v`. -/
lemma dom_meet {dom : V → ZMod 6} (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    {pos : V → ℕ} {v z : V} (hz : z ∈ G.meet pos v) : dom z = dom v + 1 + 1 + 1 := by
  obtain ⟨y2, hy2, hzl⟩ := G.mem_meet.mp hz
  obtain ⟨y1, h1, _, h2⟩ := G.mem_FF2.mp hy2
  rw [dom_succ hdom (G.live_subset pos v hzl), dom_succ hdom (G.live_subset pos v h2),
    dom_succ hdom (G.live_subset pos v h1)]

/-- Lemma E counts the meeting values: `∑ |M(v)| ≤ 4 w^2 N`. -/
lemma sum_card_meet_le (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u)
    (dom : V → ZMod 6) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (hrel : ∀ e ∈ G.E, ∀ e' ∈ G.E, dom e.1 = dom e'.1 → G.rel e = G.rel e') :
    ∑ v, (G.meet pos v).card ≤ 4 * w ^ 2 * G.E.card := by
  classical
  calc ∑ v, (G.meet pos v).card
      ≤ ∑ v, ∑ y2 ∈ G.FF2 pos v, ((G.live pos v).filter (fun e => e.1 = y2)).card := by
        apply Finset.sum_le_sum
        intro v _
        calc (G.meet pos v).card
            ≤ ((G.FF2 pos v).biUnion
                (fun y2 => ((G.live pos v).filter (fun e => e.1 = y2)).image Prod.snd)).card := by
              apply Finset.card_le_card
              intro z hz
              obtain ⟨y2, hy2, hzl⟩ := G.mem_meet.mp hz
              exact Finset.mem_biUnion.mpr ⟨y2, hy2, Finset.mem_image.mpr
                ⟨(y2, z), Finset.mem_filter.mpr ⟨hzl, rfl⟩, rfl⟩⟩
          _ ≤ ∑ y2 ∈ G.FF2 pos v,
              (((G.live pos v).filter (fun e => e.1 = y2)).image Prod.snd).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ y2 ∈ G.FF2 pos v, ((G.live pos v).filter (fun e => e.1 = y2)).card :=
              Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
    _ ≤ 4 * w ^ 2 * G.E.card := G.lemmaE pos hpos hdeg dom hdom hrel

/-- Theorem I: the live tuples from `v`'s meeting values into `B2(v)`,
summed over `v`, number at most `4 w^3 N + 5 w^2 N`. -/
theorem theoremI (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u) (hloop : ∀ e ∈ G.E, e.1 ≠ e.2)
    (dom : V → ZMod 6) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (hrel : ∀ e ∈ G.E, ∀ e' ∈ G.E, dom e.1 = dom e'.1 → G.rel e = G.rel e') :
    ∑ v, ((G.live pos v).filter (fun e => e.1 ∈ G.meet pos v ∧ e.2 ∈ G.B2 pos v)).card
      ≤ 4 * w ^ 3 * G.E.card + 5 * w ^ 2 * G.E.card := by
  classical
  have hv : ∀ v, ((G.live pos v).filter (fun e => e.1 ∈ G.meet pos v ∧ e.2 ∈ G.B2 pos v)).card
      ≤ w * ((G.meet pos v).card + (G.B2 pos v).card) := by
    intro v
    set T := (G.live pos v).filter (fun e => e.1 ∈ G.meet pos v ∧ e.2 ∈ G.B2 pos v) with hT
    rcases T.eq_empty_or_nonempty with h0 | ⟨e0, he0⟩
    · rw [h0, Finset.card_empty]
      exact Nat.zero_le _
    · have hsame : ∀ e ∈ T, G.rel e = G.rel e0 := by
        intro e he
        have heL := Finset.mem_filter.mp he
        have he0L := Finset.mem_filter.mp he0
        apply hrel _ (G.live_subset pos v heL.1) _ (G.live_subset pos v he0L.1)
        rw [G.dom_meet hdom heL.2.1, G.dom_meet hdom he0L.2.1]
      have hA := lemmaA (G.meet pos v) (G.B2 pos v) T (fun c => G.cls (G.rel e0) c)
        (by
          intro e he
          exact Finset.mem_biUnion.mpr ⟨G.chainOf e, Finset.mem_univ _,
            G.mem_cls.mpr ⟨G.live_subset pos v (Finset.mem_filter.mp he).1, hsame e he, rfl⟩⟩)
        (fun c => G.isChain (G.rel e0) c)
      have hfilt : T.filter (fun t => t ∈ G.meet pos v ×ˢ G.B2 pos v) = T := by
        apply Finset.filter_true_of_mem
        intro t ht
        exact Finset.mem_product.mpr (Finset.mem_filter.mp ht).2
      rw [hfilt] at hA
      calc T.card ≤ w * ((G.meet pos v).card + (G.B2 pos v).card - 1) := hA
        _ ≤ w * ((G.meet pos v).card + (G.B2 pos v).card) :=
            Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  calc ∑ v, ((G.live pos v).filter (fun e => e.1 ∈ G.meet pos v ∧ e.2 ∈ G.B2 pos v)).card
      ≤ ∑ v, w * ((G.meet pos v).card + (G.B2 pos v).card) := Finset.sum_le_sum (fun v _ => hv v)
    _ = w * ∑ v, (G.meet pos v).card + w * ∑ v, (G.B2 pos v).card := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Nat.mul_add]
    _ ≤ w * (4 * w ^ 2 * G.E.card) + w * (5 * w * G.E.card) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (G.sum_card_meet_le pos hpos hdeg dom hdom hrel))
          (Nat.mul_le_mul_left _ (G.lemmaD pos hpos hdeg hloop))
    _ = 4 * w ^ 3 * G.E.card + 5 * w ^ 2 * G.E.card := by ring

end ChainGraph

end BaseMonoidLattice
