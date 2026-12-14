/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.CountTime
public import BaseMonoidLattice.TheoremV

/-!
# Counting 6-cycles in `O(w^2 N)` time

`docs/MULTI_BASE_LATTICE.md`, appendix, Theorem W (`tools/multi_base/multi_base_hexagon_w2count.py`,
`w2_count`). At each value `v` the fat-forward product is summed over `v`'s live backward 2-paths
`x4 -> x5 -> v`, each reading the forward counts of the meeting values behind `x4`:
- a 2-path outside the rest class reads every live in-tuple of `x4`, and such `x4` lie behind a
  fat backward start (`BF2`, Lemma F), or are joined fat at their own end to a thin backward
  start (`endReads`: at most `2 w^2` of them, unprocessed, so of in-degree at most `d(v)`), or
  are joined thin at their own end to a start whose tuple into `v` is thin at the start
  (`thinReads`: each tuple into `x4` read at most `w^2` times);
- a rest 2-path reads at most `w` in-tuples of `x4`, those thin at `x4`;
- the rest 2-paths' in-tuples fat at `x4` are summed through the S paths `y2, z, x4, x5`
  (Theorem V's `sInc`), listed once by when they die and read by a pointer that only moves
  forward, at most one read per forward two-step value and thin backward start (Theorem Q).
The thin-forward product is the same on the relations read backward, and the all-thin remainder
walks its paths both ways as in `CountTime.lean`. Each term is bounded here, so the work is at
most `6 N + 22 w N + 56 w^2 N` (`countW2_le`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

variable {V : Type*} [LinearOrder V] [Fintype V] {w : ℕ}
variable (G : ChainGraph V (ZMod 6) w)

/-- The values joined fat at their own end to a thin backward start of `v`: the first and last
values of the starts' in-runs. -/
noncomputable def endReads (pos : V → ℕ) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun x4 => ∃ e ∈ G.thinIn pos v, (x4, e.1) ∈ G.live pos v ∧
    G.FatOut (x4, e.1))

/-- The values joined thin at their own end to a start whose tuple into `v` is thin at the
start. -/
noncomputable def thinReads (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun x4 => ∃ x5, (x4, x5) ∈ G.E ∧ ¬ G.FatOut (x4, x5) ∧
    (x5, v) ∈ G.E ∧ ¬ G.FatOut (x5, v))

/-- The reads at the endpoint values: at most `2 w^2` of them at `v`, each unprocessed and so of
in-degree at most `d(v)`, `4 w^2 N` in all (Theorem L's endpoint charge). -/
theorem sum_endReads_le (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u) :
    ∑ v, ∑ x4 ∈ G.endReads pos v, ((G.live pos v).filter (fun e => e.2 = x4)).card
      ≤ 4 * w ^ 2 * G.E.card := by
  classical
  have hcard : ∀ v, (G.endReads pos v).card ≤ 2 * w * w := by
    intro v
    calc (G.endReads pos v).card
        ≤ ((G.thinIn pos v).biUnion (fun e => Finset.univ.filter
            (fun x4 => (x4, e.1) ∈ G.E ∧ G.FatOut (x4, e.1)))).card := by
          apply Finset.card_le_card
          intro x4 hx4
          unfold endReads at hx4
          obtain ⟨e, he, hl, hf⟩ := (Finset.mem_filter.mp hx4).2
          exact Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, G.live_subset pos v hl, hf⟩⟩
      _ ≤ ∑ e ∈ G.thinIn pos v, (Finset.univ.filter
            (fun x4 => (x4, e.1) ∈ G.E ∧ G.FatOut (x4, e.1))).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ G.thinIn pos v, 2 * w := by
          apply Finset.sum_le_sum
          intro e _
          exact G.card_fat_into_le e.1 _ (fun x4 hx4 => (Finset.mem_filter.mp hx4).2)
      _ = (G.thinIn pos v).card * (2 * w) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ w * (2 * w) := Nat.mul_le_mul_right _ (G.card_thinIn_le pos v)
      _ = 2 * w * w := by ring
  have hread : ∀ v, ∀ x4 ∈ G.endReads pos v,
      ((G.live pos v).filter (fun e => e.2 = x4)).card ≤ G.deg v := by
    intro v x4 hx4
    unfold endReads at hx4
    obtain ⟨e, _, hl, hf⟩ := (Finset.mem_filter.mp hx4).2
    have hnot : ¬ pos x4 < pos v := fun h => G.not_fat_of_live hl h (Or.inl ⟨rfl, hf⟩)
    have hdx : G.deg x4 ≤ G.deg v := by
      rcases lt_or_eq_of_le (not_lt.mp hnot) with h | h
      · exact hdeg v x4 h
      · rw [hpos h]
    calc ((G.live pos v).filter (fun e => e.2 = x4)).card ≤ G.indeg x4 :=
          Finset.card_le_card (Finset.filter_subset_filter _ (G.live_subset pos v))
      _ ≤ G.deg x4 := Nat.le_add_left _ _
      _ ≤ G.deg v := hdx
  calc ∑ v, ∑ x4 ∈ G.endReads pos v, ((G.live pos v).filter (fun e => e.2 = x4)).card
      ≤ ∑ v, ∑ _x4 ∈ G.endReads pos v, G.deg v :=
        Finset.sum_le_sum (fun v _ => Finset.sum_le_sum (fun x4 hx4 => hread v x4 hx4))
    _ = ∑ v, (G.endReads pos v).card * G.deg v := by
        simp only [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ v, 2 * w * w * G.deg v :=
        Finset.sum_le_sum (fun v _ => Nat.mul_le_mul_right _ (hcard v))
    _ = 2 * w * w * (2 * G.E.card) := by rw [← Finset.mul_sum, G.sum_deg]
    _ = 4 * w ^ 2 * G.E.card := by ring

/-- The reads behind starts thin at both ends: each tuple into `x4` is read at most `w^2` times,
once per thin step out of `x4` and thin step out of its start, `w^2 N` in all. -/
theorem sum_thinReads_le (pos : V → ℕ) :
    ∑ v, ∑ x4 ∈ G.thinReads v, ((G.live pos v).filter (fun e => e.2 = x4)).card
      ≤ w ^ 2 * G.E.card := by
  classical
  have hle : ∀ v, ∑ x4 ∈ G.thinReads v, ((G.live pos v).filter (fun e => e.2 = x4)).card
      ≤ ∑ x4, (if x4 ∈ G.thinReads v then G.indeg x4 else 0) := by
    intro v
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact Finset.sum_le_sum (fun x4 _ =>
      Finset.card_le_card (Finset.filter_subset_filter _ (G.live_subset pos v)))
  calc ∑ v, ∑ x4 ∈ G.thinReads v, ((G.live pos v).filter (fun e => e.2 = x4)).card
      ≤ ∑ v, ∑ x4, (if x4 ∈ G.thinReads v then G.indeg x4 else 0) :=
        Finset.sum_le_sum (fun v _ => hle v)
    _ = ∑ x4, ∑ v, (if x4 ∈ G.thinReads v then G.indeg x4 else 0) := Finset.sum_comm
    _ = ∑ x4, (Finset.univ.filter (fun v => x4 ∈ G.thinReads v)).card * G.indeg x4 := by
        apply Finset.sum_congr rfl
        intro x4 _
        rw [sum_ite_const_zero]
    _ ≤ ∑ x4, w * w * G.indeg x4 := by
        apply Finset.sum_le_sum
        intro x4 _
        apply Nat.mul_le_mul_right
        apply G.card_thin_two_le x4
        intro v hv
        have h := (Finset.mem_filter.mp hv).2
        unfold thinReads at h
        exact (Finset.mem_filter.mp h).2
    _ = w ^ 2 * G.E.card := by rw [← Finset.mul_sum, G.sum_indeg]; ring

/-- The S lists: every S path `y2, z, x4, x5`, at most `2 w^2` per tuple into `z`, `2 w^2 N` in
all (Theorem V's fat heads). -/
theorem sum_sLists_le : ∑ y2, ∑ x5, (G.sInc y2 x5).card ≤ 2 * w * w * G.E.card := by
  calc ∑ y2, ∑ x5, (G.sInc y2 x5).card ≤ ∑ y2, 2 * w * w * G.outdeg y2 :=
        Finset.sum_le_sum (fun y2 _ => G.sum_sInc_le y2)
    _ = 2 * w * w * G.E.card := by rw [← Finset.mul_sum, G.sum_outdeg]

/-- One product's work: the first steps both ways, the forward 2-paths, the backward 2-paths
each classified and, in the rest class, at most `w` reads; the forward meeting edges; the full
reads behind fat starts, at endpoint values and behind starts thin at both ends; the S lists,
built and passed by their pointers once; and the reads of the S lists, one per forward two-step
value and thin backward start. -/
noncomputable def countSideW2 (pos : V → ℕ) : ℕ :=
  (∑ v, ((G.live pos v).filter (fun e => e.1 = v)).card)
  + (∑ v, ((G.live pos v).filter (fun e => e.2 = v)).card)
  + (∑ v, ∑ e ∈ (G.live pos v).filter (fun e => e.1 = v),
      ((G.live pos v).filter (fun e' => e'.1 = e.2)).card)
  + (w + 1) * (∑ v, ∑ e ∈ (G.live pos v).filter (fun e => e.2 = v),
      ((G.live pos v).filter (fun e' => e'.2 = e.1)).card)
  + (∑ v, ∑ y2 ∈ G.FF2 pos v, ((G.live pos v).filter (fun e => e.1 = y2)).card)
  + (∑ v, ∑ x4 ∈ G.BF2 pos v, ((G.live pos v).filter (fun e => e.2 = x4)).card)
  + (∑ v, ∑ x4 ∈ G.endReads pos v, ((G.live pos v).filter (fun e => e.2 = x4)).card)
  + (∑ v, ∑ x4 ∈ G.thinReads v, ((G.live pos v).filter (fun e => e.2 = x4)).card)
  + 2 * (∑ y2, ∑ x5, (G.sInc y2 x5).card)
  + (∑ v, (G.F2 pos v).card * (G.thinIn pos v).card)

/-- One product's work is at most `2 N + 10 w N + 27 w^2 N`. -/
theorem countSideW2_le (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u) (hloop : ∀ e ∈ G.E, e.1 ≠ e.2)
    (dom : V → ZMod 6) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (hrel : ∀ e ∈ G.E, ∀ e' ∈ G.E, dom e.1 = dom e'.1 → G.rel e = G.rel e') :
    G.countSideW2 pos ≤ 2 * G.E.card + 10 * w * G.E.card + 27 * w ^ 2 * G.E.card := by
  have s1 : ∑ v, ((G.live pos v).filter (fun e => e.1 = v)).card ≤ G.E.card := by
    calc ∑ v, ((G.live pos v).filter (fun e => e.1 = v)).card ≤ ∑ v, G.outdeg v :=
          Finset.sum_le_sum (fun v _ =>
            Finset.card_le_card (Finset.filter_subset_filter _ (G.live_subset pos v)))
      _ = G.E.card := G.sum_outdeg
  have s2 : ∑ v, ((G.live pos v).filter (fun e => e.2 = v)).card ≤ G.E.card := by
    calc ∑ v, ((G.live pos v).filter (fun e => e.2 = v)).card ≤ ∑ v, G.indeg v :=
          Finset.sum_le_sum (fun v _ =>
            Finset.card_le_card (Finset.filter_subset_filter _ (G.live_subset pos v)))
      _ = G.E.card := G.sum_indeg
  have s3 := G.lemmaD_forward_paths pos hpos hdeg hloop
  have s4 := G.lemmaD_paths pos hpos hdeg hloop
  have s5 := G.lemmaE pos hpos hdeg dom hdom hrel
  have s6 := G.lemmaF pos hpos hdeg dom hdom hrel
  have s7 := G.sum_endReads_le pos hpos hdeg
  have s8 := G.sum_thinReads_le pos
  have s9 := G.sum_sLists_le
  have s10 := G.theoremQ_rest_entries pos hpos hdeg hloop
  have s4w : (w + 1) * (∑ v, ∑ e ∈ (G.live pos v).filter (fun e => e.2 = v),
      ((G.live pos v).filter (fun e' => e'.2 = e.1)).card) ≤ (w + 1) * (5 * w * G.E.card) :=
    Nat.mul_le_mul_left _ s4
  unfold countSideW2
  nlinarith [s1, s2, s3, s4, s4w, s5, s6, s7, s8, s9, s10]

/-- The counter's work: the fat-forward product, the thin-forward product as the fat-forward one
on the relations read backward, and the all-thin remainder's paths of one, two and three tuples
walked both ways. -/
noncomputable def countW2 (pos : V → ℕ) : ℕ :=
  G.countSideW2 pos + G.reverse.countSideW2 pos
    + 2 * (G.E.card + G.thinPaths2.card + G.thinPaths.card)

/-- Theorem W: the fat-thin order counts 6-cycles in `O(w^2 N)` steps, at most
`6 N + 22 w N + 56 w^2 N`. -/
theorem countW2_le (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u) (hloop : ∀ e ∈ G.E, e.1 ≠ e.2)
    (dom : V → ZMod 6) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (hrel : ∀ e ∈ G.E, ∀ e' ∈ G.E, dom e.1 = dom e'.1 → G.rel e = G.rel e') :
    G.countW2 pos ≤ 6 * G.E.card + 22 * w * G.E.card + 56 * w ^ 2 * G.E.card := by
  have hdeg' : ∀ u v, pos u < pos v → G.reverse.deg v ≤ G.reverse.deg u := by
    intro u v h
    rw [G.reverse_deg, G.reverse_deg]
    exact hdeg u v h
  have hloop' : ∀ e ∈ G.reverse.E, e.1 ≠ e.2 :=
    fun e he h => hloop e.swap (G.mem_reverse_E.mp he) h.symm
  have h1 := G.countSideW2_le pos hpos hdeg hloop dom hdom hrel
  have h2 := G.reverse.countSideW2_le pos hpos hdeg' hloop' (fun x => -dom x)
    (G.reverse_dom dom hdom) (G.reverse_rel dom hdom hrel)
  rw [G.reverse_E_card] at h2
  have t2 := G.thin_paths2_card_le
  have t3 := G.thin_paths_card_le
  unfold countW2
  nlinarith [h1, h2, t2, t3]

end ChainGraph

end BaseMonoidLattice
