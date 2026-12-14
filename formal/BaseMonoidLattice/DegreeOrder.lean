/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.Square

/-!
# The degree order's meeting values

`docs/MULTI_BASE_LATTICE.md`, the hexagon, first bullet: the degree order
is `O(w^1.5 N^1.5)`; split `v` at degree `T`. Under degree-ordered
elimination the meeting values of `v` are its three-step frontier. Below
`T`, each comes from a live two-step path extended from its end `u`, which
is taken no earlier than `v` and so has degree at most `d(v) ≤ T`: the
meeting values number at most `T` times the two-step paths, `4 w N T` in
all. Above `T`, the values number at most `2 N / (T + 1)` and each has at
most `N` meeting values.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

variable {V : Type*} [LinearOrder V] [Fintype V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

/-- The meeting values of `v` under elimination: its live three-step
frontier. -/
def meet3 (pos : V → ℕ) (v : V) : Finset V :=
  Finset.univ.filter (fun z => ∃ u, (G.S1 pos v u).Nonempty ∧ (u, z) ∈ G.elimLive pos v)

lemma card_meet3_le (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u) (v : V) :
    (G.meet3 pos v).card ≤ (∑ u, (G.S1 pos v u).card) * G.deg v := by
  classical
  set F := Finset.univ.filter (fun u => (G.S1 pos v u).Nonempty) with hF
  calc (G.meet3 pos v).card
      ≤ (F.biUnion (fun u =>
          ((G.elimLive pos v).filter (fun e => e.1 = u)).image Prod.snd)).card := by
        apply Finset.card_le_card
        intro z hz
        obtain ⟨u, hu, huz⟩ := (Finset.mem_filter.mp hz).2
        exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩,
          Finset.mem_image.mpr ⟨(u, z), Finset.mem_filter.mpr ⟨huz, rfl⟩, rfl⟩⟩
    _ ≤ ∑ u ∈ F, (((G.elimLive pos v).filter (fun e => e.1 = u)).image Prod.snd).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ u ∈ F, G.deg v := by
        apply Finset.sum_le_sum
        intro u hu
        obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hu).2
        have hxu := (Finset.mem_filter.mp hx).2.2
        have hle : pos v ≤ pos u := (Finset.mem_filter.mp hxu).2.2
        have hdu : G.deg u ≤ G.deg v := by
          rcases lt_or_eq_of_le hle with h | h
          · exact hdeg v u h
          · rw [hpos h]
        calc (((G.elimLive pos v).filter (fun e => e.1 = u)).image Prod.snd).card
            ≤ ((G.elimLive pos v).filter (fun e => e.1 = u)).card := Finset.card_image_le
          _ ≤ G.outdeg u := Finset.card_le_card
              (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
          _ ≤ G.deg u := Nat.le_add_right _ _
          _ ≤ G.deg v := hdu
    _ = F.card * G.deg v := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (∑ u, (G.S1 pos v u).card) * G.deg v := by
        apply Nat.mul_le_mul_right
        calc F.card = ∑ u ∈ F, 1 := by rw [Finset.card_eq_sum_ones]
          _ ≤ ∑ u ∈ F, (G.S1 pos v u).card := by
              apply Finset.sum_le_sum
              intro u hu
              exact Finset.card_pos.mpr (Finset.mem_filter.mp hu).2
          _ ≤ ∑ u, (G.S1 pos v u).card := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Few values have high degree: those above `T` number at most
`2 N / (T + 1)`. -/
lemma card_high_le (T : ℕ) :
    (Finset.univ.filter (fun v => T < G.deg v)).card * (T + 1) ≤ 2 * G.E.card := by
  classical
  calc (Finset.univ.filter (fun v => T < G.deg v)).card * (T + 1)
      = ∑ v ∈ Finset.univ.filter (fun v => T < G.deg v), (T + 1) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ v ∈ Finset.univ.filter (fun v => T < G.deg v), G.deg v :=
        Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp hv).2)
    _ ≤ ∑ v, G.deg v := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = 2 * G.E.card := G.sum_deg

/-- A value's meeting values are heads of tuples: at most `N`. -/
lemma card_meet3_le_N (pos : V → ℕ) (v : V) : (G.meet3 pos v).card ≤ G.E.card := by
  classical
  calc (G.meet3 pos v).card ≤ (G.E.image Prod.snd).card := by
        apply Finset.card_le_card
        intro z hz
        obtain ⟨u, _, huz⟩ := (Finset.mem_filter.mp hz).2
        exact Finset.mem_image.mpr ⟨(u, z), (Finset.mem_filter.mp huz).1, rfl⟩
    _ ≤ G.E.card := Finset.card_image_le

/-- The degree order's split at `T`: the meeting values number at most
`4 w N T` at values of degree at most `T`, plus `N` per value of degree
above `T`, of which there are at most `2 N / (T + 1)`. -/
theorem degree_order_split [Finite ι] (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u) (hloop : ∀ e ∈ G.E, e.1 ≠ e.2) (T : ℕ) :
    ∑ v, (G.meet3 pos v).card
      ≤ 4 * w * G.E.card * T + G.E.card * (Finset.univ.filter (fun v => T < G.deg v)).card := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset V))
    (p := fun v => G.deg v ≤ T) (f := fun v => (G.meet3 pos v).card)
  have hlow : ∑ v ∈ Finset.univ.filter (fun v => G.deg v ≤ T), (G.meet3 pos v).card
      ≤ 4 * w * G.E.card * T := by
    calc ∑ v ∈ Finset.univ.filter (fun v => G.deg v ≤ T), (G.meet3 pos v).card
        ≤ ∑ v ∈ Finset.univ.filter (fun v => G.deg v ≤ T), (∑ u, (G.S1 pos v u).card) * T := by
          apply Finset.sum_le_sum
          intro v hv
          exact le_trans (G.card_meet3_le pos hpos hdeg v)
            (Nat.mul_le_mul_left _ (Finset.mem_filter.mp hv).2)
      _ ≤ ∑ v, (∑ u, ((G.S1 pos v u).card + (G.S2 pos v u).card)) * T := by
          apply le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
          apply Finset.sum_le_sum
          intro v _
          apply Nat.mul_le_mul_right
          exact Finset.sum_le_sum (fun u _ => Nat.le_add_right _ _)
      _ = G.squareSize pos * T := by rw [squareSize, Finset.sum_mul]
      _ ≤ 4 * w * G.E.card * T :=
          Nat.mul_le_mul_right _ (G.squareSize_le pos hpos hdeg hloop)
  have hhigh : ∑ v ∈ Finset.univ.filter (fun v => ¬ G.deg v ≤ T), (G.meet3 pos v).card
      ≤ G.E.card * (Finset.univ.filter (fun v => T < G.deg v)).card := by
    calc ∑ v ∈ Finset.univ.filter (fun v => ¬ G.deg v ≤ T), (G.meet3 pos v).card
        ≤ ∑ _v ∈ Finset.univ.filter (fun v => ¬ G.deg v ≤ T), G.E.card :=
          Finset.sum_le_sum (fun v _ => G.card_meet3_le_N pos v)
      _ = (Finset.univ.filter (fun v => ¬ G.deg v ≤ T)).card * G.E.card := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = G.E.card * (Finset.univ.filter (fun v => T < G.deg v)).card := by
          rw [Nat.mul_comm]
          congr 2
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
  rw [← hsplit]
  exact Nat.add_le_add hlow hhigh

end ChainGraph

end BaseMonoidLattice
