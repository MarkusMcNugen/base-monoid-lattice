/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.CorollaryH

/-!
# Counting 6-cycles in `O(w^3 N log N)` time

`docs/MULTI_BASE_LATTICE.md`: the fat-thin order counts 6-cycles in
`O(w^3 N log N)` time, reading each meeting value's runs as range sums in one
Fenwick tree per chain (`tools/multi_base/multi_base_hexagon_fatcount.py`,
`fat_thin_count`). At each value the counter walks its starts, their next
steps, the third steps out of its fat forward two-step values and into its
fat backward ones; it inserts each two-step value of the side it does not
walk three steps into at most `w` Fenwick trees and reads each candidate
meeting value by at most `w` range sums, each Fenwick operation costing at
most `L`. The all-thin remainder walks its paths of up to three tuples both
ways. The work is bounded here by those counts: the walks are the pieces of
Corollary H's proof, each two-step value or candidate is reached by one of
the walked tuples, and the remainder's paths of two and three tuples number
at most `w N` and `w^2 N`, so the work is at most
`4 N + 17 w N + 10 w^2 N + L w (10 w N + 8 w^2 N)`.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

variable {V : Type*} [LinearOrder V] [Fintype V] {w : ℕ}
variable (G : ChainGraph V (ZMod 6) w)

/-- Paths of two tuples whose second tuple is thin at its first value. -/
noncomputable def thinPaths2 : Finset ((V × V) × (V × V)) := by
  classical
  exact (G.E ×ˢ G.E).filter (fun t => t.1.2 = t.2.1 ∧ ¬ G.FatOut t.2)

omit [Fintype V] in
theorem thin_paths2_card_le : G.thinPaths2.card ≤ w * G.E.card := by
  classical
  calc G.thinPaths2.card ≤ (G.E ×ˢ (Finset.univ : Finset (Fin w))).card := by
        apply Finset.card_le_card_of_injOn (fun t => (t.1, G.chainOf t.2))
        · intro t ht
          have ht' := Finset.mem_filter.mp (by unfold thinPaths2 at ht; exact ht)
          exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp ht'.1).1, Finset.mem_univ _⟩
        · intro t ht t' ht' h
          have h1 := Finset.mem_filter.mp (by unfold thinPaths2 at ht; exact ht)
          have h2 := Finset.mem_filter.mp (by unfold thinPaths2 at ht'; exact ht')
          simp only [Prod.mk.injEq] at h
          obtain ⟨he1, hc⟩ := h
          have hb : t.2.1 = t'.2.1 := by rw [← h1.2.1, ← h2.2.1, he1]
          have hc2 : t.2 = t'.2 := by
            by_contra hne
            apply h1.2.2
            refine ⟨t'.2, (Finset.mem_product.mp h2.1).2, hb.symm, ?_, hc.symm⟩
            intro h2'
            exact hne (Prod.ext hb h2'.symm)
          exact Prod.ext he1 hc2
    _ = w * G.E.card := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]

lemma card_B2_le (pos : V → ℕ) (v : V) :
    (G.B2 pos v).card ≤ ∑ e ∈ (G.live pos v).filter (fun e => e.2 = v),
      ((G.live pos v).filter (fun e' => e'.2 = e.1)).card := by
  classical
  calc (G.B2 pos v).card
      ≤ (((G.live pos v).filter (fun e => e.2 = v)).biUnion
          (fun e => ((G.live pos v).filter (fun e' => e'.2 = e.1)).image Prod.fst)).card := by
        apply Finset.card_le_card
        intro x4 hx4
        obtain ⟨x5, h45, h5v⟩ := G.mem_B2.mp hx4
        exact Finset.mem_biUnion.mpr ⟨(x5, v), Finset.mem_filter.mpr ⟨h5v, rfl⟩,
          Finset.mem_image.mpr ⟨(x4, x5), Finset.mem_filter.mpr ⟨h45, rfl⟩, rfl⟩⟩
    _ ≤ _ := Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun _ _ => Finset.card_image_le))

lemma card_F2_le (pos : V → ℕ) (v : V) :
    (G.F2 pos v).card ≤ ∑ e ∈ (G.live pos v).filter (fun e => e.1 = v),
      ((G.live pos v).filter (fun e' => e'.1 = e.2)).card := by
  classical
  calc (G.F2 pos v).card
      ≤ (((G.live pos v).filter (fun e => e.1 = v)).biUnion
          (fun e => ((G.live pos v).filter (fun e' => e'.1 = e.2)).image Prod.snd)).card := by
        apply Finset.card_le_card
        intro y2 hy2
        obtain ⟨y1, hv1, h12⟩ := G.mem_F2.mp hy2
        exact Finset.mem_biUnion.mpr ⟨(v, y1), Finset.mem_filter.mpr ⟨hv1, rfl⟩,
          Finset.mem_image.mpr ⟨(y1, y2), Finset.mem_filter.mpr ⟨h12, rfl⟩, rfl⟩⟩
    _ ≤ _ := Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun _ _ => Finset.card_image_le))

lemma card_meet_le (pos : V → ℕ) (v : V) :
    (G.meet pos v).card ≤ ∑ y2 ∈ G.FF2 pos v, ((G.live pos v).filter (fun e => e.1 = y2)).card := by
  classical
  calc (G.meet pos v).card
      ≤ ((G.FF2 pos v).biUnion
          (fun y2 => ((G.live pos v).filter (fun e => e.1 = y2)).image Prod.snd)).card := by
        apply Finset.card_le_card
        intro z hz
        obtain ⟨y2, hy2, h2z⟩ := G.mem_meet.mp hz
        exact Finset.mem_biUnion.mpr ⟨y2, hy2,
          Finset.mem_image.mpr ⟨(y2, z), Finset.mem_filter.mpr ⟨h2z, rfl⟩, rfl⟩⟩
    _ ≤ _ := Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun _ _ => Finset.card_image_le))

lemma card_meetBack_le (pos : V → ℕ) (v : V) :
    (G.meetBack pos v).card ≤
      ∑ x4 ∈ G.BF2 pos v, ((G.live pos v).filter (fun e => e.2 = x4)).card := by
  classical
  calc (G.meetBack pos v).card
      ≤ ((G.BF2 pos v).biUnion
          (fun x4 => ((G.live pos v).filter (fun e => e.2 = x4)).image Prod.fst)).card := by
        apply Finset.card_le_card
        intro z hz
        have hz' : ∃ x4 ∈ G.BF2 pos v, (z, x4) ∈ G.live pos v := by
          unfold meetBack at hz
          exact (Finset.mem_filter.mp hz).2
        obtain ⟨x4, hx4, hzx⟩ := hz'
        exact Finset.mem_biUnion.mpr ⟨x4, hx4,
          Finset.mem_image.mpr ⟨(z, x4), Finset.mem_filter.mpr ⟨hzx, rfl⟩, rfl⟩⟩
    _ ≤ _ := Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun _ _ => Finset.card_image_le))

/-- The counter's work, with each Fenwick operation costing at most `L`: the
walks of both products, `w` Fenwick operations per two-step value and per
candidate meeting value, and the remainder's paths of one, two and three
tuples walked both ways. -/
noncomputable def countWork (pos : V → ℕ) (L : ℕ) : ℕ :=
  (∑ v, ((G.live pos v).filter (fun e => e.1 = v)).card)
  + (∑ v, ((G.live pos v).filter (fun e => e.2 = v)).card)
  + (∑ v, ∑ e ∈ (G.live pos v).filter (fun e => e.1 = v),
      ((G.live pos v).filter (fun e' => e'.1 = e.2)).card)
  + 2 * (∑ v, ∑ e ∈ (G.live pos v).filter (fun e => e.2 = v),
      ((G.live pos v).filter (fun e' => e'.2 = e.1)).card)
  + (∑ v, ∑ y2 ∈ G.FF2 pos v, ((G.live pos v).filter (fun e => e.1 = y2)).card)
  + (∑ v, ∑ x4 ∈ G.BF2 pos v, ((G.live pos v).filter (fun e => e.2 = x4)).card)
  + L * w * (∑ v, ((G.B2 pos v).card + (G.meet pos v).card + (G.F2 pos v).card +
      (G.meetBack pos v).card))
  + 2 * (G.E.card + G.thinPaths2.card + G.thinPaths.card)

/-- The fat-thin order counts 6-cycles in `O(w^3 N log N)` time: its work is
at most `4 N + 17 w N + 10 w^2 N + L w (10 w N + 8 w^2 N)`. -/
theorem countWork_le (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u) (hloop : ∀ e ∈ G.E, e.1 ≠ e.2)
    (dom : V → ZMod 6) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (hrel : ∀ e ∈ G.E, ∀ e' ∈ G.E, dom e.1 = dom e'.1 → G.rel e = G.rel e') (L : ℕ) :
    G.countWork pos L ≤ 4 * G.E.card + 17 * w * G.E.card + 10 * w ^ 2 * G.E.card +
      L * w * (10 * w * G.E.card + 8 * w ^ 2 * G.E.card) := by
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
  have f1 : ∑ v, ((G.B2 pos v).card + (G.meet pos v).card + (G.F2 pos v).card +
      (G.meetBack pos v).card) ≤ 10 * w * G.E.card + 8 * w ^ 2 * G.E.card := by
    have hB := Finset.sum_le_sum (fun v (_ : v ∈ Finset.univ) => G.card_B2_le pos v)
    have hM := Finset.sum_le_sum (fun v (_ : v ∈ Finset.univ) => G.card_meet_le pos v)
    have hF := Finset.sum_le_sum (fun v (_ : v ∈ Finset.univ) => G.card_F2_le pos v)
    have hK := Finset.sum_le_sum (fun v (_ : v ∈ Finset.univ) => G.card_meetBack_le pos v)
    simp only [Finset.sum_add_distrib]
    linarith
  have t2 := G.thin_paths2_card_le
  have t3 := G.thin_paths_card_le
  have hL : L * w * (∑ v, ((G.B2 pos v).card + (G.meet pos v).card + (G.F2 pos v).card +
      (G.meetBack pos v).card)) ≤ L * w * (10 * w * G.E.card + 8 * w ^ 2 * G.E.card) :=
    Nat.mul_le_mul_left _ f1
  unfold countWork
  nlinarith [hL, s1, s2, s3, s4, s5, s6, t2, t3]

end ChainGraph

end BaseMonoidLattice
