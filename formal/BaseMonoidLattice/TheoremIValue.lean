/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.CorollaryH

/-!
# Theorem I for the whole value: fat-thin is O(w^3 N)

`docs/MULTI_BASE_LATTICE.md`, Theorem I. The thin-start meeting edges of
the first product are tuples from `v`'s meeting values into `B2(v)`, which
Theorem I bounds by `4 w^3 N + 5 w^2 N`; those of the second product are
tuples of one relation from `v`'s forward two-step frontier into the
meeting values of its fat-backward side, which Lemma A bounds by `w` times
the two sets, `5 w^2 N + 4 w^3 N` with Lemmas D and F. With Corollary H's
other pieces the fat-thin value is at most
`2 N + 10 w N + 23 w^2 N + 8 w^3 N`, with no hypothesis on degrees.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

variable {V : Type*} [LinearOrder V] [Fintype V] {w : ℕ}
variable (G : ChainGraph V (ZMod 6) w)

omit [Fintype V] in
/-- Counted into a set of second values, the live tuples from `Z` are the
tuples of `L` between `Z` and that set. -/
lemma sum_rcount_le_pairs (L : Finset (V × V)) (Z S : Finset V) :
    ∑ x ∈ S, (Z.filter (fun z => (z, x) ∈ L)).card
      ≤ (L.filter (fun e => e.1 ∈ Z ∧ e.2 ∈ S)).card := by
  classical
  calc ∑ x ∈ S, (Z.filter (fun z => (z, x) ∈ L)).card
      = (S.biUnion (fun x => (Z.filter (fun z => (z, x) ∈ L)).image (fun z => (z, x)))).card := by
        rw [Finset.card_biUnion]
        · apply Finset.sum_congr rfl
          intro x _
          rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
        · intro x _ x' _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro t ht ht'
          obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp ht
          obtain ⟨z', _, hz'⟩ := Finset.mem_image.mp ht'
          exact hne (Prod.mk.inj hz').2.symm
    _ ≤ (L.filter (fun e => e.1 ∈ Z ∧ e.2 ∈ S)).card := by
        apply Finset.card_le_card
        intro t ht
        obtain ⟨x, hx, ht'⟩ := Finset.mem_biUnion.mp ht
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht'
        obtain ⟨hzZ, hzL⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨hzL, hzZ, hx⟩

omit [Fintype V] in
/-- Out of a set of first values, the live tuples into `Z` are the tuples of
`L` between that set and `Z`. -/
lemma sum_rcountOut_le_pairs (L : Finset (V × V)) (Z S : Finset V) :
    ∑ y ∈ S, (Z.filter (fun z => (y, z) ∈ L)).card
      ≤ (L.filter (fun e => e.1 ∈ S ∧ e.2 ∈ Z)).card := by
  classical
  calc ∑ y ∈ S, (Z.filter (fun z => (y, z) ∈ L)).card
      = (S.biUnion (fun y => (Z.filter (fun z => (y, z) ∈ L)).image (fun z => (y, z)))).card := by
        rw [Finset.card_biUnion]
        · apply Finset.sum_congr rfl
          intro y _
          rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
        · intro y _ y' _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro t ht ht'
          obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp ht
          obtain ⟨z', _, hz'⟩ := Finset.mem_image.mp ht'
          exact hne (Prod.mk.inj hz').1.symm
    _ ≤ (L.filter (fun e => e.1 ∈ S ∧ e.2 ∈ Z)).card := by
        apply Finset.card_le_card
        intro t ht
        obtain ⟨y, hy, ht'⟩ := Finset.mem_biUnion.mp ht
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht'
        obtain ⟨hzZ, hzL⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨hzL, hy, hzZ⟩

/-- The fat-backward side's meeting values number at most `4 w^2 N` in all
(Lemma F). -/
lemma sum_card_meetBack_le (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u)
    (dom : V → ZMod 6) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (hrel : ∀ e ∈ G.E, ∀ e' ∈ G.E, dom e.1 = dom e'.1 → G.rel e = G.rel e') :
    ∑ v, (G.meetBack pos v).card ≤ 4 * w ^ 2 * G.E.card := by
  classical
  refine le_trans (Finset.sum_le_sum (fun v _ => ?_)) (G.lemmaF pos hpos hdeg dom hdom hrel)
  calc (G.meetBack pos v).card
      ≤ ((G.BF2 pos v).biUnion
          (fun x4 => ((G.live pos v).filter (fun e => e.2 = x4)).image Prod.fst)).card := by
        apply Finset.card_le_card
        intro z hz
        unfold meetBack at hz
        obtain ⟨x4, hx4, hzl⟩ := (Finset.mem_filter.mp hz).2
        exact Finset.mem_biUnion.mpr ⟨x4, hx4, Finset.mem_image.mpr
          ⟨(z, x4), Finset.mem_filter.mpr ⟨hzl, rfl⟩, rfl⟩⟩
    _ ≤ ∑ x4 ∈ G.BF2 pos v, (((G.live pos v).filter (fun e => e.2 = x4)).image Prod.fst).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ x4 ∈ G.BF2 pos v, ((G.live pos v).filter (fun e => e.2 = x4)).card :=
        Finset.sum_le_sum (fun _ _ => Finset.card_image_le)

/-- The second product's thin-side meeting edges: at most
`5 w^2 N + 4 w^3 N`. -/
lemma thin_forward_edges_le (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u) (hloop : ∀ e ∈ G.E, e.1 ≠ e.2)
    (dom : V → ZMod 6) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (hrel : ∀ e ∈ G.E, ∀ e' ∈ G.E, dom e.1 = dom e'.1 → G.rel e = G.rel e') :
    ∑ v, ∑ y2 ∈ G.aheadThin pos v, G.rcountOut pos v (G.meetBack pos v) y2
      ≤ 5 * w ^ 2 * G.E.card + 4 * w ^ 3 * G.E.card := by
  classical
  have hv : ∀ v, ∑ y2 ∈ G.aheadThin pos v, G.rcountOut pos v (G.meetBack pos v) y2
      ≤ w * ((G.F2 pos v).card + (G.meetBack pos v).card) := by
    intro v
    have hsub : G.aheadThin pos v ⊆ G.F2 pos v := by
      intro y2 hy2
      obtain ⟨e, he, hl⟩ := G.mem_aheadThin.mp hy2
      obtain ⟨heL, he1, _⟩ := G.mem_thinOut.mp he
      apply G.mem_F2.mpr
      refine ⟨e.2, ?_, hl⟩
      have : (v, e.2) = e := Prod.ext he1.symm rfl
      rw [this]
      exact heL
    set T := (G.live pos v).filter (fun e => e.1 ∈ G.F2 pos v ∧ e.2 ∈ G.meetBack pos v) with hT
    have h1 : ∑ y2 ∈ G.aheadThin pos v, G.rcountOut pos v (G.meetBack pos v) y2 ≤ T.card := by
      calc ∑ y2 ∈ G.aheadThin pos v, G.rcountOut pos v (G.meetBack pos v) y2
          ≤ ((G.live pos v).filter
              (fun e => e.1 ∈ G.aheadThin pos v ∧ e.2 ∈ G.meetBack pos v)).card :=
            sum_rcountOut_le_pairs (G.live pos v) (G.meetBack pos v) (G.aheadThin pos v)
        _ ≤ T.card := by
            apply Finset.card_le_card
            intro e he
            obtain ⟨heL, h1, h2⟩ := Finset.mem_filter.mp he
            exact Finset.mem_filter.mpr ⟨heL, hsub h1, h2⟩
    refine le_trans h1 ?_
    rcases T.eq_empty_or_nonempty with h0 | ⟨e0, he0⟩
    · rw [h0, Finset.card_empty]
      exact Nat.zero_le _
    · have hdomT : ∀ e ∈ T, dom e.1 = dom v + 1 + 1 := by
        intro e he
        obtain ⟨_, hF, _⟩ := Finset.mem_filter.mp he
        obtain ⟨y1, h1', h2'⟩ := G.mem_F2.mp hF
        have e1 := dom_succ hdom (G.live_subset pos v h1')
        have e2 := dom_succ hdom (G.live_subset pos v h2')
        rw [e2, e1]
      have hsame : ∀ e ∈ T, G.rel e = G.rel e0 := by
        intro e he
        exact hrel _ (G.live_subset pos v (Finset.mem_filter.mp he).1) _
          (G.live_subset pos v (Finset.mem_filter.mp he0).1)
          ((hdomT e he).trans (hdomT e0 he0).symm)
      have hA := lemmaA (G.F2 pos v) (G.meetBack pos v) T (fun c => G.cls (G.rel e0) c)
        (by
          intro e he
          exact Finset.mem_biUnion.mpr ⟨G.chainOf e, Finset.mem_univ _,
            G.mem_cls.mpr ⟨G.live_subset pos v (Finset.mem_filter.mp he).1, hsame e he, rfl⟩⟩)
        (fun c => G.isChain (G.rel e0) c)
      have hfilt : T.filter (fun t => t ∈ G.F2 pos v ×ˢ G.meetBack pos v) = T := by
        apply Finset.filter_true_of_mem
        intro t ht
        exact Finset.mem_product.mpr (Finset.mem_filter.mp ht).2
      rw [hfilt] at hA
      exact le_trans hA (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  calc ∑ v, ∑ y2 ∈ G.aheadThin pos v, G.rcountOut pos v (G.meetBack pos v) y2
      ≤ ∑ v, w * ((G.F2 pos v).card + (G.meetBack pos v).card) :=
        Finset.sum_le_sum (fun v _ => hv v)
    _ = w * ∑ v, (G.F2 pos v).card + w * ∑ v, (G.meetBack pos v).card := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Nat.mul_add]
    _ ≤ w * (5 * w * G.E.card) + w * (4 * w ^ 2 * G.E.card) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (G.lemmaD_forward pos hpos hdeg hloop))
          (Nat.mul_le_mul_left _ (G.sum_card_meetBack_le pos hpos hdeg dom hdom hrel))
    _ = 5 * w ^ 2 * G.E.card + 4 * w ^ 3 * G.E.card := by ring

/-- Theorem I for the whole value: the fat-thin value is at most
`2 N + 10 w N + 23 w^2 N + 8 w^3 N`, `O(w^3 N)` on every instance. -/
theorem fatThin_cubic (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u) (hloop : ∀ e ∈ G.E, e.1 ≠ e.2)
    (dom : V → ZMod 6) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (hrel : ∀ e ∈ G.E, ∀ e' ∈ G.E, dom e.1 = dom e'.1 → G.rel e = G.rel e') :
    G.fatThinSize pos
      ≤ 2 * G.E.card + 10 * w * G.E.card + 23 * w ^ 2 * G.E.card + 8 * w ^ 3 * G.E.card := by
  classical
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
  have s7 : ∑ v, ∑ x4 ∈ G.BF2 pos v, G.rcount pos v (G.meet pos v) x4
      ≤ 4 * w ^ 2 * G.E.card :=
    le_trans (Finset.sum_le_sum (fun v _ => Finset.sum_le_sum (fun x4 _ =>
      G.rcount_le pos v (G.meet pos v) x4))) s6
  have s8 : ∑ v, ∑ x4 ∈ G.behindThin pos v, G.rcount pos v (G.meet pos v) x4
      ≤ 4 * w ^ 3 * G.E.card + 5 * w ^ 2 * G.E.card := by
    refine le_trans (Finset.sum_le_sum (fun v _ => ?_))
      (G.theoremI pos hpos hdeg hloop dom hdom hrel)
    refine le_trans (sum_rcount_le_pairs (G.live pos v) (G.meet pos v) (G.behindThin pos v)) ?_
    apply Finset.card_le_card
    intro e he
    obtain ⟨heL, h1, h2⟩ := Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨heL, h1, ?_⟩
    obtain ⟨t, ht, hl⟩ := G.mem_behindThin.mp h2
    obtain ⟨htL, ht2, _⟩ := G.mem_thinIn.mp ht
    apply G.mem_B2.mpr
    refine ⟨t.1, hl, ?_⟩
    have : (t.1, v) = t := Prod.ext rfl ht2.symm
    rw [this]
    exact htL
  have s9 := G.thin_forward_edges_le pos hpos hdeg hloop dom hdom hrel
  have s10 := G.thin_paths_card_le
  unfold fatThinSize
  linarith

end ChainGraph

end BaseMonoidLattice
