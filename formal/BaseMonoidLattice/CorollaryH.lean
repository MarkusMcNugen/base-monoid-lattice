/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.TheoremG

/-!
# Corollary H (the fat-thin value)

`docs/MULTI_BASE_LATTICE.md`, appendix. Each value `v`, in the fat-thin
order, takes the live hexagons through `v` that use a tuple fat at `v` as
two products, fat forward with all backward and thin forward with fat
backward, then deletes its fat tuples. The value's size is counted here by
the pieces Corollary H's proof names, at each `v`:
- the first level, `v`'s live tuples on both sides;
- the second level, the live two-step paths from them (Lemma D);
- the fat side's meeting edges: out of the fat forward two-step values
  (Lemma E) and into the fat backward ones (Lemma F), which also bound
  the meeting values at their ends;
- the first product's backward meeting edges, from its meeting values
  into the values behind fat starts (Lemma F) and behind thin starts
  (Theorem G);
- the second product's forward meeting edges, out of the values ahead of
  thin forward starts into its meeting values (Theorem G's mirror);
and once, the all-thin remainder's 3-paths. With `D` bounding the degree
of every thin start, the total is at most
`2 N + 10 w N + 23 w^2 N + 4 w D N`, so `O(w^2 N)` at degree `O(w)`.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

variable {V : Type*} [LinearOrder V] [Fintype V] {w : ℕ}
variable (G : ChainGraph V (ZMod 6) w)

/-- The meeting values of `v`'s fat-backward side. -/
noncomputable def meetBack (pos : V → ℕ) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun z => ∃ x4 ∈ G.BF2 pos v, (z, x4) ∈ G.live pos v)

/-- The size of the fat-thin value, by the pieces of Corollary H's proof. -/
noncomputable def fatThinSize (pos : V → ℕ) : ℕ :=
  (∑ v, ((G.live pos v).filter (fun e => e.1 = v)).card)
  + (∑ v, ((G.live pos v).filter (fun e => e.2 = v)).card)
  + (∑ v, ∑ e ∈ (G.live pos v).filter (fun e => e.1 = v),
      ((G.live pos v).filter (fun e' => e'.1 = e.2)).card)
  + (∑ v, ∑ e ∈ (G.live pos v).filter (fun e => e.2 = v),
      ((G.live pos v).filter (fun e' => e'.2 = e.1)).card)
  + (∑ v, ∑ y2 ∈ G.FF2 pos v, ((G.live pos v).filter (fun e => e.1 = y2)).card)
  + (∑ v, ∑ x4 ∈ G.BF2 pos v, ((G.live pos v).filter (fun e => e.2 = x4)).card)
  + (∑ v, ∑ x4 ∈ G.BF2 pos v, G.rcount pos v (G.meet pos v) x4)
  + (∑ v, ∑ x4 ∈ G.behindThin pos v, G.rcount pos v (G.meet pos v) x4)
  + (∑ v, ∑ y2 ∈ G.aheadThin pos v, G.rcountOut pos v (G.meetBack pos v) y2)
  + G.thinPaths.card

/-- Corollary H: with `D` bounding the in-degree of every thin backward
start and the out-degree of every thin forward start, the fat-thin value
has size at most `2 N + 10 w N + 23 w^2 N + 4 w D N`. -/
theorem corollaryH (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u) (hloop : ∀ e ∈ G.E, e.1 ≠ e.2)
    (dom : V → ZMod 6) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (hrel : ∀ e ∈ G.E, ∀ e' ∈ G.E, dom e.1 = dom e'.1 → G.rel e = G.rel e')
    (D : ℕ) (hDin : ∀ v, ∀ e ∈ G.thinIn pos v, G.indeg e.1 ≤ D)
    (hDout : ∀ v, ∀ e ∈ G.thinOut pos v, G.outdeg e.2 ≤ D) :
    G.fatThinSize pos
      ≤ 2 * G.E.card + 10 * w * G.E.card + 23 * w ^ 2 * G.E.card + 4 * w * D * G.E.card := by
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
  have s8 := G.theoremG_bound pos hpos hdeg hloop D hDin (G.meet pos)
  have s9 := G.theoremG_forward_bound pos hpos hdeg hloop D hDout (G.meetBack pos)
  have s10 := G.thin_paths_card_le
  unfold fatThinSize
  linarith

/-- Corollary H at bounded degree: if every value has degree at most `Δ`,
the fat-thin value has size at most `2 N + 10 w N + 23 w^2 N + 4 w Δ N`,
so `O(w^2 N)` when `Δ` is `O(w)`. -/
theorem corollaryH_degree (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u) (hloop : ∀ e ∈ G.E, e.1 ≠ e.2)
    (dom : V → ZMod 6) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (hrel : ∀ e ∈ G.E, ∀ e' ∈ G.E, dom e.1 = dom e'.1 → G.rel e = G.rel e')
    (Δ : ℕ) (hΔ : ∀ x, G.deg x ≤ Δ) :
    G.fatThinSize pos
      ≤ 2 * G.E.card + 10 * w * G.E.card + 23 * w ^ 2 * G.E.card + 4 * w * Δ * G.E.card :=
  G.corollaryH pos hpos hdeg hloop dom hdom hrel Δ
    (fun _ e _ => le_trans (Nat.le_add_left (G.indeg e.1) (G.outdeg e.1)) (hΔ e.1))
    (fun _ e _ => le_trans (Nat.le_add_right (G.outdeg e.2) (G.indeg e.2)) (hΔ e.2))

end ChainGraph

end BaseMonoidLattice
