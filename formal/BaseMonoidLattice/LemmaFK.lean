/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.LemmaEK
public import BaseMonoidLattice.Reverse

/-!
# Lemma F for cycles of every length

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^⌈(k-2)/2⌉`. `Reverse.lean` proves Lemma F, the backward mirror of Lemma E, for the hexagon's
six domains; this file proves it over `k ≥ 3` domains `ZMod k` and any relation names, as Lemma E
over every `k` (`LemmaEK.lean`) read on the relations backward.

`BF2K v` holds the values reached backward by live paths `x4, x5, v` whose last tuple is fat at `v`
(`reverse_FF2K`: the reversed graph's `FF2K`). Lemma F (`lemmaFK`): over a processing order
non-increasing in degree, the live in-degrees of the fat backward two-step values sum to at most
`4 w^2 N`.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

variable {V : Type*} [LinearOrder V] [Fintype V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

/-- `BF2K v`: the values reached backward by live paths `x4, x5, v` whose last tuple is fat at
`v`. -/
noncomputable def BF2K (pos : V → ℕ) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter
    (fun x4 => ∃ x5, (x5, v) ∈ G.live pos v ∧ G.FatIn (x5, v) ∧ (x4, x5) ∈ G.live pos v)

lemma mem_BF2K {pos : V → ℕ} {v x4 : V} :
    x4 ∈ G.BF2K pos v ↔
      ∃ x5, (x5, v) ∈ G.live pos v ∧ G.FatIn (x5, v) ∧ (x4, x5) ∈ G.live pos v := by
  classical
  unfold BF2K
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma reverse_FF2K (pos : V → ℕ) (v : V) : G.reverse.FF2K pos v = G.BF2K pos v := by
  ext x4
  rw [G.reverse.mem_FF2K, G.mem_BF2K]
  constructor
  · rintro ⟨y1, h1, h2, h3⟩
    exact ⟨y1, G.mem_reverse_live.mp h1, G.reverse_fatOut.mp h2, G.mem_reverse_live.mp h3⟩
  · rintro ⟨x5, h1, h2, h3⟩
    exact ⟨x5, G.mem_reverse_live.mpr h1, G.reverse_fatOut.mpr h2, G.mem_reverse_live.mpr h3⟩

/-- Lemma F over `k ≥ 3` domains: the live in-degrees of the values two steps behind `v` along a
last tuple fat at `v` sum to at most `4 w^2 N`. -/
theorem lemmaFK (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u) {k : ℕ} (hk : 3 ≤ k)
    (dom : V → ZMod k) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (hrel : ∀ e ∈ G.E, ∀ e' ∈ G.E, dom e.1 = dom e'.1 → G.rel e = G.rel e') :
    ∑ v, ∑ x4 ∈ G.BF2K pos v, ((G.live pos v).filter (fun e => e.2 = x4)).card
      ≤ 4 * w ^ 2 * G.E.card := by
  have hdeg' : ∀ u v, pos u < pos v → G.reverse.deg v ≤ G.reverse.deg u := by
    intro u v h
    rw [G.reverse_deg, G.reverse_deg]
    exact hdeg u v h
  have hdom' : ∀ e ∈ G.reverse.E, -dom e.2 = -dom e.1 + 1 := by
    intro e he
    have h := hdom _ (G.mem_reverse_E.mp he)
    have h' : dom e.1 = dom e.2 + 1 := h
    rw [h']
    ring
  have hrel' : ∀ e ∈ G.reverse.E, ∀ e' ∈ G.reverse.E, -dom e.1 = -dom e'.1 →
      G.reverse.rel e = G.reverse.rel e' := by
    intro e he e' he' h
    have h1 : dom e.1 = dom e'.1 := neg_inj.mp h
    have ha := hdom _ (G.mem_reverse_E.mp he)
    have hb := hdom _ (G.mem_reverse_E.mp he')
    have ha' : dom e.1 = dom e.2 + 1 := ha
    have hb' : dom e'.1 = dom e'.2 + 1 := hb
    have h2 : dom e.2 = dom e'.2 := add_right_cancel (ha'.symm.trans (h1.trans hb'))
    exact hrel _ (G.mem_reverse_E.mp he) _ (G.mem_reverse_E.mp he') h2
  have h := G.reverse.lemmaEK pos hpos hdeg' hk (fun x => -dom x) hdom' hrel'
  rw [G.reverse_E_card] at h
  calc ∑ v, ∑ x4 ∈ G.BF2K pos v, ((G.live pos v).filter (fun e => e.2 = x4)).card
      = ∑ v, ∑ x4 ∈ G.reverse.FF2K pos v,
          ((G.reverse.live pos v).filter (fun e => e.1 = x4)).card := by
        apply Finset.sum_congr rfl
        intro v _
        rw [G.reverse_FF2K]
        apply Finset.sum_congr rfl
        intro x4 _
        rw [G.reverse_live, card_filter_image_swap_fst]
    _ ≤ 4 * w ^ 2 * G.E.card := h

end ChainGraph

end BaseMonoidLattice
