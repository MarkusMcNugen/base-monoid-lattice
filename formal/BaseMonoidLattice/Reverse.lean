/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.LemmaE

/-!
# The relations read backward, and Lemma F

`ChainGraph.reverse` swaps every tuple. A chain read backward is a chain,
a tuple is fat at a value in the reverse exactly when its swap is fat
there, and degrees are unchanged, so the live tuples and the processing
order carry over. Lemma F (fat backward starts) is Lemma E on the reverse,
with the domains numbered backward.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

variable {V : Type*} [LinearOrder V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

/-- The relations read backward. -/
def reverse : ChainGraph V ι w where
  E := G.E.image Prod.swap
  rel := fun e => G.rel e.swap
  chainOf := fun e => G.chainOf e.swap
  isChain := by
    intro r c x hx y hy
    obtain ⟨hxE, hxr, hxc⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyE, hyr, hyc⟩ := Finset.mem_filter.mp hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hxE
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hyE
    have hxr' : G.rel x' = r := by simpa using hxr
    have hxc' : G.chainOf x' = c := by simpa using hxc
    have hyr' : G.rel y' = r := by simpa using hyr
    have hyc' : G.chainOf y' = c := by simpa using hyc
    rcases G.isChain r c x' (Finset.mem_filter.mpr ⟨hx', hxr', hxc'⟩) y'
        (Finset.mem_filter.mpr ⟨hy', hyr', hyc'⟩) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr ⟨h2, h1⟩
  rel_out := by
    intro e he e' he' h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he'
    show G.rel a.swap.swap = G.rel b.swap.swap
    rw [Prod.swap_swap, Prod.swap_swap]
    exact G.rel_in a ha b hb h
  rel_in := by
    intro e he e' he' h
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he'
    show G.rel a.swap.swap = G.rel b.swap.swap
    rw [Prod.swap_swap, Prod.swap_swap]
    exact G.rel_out a ha b hb h
  pass := G.pass.image Prod.swap
  pass_subset := Finset.image_subset_image G.pass_subset

lemma reverse_E : G.reverse.E = G.E.image Prod.swap := rfl

lemma mem_reverse_pass {e : V × V} : e ∈ G.reverse.pass ↔ e.swap ∈ G.pass := by
  change e ∈ G.pass.image Prod.swap ↔ _
  rw [Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rwa [Prod.swap_swap]
  · intro h
    exact ⟨e.swap, h, Prod.swap_swap e⟩

lemma mem_reverse_E {e : V × V} : e ∈ G.reverse.E ↔ e.swap ∈ G.E := by
  rw [reverse_E, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rwa [Prod.swap_swap]
  · intro h
    exact ⟨e.swap, h, Prod.swap_swap e⟩

lemma reverse_E_card : G.reverse.E.card = G.E.card := by
  rw [reverse_E, Finset.card_image_of_injective _ Prod.swap_injective]

lemma reverse_fatOut {e : V × V} : G.reverse.FatOut e ↔ G.FatIn e.swap := by
  constructor
  · rintro ⟨e', he', h1, h2, h3⟩
    exact ⟨e'.swap, G.mem_reverse_E.mp he', h1, h2, h3⟩
  · rintro ⟨a, ha, h1, h2, h3⟩
    refine ⟨a.swap, G.mem_reverse_E.mpr (by rwa [Prod.swap_swap]), h1, h2, ?_⟩
    change G.chainOf a.swap.swap = G.chainOf e.swap
    rw [Prod.swap_swap]
    exact h3

lemma reverse_fatIn {e : V × V} : G.reverse.FatIn e ↔ G.FatOut e.swap := by
  constructor
  · rintro ⟨e', he', h1, h2, h3⟩
    exact ⟨e'.swap, G.mem_reverse_E.mp he', h1, h2, h3⟩
  · rintro ⟨a, ha, h1, h2, h3⟩
    refine ⟨a.swap, G.mem_reverse_E.mpr (by rwa [Prod.swap_swap]), h1, h2, ?_⟩
    change G.chainOf a.swap.swap = G.chainOf e.swap
    rw [Prod.swap_swap]
    exact h3

lemma reverse_fatAt {u : V} {e : V × V} : G.reverse.FatAt u e ↔ G.FatAt u e.swap := by
  change (e.1 = u ∧ G.reverse.FatOut e) ∨ (e.2 = u ∧ G.reverse.FatIn e) ↔
    (e.2 = u ∧ G.FatOut e.swap) ∨ (e.1 = u ∧ G.FatIn e.swap)
  rw [G.reverse_fatOut, G.reverse_fatIn]
  exact or_comm

lemma mem_reverse_live {pos : V → ℕ} {v : V} {e : V × V} :
    e ∈ G.reverse.live pos v ↔ e.swap ∈ G.live pos v := by
  rw [G.reverse.mem_live, G.mem_live, G.mem_reverse_pass]
  simp only [G.reverse_fatAt]

lemma reverse_live (pos : V → ℕ) (v : V) :
    G.reverse.live pos v = (G.live pos v).image Prod.swap := by
  ext e
  rw [G.mem_reverse_live, Finset.mem_image]
  constructor
  · intro h
    exact ⟨e.swap, h, Prod.swap_swap e⟩
  · rintro ⟨a, ha, rfl⟩
    rwa [Prod.swap_swap]

/-- A set of tuples read backward keeps its count of tuples into a value
as tuples out of it. -/
lemma card_filter_image_swap_fst (L : Finset (V × V)) (x : V) :
    ((L.image Prod.swap).filter (fun e => e.1 = x)).card = (L.filter (fun e => e.2 = x)).card := by
  rw [Finset.filter_image, Finset.card_image_of_injective _ Prod.swap_injective]
  rfl

lemma card_filter_image_swap_snd (L : Finset (V × V)) (x : V) :
    ((L.image Prod.swap).filter (fun e => e.2 = x)).card = (L.filter (fun e => e.1 = x)).card := by
  rw [Finset.filter_image, Finset.card_image_of_injective _ Prod.swap_injective]
  rfl

lemma reverse_outdeg (x : V) : G.reverse.outdeg x = G.indeg x :=
  card_filter_image_swap_fst G.E x

lemma reverse_indeg (x : V) : G.reverse.indeg x = G.outdeg x :=
  card_filter_image_swap_snd G.E x

lemma reverse_deg (x : V) : G.reverse.deg x = G.deg x := by
  unfold deg
  rw [G.reverse_outdeg, G.reverse_indeg, Nat.add_comm]

end ChainGraph

namespace ChainGraph

variable {V : Type*} [LinearOrder V] [Fintype V] {w : ℕ}
variable (G : ChainGraph V (ZMod 6) w)

/-- `BF2 v`: the values reached backward by live paths `x4, x5, v` whose
last tuple is fat at `v`. -/
noncomputable def BF2 (pos : V → ℕ) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter
    (fun x4 => ∃ x5, (x5, v) ∈ G.live pos v ∧ G.FatIn (x5, v) ∧ (x4, x5) ∈ G.live pos v)

lemma mem_BF2 {pos : V → ℕ} {v x4 : V} :
    x4 ∈ G.BF2 pos v ↔
      ∃ x5, (x5, v) ∈ G.live pos v ∧ G.FatIn (x5, v) ∧ (x4, x5) ∈ G.live pos v := by
  classical
  unfold BF2
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma reverse_FF2 (pos : V → ℕ) (v : V) : G.reverse.FF2 pos v = G.BF2 pos v := by
  ext x4
  rw [G.reverse.mem_FF2, G.mem_BF2]
  constructor
  · rintro ⟨y1, h1, h2, h3⟩
    exact ⟨y1, G.mem_reverse_live.mp h1, G.reverse_fatOut.mp h2, G.mem_reverse_live.mp h3⟩
  · rintro ⟨x5, h1, h2, h3⟩
    exact ⟨x5, G.mem_reverse_live.mpr h1, G.reverse_fatOut.mpr h2, G.mem_reverse_live.mpr h3⟩

/-- Lemma F (fat backward starts): the live in-degrees of the values two
steps behind `v` along a last tuple fat at `v` sum to at most `4 w^2 N`. -/
theorem lemmaF (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u)
    (dom : V → ZMod 6) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (hrel : ∀ e ∈ G.E, ∀ e' ∈ G.E, dom e.1 = dom e'.1 → G.rel e = G.rel e') :
    ∑ v, ∑ x4 ∈ G.BF2 pos v, ((G.live pos v).filter (fun e => e.2 = x4)).card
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
  have h := G.reverse.lemmaE pos hpos hdeg' (fun x => -dom x) hdom' hrel'
  rw [G.reverse_E_card] at h
  calc ∑ v, ∑ x4 ∈ G.BF2 pos v, ((G.live pos v).filter (fun e => e.2 = x4)).card
      = ∑ v, ∑ x4 ∈ G.reverse.FF2 pos v,
          ((G.reverse.live pos v).filter (fun e => e.1 = x4)).card := by
        apply Finset.sum_congr rfl
        intro v _
        rw [G.reverse_FF2]
        apply Finset.sum_congr rfl
        intro x4 _
        rw [G.reverse_live, card_filter_image_swap_fst]
    _ ≤ 4 * w ^ 2 * G.E.card := h

end ChainGraph

end BaseMonoidLattice
