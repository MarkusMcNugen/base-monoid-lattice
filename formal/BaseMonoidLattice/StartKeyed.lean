/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.TheoremN
public import BaseMonoidLattice.CheckerSize

/-!
# The start-keyed value's R entries in distinct U contents

`docs/MULTI_BASE_LATTICE.md`, Theorem N and O2: the start-keyed value (`startkey_value` of
`tools/multi_base/multi_base_hexagon_startkey.py`, mode 'start') is `O(w^2 N)` plus the R entries
beyond the first in its distinct U contents. At each value `v`'s turn, for each meeting value `z`
of its walk from its fat forward starts over the live tuples, `U(z)` holds one R entry per rest
start `x5` of `v` (an in-tuple thin at `v` and fat at `x5`) whose node `R(z, x5)`, the `x4`
between them joined thin at `x4`, is not empty. Here each U content is keyed by its meeting value
and its set of such rest starts, a key the checker's contents refine, so the sum below of the
entries beyond the first over distinct keys is at most the checker's count.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

variable {V : Type*} [LinearOrder V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

/-- `R(z, x5)` over the tuples `A`: the `x4` with `(z, x4)` and `(x4, x5)` in `A`, joined thin at
`x4`. -/
noncomputable def rIn (A : Finset (V × V)) (z x5 : V) : Finset V := by
  classical
  exact ((A.filter (fun e => e.1 = z)).image Prod.snd).filter
    (fun x4 => (x4, x5) ∈ A ∧ ¬ G.FatOut (x4, x5))

lemma mem_rIn {A : Finset (V × V)} {z x5 x4 : V} :
    x4 ∈ G.rIn A z x5 ↔ (z, x4) ∈ A ∧ (x4, x5) ∈ A ∧ ¬ G.FatOut (x4, x5) := by
  classical
  unfold rIn
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨e, ⟨he, h1⟩, h2⟩, h3, h4⟩
    have : e = (z, x4) := Prod.ext h1 h2
    subst this
    exact ⟨he, h3, h4⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨(z, x4), ⟨h1, rfl⟩, rfl⟩, h2, h3⟩

/-- `v`'s rest starts over `A`: the sources of its in-tuples thin at `v` and fat at the source. -/
noncomputable def restStarts (A : Finset (V × V)) (v : V) : Finset V := by
  classical
  exact (A.filter (fun e => e.2 = v ∧ ¬ G.FatIn e ∧ G.FatOut e)).image Prod.fst

lemma mem_restStarts {A : Finset (V × V)} {v x5 : V} :
    x5 ∈ G.restStarts A v ↔ (x5, v) ∈ A ∧ ¬ G.FatIn (x5, v) ∧ G.FatOut (x5, v) := by
  classical
  unfold restStarts
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨e, ⟨he, h1, h2, h3⟩, h4⟩
    have : e = (x5, v) := Prod.ext h4 h1
    subst this
    exact ⟨he, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(x5, v), ⟨h1, rfl, h2, h3⟩, rfl⟩

/-- The rest starts of `v` whose R node at `z` is not empty. -/
noncomputable def rset (A : Finset (V × V)) (v z : V) : Finset V := by
  classical
  exact (G.restStarts A v).filter (fun x5 => (G.rIn A z x5).Nonempty)

lemma mem_rset {A : Finset (V × V)} {v z x5 : V} :
    x5 ∈ G.rset A v z ↔ x5 ∈ G.restStarts A v ∧ (G.rIn A z x5).Nonempty := by
  classical
  unfold rset
  rw [Finset.mem_filter]

/-- The meeting values of `v`'s walk over `A` from its fat forward starts. -/
noncomputable def fwdMeet (A : Finset (V × V)) (v : V) : Finset V := by
  classical
  exact fwd1 A (fwd1 A ((A.filter (fun e => e.1 = v ∧ G.FatOut e)).image Prod.snd))

lemma mem_fwdMeet {A : Finset (V × V)} {v z y1 y2 : V} (h0 : (v, y1) ∈ A)
    (hf : G.FatOut (v, y1)) (h1 : (y1, y2) ∈ A) (h2 : (y2, z) ∈ A) : z ∈ G.fwdMeet A v := by
  classical
  unfold fwdMeet
  refine mem_fwd1.mpr ⟨y2, mem_fwd1.mpr ⟨y1, ?_, h1⟩, h2⟩
  exact Finset.mem_image.mpr ⟨(v, y1), Finset.mem_filter.mpr ⟨h0, rfl, hf⟩, rfl⟩

/-- `v`'s U keys at its turn: each meeting value of its walk with its rest starts reaching it,
when there are any. -/
noncomputable def ukeys (pos : V → ℕ) (v : V) : Finset (V × Finset V) := by
  classical
  exact ((G.fwdMeet (G.liveAt pos (pos v)) v).image
    (fun z => (z, G.rset (G.liveAt pos (pos v)) v z))).filter (fun k => k.2.Nonempty)

lemma mem_ukeys {pos : V → ℕ} {v z : V} (hz : z ∈ G.fwdMeet (G.liveAt pos (pos v)) v)
    (hne : (G.rset (G.liveAt pos (pos v)) v z).Nonempty) :
    (z, G.rset (G.liveAt pos (pos v)) v z) ∈ G.ukeys pos v := by
  classical
  unfold ukeys
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨z, hz, rfl⟩, hne⟩

/-- The start-keyed value's R entries beyond the first in its distinct U contents, each content
keyed by its meeting value and its rest starts, over the values processed in the order `pos`. -/
noncomputable def extraDistinct (pos : V → ℕ) : ℕ := by
  classical
  exact ∑ k ∈ G.support.biUnion (G.ukeys pos), (k.2.card - 1)

/-- Any set of keys that every value of the support produces is counted. -/
lemma sum_le_extraDistinct (pos : V → ℕ) (K : Finset (V × Finset V))
    (hK : K ⊆ G.support.biUnion (G.ukeys pos)) :
    ∑ k ∈ K, (k.2.card - 1) ≤ G.extraDistinct pos := by
  classical
  unfold extraDistinct
  exact Finset.sum_le_sum_of_subset_of_nonneg hK (fun _ _ _ => Nat.zero_le _)

/-- A U key of `v` is a meeting value of its walk with its rest starts reaching it. -/
lemma of_mem_ukeys {pos : V → ℕ} {v : V} {k : V × Finset V} (hk : k ∈ G.ukeys pos v) :
    k.1 ∈ G.fwdMeet (G.liveAt pos (pos v)) v ∧ k.2 = G.rset (G.liveAt pos (pos v)) v k.1 := by
  classical
  unfold ukeys at hk
  obtain ⟨hk, -⟩ := Finset.mem_filter.mp hk
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hk
  exact ⟨hz, rfl⟩

/-- The count exactly: keys `K` that the support produces, when every other key it produces has
at most one rest start. -/
lemma extraDistinct_eq (pos : V → ℕ) (K : Finset (V × Finset V))
    (hK : K ⊆ G.support.biUnion (G.ukeys pos))
    (h1 : ∀ k ∈ G.support.biUnion (G.ukeys pos), k ∉ K → k.2.card ≤ 1) :
    G.extraDistinct pos = ∑ k ∈ K, (k.2.card - 1) := by
  classical
  unfold extraDistinct
  exact (Finset.sum_subset hK (fun k hk hkK => by have := h1 k hk hkK; omega)).symm

end ChainGraph

end BaseMonoidLattice
