/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.StartKeyed

/-!
# The opposite-rest value's distinct B contents

`docs/MULTI_BASE_LATTICE.md`, Theorem Q and O5: the opposite-rest value (`startkey_value` of
`tools/multi_base/multi_base_hexagon_startkey.py`, mode 'opposite') is `O(w^2 N)` plus the entries
of its distinct B contents. At each value `v`'s turn, for each forward two-step value `y2` of its
walk from its fat forward starts over the live tuples and each rest start `x5` of `v` (an
in-tuple thin at `v` and fat at `x5`), the node `B(y2, x5)` holds the pairs `(z, R(z, x5))` over
the meeting values `z` after `y2` whose node `R(z, x5)` is not empty. Every node is hash-consed by
content, so `bEntries` sums the sizes of the distinct B contents.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

variable {V : Type*} [LinearOrder V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

/-- The forward two-step values of `v`'s walk over `A` from its fat forward starts. -/
noncomputable def fwdTwo (A : Finset (V × V)) (v : V) : Finset V := by
  classical
  exact fwd1 A ((A.filter (fun e => e.1 = v ∧ G.FatOut e)).image Prod.snd)

lemma mem_fwdTwo {A : Finset (V × V)} {v y1 y2 : V} (h0 : (v, y1) ∈ A)
    (hf : G.FatOut (v, y1)) (h1 : (y1, y2) ∈ A) : y2 ∈ G.fwdTwo A v := by
  classical
  unfold fwdTwo
  exact mem_fwd1.mpr ⟨y1, Finset.mem_image.mpr ⟨(v, y1), Finset.mem_filter.mpr ⟨h0, rfl, hf⟩,
    rfl⟩, h1⟩

/-- `B(y2, x5)` over `A`: the pairs `(z, R(z, x5))` over the meeting values `z` after `y2` with
`R(z, x5)` not empty. -/
noncomputable def bnode (A : Finset (V × V)) (y2 x5 : V) : Finset (V × Finset V) := by
  classical
  exact (((A.filter (fun e => e.1 = y2)).image Prod.snd).filter
    (fun z => (G.rIn A z x5).Nonempty)).image (fun z => (z, G.rIn A z x5))

lemma mem_bnode {A : Finset (V × V)} {y2 x5 z : V} (h1 : (y2, z) ∈ A)
    (h2 : (G.rIn A z x5).Nonempty) : (z, G.rIn A z x5) ∈ G.bnode A y2 x5 := by
  classical
  unfold bnode
  exact Finset.mem_image.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
    ⟨(y2, z), Finset.mem_filter.mpr ⟨h1, rfl⟩, rfl⟩, h2⟩, rfl⟩

lemma of_mem_bnode {A : Finset (V × V)} {y2 x5 : V} {p : V × Finset V}
    (hp : p ∈ G.bnode A y2 x5) : (y2, p.1) ∈ A ∧ p.2 = G.rIn A p.1 x5 := by
  classical
  unfold bnode at hp
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨hz1, -⟩ := Finset.mem_filter.mp hz
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hz1
  obtain ⟨heA, h1⟩ := Finset.mem_filter.mp he
  have : e = (y2, e.2) := Prod.ext h1 rfl
  exact ⟨this ▸ heA, rfl⟩

/-- `v`'s B contents at its turn. -/
noncomputable def bkeys (pos : V → ℕ) (v : V) : Finset (Finset (V × Finset V)) := by
  classical
  exact ((G.fwdTwo (G.liveAt pos (pos v)) v ×ˢ G.restStarts (G.liveAt pos (pos v)) v).image
    (fun p => G.bnode (G.liveAt pos (pos v)) p.1 p.2)).filter (fun B => B.Nonempty)

lemma mem_bkeys {pos : V → ℕ} {v y2 x5 : V} (hy : y2 ∈ G.fwdTwo (G.liveAt pos (pos v)) v)
    (hx : x5 ∈ G.restStarts (G.liveAt pos (pos v)) v)
    (hne : (G.bnode (G.liveAt pos (pos v)) y2 x5).Nonempty) :
    G.bnode (G.liveAt pos (pos v)) y2 x5 ∈ G.bkeys pos v := by
  classical
  unfold bkeys
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(y2, x5), Finset.mem_product.mpr ⟨hy, hx⟩,
    rfl⟩, hne⟩

/-- The entries of the opposite-rest value's distinct B contents over the values processed in the
order `pos`. -/
noncomputable def bEntries (pos : V → ℕ) : ℕ := by
  classical
  exact ∑ B ∈ G.support.biUnion (G.bkeys pos), B.card

/-- Any set of B contents that values of the support produce is counted. -/
lemma sum_le_bEntries (pos : V → ℕ) (K : Finset (Finset (V × Finset V)))
    (hK : K ⊆ G.support.biUnion (G.bkeys pos)) : ∑ B ∈ K, B.card ≤ G.bEntries pos := by
  classical
  unfold bEntries
  exact Finset.sum_le_sum_of_subset_of_nonneg hK (fun _ _ _ => Nat.zero_le _)

/-- The count exactly, when the support produces exactly the B contents `K`. -/
lemma bEntries_eq (pos : V → ℕ) (K : Finset (Finset (V × Finset V)))
    (hK : G.support.biUnion (G.bkeys pos) = K) : G.bEntries pos = ∑ B ∈ K, B.card := by
  classical
  unfold bEntries
  rw [hK]

/-- A two-step value of `v`'s walk follows a forward start fat at `v`. -/
lemma fat_of_mem_fwdTwo {A : Finset (V × V)} {v y2 : V} (h : y2 ∈ G.fwdTwo A v) :
    ∃ y1, (v, y1) ∈ A ∧ G.FatOut (v, y1) ∧ (y1, y2) ∈ A := by
  classical
  unfold fwdTwo at h
  obtain ⟨y1, hy1, h2⟩ := mem_fwd1.mp h
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hy1
  obtain ⟨hA, h1, hf⟩ := Finset.mem_filter.mp hab
  dsimp only at h1
  subst h1
  exact ⟨b, hA, hf, h2⟩

/-- A pair of a B content has its R node not empty. -/
lemma rIn_nonempty_of_mem_bnode {A : Finset (V × V)} {y2 x5 : V} {p : V × Finset V}
    (hp : p ∈ G.bnode A y2 x5) : (G.rIn A p.1 x5).Nonempty := by
  classical
  unfold bnode at hp
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
  exact (Finset.mem_filter.mp hz).2

/-- A B content of `v` is the node of a two-step value of its walk and one of its rest starts. -/
lemma bnode_of_mem_bkeys {pos : V → ℕ} {v : V} {B : Finset (V × Finset V)}
    (hB : B ∈ G.bkeys pos v) :
    ∃ y2 ∈ G.fwdTwo (G.liveAt pos (pos v)) v, ∃ x5 ∈ G.restStarts (G.liveAt pos (pos v)) v,
      G.bnode (G.liveAt pos (pos v)) y2 x5 = B ∧ B.Nonempty := by
  classical
  unfold bkeys at hB
  obtain ⟨hB, hne⟩ := Finset.mem_filter.mp hB
  obtain ⟨⟨y2, x5⟩, hp, rfl⟩ := Finset.mem_image.mp hB
  obtain ⟨hy, hx⟩ := Finset.mem_product.mp hp
  exact ⟨y2, hy, x5, hx, rfl, hne⟩

end ChainGraph

end BaseMonoidLattice
