/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.O2Tree

/-!
# The start-keyed tree's `log w` is reached on R16's staggered variant

`docs/MULTI_BASE_LATTICE.md`, O2: keeping each start-set node as a persistent balanced tree of
depth `k` turns O2's position count into a value costing `O(w^2 N log w)`; the upper bound lives in
`O2Tree.lean` (`sweep_tree_nodes_le`, `sum_sweep_tree_nodes_le`). On the staggered variant every
holder's pattern is new, so the `log w` factor is reached: this file carries the matching lower
bound.

The core is a counting injection. If a sweep has `S` marked positions, each carrying a leaf whose
value occurs among the marked versions only there, then the `k + 1` nodes on that leaf's root path
all carry the value, so they are distinct across levels and across `S`: the sweep's distinct nodes
number at least `(k + 1) |S|`.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

section TreeLower

variable {α : Type*} [DecidableEq α]

/-- If each marked position `t ∈ S` carries a leaf `leaf t < 2 ^ k` whose value `vs t (leaf t)`
occurs, among the marked versions, only at `t`, the sweep's distinct nodes number at least
`(k + 1) |S|`: the leaf sits under one node per level `0 ≤ j ≤ k`, each node's content holds the
value, and the value fixes `t`, so the `(k + 1) |S|` nodes `(j, leaf t / 2 ^ (k - j), content)` are
distinct. -/
lemma card_sweep_nodes_ge (k : ℕ) (S : Finset ℕ) (vs : ℕ → ℕ → α) (leaf : ℕ → ℕ)
    (hleaf : ∀ t ∈ S, leaf t < 2 ^ k)
    (huniq : ∀ t ∈ S, ∀ t' ∈ S, ∀ m, vs t' m = vs t (leaf t) → t' = t) :
    (k + 1) * S.card ≤ (S.biUnion (fun t => treeNodes k (vs t))).card := by
  classical
  have hmem : ∀ p ∈ S ×ˢ Finset.range (k + 1),
      (p.2, leaf p.1 / 2 ^ (k - p.2), nodeContent k (vs p.1) p.2 (leaf p.1 / 2 ^ (k - p.2))) ∈
        S.biUnion (fun t => treeNodes k (vs t)) := by
    intro p hp
    rw [Finset.mem_product, Finset.mem_range] at hp
    rw [Finset.mem_biUnion]
    refine ⟨p.1, hp.1, ?_⟩
    unfold treeNodes
    apply Finset.mem_image.mpr
    refine ⟨(p.2, leaf p.1 / 2 ^ (k - p.2)), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hp.2, Finset.mem_range.mpr ?_⟩, ?_⟩, rfl⟩
    · exact lt_of_le_of_lt (Nat.div_le_self _ _) (hleaf p.1 hp.1)
    · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add,
        show p.2 + (k - p.2) = k from by omega]
      exact hleaf p.1 hp.1
  have hinj : Set.InjOn (fun (p : ℕ × ℕ) => (p.2, leaf p.1 / 2 ^ (k - p.2),
      nodeContent k (vs p.1) p.2 (leaf p.1 / 2 ^ (k - p.2))))
      (S ×ˢ Finset.range (k + 1) : Finset (ℕ × ℕ)) := by
    intro p hp q hq heq
    rw [Finset.mem_coe, Finset.mem_product] at hp hq
    have hj : p.2 = q.2 := congrArg Prod.fst heq
    have hc : nodeContent k (vs p.1) p.2 (leaf p.1 / 2 ^ (k - p.2)) =
        nodeContent k (vs q.1) q.2 (leaf q.1 / 2 ^ (k - q.2)) := congrArg (fun x => x.2.2) heq
    have hvL : vs p.1 (leaf p.1) ∈ nodeContent k (vs p.1) p.2 (leaf p.1 / 2 ^ (k - p.2)) := by
      unfold nodeContent
      apply List.mem_map.mpr
      refine ⟨leaf p.1 % 2 ^ (k - p.2),
        List.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)), ?_⟩
      congr 1
      rw [Nat.mul_comm]
      exact Nat.div_add_mod _ _
    rw [hc] at hvL
    unfold nodeContent at hvL
    obtain ⟨m, -, hrv⟩ := List.mem_map.mp hvL
    exact Prod.ext (huniq p.1 hp.1 q.1 hq.1 _ hrv).symm hj
  calc (k + 1) * S.card = (S ×ˢ Finset.range (k + 1)).card := by
        rw [Finset.card_product, Finset.card_range, Nat.mul_comm]
    _ ≤ (S.biUnion (fun t => treeNodes k (vs t))).card :=
        Finset.card_le_card_of_injOn _ hmem hinj

end TreeLower

namespace ChainGraph

variable {V : Type*} [LinearOrder V] [Fintype V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

/-- The lower bound matching `sum_sweep_tree_nodes_le`: when each meeting value `z` carries marked
positions `Smk z` whose chosen leaf `lf z t < 2 ^ k` holds a pattern no other marked position of
`z` repeats, the stored tree nodes number at least `(k + 1) ∑_z |Smk z|`. With the marked
positions as many as the run boundaries, `Θ(w^2 N)` of them, the depth `k + 1 = Θ(log w)`
multiplies the position count in full, so the `O(w^2 N log w)` of `sum_sweep_tree_nodes_le` is
reached: hash-consing shares nothing more when every holder's pattern is new. -/
theorem sum_sweep_tree_nodes_ge (C : Fin w → Finset (V × V)) (k : ℕ) (pos : ℕ → V) (n : ℕ)
    (Smk : V → Finset ℕ) (lf : V → ℕ → ℕ) (hSsub : ∀ z, Smk z ⊆ Finset.range (n + 1))
    (hleaf : ∀ z, ∀ t ∈ Smk z, lf z t < 2 ^ k)
    (huniq : ∀ z, ∀ t ∈ Smk z, ∀ t' ∈ Smk z, ∀ m,
      leafVersion (fun (b : Fin w) (x5 u : V) => InSpan (C b) x5 u)
          (fun _ => (Finset.univ : Finset V).filter (fun x5 => z ∈ G.Zrest x5)) (pos t') m =
        leafVersion (fun (b : Fin w) (x5 u : V) => InSpan (C b) x5 u)
          (fun _ => (Finset.univ : Finset V).filter (fun x5 => z ∈ G.Zrest x5)) (pos t) (lf z t) →
        t' = t) :
    (k + 1) * ∑ z, (Smk z).card ≤
      ∑ z, ((Finset.range (n + 1)).biUnion (fun t => treeNodes k
        (leafVersion (fun (b : Fin w) (x5 u : V) => InSpan (C b) x5 u)
          (fun _ => (Finset.univ : Finset V).filter (fun x5 => z ∈ G.Zrest x5))
          (pos t)))).card := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  refine le_trans (card_sweep_nodes_ge k (Smk z)
    (fun t => leafVersion (fun (b : Fin w) (x5 u : V) => InSpan (C b) x5 u)
      (fun _ => (Finset.univ : Finset V).filter (fun x5 => z ∈ G.Zrest x5)) (pos t)) (lf z)
    (hleaf z) (huniq z)) (Finset.card_le_card ?_)
  intro x hx
  rw [Finset.mem_biUnion] at hx ⊢
  obtain ⟨t, ht, hxt⟩ := hx
  exact ⟨t, hSsub z ht, hxt⟩

end ChainGraph

end BaseMonoidLattice
