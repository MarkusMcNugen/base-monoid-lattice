/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.O2Split

/-!
# O2: the start-set node as a persistent balanced tree

`docs/MULTI_BASE_LATTICE.md`, O2. Kept as a balanced binary tree of depth `k` over its leaves, one
leaf per chain, a meeting value's start-set node changes at a run boundary in one leaf, and its
versions share every node whose leaves did not change: a version differing from the one before in
the leaves `L` adds at most `|L| (k + 1)` nodes. Along `X0` one chain's leaf changes only where a
run of that chain begins or ends, at most twice per run, so a meeting value's versions store at
most `(k + 1) 2^k` nodes for the first and `2 (k + 1)` per run after. Over the meeting values, with
`2^k` the least power of two at or above `w`, that is `O(w^2 N log w)` beside `O(w log w)` per
value for the first versions.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

section Tree

variable {α : Type*} [DecidableEq α]

/-- The leaves under node `i` of level `j` of a binary tree of depth `k`, read in the version
`f`. -/
def nodeContent (k : ℕ) (f : ℕ → α) (j i : ℕ) : List α :=
  (List.range (2 ^ (k - j))).map (fun r => f (i * 2 ^ (k - j) + r))

/-- A version's nodes, one per level `j ≤ k` and position `i < 2^j`, keyed by level, position and
content as hash-consing stores them. -/
def treeNodes (k : ℕ) (f : ℕ → α) : Finset (ℕ × ℕ × List α) :=
  ((Finset.range (k + 1) ×ˢ Finset.range (2 ^ k)).filter (fun p => p.2 < 2 ^ p.1)).image
    (fun p => (p.1, p.2, nodeContent k f p.1 p.2))

omit [DecidableEq α] in
/-- A node over none of the changed leaves keeps its content. -/
lemma nodeContent_eq {k : ℕ} {f g : ℕ → α} {L : Finset ℕ} (hfg : ∀ m ∉ L, g m = f m) {j i : ℕ}
    (hi : ∀ ℓ ∈ L, ℓ / 2 ^ (k - j) ≠ i) : nodeContent k g j i = nodeContent k f j i := by
  unfold nodeContent
  apply List.map_congr_left
  intro r hr
  apply hfg
  intro hmem
  apply hi _ hmem
  have hr' := List.mem_range.mp hr
  have hpos : 0 < 2 ^ (k - j) := Nat.two_pow_pos _
  rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt hr', Nat.add_zero]

/-- A version has at most `(k + 1) 2^k` nodes. -/
lemma card_treeNodes_le (k : ℕ) (f : ℕ → α) : (treeNodes k f).card ≤ (k + 1) * 2 ^ k := by
  unfold treeNodes
  calc _ ≤ ((Finset.range (k + 1) ×ˢ Finset.range (2 ^ k)).filter
          (fun p => p.2 < 2 ^ p.1)).card := Finset.card_image_le
    _ ≤ (Finset.range (k + 1) ×ˢ Finset.range (2 ^ k)).card := Finset.card_filter_le _ _
    _ = (k + 1) * 2 ^ k := by rw [Finset.card_product, Finset.card_range, Finset.card_range]

/-- A version differing from `f` only in the leaves `L` adds at most `|L| (k + 1)` nodes: those
over a changed leaf, one per level. -/
theorem card_new_nodes_le (k : ℕ) {f g : ℕ → α} {L : Finset ℕ} (hfg : ∀ m ∉ L, g m = f m) :
    (treeNodes k g \ treeNodes k f).card ≤ L.card * (k + 1) := by
  classical
  have hsub : treeNodes k g \ treeNodes k f ⊆
      L.biUnion (fun ℓ => (Finset.range (k + 1)).image
        (fun j => (j, ℓ / 2 ^ (k - j), nodeContent k g j (ℓ / 2 ^ (k - j))))) := by
    intro x hx
    obtain ⟨hxg, hxf⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hxg
    obtain ⟨hpr, _⟩ := Finset.mem_filter.mp hp
    by_cases hcov : ∃ ℓ ∈ L, ℓ / 2 ^ (k - p.1) = p.2
    · obtain ⟨ℓ, hℓ, hℓi⟩ := hcov
      refine Finset.mem_biUnion.mpr ⟨ℓ, hℓ, Finset.mem_image.mpr ⟨p.1, ?_, ?_⟩⟩
      · exact Finset.mem_range.mpr (Finset.mem_range.mp (Finset.mem_product.mp hpr).1)
      · rw [hℓi]
    · simp only [not_exists, not_and] at hcov
      exact absurd (Finset.mem_image.mpr ⟨p, hp, by rw [nodeContent_eq hfg hcov]⟩) hxf
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ ℓ ∈ L, ((Finset.range (k + 1)).image (fun j => (j, ℓ / 2 ^ (k - j),
          nodeContent k g j (ℓ / 2 ^ (k - j))))).card := Finset.card_biUnion_le
    _ ≤ ∑ _ℓ ∈ L, (k + 1) :=
        Finset.sum_le_sum (fun ℓ _ => le_trans Finset.card_image_le (Finset.card_range _).le)
    _ = L.card * (k + 1) := by rw [Finset.sum_const, smul_eq_mul]

/-- Versions `vs 0, ..., vs T`, each differing from the one before only in the leaves `L t`, store
at most the first version's nodes plus `k + 1` per changed leaf. -/
theorem card_versions_nodes_le (k T : ℕ) (vs : ℕ → ℕ → α) (L : ℕ → Finset ℕ)
    (hstep : ∀ t < T, ∀ m ∉ L t, vs (t + 1) m = vs t m) :
    ((Finset.range (T + 1)).biUnion (fun t => treeNodes k (vs t))).card ≤
      (treeNodes k (vs 0)).card + (k + 1) * ∑ t ∈ Finset.range T, (L t).card := by
  induction T with
  | zero => simp
  | succ T ih =>
    have ih' := ih (fun t ht => hstep t (Nat.lt_succ_of_lt ht))
    have hnew := card_new_nodes_le k (hstep T (Nat.lt_succ_self T))
    have hsub : treeNodes k (vs (T + 1)) \
        (Finset.range (T + 1)).biUnion (fun t => treeNodes k (vs t)) ⊆
        treeNodes k (vs (T + 1)) \ treeNodes k (vs T) :=
      Finset.sdiff_subset_sdiff (Finset.Subset.refl _)
        (Finset.subset_biUnion_of_mem (fun t => treeNodes k (vs t))
          (Finset.mem_range.mpr (Nat.lt_succ_self T)))
    have hcard : (treeNodes k (vs (T + 1)) ∪
        (Finset.range (T + 1)).biUnion (fun t => treeNodes k (vs t))).card ≤
        ((Finset.range (T + 1)).biUnion (fun t => treeNodes k (vs t))).card +
          (treeNodes k (vs (T + 1)) \
            (Finset.range (T + 1)).biUnion (fun t => treeNodes k (vs t))).card := by
      rw [Finset.union_comm, ← Finset.union_sdiff_self_eq_union]
      exact Finset.card_union_le _ _
    have hs := Finset.card_le_card hsub
    rw [Finset.range_add_one (n := T + 1), Finset.biUnion_insert, Finset.sum_range_succ,
      Nat.mul_add]
    rw [Nat.mul_comm] at hnew
    omega

end Tree

/-- A monotone sequence of naturals strictly increases at most `g n - g 0` times before `n`. -/
lemma card_increases_le (g : ℕ → ℕ) : ∀ n, (∀ t < n, g t ≤ g (t + 1)) →
    ((Finset.range n).filter (fun t => g t < g (t + 1))).card + g 0 ≤ g n := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hmono
    have ih' := ih (fun t ht => hmono t (Nat.lt_succ_of_lt ht))
    have hn := hmono n (Nat.lt_succ_self n)
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · have := Finset.card_insert_le n ((Finset.range n).filter (fun t => g t < g (t + 1)))
      omega
    · omega

section Sweep

variable {ι P : Type*} [DecidableEq ι] [LinearOrder P] (mem : ι → P → Prop)
  [∀ i u, Decidable (mem i u)]

/-- Along positions of `U` taken in order, the pattern of convex members changes at most
`2 |A|` times. -/
theorem card_pattern_changes_le (A : Finset ι) (U : Finset P)
    (hconv : ∀ i u1 u2 u, mem i u1 → mem i u2 → u1 ≤ u → u ≤ u2 → mem i u)
    (pos : ℕ → P) (n : ℕ) (hpos : ∀ t ≤ n, pos t ∈ U) (hmono : ∀ t < n, pos t ≤ pos (t + 1)) :
    ((Finset.range n).filter
      (fun t => patternAt A mem (pos (t + 1)) ≠ patternAt A mem (pos t))).card ≤ 2 * A.card := by
  have hinc := card_increases_le (fun t => sweepIndex A mem U (pos t)) n
    (fun t ht => sweepIndex_mono hconv (hmono t ht))
  beta_reduce at hinc
  have hsub : (Finset.range n).filter
      (fun t => patternAt A mem (pos (t + 1)) ≠ patternAt A mem (pos t)) ⊆
      (Finset.range n).filter (fun t => sweepIndex A mem U (pos t) <
        sweepIndex A mem U (pos (t + 1))) := by
    intro t ht
    obtain ⟨htr, hne⟩ := Finset.mem_filter.mp ht
    have htn := Finset.mem_range.mp htr
    refine Finset.mem_filter.mpr ⟨htr, lt_of_le_of_ne (sweepIndex_mono hconv (hmono t htn)) ?_⟩
    intro heq
    exact hne (patternAt_eq_of_sweepIndex_eq hconv (hpos (t + 1) htn) (hpos t (le_of_lt htn))
      heq.symm)
  have hle := sweepIndex_le (A := A) (mem := mem) (U := U) (pos n)
  have := Finset.card_le_card hsub
  omega

end Sweep

section Leaves

variable {ι P : Type*} [DecidableEq ι] [LinearOrder P] {w : ℕ} (mem : Fin w → ι → P → Prop)
  [∀ b i u, Decidable (mem b i u)]

/-- The leaves of a start-set node at a position: leaf `m < w` holds chain `m`'s pattern. -/
def leafVersion (A : Fin w → Finset ι) (u : P) (m : ℕ) : Finset ι :=
  if h : m < w then patternAt (A ⟨m, h⟩) (mem ⟨m, h⟩) u else ∅

/-- A start-set node along a sweep of `U` in order, kept as a persistent tree of depth `k` over its
leaves, leaf `b < w` holding chain `b`'s pattern of convex members `A b`: at most `(k + 1) 2^k`
nodes for the first version and `2 (k + 1)` per member after. -/
theorem sweep_tree_nodes_le (A : Fin w → Finset ι) (U : Finset P)
    (hconv : ∀ b i u1 u2 u, mem b i u1 → mem b i u2 → u1 ≤ u → u ≤ u2 → mem b i u) (k : ℕ)
    (pos : ℕ → P) (n : ℕ) (hpos : ∀ t ≤ n, pos t ∈ U) (hmono : ∀ t < n, pos t ≤ pos (t + 1)) :
    ((Finset.range (n + 1)).biUnion (fun t => treeNodes k (leafVersion mem A (pos t)))).card ≤
      (k + 1) * 2 ^ k + (k + 1) * (2 * ∑ b, (A b).card) := by
  classical
  have hstep : ∀ t < n, ∀ m ∉ ((Finset.univ : Finset (Fin w)).filter (fun b =>
      patternAt (A b) (mem b) (pos (t + 1)) ≠ patternAt (A b) (mem b) (pos t))).image Fin.val,
      leafVersion mem A (pos (t + 1)) m = leafVersion mem A (pos t) m := by
    intro t _ m hm
    unfold leafVersion
    by_cases hmw : m < w
    · simp only [hmw, ↓reduceDIte]
      by_contra hne
      exact hm (Finset.mem_image.mpr ⟨⟨m, hmw⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩)
    · simp only [hmw, ↓reduceDIte]
  have h1 := card_versions_nodes_le k n (fun t => leafVersion mem A (pos t))
    (fun t => ((Finset.univ : Finset (Fin w)).filter (fun b =>
      patternAt (A b) (mem b) (pos (t + 1)) ≠ patternAt (A b) (mem b) (pos t))).image Fin.val)
    hstep
  have h2 := card_treeNodes_le k (leafVersion mem A (pos 0))
  have h3 : ∑ t ∈ Finset.range n, (((Finset.univ : Finset (Fin w)).filter (fun b =>
      patternAt (A b) (mem b) (pos (t + 1)) ≠ patternAt (A b) (mem b) (pos t))).image
        Fin.val).card ≤ 2 * ∑ b, (A b).card := by
    calc ∑ t ∈ Finset.range n, (((Finset.univ : Finset (Fin w)).filter (fun b =>
          patternAt (A b) (mem b) (pos (t + 1)) ≠ patternAt (A b) (mem b) (pos t))).image
            Fin.val).card
        ≤ ∑ t ∈ Finset.range n, ((Finset.univ : Finset (Fin w)).filter (fun b =>
            patternAt (A b) (mem b) (pos (t + 1)) ≠ patternAt (A b) (mem b) (pos t))).card :=
          Finset.sum_le_sum (fun t _ => Finset.card_image_le)
      _ = ∑ b, ((Finset.range n).filter (fun t =>
            patternAt (A b) (mem b) (pos (t + 1)) ≠ patternAt (A b) (mem b) (pos t))).card := by
          simp only [Finset.card_filter]
          exact Finset.sum_comm
      _ ≤ ∑ b, 2 * (A b).card := Finset.sum_le_sum (fun b _ =>
            card_pattern_changes_le (mem b) (A b) U (hconv b) pos n hpos hmono)
      _ = 2 * ∑ b, (A b).card := by rw [Finset.mul_sum]
  have h4 := Nat.mul_le_mul_left (k + 1) h3
  omega

end Leaves

namespace ChainGraph

variable {V : Type*} [LinearOrder V] [Fintype V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

/-- O2's start-keyed tree by position: along one sweep of `X0` in order, each meeting value `z`
keeps its start-set node as a persistent tree of depth `k` whose leaf `b` holds the runs of chain
`b` of `R5` reached from `z`; over all meeting values the nodes stored number at most
`|V| (k + 1) 2^k` for the first versions plus `(k + 1) 2 w (w N)`, so `O(w^2 N log w)` when `2^k`
is the least power of two at or above `w`. -/
theorem sum_sweep_tree_nodes_le (C : Fin w → Finset (V × V)) (k : ℕ) (pos : ℕ → V) (n : ℕ)
    (hmono : ∀ t < n, pos t ≤ pos (t + 1)) :
    ∑ z, ((Finset.range (n + 1)).biUnion (fun t => treeNodes k
      (leafVersion (fun (b : Fin w) (x5 u : V) => InSpan (C b) x5 u)
        (fun _ => (Finset.univ : Finset V).filter (fun x5 => z ∈ G.Zrest x5)) (pos t)))).card ≤
      Fintype.card V * ((k + 1) * 2 ^ k) + (k + 1) * (2 * (w * (w * G.E.card))) := by
  have hz : ∀ z, ((Finset.range (n + 1)).biUnion (fun t => treeNodes k
      (leafVersion (fun (b : Fin w) (x5 u : V) => InSpan (C b) x5 u)
        (fun _ => (Finset.univ : Finset V).filter (fun x5 => z ∈ G.Zrest x5)) (pos t)))).card ≤
      (k + 1) * 2 ^ k + (k + 1) * (2 * (w * ((Finset.univ : Finset V).filter
        (fun x5 => z ∈ G.Zrest x5)).card)) := by
    intro z
    have h := sweep_tree_nodes_le (fun (b : Fin w) (x5 u : V) => InSpan (C b) x5 u)
      (fun _ => (Finset.univ : Finset V).filter (fun x5 => z ∈ G.Zrest x5)) Finset.univ
      (fun _ _ _ _ _ h1 h2 hlo hhi => inSpan_conv h1 h2 hlo hhi) k pos n
      (fun t _ => Finset.mem_univ _) hmono
    beta_reduce at h
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
    exact h
  have hZ : ∀ x5, ∑ z : V, (if z ∈ G.Zrest x5 then 1 else 0) = (G.Zrest x5).card := by
    intro x5
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.card_eq_sum_ones]
  have hcount : ∑ z : V, ((Finset.univ : Finset V).filter (fun x5 => z ∈ G.Zrest x5)).card =
      ∑ x5, (G.Zrest x5).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    simp only [hZ]
  have hsum := Finset.sum_le_sum (fun z (_ : z ∈ Finset.univ) => hz z)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, hcount] at hsum
  have hZN := Nat.mul_le_mul_left (k + 1) (Nat.mul_le_mul_left 2
    (Nat.mul_le_mul_left w G.sum_card_Zrest_le))
  omega

end ChainGraph

end BaseMonoidLattice
