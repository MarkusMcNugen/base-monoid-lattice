/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.LemmaA
public import BaseMonoidLattice.ErdosSzekeres

/-!
# Lemma G (product orders)

`docs/MULTI_BASE_LATTICE.md`, appendix: let `n^2` values of one domain be
indexed by the pairs `(i, j)`, `i, j < n`, one relation joining value
`(i, j)` to `a_i` and another joining it to `b_j`, with the `a`s and the
`b`s rising. Then `n ≤ w_a w_b` for the widths of the two relations, so
one of them has width at least `sqrt n`. The proof is the document's:
take the anti-diagonal values `(i, n - 1 - i)` and read `i` along their
domain's order. Where `i` rises, the tuples to the `b`s form an
antichain; where it falls, the tuples to the `a`s do; an antichain meets
each chain of a cover at most once, and Erdős–Szekeres closes it.

A relation's width is the least number of chains covering it, so every
statement here takes an arbitrary cover by chains.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

/-- An antichain inside a relation covered by `w` chains has at most `w`
tuples. -/
theorem antichain_card_le {α β : Type*} [LinearOrder α] [LinearOrder β] {w : ℕ}
    (R : Finset (α × β)) (chains : Fin w → Finset (α × β))
    (hcover : R ⊆ Finset.univ.biUnion chains) (hchains : ∀ i, IsChain' (chains i))
    (A : Finset (α × β)) (hA : A ⊆ R) (hanti : ∀ a ∈ A, ∀ b ∈ A, Comparable a b → a = b) :
    A.card ≤ w := by
  classical
  set F : Fin w → Finset (α × β) := fun i => A.filter (fun a => a ∈ chains i) with hF
  have hsub : A ⊆ Finset.univ.biUnion F := by
    intro a ha
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (hcover (hA ha))
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨ha, hi⟩⟩
  have hone : ∀ i, (F i).card ≤ 1 := by
    intro i
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨haA, hai⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbA, hbi⟩ := Finset.mem_filter.mp hb
    exact hanti a haA b hbA (hchains i a hai b hbi)
  calc A.card ≤ (Finset.univ.biUnion F).card := Finset.card_le_card hsub
    _ ≤ ∑ i, (F i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin w, 1 := Finset.sum_le_sum (fun i _ => hone i)
    _ = w := by simp

/-- A chain read backwards is a chain: a relation and its reverse have the
same width, so either relation of Lemma G may run into the domain. -/
theorem isChain'_image_swap {α β : Type*} [LinearOrder α] [LinearOrder β]
    {C : Finset (α × β)} (hC : IsChain' C) : IsChain' (C.image Prod.swap) := by
  intro x hx y hy
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
  rcases hC p hp q hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h2, h1⟩
  · exact Or.inr ⟨h2, h1⟩

/-- Lemma G. The values `v i j` (`i, j < n`) of one domain are distinct,
`Ra` joins `v i j` to `a i` and `Rb` joins it to `b j`, with `a` and `b`
rising. If `Ra` is covered by `wa` chains and `Rb` by `wb`, then
`n ≤ wa wb`. -/
theorem lemmaG {D A B : Type*} [LinearOrder D] [LinearOrder A] [LinearOrder B] {n wa wb : ℕ}
    (v : Fin n → Fin n → D) (hv : ∀ i j i' j', v i j = v i' j' → i = i' ∧ j = j')
    (a : Fin n → A) (ha : StrictMono a) (b : Fin n → B) (hb : StrictMono b)
    (Ra : Finset (D × A)) (ca : Fin wa → Finset (D × A))
    (hcova : Ra ⊆ Finset.univ.biUnion ca) (hcha : ∀ i, IsChain' (ca i))
    (hRa : ∀ i j, (v i j, a i) ∈ Ra)
    (Rb : Finset (D × B)) (cb : Fin wb → Finset (D × B))
    (hcovb : Rb ⊆ Finset.univ.biUnion cb) (hchb : ∀ i, IsChain' (cb i))
    (hRb : ∀ i j, (v i j, b j) ∈ Rb) :
    n ≤ wa * wb := by
  set u : Fin n → D := fun i => v i i.rev with hu
  have hinjU : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ j ∈ (Finset.univ : Finset (Fin n)),
      u i = u j → i = j := fun i _ j _ h => (hv i i.rev j j.rev h).1
  -- where `i` rises along the domain, the tuples to the `b`s form an antichain
  have hinc : ∀ T ⊆ (Finset.univ : Finset (Fin n)), Rising u T → T.card ≤ wb := by
    intro T _ hrise
    have hinjT : Set.InjOn (fun i => (u i, b i.rev)) T := by
      intro i _ j _ h
      exact (hv i i.rev j j.rev (Prod.mk.inj h).1).1
    rw [← Finset.card_image_of_injOn hinjT]
    apply antichain_card_le Rb cb hcovb hchb
    · intro t ht
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
      exact hRb i i.rev
    · intro x hx y hy hxy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      rcases lt_trichotomy i j with hij | rfl | hij
      · have h1 : u i < u j := hrise i hi j hj hij
        have h2 : b j.rev < b i.rev := hb (Fin.rev_lt_rev.mpr hij)
        rcases hxy with ⟨_, h'⟩ | ⟨h, _⟩
        · exact absurd h' (not_le.mpr h2)
        · exact absurd h (not_le.mpr h1)
      · rfl
      · have h1 : u j < u i := hrise j hj i hi hij
        have h2 : b i.rev < b j.rev := hb (Fin.rev_lt_rev.mpr hij)
        rcases hxy with ⟨h, _⟩ | ⟨_, h'⟩
        · exact absurd h (not_le.mpr h1)
        · exact absurd h' (not_le.mpr h2)
  -- where `i` falls along the domain, the tuples to the `a`s form an antichain
  have hdec : ∀ T ⊆ (Finset.univ : Finset (Fin n)), Falling u T → T.card ≤ wa := by
    intro T _ hfall
    have hinjT : Set.InjOn (fun i => (u i, a i)) T := by
      intro i _ j _ h
      exact (hv i i.rev j j.rev (Prod.mk.inj h).1).1
    rw [← Finset.card_image_of_injOn hinjT]
    apply antichain_card_le Ra ca hcova hcha
    · intro t ht
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
      exact hRa i i.rev
    · intro x hx y hy hxy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      rcases lt_trichotomy i j with hij | rfl | hij
      · have h1 : u j < u i := hfall i hi j hj hij
        have h2 : a i < a j := ha hij
        rcases hxy with ⟨h, _⟩ | ⟨_, h'⟩
        · exact absurd h (not_le.mpr h1)
        · exact absurd h' (not_le.mpr h2)
      · rfl
      · have h1 : u i < u j := hfall j hj i hi hij
        have h2 : a j < a i := ha hij
        rcases hxy with ⟨_, h'⟩ | ⟨h, _⟩
        · exact absurd h' (not_le.mpr h2)
        · exact absurd h (not_le.mpr h1)
  have hES := erdos_szekeres u Finset.univ wb wa hinjU hinc hdec
  rw [Finset.card_univ, Fintype.card_fin] at hES
  rw [Nat.mul_comm]
  exact hES

/-- The width form of Lemma G: one of the two relations has width at
least `sqrt n`. -/
theorem le_max_mul_max {n wa wb : ℕ} (h : n ≤ wa * wb) : n ≤ max wa wb * max wa wb :=
  le_trans h (Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _))

end BaseMonoidLattice
