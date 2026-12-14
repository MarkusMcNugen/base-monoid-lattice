/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.O4Cover

/-!
# O4: case (c) bounded through the width of thin reachability

`docs/MULTI_BASE_LATTICE.md`, O4. A meeting value `z` reaches a rest start `x5` thin when some
`x4` has `(z, x4)` in `R3` and `(x4, x5)` thin at `x4` in a chain of `R4`. Through one chain `C`
of `R3` and one chain `D` of `R4` these pairs form a chain, since thinness makes `x4`'s value in
`D` a monotone function; so over `W3` and `W4` chains the thin reachability has width at most
`W3 W4`. A heavy separated pair `(z, x5)` carries at most `min (indeg z) (holders x5)` holders:
separation injects them into `z`'s in-tuples, and they hold `x5`. Summed by layers, Lemma A on each
layer `{a > k} x {b > k}` bounds the sum over a relation covered by `K` chains of `min (a z) (b x5)`
by `K` times the sums of `a` and `b`. So start-keying's case (c) R part is at most
`W3 W4 (|R2| + |R5|)`.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

section Layers

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- The layers of `n` below `M`: `n` itself when `n <= M`. -/
theorem sum_layers_eq (M n : ℕ) (hn : n ≤ M) :
    ∑ k ∈ Finset.range M, (if k < n then 1 else 0) = n := by
  rw [← Finset.card_filter]
  have h : (Finset.range M).filter (fun k => k < n) = Finset.range n := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [h, Finset.card_range]

/-- The layers of `n` below any `M` number at most `n`. -/
theorem sum_layers_le (M n : ℕ) :
    ∑ k ∈ Finset.range M, (if k < n then 1 else 0) ≤ n := by
  rw [← Finset.card_filter]
  calc ((Finset.range M).filter (fun k => k < n)).card ≤ (Finset.range n).card := by
        apply Finset.card_le_card
        intro k hk
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
    _ = n := Finset.card_range n

/-- Lemma A weighted: over a relation covered by `K` chains, the sum of `min (a x) (b y)` is at
most `K` times the sums of `a` over its first values and `b` over its second, by Lemma A on each
layer `{a > k} x {b > k}`. -/
theorem sum_min_le {K : ℕ} (R : Finset (α × β)) (chains : Fin K → Finset (α × β))
    (hcover : R ⊆ Finset.univ.biUnion chains) (hchains : ∀ i, IsChain' (chains i))
    (a : α → ℕ) (b : β → ℕ) :
    ∑ t ∈ R, min (a t.1) (b t.2) ≤
      K * (∑ x ∈ R.image Prod.fst, a x + ∑ y ∈ R.image Prod.snd, b y) := by
  classical
  set M := R.sup (fun t => min (a t.1) (b t.2)) with hM
  set A : ℕ → Finset α := fun k => (R.image Prod.fst).filter (fun x => k < a x) with hA
  set B : ℕ → Finset β := fun k => (R.image Prod.snd).filter (fun y => k < b y) with hB
  have hlayer : ∀ k, (R.filter (fun t => k < min (a t.1) (b t.2))).card ≤
      K * ((A k).card + (B k).card) := by
    intro k
    have hsub : R.filter (fun t => k < min (a t.1) (b t.2)) ⊆
        R.filter (fun t => t ∈ A k ×ˢ B k) := by
      intro t ht
      obtain ⟨htR, hk⟩ := Finset.mem_filter.mp ht
      refine Finset.mem_filter.mpr ⟨htR, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨t, htR, rfl⟩,
          lt_of_lt_of_le hk (min_le_left _ _)⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨t, htR, rfl⟩,
          lt_of_lt_of_le hk (min_le_right _ _)⟩
    calc (R.filter (fun t => k < min (a t.1) (b t.2))).card
        ≤ (R.filter (fun t => t ∈ A k ×ˢ B k)).card := Finset.card_le_card hsub
      _ ≤ K * ((A k).card + (B k).card - 1) := lemmaA (A k) (B k) R chains hcover hchains
      _ ≤ K * ((A k).card + (B k).card) := Nat.mul_le_mul_left K (Nat.sub_le _ _)
  have hAsum : ∑ k ∈ Finset.range M, (A k).card ≤ ∑ x ∈ R.image Prod.fst, a x := by
    calc ∑ k ∈ Finset.range M, (A k).card
        = ∑ k ∈ Finset.range M, ∑ x ∈ R.image Prod.fst, (if k < a x then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [hA, Finset.card_filter]
      _ = ∑ x ∈ R.image Prod.fst, ∑ k ∈ Finset.range M, (if k < a x then 1 else 0) :=
          Finset.sum_comm
      _ ≤ ∑ x ∈ R.image Prod.fst, a x :=
          Finset.sum_le_sum (fun x _ => sum_layers_le M (a x))
  have hBsum : ∑ k ∈ Finset.range M, (B k).card ≤ ∑ y ∈ R.image Prod.snd, b y := by
    calc ∑ k ∈ Finset.range M, (B k).card
        = ∑ k ∈ Finset.range M, ∑ y ∈ R.image Prod.snd, (if k < b y then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro k _
          rw [hB, Finset.card_filter]
      _ = ∑ y ∈ R.image Prod.snd, ∑ k ∈ Finset.range M, (if k < b y then 1 else 0) :=
          Finset.sum_comm
      _ ≤ ∑ y ∈ R.image Prod.snd, b y :=
          Finset.sum_le_sum (fun y _ => sum_layers_le M (b y))
  calc ∑ t ∈ R, min (a t.1) (b t.2)
      = ∑ t ∈ R, ∑ k ∈ Finset.range M, (if k < min (a t.1) (b t.2) then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro t ht
        exact (sum_layers_eq M _ (Finset.le_sup (f := fun t => min (a t.1) (b t.2)) ht)).symm
    _ = ∑ k ∈ Finset.range M, ∑ t ∈ R, (if k < min (a t.1) (b t.2) then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ k ∈ Finset.range M, (R.filter (fun t => k < min (a t.1) (b t.2))).card := by
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.card_filter]
    _ ≤ ∑ k ∈ Finset.range M, K * ((A k).card + (B k).card) :=
        Finset.sum_le_sum (fun k _ => hlayer k)
    _ = K * (∑ k ∈ Finset.range M, (A k).card + ∑ k ∈ Finset.range M, (B k).card) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ K * (∑ x ∈ R.image Prod.fst, a x + ∑ y ∈ R.image Prod.snd, b y) :=
        Nat.mul_le_mul_left K (Nat.add_le_add hAsum hBsum)

end Layers

section Reach

variable {β γ δ : Type*} [LinearOrder β] [LinearOrder γ] [LinearOrder δ]

/-- The thin reachability through one chain `C` of `R3` and one chain `D` of `R4`: the pairs
`(z, x5)` with some `x4` such that `(z, x4)` lies in `C` and `(x4, x5)` is thin at `x4` in `D`. -/
noncomputable def thinReach (C : Finset (β × γ)) (D : Finset (γ × δ)) : Finset (β × δ) := by
  classical
  exact ((C ×ˢ D).filter (fun p => p.1.2 = p.2.1 ∧ ThinOut D p.2.1 p.2.2)).image
    (fun p => (p.1.1, p.2.2))

theorem mem_thinReach {C : Finset (β × γ)} {D : Finset (γ × δ)} {p : β × δ} :
    p ∈ thinReach C D ↔ ∃ x4, (p.1, x4) ∈ C ∧ ThinOut D x4 p.2 := by
  classical
  unfold thinReach
  constructor
  · intro h
    obtain ⟨q, hq, hqe⟩ := Finset.mem_image.mp h
    obtain ⟨hqCD, he, hthin⟩ := Finset.mem_filter.mp hq
    have h1 : q.1.1 = p.1 := congrArg Prod.fst hqe
    have h2 : q.2.2 = p.2 := congrArg Prod.snd hqe
    refine ⟨q.1.2, ?_, ?_⟩
    · have hq1 : q.1 = (p.1, q.1.2) := Prod.ext h1 rfl
      exact hq1 ▸ (Finset.mem_product.mp hqCD).1
    · rw [he, ← h2]
      exact hthin
  · rintro ⟨x4, hC, hthin⟩
    exact Finset.mem_image.mpr ⟨((p.1, x4), (x4, p.2)), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hC, hthin.1⟩, rfl, hthin⟩, rfl⟩

/-- Through one chain of `R3` and one chain of `R4`, the thin reachability is a chain (Lemma P on
the thin tuples of `D`): thinness makes `x4`'s value in `D` a function, monotone since `D` is a
chain. -/
theorem thinReach_isChain {C : Finset (β × γ)} {D : Finset (γ × δ)} (hC : IsChain' C)
    (hD : IsChain' D) : IsChain' (thinReach C D) := by
  intro a ha b hb
  obtain ⟨x4, haC, hat⟩ := mem_thinReach.mp ha
  obtain ⟨x4', hbC, hbt⟩ := mem_thinReach.mp hb
  rcases hC _ haC _ hbC with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    refine ⟨h1, ?_⟩
    rcases hD _ hat.1 _ hbt.1 with ⟨_, h4⟩ | ⟨h3, _⟩
    · exact h4
    · have hx : x4' = x4 := le_antisymm h3 h2
      exact le_of_eq (hat.2 (x4', b.2) hbt.1 hx).symm
  · right
    refine ⟨h1, ?_⟩
    rcases hD _ hat.1 _ hbt.1 with ⟨h3, _⟩ | ⟨_, h4⟩
    · have hx : x4' = x4 := le_antisymm h2 h3
      exact le_of_eq (hat.2 (x4', b.2) hbt.1 hx)
    · exact h4

/-- The thin reachability over `W3` chains of `R3` and `W4` chains of `R4` is covered by
`W3 W4` chains. -/
theorem thinReach_cover {W3 W4 : ℕ} (R3 : Finset (β × γ)) (C3 : Fin W3 → Finset (β × γ))
    (hR3 : R3 ⊆ Finset.univ.biUnion C3) (D : Fin W4 → Finset (γ × δ)) (Pc : Finset (β × δ))
    (hPc : ∀ p ∈ Pc, ∃ x4, (p.1, x4) ∈ R3 ∧ ∃ j, ThinOut (D j) x4 p.2) :
    Pc ⊆ Finset.univ.biUnion (fun k : Fin (W3 * W4) =>
      thinReach (C3 (finProdFinEquiv.symm k).1) (D (finProdFinEquiv.symm k).2)) := by
  intro p hp
  obtain ⟨x4, hx4, j, hthin⟩ := hPc p hp
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (hR3 hx4)
  refine Finset.mem_biUnion.mpr ⟨finProdFinEquiv (i, j), Finset.mem_univ _, ?_⟩
  rw [Equiv.symm_apply_apply]
  exact mem_thinReach.mpr ⟨x4, hi, hthin⟩

variable {α η : Type*}

/-- O4's case (c) bounded: over the heavy separated pairs `Pc`, each reached thin, with at most
as many holders `Hc z x5` as `z` has in-tuples in `R2` and as `x5` has tuples in `R5`, the holders
number at most `W3 W4 (|R2| + |R5|)`. -/
theorem casec_reach_le {W3 W4 : ℕ} (R2 : Finset (α × β)) (R3 : Finset (β × γ))
    (C3 : Fin W3 → Finset (β × γ)) (hR3 : R3 ⊆ Finset.univ.biUnion C3)
    (hC3 : ∀ i, IsChain' (C3 i)) (D : Fin W4 → Finset (γ × δ)) (hD : ∀ j, IsChain' (D j))
    (R5 : Finset (δ × η)) (Pc : Finset (β × δ))
    (hPc : ∀ p ∈ Pc, ∃ x4, (p.1, x4) ∈ R3 ∧ ∃ j, ThinOut (D j) x4 p.2) (Hc : β → δ → ℕ)
    (hin : ∀ p ∈ Pc, Hc p.1 p.2 ≤ (R2.filter (fun t => t.2 = p.1)).card)
    (hhold : ∀ p ∈ Pc, Hc p.1 p.2 ≤ (R5.filter (fun t => t.1 = p.2)).card) :
    ∑ p ∈ Pc, Hc p.1 p.2 ≤ W3 * W4 * (R2.card + R5.card) := by
  classical
  have hmin := sum_min_le Pc _ (thinReach_cover R3 C3 hR3 D Pc hPc)
    (fun k => thinReach_isChain (hC3 _) (hD _))
    (fun z => (R2.filter (fun t => t.2 = z)).card) (fun x5 => (R5.filter (fun t => t.1 = x5)).card)
  calc ∑ p ∈ Pc, Hc p.1 p.2
      ≤ ∑ p ∈ Pc, min (R2.filter (fun t => t.2 = p.1)).card
          (R5.filter (fun t => t.1 = p.2)).card :=
        Finset.sum_le_sum (fun p hp => le_min (hin p hp) (hhold p hp))
    _ ≤ W3 * W4 * (∑ z ∈ Pc.image Prod.fst, (R2.filter (fun t => t.2 = z)).card +
          ∑ x5 ∈ Pc.image Prod.snd, (R5.filter (fun t => t.1 = x5)).card) := hmin
    _ ≤ W3 * W4 * (R2.card + R5.card) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add (sum_fiber_card_le R2 Prod.snd _)
          (sum_fiber_card_le R5 Prod.fst _))

end Reach

end BaseMonoidLattice
