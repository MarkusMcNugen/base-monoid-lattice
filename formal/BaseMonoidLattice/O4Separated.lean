/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.O4Pairs

/-!
# O4: the case (c) pairs

`docs/MULTI_BASE_LATTICE.md`, O4. In case (c) the holders of a rest start `x5` reach a meeting
value `z` through pairwise disjoint sets of two-step values, so they inject into `z`'s in-tuples
in `R2`: a heavy separated pair `(z, x5)` has at most `indeg(z)` holders. A meeting value reaches
at most `W` rest starts through each `x4` joined thin at `x4`, so at most `W outdeg(z)` of them.
The case (c) pairs are therefore at most `W` times the sum over meeting values of their in-degree
in `R2` times their out-degree in `R3`: they can exceed `O(w N)` only through meeting values with
more than `2 W` in-tuples that reach many rest starts. Per rest start, each heavy meeting value
having more than `2 W` tuples from the two-step values `Y`, Lemma A bounds those tuples by
`2 W |Y|`.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

section Separated

variable {α β γ δ η : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder γ] [LinearOrder δ]
  [DecidableEq η]

omit [LinearOrder β] [LinearOrder γ] [LinearOrder δ] [DecidableEq η] in
/-- Holders with nonempty, pairwise disjoint witness sets in `Y` number at most `|Y|`. -/
theorem card_le_of_disjoint (H : Finset η) (S : η → Finset α) (Y : Finset α)
    (hsub : ∀ h ∈ H, S h ⊆ Y) (hne : ∀ h ∈ H, (S h).Nonempty)
    (hdisj : ∀ h ∈ H, ∀ h' ∈ H, h ≠ h' → Disjoint (S h) (S h')) : H.card ≤ Y.card := by
  classical
  calc H.card = ∑ _h ∈ H, 1 := by rw [Finset.card_eq_sum_ones]
    _ ≤ ∑ h ∈ H, (S h).card := Finset.sum_le_sum (fun h hh => Finset.card_pos.mpr (hne h hh))
    _ = (H.biUnion S).card := (Finset.card_biUnion hdisj).symm
    _ ≤ Y.card := Finset.card_le_card (Finset.biUnion_subset.mpr hsub)

omit [LinearOrder γ] [LinearOrder δ] [DecidableEq η] in
/-- Per rest start: when every meeting value of `Z` has more than `2 W` tuples of `R2` from the
two-step values `Y`, those tuples number at most `2 W |Y|` (Lemma A). -/
theorem heavy_in_le {W : ℕ} (R2 : Finset (α × β)) (chains : Fin W → Finset (α × β))
    (hcover : R2 ⊆ Finset.univ.biUnion chains) (hchains : ∀ i, IsChain' (chains i))
    (Y : Finset α) (Z : Finset β)
    (hheavy : ∀ z ∈ Z, 2 * W < ((R2.filter (fun t => t ∈ Y ×ˢ Z)).filter (fun t => t.2 = z)).card) :
    (R2.filter (fun t => t ∈ Y ×ˢ Z)).card ≤ 2 * W * Y.card := by
  classical
  have hA := lemmaA Y Z R2 chains hcover hchains
  have hfib := Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Z)
    (s := R2.filter (fun t => t ∈ Y ×ˢ Z))
    (fun t ht => (Finset.mem_product.mp (Finset.mem_filter.mp ht).2).2)
  have hlow : (2 * W + 1) * Z.card ≤ (R2.filter (fun t => t ∈ Y ×ˢ Z)).card := by
    rw [hfib]
    calc (2 * W + 1) * Z.card = ∑ _z ∈ Z, (2 * W + 1) := by
          rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun z hz => hheavy z hz)
  have e1 : (2 * W + 1) * Z.card = 2 * (W * Z.card) + Z.card := by ring
  have e2 : W * (Y.card + Z.card - 1) ≤ W * Y.card + W * Z.card := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left W (Nat.sub_le _ _)
  rw [Nat.mul_assoc]
  omega

omit [LinearOrder α] [DecidableEq η] in
/-- A meeting value reaches at most `W` rest starts through each of its `x4` joined thin at
`x4`: at most `W` times its out-degree in `R3`. -/
theorem card_reached_starts_le {W : ℕ} (R3 : Finset (β × γ)) (D : Fin W → Finset (γ × δ))
    (z : β) (Y5 : Finset δ) :
    (Y5.filter (fun x5 => ∃ t ∈ R3, t.1 = z ∧ ∃ b, ThinOut (D b) t.2 x5)).card ≤
      W * (R3.filter (fun t => t.1 = z)).card := by
  classical
  calc (Y5.filter (fun x5 => ∃ t ∈ R3, t.1 = z ∧ ∃ b, ThinOut (D b) t.2 x5)).card
      ≤ ((R3.filter (fun t => t.1 = z)).biUnion
          (fun t => Y5.filter (fun x5 => ∃ b, ThinOut (D b) t.2 x5))).card := by
        apply Finset.card_le_card
        intro x5 hx5
        obtain ⟨hY, t, ht, htz, hb⟩ := Finset.mem_filter.mp hx5
        exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, htz⟩,
          Finset.mem_filter.mpr ⟨hY, hb⟩⟩
    _ ≤ ∑ t ∈ R3.filter (fun t => t.1 = z),
          (Y5.filter (fun x5 => ∃ b, ThinOut (D b) t.2 x5)).card := Finset.card_biUnion_le
    _ ≤ ∑ _t ∈ R3.filter (fun t => t.1 = z), W :=
        Finset.sum_le_sum (fun t _ => card_thinOut_le D t.2 Y5)
    _ = W * (R3.filter (fun t => t.1 = z)).card := by
        rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]

omit [LinearOrder α] [LinearOrder β] [LinearOrder γ] [LinearOrder δ] [DecidableEq η] in
/-- The case (c) pairs: over meeting values `z` and their heavy separated rest starts `X z`, the
holders `H z x5` of each, injecting into `z`'s two-step in-neighbours `Y z`, total at most the sum
over `z` of `|X z| |Y z|`, and so at most `W` times the sum of `|Y z|` times `z`'s out-degree
`o z` when `|X z| ≤ W o z`. -/
theorem separated_pairs_le {W : ℕ} (Zs : Finset β) (X : β → Finset δ) (Y : β → Finset α)
    (H : β → δ → Finset η) (hH : ∀ z ∈ Zs, ∀ x5 ∈ X z, (H z x5).card ≤ (Y z).card)
    (o : β → ℕ) (hX : ∀ z ∈ Zs, (X z).card ≤ W * o z) :
    ∑ z ∈ Zs, ∑ x5 ∈ X z, (H z x5).card ≤ W * ∑ z ∈ Zs, (Y z).card * o z := by
  calc ∑ z ∈ Zs, ∑ x5 ∈ X z, (H z x5).card ≤ ∑ z ∈ Zs, (X z).card * (Y z).card :=
        Finset.sum_le_sum (fun z hz => by
          calc ∑ x5 ∈ X z, (H z x5).card ≤ ∑ _x5 ∈ X z, (Y z).card :=
                Finset.sum_le_sum (fun x5 hx5 => hH z hz x5 hx5)
            _ = (X z).card * (Y z).card := by rw [Finset.sum_const, smul_eq_mul])
    _ ≤ ∑ z ∈ Zs, W * o z * (Y z).card :=
        Finset.sum_le_sum (fun z hz => Nat.mul_le_mul_right _ (hX z hz))
    _ = W * ∑ z ∈ Zs, (Y z).card * o z := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        ring

end Separated

end BaseMonoidLattice
