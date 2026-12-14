/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.O4Reach
public import BaseMonoidLattice.BipartiteWidth

/-!
# Complete thin reachability: its ceiling and the group construction

`docs/MULTI_BASE_LATTICE.md`, O4. When every meeting value of `Z` reaches every rest start of `X`
thin, through `W3` chains of `R3` and `W4` chains of `R4`, the pairs `Z × X` lie in the thin
reachability, which `W3 W4` chains cover (`thinReach_cover`), so Lemma A bounds them:
`|Z| |X| ≤ W3 W4 (|Z| + |X| - 1)` (`complete_reach_le`). With `W` chains each and `|X| = W^3`,
`W ≥ 2`, at most `W^2 + W + 1` meeting values reach every rest start (`complete_reach_cube`).

The group construction reaches `W^3` rest starts from `W^2` meeting values: meeting value
`j W + i` of group `j < W` is joined to its group's `W^3` values `x4 = j W^3 + x` (`gR3`), and
`x4 = j W^3 + x` to rest start `x` alone (`gR4`). `gR3` is one chain per `i` (`gC3`) and `gR4` one
chain per group (`gD`), each exactly `W` wide (`width_gR3`, `width_gR4`); each `x4` is thin in its
chain, and every meeting value reaches every rest start (`group_reach`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

section Ceiling

variable {β γ δ : Type*} [LinearOrder β] [LinearOrder γ] [LinearOrder δ]

/-- Complete thin reachability is bounded by Lemma A on the thin reachability's chains. -/
theorem complete_reach_le {W3 W4 : ℕ} (R3 : Finset (β × γ)) (C3 : Fin W3 → Finset (β × γ))
    (hR3 : R3 ⊆ Finset.univ.biUnion C3) (hC3 : ∀ i, IsChain' (C3 i))
    (D : Fin W4 → Finset (γ × δ)) (hD : ∀ j, IsChain' (D j)) (Z : Finset β) (X : Finset δ)
    (hreach : ∀ z ∈ Z, ∀ x5 ∈ X, ∃ x4, (z, x4) ∈ R3 ∧ ∃ j, ThinOut (D j) x4 x5) :
    Z.card * X.card ≤ W3 * W4 * (Z.card + X.card - 1) := by
  classical
  have hcov := thinReach_cover R3 C3 hR3 D (Z ×ˢ X) (fun p hp => by
    obtain ⟨hz, hx⟩ := Finset.mem_product.mp hp
    exact hreach p.1 hz p.2 hx)
  have h := lemmaA Z X (Z ×ˢ X) _ hcov (fun k => thinReach_isChain (hC3 _) (hD _))
  rw [Finset.filter_true_of_mem (fun t ht => ht), Finset.card_product] at h
  exact h

/-- With `W` chains each and `W^3` rest starts, `W ≥ 2`, at most `W^2 + W + 1` meeting values
reach every rest start thin. -/
theorem complete_reach_cube {W : ℕ} (hW : 2 ≤ W) (R3 : Finset (β × γ))
    (C3 : Fin W → Finset (β × γ)) (hR3 : R3 ⊆ Finset.univ.biUnion C3)
    (hC3 : ∀ i, IsChain' (C3 i)) (D : Fin W → Finset (γ × δ)) (hD : ∀ j, IsChain' (D j))
    (Z : Finset β) (X : Finset δ) (hX : X.card = W ^ 3)
    (hreach : ∀ z ∈ Z, ∀ x5 ∈ X, ∃ x4, (z, x4) ∈ R3 ∧ ∃ j, ThinOut (D j) x4 x5) :
    Z.card ≤ W ^ 2 + W + 1 := by
  have h := complete_reach_le R3 C3 hR3 hC3 D hD Z X hreach
  rw [hX] at h
  have hone : 1 ≤ Z.card + W ^ 3 := by
    have : 1 ≤ W ^ 3 := Nat.one_le_pow _ _ (by omega)
    omega
  have hz : (Z.card : ℤ) * (W : ℤ) ^ 3 ≤ (W : ℤ) * W * ((Z.card : ℤ) + (W : ℤ) ^ 3 - 1) := by
    have h' : ((Z.card * W ^ 3 : ℕ) : ℤ) ≤ ((W * W * (Z.card + W ^ 3 - 1) : ℕ) : ℤ) :=
      Nat.cast_le.mpr h
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hone] at h'
    push_cast at h'
    exact h'
  by_contra hc
  rw [not_le] at hc
  have hn : (W : ℤ) ^ 2 + W + 2 ≤ Z.card := by exact_mod_cast hc
  have hW' : (2 : ℤ) ≤ W := by exact_mod_cast hW
  have hk : (0 : ℤ) ≤ (W : ℤ) ^ 2 * ((W : ℤ) - 1) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  have hp : (0 : ℤ) < (W : ℤ) ^ 2 * ((W : ℤ) - 1) :=
    mul_pos (by positivity) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hn hk]

end Ceiling

namespace GroupReach

open FlatCycles

/-- Group `j`'s meeting values `j W + i` joined to its group's `W^3` values `j W^3 + x`. -/
def gR3 (W : ℕ) : Finset (ℕ × ℕ) :=
  ((range W ×ˢ range W) ×ˢ range (W ^ 3)).image
    (fun t => (t.1.1 * W + t.1.2, t.1.1 * W ^ 3 + t.2))

/-- `x4 = j W^3 + x` joined to rest start `x` alone. -/
def gR4 (W : ℕ) : Finset (ℕ × ℕ) :=
  (range W ×ˢ range (W ^ 3)).image (fun t => (t.1 * W ^ 3 + t.2, t.2))

/-- `gR3`'s chain `i`: the meeting values `j W + i` across the groups. -/
def gC3 (W : ℕ) (i : Fin W) : Finset (ℕ × ℕ) :=
  (range W ×ˢ range (W ^ 3)).image (fun t => (t.1 * W + i.val, t.1 * W ^ 3 + t.2))

/-- `gR4`'s chain `j`: group `j`'s values. -/
def gD (W : ℕ) (j : Fin W) : Finset (ℕ × ℕ) :=
  (range (W ^ 3)).image (fun x => (j.val * W ^ 3 + x, x))

variable {W : ℕ}

lemma gR3_subset : gR3 W ⊆ Finset.univ.biUnion (gC3 W) := by
  intro p hp
  obtain ⟨⟨⟨j, i⟩, x⟩, hx, rfl⟩ := Finset.mem_image.mp hp
  simp only [Finset.mem_product, Finset.mem_range] at hx
  exact Finset.mem_biUnion.mpr ⟨⟨i, hx.1.2⟩, Finset.mem_univ _,
    Finset.mem_image.mpr ⟨(j, x), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hx.1.1, Finset.mem_range.mpr hx.2⟩, rfl⟩⟩

lemma gC3_chain (i : Fin W) : IsChain' (gC3 W i) := by
  intro p hp q hq
  obtain ⟨⟨j, x⟩, hx, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨⟨j', x'⟩, hx', rfl⟩ := Finset.mem_image.mp hq
  simp only [Finset.mem_product, Finset.mem_range] at hx hx'
  unfold Comparable
  dsimp only
  rcases lt_trichotomy j j' with h | rfl | h
  · have h1 : j * W ≤ j' * W := Nat.mul_le_mul_right W h.le
    have h2 := radix_lt (B := W ^ 3) (b' := x') hx.2 h
    exact Or.inl ⟨by omega, by omega⟩
  · rcases le_total x x' with h | h
    · exact Or.inl ⟨le_rfl, by omega⟩
    · exact Or.inr ⟨le_rfl, by omega⟩
  · have h1 : j' * W ≤ j * W := Nat.mul_le_mul_right W h.le
    have h2 := radix_lt (B := W ^ 3) (b' := x) hx'.2 h
    exact Or.inr ⟨by omega, by omega⟩

lemma gR4_subset : gR4 W ⊆ Finset.univ.biUnion (gD W) := by
  intro p hp
  obtain ⟨⟨j, x⟩, hx, rfl⟩ := Finset.mem_image.mp hp
  simp only [Finset.mem_product, Finset.mem_range] at hx
  exact Finset.mem_biUnion.mpr ⟨⟨j, hx.1⟩, Finset.mem_univ _,
    Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr hx.2, rfl⟩⟩

lemma gD_chain (j : Fin W) : IsChain' (gD W j) := by
  intro p hp q hq
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨x', -, rfl⟩ := Finset.mem_image.mp hq
  unfold Comparable
  dsimp only
  omega

/-- `gR3` is exactly `W` wide. -/
theorem width_gR3 (hW : 0 < W) : width (gR3 W) = W := by
  apply le_antisymm (width_le ⟨gC3 W, gR3_subset, gC3_chain⟩)
  have hW3 : W ≤ W ^ 3 := Nat.le_self_pow (by norm_num) W
  refine Bipartite.le_of_antichain (coveredBy_width _)
    (fun i : Fin W => (0 * W + i.val, 0 * W ^ 3 + (W ^ 3 - 1 - i.val)))
    (fun i => Finset.mem_image.mpr ⟨((0, i.val), W ^ 3 - 1 - i.val), by
      simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨⟨hW, i.isLt⟩, by omega⟩, rfl⟩)
    (fun i i' h => ?_)
  have hi := i.isLt
  have hi' := i'.isLt
  unfold Comparable at h
  dsimp only at h
  apply Fin.ext
  omega

/-- `gR4` is exactly `W` wide. -/
theorem width_gR4 : width (gR4 W) = W := by
  apply le_antisymm (width_le ⟨gD W, gR4_subset, gD_chain⟩)
  have hW3 : W ≤ W ^ 3 := Nat.le_self_pow (by norm_num) W
  refine Bipartite.le_of_antichain (coveredBy_width _)
    (fun j : Fin W => (j.val * W ^ 3 + (W - 1 - j.val), W - 1 - j.val))
    (fun j => Finset.mem_image.mpr ⟨(j.val, W - 1 - j.val), by
      simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨j.isLt, by omega⟩, rfl⟩)
    (fun j j' h => ?_)
  have hj := j.isLt
  have hj' := j'.isLt
  unfold Comparable at h
  dsimp only at h
  apply Fin.ext
  rcases lt_trichotomy j.val j'.val with hlt | heq | hlt
  · have := radix_lt (B := W ^ 3) (b' := W - 1 - j'.val) (show W - 1 - j.val < W ^ 3 by omega) hlt
    omega
  · exact heq
  · have := radix_lt (B := W ^ 3) (b' := W - 1 - j.val) (show W - 1 - j'.val < W ^ 3 by omega) hlt
    omega

/-- Every meeting value `z < W^2` reaches every rest start `x5 < W^3` through `x4 =
(z / W) W^3 + x5`, thin at `x4` in its group's chain. -/
theorem group_reach (hW : 0 < W) {z x5 : ℕ} (hz : z < W * W) (hx5 : x5 < W ^ 3) :
    ∃ x4, (z, x4) ∈ gR3 W ∧ ∃ j, ThinOut (gD W j) x4 x5 := by
  have hj : z / W < W := Nat.div_lt_of_lt_mul hz
  have hi : z % W < W := Nat.mod_lt z hW
  have hzd : z / W * W + z % W = z := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod z W
  refine ⟨z / W * W ^ 3 + x5, Finset.mem_image.mpr ⟨((z / W, z % W), x5), by
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨⟨hj, hi⟩, hx5⟩, by rw [hzd]⟩, ⟨z / W, hj⟩, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨x5, Finset.mem_range.mpr hx5, rfl⟩
  · intro q hq hq1
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hq
    dsimp only at hq1 ⊢
    omega

end GroupReach

end BaseMonoidLattice
