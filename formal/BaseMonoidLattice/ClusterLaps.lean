/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.BipartiteWidth
public import BaseMonoidLattice.ClusterRows

/-!
# R9's `R1` in laps, and R8's count against `R3`

`docs/MULTI_BASE_LATTICE.md`, O5 and R18. R9's cluster family (`ClusterRows.lean`) keeps `R1`
within `2 k + 1` chains because its `(2 k)^2` holders' bands span `(2 k)^2 + 2 k` values `y1`: its
`R1` is the lap relation of `BipartiteWidth.lean` (`rel1_eq`) with `2 k + 1` laps (`laps_P0`), so
`2 k + 1` chains cover it (`width_rel1_le`), and from `k = 3` no fewer do (`width_rel1`). More
holders add a lap per `2 k` of them (`laps_add`), and the width follows the laps
(`width_holders`). R8's count, `(2 k)^2 r (k - 1)` for each of `M` alphas (`extra_ge`), is at most
`M / 2` times `R3`'s `(2 k)^3 r` tuples (`card_rel3`, `count_le_half`), so it passes `C W^2 N` only
with `M > 2 C W^2` (`count_needs_M`, `count_needs_M_R8`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

open FlatCycles

namespace ClusterLaps

/-- R9's `R1` is the lap relation: `y1 < (2 k)^2 + 2 k` reaches the block of `2^k` two-step values
of its residue mod `2 k`. -/
theorem rel1_eq (k : ℕ) : ClusterRows.rel k 1 =
    ClusterR1.R1 (ClusterRows.P0 k) (2 * k) (2 ^ k) (2 * k * 2 ^ k) := by
  ext t
  rw [ClusterRows.mem_rel1]
  unfold ClusterR1.R1
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨y, p, ⟨hy, hp⟩, rfl⟩
    have hk : 0 < 2 * k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      subst hk0
      simp [ClusterRows.P0, ClusterRows.H] at hy
    have hmod : y % (2 * k) < 2 * k := Nat.mod_lt _ hk
    have h1 : (y % (2 * k) + 1) * 2 ^ k ≤ 2 * k * 2 ^ k := Nat.mul_le_mul_right _ hmod
    have e : (y % (2 * k) + 1) * 2 ^ k = y % (2 * k) * 2 ^ k + 2 ^ k := by ring
    dsimp only
    refine ⟨⟨hy, by omega⟩, by omega, by omega⟩
  · rintro ⟨⟨hy, -⟩, h1, h2⟩
    exact ⟨t.1, t.2 - t.1 % (2 * k) * 2 ^ k, ⟨hy, by omega⟩, Prod.ext rfl (by dsimp only; omega)⟩

/-- The `(2 k)^2 + 2 k` values `y1` make `2 k + 1` laps of `2 k`. -/
theorem laps_P0 {k : ℕ} (hk : 1 ≤ k) : ClusterR1.laps (ClusterRows.P0 k) (2 * k) = 2 * k + 1 := by
  unfold ClusterR1.laps ClusterRows.P0 ClusterRows.H
  have e1 : (2 * k + 1) * (2 * k) = 2 * k * (2 * k) + 2 * k := by ring
  have e2 : (2 * k + 1 + 1) * (2 * k) = 2 * k * (2 * k) + 4 * k := by ring
  apply Nat.div_eq_of_lt_le <;> omega

/-- `2 k + 1` chains cover R9's `R1`. -/
theorem width_rel1_le {k : ℕ} (hk : 1 ≤ k) : width (ClusterRows.rel k 1) ≤ 2 * k + 1 := by
  rw [rel1_eq, ← laps_P0 hk]
  exact width_le (ClusterR1.coveredBy_laps (by omega))

lemma two_k_add_one_le_pow {k : ℕ} (hk : 3 ≤ k) : 2 * k + 1 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    omega

/-- From `k = 3`, no fewer than `2 k + 1` chains cover R9's `R1`. -/
theorem width_rel1 {k : ℕ} (hk : 3 ≤ k) : width (ClusterRows.rel k 1) = 2 * k + 1 := by
  have hl := laps_P0 (k := k) (by omega)
  have hpart : ClusterR1.laps (ClusterRows.P0 k) (2 * k) ≤ 2 ^ k := by
    rw [hl]
    exact two_k_add_one_le_pow hk
  have hkc : 2 ^ k ≤ 2 * k * 2 ^ k := Nat.le_mul_of_pos_left _ (by omega)
  rw [rel1_eq, ClusterR1.width_R1 (by omega) hpart hkc, hl]

/-- More values `y1` add a lap per `band` of them: `2 k` more holders add one lap. -/
theorem laps_add {y band : ℕ} (hb : 1 ≤ band) :
    ClusterR1.laps (y + band) band = ClusterR1.laps y band + 1 := by
  unfold ClusterR1.laps
  rw [show y + band + band - 1 = (y + band - 1) + band by omega, Nat.add_div_right _ (by omega)]

/-- With `M` holders, `R1`'s bands span `M + 2 k` values `y1`, and its width is its laps while
every block has as many two-step values. -/
theorem width_holders {k M : ℕ} (hk : 1 ≤ k)
    (hlaps : ClusterR1.laps (M + 2 * k) (2 * k) ≤ 2 ^ k) :
    width (ClusterR1.R1 (M + 2 * k) (2 * k) (2 ^ k) (2 * k * 2 ^ k)) =
      ClusterR1.laps (M + 2 * k) (2 * k) :=
  ClusterR1.width_R1 (by omega) hlaps (Nat.le_mul_of_pos_left _ (by omega))

/-- R8's `R3` has `(2 k)^3 r` tuples. -/
theorem card_rel3 (k M r : ℕ) :
    (SubsetClosers.rel k M r 3).card = 2 * k * (2 * k) * r * (2 * k) := by
  simp only [SubsetClosers.rel]
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_product, Finset.card_range,
    Finset.card_range, Finset.card_range]
  intro x hx y hy hxy
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
  simp only [Prod.mk.injEq] at hxy
  obtain ⟨h1, h2⟩ := radix_inj (a := x.1.1) (a' := y.1.1) hx.1.2 hy.1.2 hxy.1
  obtain ⟨-, h4⟩ := radix_inj (a := x.1.1) (a' := y.1.1) hx.2 hy.2 hxy.2
  exact Prod.ext (Prod.ext h1 h2) h4

/-- `R3`'s tuples are among R8's `N`. -/
theorem card_rel3_le_N (k M r : ℕ) :
    2 * k * (2 * k) * r * (2 * k) ≤ (SubsetClosers.graph k M r).E.card := by
  rw [← card_rel3 k M r]
  change _ ≤ (SixDomains.E (SubsetClosers.rel k M r)).card
  rw [SixDomains.card_E]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  omega

/-- R8's count, `(2 k)^2 r (k - 1)` per alpha, is at most `M / 2` times `R3`'s `(2 k)^3 r`. -/
theorem count_le_half (k r M : ℕ) :
    2 * (2 * k * (2 * k) * r * M * (k - 1)) ≤ M * (2 * k * (2 * k) * r * (2 * k)) := by
  have h : 2 * (k - 1) ≤ 2 * k := by omega
  calc 2 * (2 * k * (2 * k) * r * M * (k - 1)) = 2 * k * (2 * k) * r * M * (2 * (k - 1)) := by
        ring
    _ ≤ 2 * k * (2 * k) * r * M * (2 * k) := Nat.mul_le_mul_left _ h
    _ = M * (2 * k * (2 * k) * r * (2 * k)) := by ring

/-- So the count passes `C W^2 N`, with `N` at least `R3`'s tuples, only with `M > 2 C W^2`. -/
theorem count_needs_M {k r M C W N : ℕ} (hN : 2 * k * (2 * k) * r * (2 * k) ≤ N)
    (h : C * W ^ 2 * N < 2 * k * (2 * k) * r * M * (k - 1)) : 2 * C * W ^ 2 < M := by
  have h1 := count_le_half k r M
  have h2 : 2 * C * W ^ 2 * N < M * N :=
    calc 2 * C * W ^ 2 * N = 2 * (C * W ^ 2 * N) := by ring
      _ < 2 * (2 * k * (2 * k) * r * M * (k - 1)) := by omega
      _ ≤ M * (2 * k * (2 * k) * r * (2 * k)) := h1
      _ ≤ M * N := Nat.mul_le_mul_left M hN
  exact Nat.lt_of_mul_lt_mul_right h2

/-- On R8's family itself: its count passes `C W^2 N` only with `M > 2 C W^2`. -/
theorem count_needs_M_R8 {k r M C W : ℕ}
    (h : C * W ^ 2 * (SubsetClosers.graph k M r).E.card < 2 * k * (2 * k) * r * M * (k - 1)) :
    2 * C * W ^ 2 < M :=
  count_needs_M (card_rel3_le_N k M r) h

end ClusterLaps

end BaseMonoidLattice
