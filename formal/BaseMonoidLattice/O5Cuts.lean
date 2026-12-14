/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.CorollaryR

/-!
# O5: the entries in cuts of two or more values

`docs/MULTI_BASE_LATTICE.md`, O5. Split each B content's entries by the size of their cut. In one
chain `b` of `R2`, a two-step value's run cut to the meeting values `Z = Z_b(x5)` that holds two
or more values is a cut of two or more values. Counted per two-step value, not per distinct
content, those cuts hold at most `2 |Z|` entries: a meeting value lies in at most two of them
(Lemma B, `card_long_cuts_le_two`). Over the `w` chains and the rest starts, with the `Z(x5)`
totalling at most `w N`, this is O5's `O(w^2 N)` for the entries in cuts of two or more values.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

variable {β γ : Type*} [LinearOrder β] [LinearOrder γ]

/-- The cuts of two or more values of the two-step values `Y` in one chain hold at most `2 |Z|`
entries. -/
theorem sum_long_cutRuns_le {C : Finset (β × γ)} (hC : IsChain' C) (Z : Finset γ)
    (Y : Finset β) :
    ∑ y ∈ Y.filter (fun y => 2 ≤ (cutRun C Z y).card), (cutRun C Z y).card ≤ 2 * Z.card := by
  classical
  have hsub : ∀ y, cutRun C Z y ⊆ Z := fun y z hz => (mem_cutRun.mp hz).2
  calc ∑ y ∈ Y.filter (fun y => 2 ≤ (cutRun C Z y).card), (cutRun C Z y).card
      = ∑ y ∈ Y.filter (fun y => 2 ≤ (cutRun C Z y).card),
          ∑ z ∈ Z, (if z ∈ cutRun C Z y then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro y _
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1
        ext z
        rw [Finset.mem_filter]
        exact ⟨fun h => ⟨hsub y h, h⟩, fun h => h.2⟩
    _ = ∑ z ∈ Z, ((Y.filter (fun y => 2 ≤ (cutRun C Z y).card)).filter
          (fun y => z ∈ cutRun C Z y)).card := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro z _
        rw [Finset.sum_boole, Nat.cast_id]
    _ ≤ ∑ _z ∈ Z, 2 := by
        apply Finset.sum_le_sum
        intro z _
        apply card_long_cuts_le_two hC Z z
        intro y hy
        obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
        exact ⟨hy2, (Finset.mem_filter.mp hy1).2⟩
    _ = 2 * Z.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]

/-- At most `|Z|` two-step values have a cut of two or more values in one chain, so the open
contents with such a cut number at most `w |Z(x5)|` per rest start. -/
theorem card_long_cutRuns_le {C : Finset (β × γ)} (hC : IsChain' C) (Z : Finset γ)
    (Y : Finset β) : (Y.filter (fun y => 2 ≤ (cutRun C Z y).card)).card ≤ Z.card := by
  have h1 := sum_long_cutRuns_le hC Z Y
  have h2 := Finset.card_nsmul_le_sum (Y.filter (fun y => 2 ≤ (cutRun C Z y).card))
    (fun y => (cutRun C Z y).card) 2 (fun y hy => (Finset.mem_filter.mp hy).2)
  rw [smul_eq_mul] at h2
  omega

/-- O5's single cuts at the ends of an in-run: among the two-step values of `Y` with a tuple to
`z` in `C`, at most two are the first or the last of `z`'s in-run, so these single cuts number at
most two per rest start, chain and meeting value. -/
theorem card_in_run_ends_le (C : Finset (β × γ)) (z : γ) (Y : Finset β) :
    (Y.filter (fun y => (y, z) ∈ C ∧ ((∀ y' ∈ Y, (y', z) ∈ C → y ≤ y') ∨
      (∀ y' ∈ Y, (y', z) ∈ C → y' ≤ y)))).card ≤ 2 := by
  classical
  set S := Y.filter (fun y => (y, z) ∈ C ∧ ((∀ y' ∈ Y, (y', z) ∈ C → y ≤ y') ∨
    (∀ y' ∈ Y, (y', z) ∈ C → y' ≤ y))) with hS
  have h1 : (S.filter (fun y => ∀ y' ∈ Y, (y', z) ∈ C → y ≤ y')).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb1, hb2⟩ := Finset.mem_filter.mp hb
    have hay := Finset.mem_filter.mp ha1
    have hby := Finset.mem_filter.mp hb1
    exact le_antisymm (ha2 b hby.1 hby.2.1) (hb2 a hay.1 hay.2.1)
  have h2 : (S.filter (fun y => ¬ ∀ y' ∈ Y, (y', z) ∈ C → y ≤ y')).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb1, hb2⟩ := Finset.mem_filter.mp hb
    have hay := Finset.mem_filter.mp ha1
    have hby := Finset.mem_filter.mp hb1
    have hal : ∀ y' ∈ Y, (y', z) ∈ C → y' ≤ a := hay.2.2.resolve_left ha2
    have hbl : ∀ y' ∈ Y, (y', z) ∈ C → y' ≤ b := hby.2.2.resolve_left hb2
    exact le_antisymm (hbl a hay.1 hay.2.1) (hal b hby.1 hby.2.1)
  have := Finset.card_filter_add_card_filter_not (s := S)
    (fun y => ∀ y' ∈ Y, (y', z) ∈ C → y ≤ y')
  omega

/-- Over chains `b < w` of `R2`, each with its meeting values `Z b`, the cuts of two or more
values hold at most twice the meeting values summed: `2 w |Z(x5)|` when each `Z b` is a part of
`Z(x5)`. -/
theorem sum_long_cutRuns_chains_le (w : ℕ) (C : ℕ → Finset (β × γ))
    (hC : ∀ b < w, IsChain' (C b)) (Z : ℕ → Finset γ) (Y : Finset β) :
    ∑ b ∈ range w, ∑ y ∈ Y.filter (fun y => 2 ≤ (cutRun (C b) (Z b) y).card),
      (cutRun (C b) (Z b) y).card ≤ 2 * ∑ b ∈ range w, (Z b).card := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun b hb => sum_long_cutRuns_le (hC b (Finset.mem_range.mp hb)) _ _)

end BaseMonoidLattice
