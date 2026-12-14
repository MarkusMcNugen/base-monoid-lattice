/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.FVal

/-!
# The product splitting a large leaf set of a valid value

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values. A leaf set `T`
of a valid value with more than `h ≥ 1` leaves passes through a product subterm `mul s u` that
splits it as `T = A ∪ B ∪ C`, with `A` a leaf set of `s`, `B` one of `u` and `C` its context:
`A` and `B` hold at most `h` leaves, `C` fewer than `|T| - h`, and every leaf set of `s` joined
with every one of `u` and with `C` is a leaf set of the value (`exists_split`). Sums pass down to
the side holding `T`, products to a factor holding more than `h` of its leaves, and the first
product whose two parts both hold at most `h` leaves is the split.
-/

@[expose] public section

namespace BaseMonoidLattice

namespace FVal

variable {α : Type*} [DecidableEq α] {ι : Type*} [DecidableEq ι]

/-- A leaf set of more than `h ≥ 1` leaves splits at a product subterm into parts of the two
factors, each of at most `h` leaves, and a context of fewer than `|T| - h`; every choice of the
factors' parts, with that context, is again a leaf set. -/
theorem exists_split {κ : α → ι} {h : ℕ} (hh : 1 ≤ h) :
    ∀ {t : FVal α}, t.Valid κ → ∀ T ∈ t.exp, h < T.card →
      ∃ s u : FVal α, mul s u ∈ t.nodes ∧ ∃ A ∈ s.exp, ∃ B ∈ u.exp, ∃ C : Finset α,
        T = A ∪ B ∪ C ∧ A.card ≤ h ∧ B.card ≤ h ∧ C.card + h < T.card ∧
        ∀ A' ∈ s.exp, ∀ B' ∈ u.exp, A' ∪ B' ∪ C ∈ t.exp
  | leaf a, _, T, hT, hlt => by
      rw [exp, Finset.mem_singleton] at hT
      subst hT
      rw [Finset.card_singleton] at hlt
      omega
  | zero, _, T, hT, _ => by simp [exp] at hT
  | one, _, T, hT, hlt => by
      rw [exp, Finset.mem_singleton] at hT
      subst hT
      simp at hlt
  | add s u, hv, T, hT, hlt => by
      rcases Finset.mem_union.mp hT with hT | hT
      · obtain ⟨s', u', hn, A, hA, B, hB, C, hTe, hAc, hBc, hCc, hsub⟩ :=
          exists_split hh hv.1 T hT hlt
        refine ⟨s', u', ?_, A, hA, B, hB, C, hTe, hAc, hBc, hCc,
          fun A' hA' B' hB' => Finset.mem_union_left _ (hsub A' hA' B' hB')⟩
        rw [nodes_add]
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hn)
      · obtain ⟨s', u', hn, A, hA, B, hB, C, hTe, hAc, hBc, hCc, hsub⟩ :=
          exists_split hh hv.2.1 T hT hlt
        refine ⟨s', u', ?_, A, hA, B, hB, C, hTe, hAc, hBc, hCc,
          fun A' hA' B' hB' => Finset.mem_union_right _ (hsub A' hA' B' hB')⟩
        rw [nodes_add]
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hn)
  | mul s u, hv, T, hT, hlt => by
      obtain ⟨X, hX, Y, hY, rfl⟩ := Finset.mem_image₂.mp hT
      have hcard : (X ∪ Y).card = X.card + Y.card :=
        Finset.card_union_of_disjoint (disjoint_of_image (hv.2.2 X hX Y hY))
      by_cases hXs : X.card ≤ h
      · by_cases hYs : Y.card ≤ h
        · refine ⟨s, u, ?_, X, hX, Y, hY, ∅, by rw [Finset.union_empty], hXs, hYs,
            by rw [Finset.card_empty]; omega, fun A' hA' B' hB' => ?_⟩
          · rw [nodes_mul]
            exact Finset.mem_insert_self _ _
          · rw [Finset.union_empty]
            exact Finset.mem_image₂_of_mem hA' hB'
        · obtain ⟨s', u', hn, A, hA, B, hB, C, hTe, hAc, hBc, hCc, hsub⟩ :=
            exists_split hh hv.2.1 Y hY (by omega)
          refine ⟨s', u', ?_, A, hA, B, hB, X ∪ C, ?_, hAc, hBc, ?_, fun A' hA' B' hB' => ?_⟩
          · rw [nodes_mul]
            exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hn)
          · rw [hTe]
            ext x
            simp only [Finset.mem_union]
            tauto
          · have := Finset.card_union_le X C
            omega
          · have h2 := Finset.mem_image₂_of_mem (f := (· ∪ ·)) hX (hsub A' hA' B' hB')
            have e : X ∪ (A' ∪ B' ∪ C) = A' ∪ B' ∪ (X ∪ C) := by
              ext x
              simp only [Finset.mem_union]
              tauto
            rw [e] at h2
            exact h2
      · obtain ⟨s', u', hn, A, hA, B, hB, C, hTe, hAc, hBc, hCc, hsub⟩ :=
          exists_split hh hv.1 X hX (by omega)
        refine ⟨s', u', ?_, A, hA, B, hB, C ∪ Y, ?_, hAc, hBc, ?_, fun A' hA' B' hB' => ?_⟩
        · rw [nodes_mul]
          exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hn)
        · rw [hTe]
          ext x
          simp only [Finset.mem_union]
          tauto
        · have := Finset.card_union_le C Y
          omega
        · have h2 := Finset.mem_image₂_of_mem (f := (· ∪ ·)) (hsub A' hA' B' hB') hY
          have e : A' ∪ B' ∪ C ∪ Y = A' ∪ B' ∪ (C ∪ Y) := by
            ext x
            simp only [Finset.mem_union]
            tauto
          rw [e] at h2
          exact h2

end FVal

end BaseMonoidLattice
