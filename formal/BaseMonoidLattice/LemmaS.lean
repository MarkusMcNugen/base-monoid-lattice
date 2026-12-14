/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.LemmaA

/-!
# Lemma S (short runs bound bicliques)

`docs/MULTI_BASE_LATTICE.md`, appendix: let `Ri` hold all of `P × Q`, with
every out-run of a value of `P` and every in-run of a value of `Q` shorter
than `T`. Then `|P| + |Q| < T (w + 1)`. The chains are a partition of the
tuples into `w` classes, each a chain; restricted to `P × Q` they stay
chains, so the statement is made on `P × Q` alone. The proof is the
document's: the least `p` uses `t` chains, so `|Q| ≤ t (T - 1)`; a chain of
`p` other than the one holding `(p, min Q)` holds some `(p, q)` with
`q > min Q`, so it holds no `(p', min Q)` with `p' > p`, and the in-run of
`min Q` falls in the other `w - t + 1` chains.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

theorem lemmaS {w T : ℕ} (P : Finset α) (Q : Finset β) (hP : P.Nonempty) (hQ : Q.Nonempty)
    (chainOf : α × β → Fin w)
    (hchain : ∀ i, IsChain' ((P ×ˢ Q).filter (fun t => chainOf t = i)))
    (hout : ∀ p ∈ P, ∀ i, (Q.filter (fun q => chainOf (p, q) = i)).card < T)
    (hin : ∀ q ∈ Q, ∀ i, (P.filter (fun p => chainOf (p, q) = i)).card < T) :
    P.card + Q.card < T * (w + 1) := by
  classical
  set p := P.min' hP with hp
  set q₁ := Q.min' hQ with hq₁
  have hpP : p ∈ P := P.min'_mem hP
  have hq₁Q : q₁ ∈ Q := Q.min'_mem hQ
  -- the chains p uses
  set S := Q.image (fun q => chainOf (p, q)) with hS
  set t := S.card with ht
  have hT : 1 ≤ T := by
    have := hout p hpP (chainOf (p, q₁))
    omega
  -- |Q| ≤ t (T - 1)
  have hQcard : Q.card ≤ t * (T - 1) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun q => chainOf (p, q)) (t := S)
      (fun q hq => Finset.mem_image_of_mem _ hq)]
    calc ∑ i ∈ S, (Q.filter (fun q => chainOf (p, q) = i)).card
        ≤ ∑ _i ∈ S, (T - 1) := by
          apply Finset.sum_le_sum
          intro i _
          have := hout p hpP i
          omega
      _ = t * (T - 1) := by simp [ht]
  set i₁ := chainOf (p, q₁) with hi₁
  have hi₁S : i₁ ∈ S := Finset.mem_image_of_mem _ hq₁Q
  -- the in-run of q₁ avoids every chain of p but i₁
  set A := Finset.univ \ (S.erase i₁) with hA
  have hmaps : ∀ p' ∈ P, chainOf (p', q₁) ∈ A := by
    intro p' hp'
    rw [hA, Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hmem
    obtain ⟨hne, hmemS⟩ := Finset.mem_erase.mp hmem
    obtain ⟨q, hq, hqi⟩ := Finset.mem_image.mp hmemS
    have hpp' : p ≤ p' := P.min'_le p' hp'
    rcases eq_or_lt_of_le hpp' with heq | hlt
    · exact hne (by rw [← heq])
    · have hqq : q₁ ≤ q := Q.min'_le q hq
      rcases eq_or_lt_of_le hqq with hqe | hqlt
      · exact hne (by rw [← hqi, ← hqe, hi₁])
      · have h1 : (p, q) ∈ (P ×ˢ Q).filter (fun t => chainOf t = chainOf (p', q₁)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hpP, hq⟩, hqi⟩
        have h2 : (p', q₁) ∈ (P ×ˢ Q).filter (fun t => chainOf t = chainOf (p', q₁)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp', hq₁Q⟩, rfl⟩
        rcases hchain _ _ h1 _ h2 with ⟨_, h⟩ | ⟨h, _⟩
        · exact absurd h (not_le.mpr hqlt)
        · exact absurd h (not_le.mpr hlt)
  have hAcard : A.card = w - t + 1 := by
    have hSw : t ≤ w := by
      have := Finset.card_le_univ S
      simpa [ht] using this
    have ht1 : 1 ≤ t := Finset.card_pos.mpr ⟨i₁, hi₁S⟩
    rw [hA, Finset.card_univ_sdiff, Fintype.card_fin, Finset.card_erase_of_mem hi₁S]
    omega
  have hPcard : P.card ≤ (w - t + 1) * (T - 1) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p' => chainOf (p', q₁)) (t := A) hmaps]
    calc ∑ i ∈ A, (P.filter (fun p' => chainOf (p', q₁) = i)).card
        ≤ ∑ _i ∈ A, (T - 1) := by
          apply Finset.sum_le_sum
          intro i _
          have := hin q₁ hq₁Q i
          omega
      _ = (w - t + 1) * (T - 1) := by simp [hAcard]
  have ht1 : 1 ≤ t := Finset.card_pos.mpr ⟨i₁, hi₁S⟩
  have hSw : t ≤ w := by
    have := Finset.card_le_univ S
    simpa [ht] using this
  have hsum : (w - t + 1) * (T - 1) + t * (T - 1) = (w + 1) * (T - 1) := by
    rw [← Nat.add_mul]
    congr 1
    omega
  calc P.card + Q.card ≤ (w - t + 1) * (T - 1) + t * (T - 1) := Nat.add_le_add hPcard hQcard
    _ = (w + 1) * (T - 1) := hsum
    _ < T * (w + 1) := by
      rw [Nat.mul_comm T]
      apply Nat.mul_lt_mul_of_pos_left (by omega) (by omega)

end BaseMonoidLattice
