/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.CorollaryR

/-!
# O5: the distinct contents over several chains

`docs/MULTI_BASE_LATTICE.md`, O5. Fix a rest start and, for each chain `b` of `R2`, its meeting
values `Z b`. A two-step value `y`'s content is its cuts `b ↦ cutRun (C b) (Z b) y`. In one chain
a later nonempty cut lies wholly above an earlier one, so along the two-step values in order a
chain's cut never returns to a value it has left: it is fixed by how many distinct nonempty cuts
have appeared up to `y`, a count that only grows. The counts of the `w` chains move along a
monotone path, so they take at most `1 + Σ R b` values, `R b` the distinct nonempty cuts of chain
`b`, and with the set of chains whose cut is not empty the contents number at most
`2^w (1 + Σ R b) ≤ 2^w (1 + 3 Σ |Z b|)` (Corollary R). With at most `w` parts per content and the
`Z(x5)` totalling at most `w N`, this is O5's `O(2^w w^3 N)`.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

variable {β γ : Type*} [LinearOrder β] [LinearOrder γ]

/-- In a chain, a later tuple's second value is at least an earlier one's. -/
lemma chain_snd_le {C : Finset (β × γ)} (hC : IsChain' C) {y y' : β} {z z' : γ}
    (h : (y, z) ∈ C) (h' : (y', z') ∈ C) (hy : y < y') : z ≤ z' := by
  rcases hC _ h _ h' with ⟨-, h2⟩ | ⟨h1, -⟩
  · exact h2
  · exact absurd h1 (not_le.mpr hy)

/-- The distinct nonempty cuts of the two-step values of `Y` up to `y`. -/
noncomputable def cutsUpTo (C : Finset (β × γ)) (Z : Finset γ) (Y : Finset β) (y : β) :
    Finset (Finset γ) := by
  classical
  exact ((Y.filter (fun y' => y' ≤ y)).image (cutRun C Z)).filter (fun c => c.Nonempty)

lemma mem_cutsUpTo {C : Finset (β × γ)} {Z : Finset γ} {Y : Finset β} {y : β} {c : Finset γ} :
    c ∈ cutsUpTo C Z Y y ↔ (∃ y' ∈ Y, y' ≤ y ∧ cutRun C Z y' = c) ∧ c.Nonempty := by
  classical
  unfold cutsUpTo
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨y', ⟨hy', h1⟩, h2⟩, h3⟩
    exact ⟨⟨y', hy', h1, h2⟩, h3⟩
  · rintro ⟨⟨y', hy', h1, h2⟩, h3⟩
    exact ⟨⟨y', ⟨hy', h1⟩, h2⟩, h3⟩

lemma cutsUpTo_mono {C : Finset (β × γ)} {Z : Finset γ} {Y : Finset β} {y y' : β}
    (h : y ≤ y') : cutsUpTo C Z Y y ⊆ cutsUpTo C Z Y y' := by
  intro c hc
  obtain ⟨⟨y'', hy'', h1, h2⟩, h3⟩ := mem_cutsUpTo.mp hc
  exact mem_cutsUpTo.mpr ⟨⟨y'', hy'', h1.trans h, h2⟩, h3⟩

/-- Two nonempty cuts with each below the other are equal. -/
lemma cut_eq_of_le_le {A B : Finset γ} (hA : A.Nonempty) (hB : B.Nonempty)
    (h1 : ∀ a ∈ A, ∀ b ∈ B, a ≤ b) (h2 : ∀ b ∈ B, ∀ a ∈ A, b ≤ a) : A = B := by
  ext z
  constructor
  · intro hz
    obtain ⟨b, hb⟩ := hB
    have : z = b := le_antisymm (h1 z hz b hb) (h2 b hb z hz)
    rw [this]
    exact hb
  · intro hz
    obtain ⟨a, ha⟩ := hA
    have : z = a := le_antisymm (h2 z hz a ha) (h1 a ha z hz)
    rw [this]
    exact ha

/-- In a chain, a nonempty cut is fixed by the number of distinct nonempty cuts up to it. -/
lemma cut_eq_of_card_eq {C : Finset (β × γ)} (hC : IsChain' C) (Z : Finset γ) (Y : Finset β)
    {y y' : β} (hy' : y' ∈ Y) (hle : y ≤ y') (hne : (cutRun C Z y).Nonempty)
    (hne' : (cutRun C Z y').Nonempty)
    (hcard : (cutsUpTo C Z Y y).card = (cutsUpTo C Z Y y').card) :
    cutRun C Z y = cutRun C Z y' := by
  have hsub := cutsUpTo_mono (C := C) (Z := Z) (Y := Y) hle
  have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
  have hm : cutRun C Z y' ∈ cutsUpTo C Z Y y' :=
    mem_cutsUpTo.mpr ⟨⟨y', hy', le_refl _, rfl⟩, hne'⟩
  rw [← heq] at hm
  obtain ⟨⟨y'', hy'', hle'', hc⟩, -⟩ := mem_cutsUpTo.mp hm
  rcases eq_or_lt_of_le hle with hyy | hyy
  · rw [hyy]
  rcases eq_or_lt_of_le hle'' with hyy'' | hyy''
  · rw [← hyy'', hc]
  refine cut_eq_of_le_le hne hne' ?_ ?_
  · intro a ha b hb
    exact chain_snd_le hC (mem_cutRun.mp ha).1 (mem_cutRun.mp hb).1 hyy
  · intro b hb a ha
    rw [← hc] at hb
    exact chain_snd_le hC (mem_cutRun.mp hb).1 (mem_cutRun.mp ha).1 hyy''

variable {w : ℕ} (C : Fin w → Finset (β × γ)) (Z : Fin w → Finset γ) (Y : Finset β)

/-- The counts of distinct nonempty cuts up to `y`, one per chain. -/
noncomputable def ranks (y : β) : Fin w → ℕ := fun b => (cutsUpTo (C b) (Z b) Y y).card

/-- The distinct nonempty cuts of chain `b`. -/
noncomputable def cutsAll (b : Fin w) : Finset (Finset γ) := by
  classical
  exact (Y.image (cutRun (C b) (Z b))).filter (fun c => c.Nonempty)

/-- The ranks along the two-step values take at most `1 + Σ R b` values. -/
lemma card_ranks_le :
    (Y.image (ranks C Z Y)).card ≤ 1 + ∑ b, (cutsAll C Z Y b).card := by
  classical
  have hle : ∀ y, ∀ b, ranks C Z Y y b ≤ (cutsAll C Z Y b).card := by
    intro y b
    apply Finset.card_le_card
    intro c hc
    obtain ⟨⟨y', hy', -, h2⟩, h3⟩ := mem_cutsUpTo.mp hc
    unfold cutsAll
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨y', hy', h2⟩, h3⟩
  have hmono : ∀ y y', y ≤ y' → ∀ b, ranks C Z Y y b ≤ ranks C Z Y y' b :=
    fun y y' h b => Finset.card_le_card (cutsUpTo_mono h)
  have hinj : Set.InjOn (fun t : Fin w → ℕ => ∑ b, t b) ↑(Y.image (ranks C Z Y)) := by
    intro t ht t' ht' hsum
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht)
    obtain ⟨y', -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht')
    simp only at hsum
    rcases le_total y y' with h | h
    · funext b
      exact ((Finset.sum_eq_sum_iff_of_le (fun b _ => hmono y y' h b)).mp hsum) b
        (Finset.mem_univ b)
    · funext b
      exact (((Finset.sum_eq_sum_iff_of_le (fun b _ => hmono y' y h b)).mp hsum.symm) b
        (Finset.mem_univ b)).symm
  have hmaps : Set.MapsTo (fun t : Fin w → ℕ => ∑ b, t b) ↑(Y.image (ranks C Z Y))
      ↑(range (1 + ∑ b, (cutsAll C Z Y b).card)) := by
    intro t ht
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ht)
    simp only [Finset.coe_range, Set.mem_Iio]
    have := Finset.sum_le_sum (fun b (_ : b ∈ (Finset.univ : Finset (Fin w))) => hle y b)
    omega
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  rwa [Finset.card_range] at this

/-- O5's transversal count: the distinct contents of the two-step values number at most
`2^w (1 + Σ R b)`. -/
theorem card_contents_le (hC : ∀ b, IsChain' (C b)) :
    (Y.image (fun y b => cutRun (C b) (Z b) y)).card ≤
      2 ^ w * (1 + ∑ b, (cutsAll C Z Y b).card) := by
  classical
  set key := fun y => ((Finset.univ : Finset (Fin w)).filter
    (fun b => (cutRun (C b) (Z b) y).Nonempty), ranks C Z Y y) with hkey
  have hdet : ∀ y ∈ Y, ∀ y' ∈ Y, key y = key y' →
      (fun b => cutRun (C b) (Z b) y) = fun b => cutRun (C b) (Z b) y' := by
    intro y hy y' hy' h
    simp only [hkey, Prod.mk.injEq] at h
    obtain ⟨hP, hR⟩ := h
    funext b
    by_cases hb : (cutRun (C b) (Z b) y).Nonempty
    · have hb' : (cutRun (C b) (Z b) y').Nonempty := by
        have : b ∈ (Finset.univ : Finset (Fin w)).filter
            (fun b => (cutRun (C b) (Z b) y).Nonempty) := Finset.mem_filter.mpr ⟨by simp, hb⟩
        rw [hP] at this
        exact (Finset.mem_filter.mp this).2
      have hr : (cutsUpTo (C b) (Z b) Y y).card = (cutsUpTo (C b) (Z b) Y y').card :=
        congrFun hR b
      rcases le_total y y' with h | h
      · exact cut_eq_of_card_eq (hC b) (Z b) Y hy' h hb hb' hr
      · exact (cut_eq_of_card_eq (hC b) (Z b) Y hy h hb' hb hr.symm).symm
    · have hb' : ¬ (cutRun (C b) (Z b) y').Nonempty := by
        intro hne
        have : b ∈ (Finset.univ : Finset (Fin w)).filter
            (fun b => (cutRun (C b) (Z b) y').Nonempty) := Finset.mem_filter.mpr ⟨by simp, hne⟩
        rw [← hP] at this
        exact hb (Finset.mem_filter.mp this).2
      rw [Finset.not_nonempty_iff_eq_empty.mp hb, Finset.not_nonempty_iff_eq_empty.mp hb']
  have hfac : Y.image (fun y b => cutRun (C b) (Z b) y) ⊆
      (Y.image key).image (fun k => if h : ∃ y ∈ Y, key y = k then
        (fun b => cutRun (C b) (Z b) (Classical.choose h)) else fun _ => ∅) := by
    intro c hc
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hc
    refine Finset.mem_image.mpr ⟨key y, Finset.mem_image.mpr ⟨y, hy, rfl⟩, ?_⟩
    have h : ∃ y' ∈ Y, key y' = key y := ⟨y, hy, rfl⟩
    simp only [h, ↓reduceDIte]
    obtain ⟨hy0, hk0⟩ := Classical.choose_spec h
    exact hdet _ hy0 y hy hk0
  have hkeys : Y.image key ⊆ (Finset.univ : Finset (Fin w)).powerset ×ˢ Y.image (ranks C Z Y) := by
    intro k hk
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
      Finset.mem_image.mpr ⟨y, hy, rfl⟩⟩
  calc (Y.image (fun y b => cutRun (C b) (Z b) y)).card
      ≤ ((Y.image key).image _).card := Finset.card_le_card hfac
    _ ≤ (Y.image key).card := Finset.card_image_le
    _ ≤ ((Finset.univ : Finset (Fin w)).powerset ×ˢ Y.image (ranks C Z Y)).card :=
        Finset.card_le_card hkeys
    _ = 2 ^ w * (Y.image (ranks C Z Y)).card := by
        rw [Finset.card_product, Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
    _ ≤ 2 ^ w * (1 + ∑ b, (cutsAll C Z Y b).card) :=
        Nat.mul_le_mul_left _ (card_ranks_le C Z Y)

/-- With Corollary R, at most `2^w (1 + 3 Σ |Z b|)` distinct contents. -/
theorem card_contents_le_three (hC : ∀ b, IsChain' (C b)) :
    (Y.image (fun y b => cutRun (C b) (Z b) y)).card ≤
      2 ^ w * (1 + 3 * ∑ b, (Z b).card) := by
  classical
  refine (card_contents_le C Z Y hC).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left ?_ 1))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  have h1 := sum_distinct_cutRuns_le (hC b) (Z b) Y
  have h2 : (cutsAll C Z Y b).card ≤ ∑ c ∈ Y.image (cutRun (C b) (Z b)), c.card := by
    unfold cutsAll
    calc ((Y.image (cutRun (C b) (Z b))).filter (fun c => c.Nonempty)).card
        = ∑ c ∈ (Y.image (cutRun (C b) (Z b))).filter (fun c => c.Nonempty), 1 :=
          Finset.card_eq_sum_ones _
      _ ≤ ∑ c ∈ (Y.image (cutRun (C b) (Z b))).filter (fun c => c.Nonempty), c.card :=
          Finset.sum_le_sum (fun c hc => Finset.card_pos.mpr (Finset.mem_filter.mp hc).2)
      _ ≤ ∑ c ∈ Y.image (cutRun (C b) (Z b)), c.card :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => Nat.zero_le _)
  omega

end BaseMonoidLattice
