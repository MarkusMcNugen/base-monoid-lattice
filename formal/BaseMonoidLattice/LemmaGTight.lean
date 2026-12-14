/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.LemmaG

/-!
# Lemma G is tight

`docs/MULTI_BASE_LATTICE.md`, appendix, after Lemma G: with `n = s^2` and
the values `(i, j)` ordered in blocks of `s` rows, then by `j`, then by
the row within the block, both relations have width exactly `s`. Value
`(i, j)` sits at `gKey s i j = (i / s) s^3 + j s + i % s`. The values of
one row class `i % s` form a chain of `Ra` (a later block has larger `i`
and larger keys); the values of one block form a chain of `Rb` (keys rise
with `j`). One block's anti-diagonal is an antichain of `Ra`, and one
value per block with `j` falling is an antichain of `Rb`, so neither
relation has a cover with fewer than `s` chains.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

/-- The position of value `(i, j)` in the block order. -/
def gKey (s i j : ℕ) : ℕ := i / s * (s * s * s) + j * s + i % s

/-- The pairs `(i, j)` with `i, j < s^2`. -/
def gPairs (s : ℕ) : Finset (ℕ × ℕ) := Finset.range (s * s) ×ˢ Finset.range (s * s)

/-- The relation joining value `(i, j)` to `a_i = i`. -/
def gRa (s : ℕ) : Finset (ℕ × ℕ) := (gPairs s).image (fun p => (gKey s p.1 p.2, p.1))

/-- The relation joining value `(i, j)` to `b_j = j`. -/
def gRb (s : ℕ) : Finset (ℕ × ℕ) := (gPairs s).image (fun p => (gKey s p.1 p.2, p.2))

/-- The chains of `Ra`: one row class each. -/
def gCa (s : ℕ) (k : Fin s) : Finset (ℕ × ℕ) :=
  ((gPairs s).filter (fun p => p.1 % s = k)).image (fun p => (gKey s p.1 p.2, p.1))

/-- The chains of `Rb`: one block each. -/
def gCb (s : ℕ) (k : Fin s) : Finset (ℕ × ℕ) :=
  ((gPairs s).filter (fun p => p.1 / s = k)).image (fun p => (gKey s p.1 p.2, p.2))

lemma gKey_lt_block (s i j : ℕ) (hs : 0 < s) (hj : j < s * s) :
    j * s + i % s < s * s * s := by
  have h1 : i % s < s := Nat.mod_lt i hs
  have h2 : (j + 1) * s ≤ (s * s) * s := Nat.mul_le_mul_right s (Nat.succ_le_of_lt hj)
  have h3 : (j + 1) * s = j * s + s := Nat.succ_mul j s
  omega

lemma gKey_small (s i j : ℕ) (hi : i < s) : gKey s i j = j * s + i := by
  unfold gKey
  rw [Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
  ring

lemma gKey_block (s b j : ℕ) (hs : 0 < s) : gKey s (b * s) j = b * (s * s * s) + j * s := by
  unfold gKey
  rw [Nat.mul_div_cancel b hs, Nat.mul_mod_left]
  ring

lemma gCa_chain (s : ℕ) (hs : 0 < s) (k : Fin s) : IsChain' (gCa s k) := by
  have hblock : ∀ a b : ℕ, a % s = b % s → a < b → a / s < b / s := by
    intro a b hab hlt
    by_contra hge
    have hge' : b / s ≤ a / s := not_lt.mp hge
    have h1 := Nat.mul_le_mul_left s hge'
    have ea := Nat.div_add_mod a s
    have eb := Nat.div_add_mod b s
    omega
  have hkey : ∀ a b c d : ℕ, a / s < b / s → c < s * s → gKey s a c < gKey s b d := by
    intro a b c d hab hc
    have hm := Nat.mul_le_mul_right (s * s * s) (Nat.succ_le_of_lt hab)
    have hs1 := Nat.succ_mul (a / s) (s * s * s)
    have hb := gKey_lt_block s a c hs hc
    unfold gKey
    omega
  intro x hx y hy
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨hpP, hpk⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqP, hqk⟩ := Finset.mem_filter.mp hq
  have hpj : p.2 < s * s := Finset.mem_range.mp (Finset.mem_product.mp hpP).2
  have hqj : q.2 < s * s := Finset.mem_range.mp (Finset.mem_product.mp hqP).2
  have hmod : p.1 % s = q.1 % s := hpk.trans hqk.symm
  rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
  · exact Or.inl ⟨le_of_lt (hkey p.1 q.1 p.2 q.2 (hblock _ _ hmod hlt) hpj), le_of_lt hlt⟩
  · rcases le_total (gKey s p.1 p.2) (gKey s q.1 q.2) with h | h
    · exact Or.inl ⟨h, le_of_eq heq⟩
    · exact Or.inr ⟨h, le_of_eq heq.symm⟩
  · exact Or.inr ⟨le_of_lt (hkey q.1 p.1 q.2 p.2 (hblock _ _ hmod.symm hgt) hqj), le_of_lt hgt⟩

lemma gCb_chain (s : ℕ) (hs : 0 < s) (k : Fin s) : IsChain' (gCb s k) := by
  have hkey : ∀ a b c d : ℕ, a / s = b / s → c < d → gKey s a c < gKey s b d := by
    intro a b c d hab hcd
    have hm := Nat.mul_le_mul_right s (Nat.succ_le_of_lt hcd)
    have hs1 := Nat.succ_mul c s
    have hr := Nat.mod_lt a hs
    unfold gKey
    rw [hab]
    omega
  intro x hx y hy
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨_, hpk⟩ := Finset.mem_filter.mp hp
  obtain ⟨_, hqk⟩ := Finset.mem_filter.mp hq
  have hblk : p.1 / s = q.1 / s := hpk.trans hqk.symm
  rcases lt_trichotomy p.2 q.2 with hlt | heq | hgt
  · exact Or.inl ⟨le_of_lt (hkey p.1 q.1 p.2 q.2 hblk hlt), le_of_lt hlt⟩
  · rcases le_total (gKey s p.1 p.2) (gKey s q.1 q.2) with h | h
    · exact Or.inl ⟨h, le_of_eq heq⟩
    · exact Or.inr ⟨h, le_of_eq heq.symm⟩
  · exact Or.inr ⟨le_of_lt (hkey q.1 p.1 q.2 p.2 hblk.symm hgt), le_of_lt hgt⟩

lemma gRa_cover (s : ℕ) (hs : 0 < s) : gRa s ⊆ Finset.univ.biUnion (gCa s) := by
  intro t ht
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
  exact Finset.mem_biUnion.mpr ⟨⟨p.1 % s, Nat.mod_lt _ hs⟩, Finset.mem_univ _,
    Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩, rfl⟩⟩

lemma gRb_cover (s : ℕ) (hs : 0 < s) : gRb s ⊆ Finset.univ.biUnion (gCb s) := by
  intro t ht
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
  have hpi : p.1 < s * s := Finset.mem_range.mp (Finset.mem_product.mp hp).1
  have hlt : p.1 / s < s := (Nat.div_lt_iff_lt_mul hs).mpr hpi
  exact Finset.mem_biUnion.mpr ⟨⟨p.1 / s, hlt⟩, Finset.mem_univ _,
    Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩, rfl⟩⟩

/-- One block's anti-diagonal: an antichain of `Ra` with `s` tuples. -/
lemma gRa_antichain (s : ℕ) :
    ∃ A ⊆ gRa s, A.card = s ∧ ∀ a ∈ A, ∀ b ∈ A, Comparable a b → a = b := by
  have hss : s ≤ s * s := Nat.le_mul_self s
  refine ⟨(Finset.range s).image (fun j => (gKey s (s - 1 - j) j, s - 1 - j)), ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
    have hj' := Finset.mem_range.mp hj
    exact Finset.mem_image.mpr ⟨(s - 1 - j, j), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, rfl⟩
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    intro j hj j' hj' h
    have h2 : s - 1 - j = s - 1 - j' := (Prod.mk.inj h).2
    have hj1 := Finset.mem_range.mp (Finset.mem_coe.mp hj)
    have hj2 := Finset.mem_range.mp (Finset.mem_coe.mp hj')
    omega
  · have hlt : ∀ j j', j < j' → j' < s →
        gKey s (s - 1 - j) j < gKey s (s - 1 - j') j' := by
      intro j j' hjj hj'
      rw [gKey_small s _ _ (by omega), gKey_small s _ _ (by omega)]
      have h1 := Nat.mul_le_mul_right s (Nat.succ_le_of_lt hjj)
      have h2 := Nat.succ_mul j s
      omega
    intro a ha b hb hab
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j', hj', rfl⟩ := Finset.mem_image.mp hb
    have hj1 := Finset.mem_range.mp hj
    have hj2 := Finset.mem_range.mp hj'
    rcases lt_trichotomy j j' with hjj | rfl | hjj
    · exfalso
      have hk := hlt j j' hjj hj2
      rcases hab with ⟨_, h2⟩ | ⟨h1, _⟩
      · have h2' : s - 1 - j ≤ s - 1 - j' := h2
        omega
      · have h1' : gKey s (s - 1 - j') j' ≤ gKey s (s - 1 - j) j := h1
        omega
    · rfl
    · exfalso
      have hk := hlt j' j hjj hj1
      rcases hab with ⟨h1, _⟩ | ⟨_, h2⟩
      · have h1' : gKey s (s - 1 - j) j ≤ gKey s (s - 1 - j') j' := h1
        omega
      · have h2' : s - 1 - j' ≤ s - 1 - j := h2
        omega

/-- One value per block with `j` falling: an antichain of `Rb` with `s`
tuples. -/
lemma gRb_antichain (s : ℕ) (hs : 0 < s) :
    ∃ A ⊆ gRb s, A.card = s ∧ ∀ a ∈ A, ∀ b ∈ A, Comparable a b → a = b := by
  have hss : s ≤ s * s := Nat.le_mul_self s
  have hsss : s * s ≤ s * s * s := Nat.le_mul_of_pos_right (s * s) hs
  refine ⟨(Finset.range s).image (fun b => (gKey s (b * s) (s - 1 - b), s - 1 - b)), ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
    have hb' := Finset.mem_range.mp hb
    have hbs : b * s < s * s := Nat.mul_lt_mul_of_pos_right hb' hs
    exact Finset.mem_image.mpr ⟨(b * s, s - 1 - b), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hbs, Finset.mem_range.mpr (by omega)⟩, rfl⟩
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    intro b hb b' hb' h
    have h2 : s - 1 - b = s - 1 - b' := (Prod.mk.inj h).2
    have hb1 := Finset.mem_range.mp (Finset.mem_coe.mp hb)
    have hb2 := Finset.mem_range.mp (Finset.mem_coe.mp hb')
    omega
  · have hlt : ∀ b b', b < b' → b' < s →
        gKey s (b * s) (s - 1 - b) < gKey s (b' * s) (s - 1 - b') := by
      intro b b' hbb hb'
      rw [gKey_block s _ _ hs, gKey_block s _ _ hs]
      have h1 := Nat.mul_le_mul_right (s * s * s) (Nat.succ_le_of_lt hbb)
      have h2 := Nat.succ_mul b (s * s * s)
      have h3 : (s - 1 - b) * s < s * s := Nat.mul_lt_mul_of_pos_right (by omega) hs
      omega
    intro a ha c hc hac
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hc
    have hb1 := Finset.mem_range.mp hb
    have hb2 := Finset.mem_range.mp hb'
    rcases lt_trichotomy b b' with hbb | rfl | hbb
    · exfalso
      have hk := hlt b b' hbb hb2
      rcases hac with ⟨_, h2⟩ | ⟨h1, _⟩
      · have h2' : s - 1 - b ≤ s - 1 - b' := h2
        omega
      · have h1' : gKey s (b' * s) (s - 1 - b') ≤ gKey s (b * s) (s - 1 - b) := h1
        omega
    · rfl
    · exfalso
      have hk := hlt b' b hbb hb1
      rcases hac with ⟨h1, _⟩ | ⟨_, h2⟩
      · have h1' : gKey s (b * s) (s - 1 - b) ≤ gKey s (b' * s) (s - 1 - b') := h1
        omega
      · have h2' : s - 1 - b' ≤ s - 1 - b := h2
        omega

/-- Lemma G is tight: in the block order both relations are covered by
`s` chains, and no cover of either has fewer than `s` chains, so both
have width exactly `s = sqrt n`. -/
theorem lemmaG_tight (s : ℕ) (hs : 0 < s) :
    (gRa s ⊆ Finset.univ.biUnion (gCa s) ∧ ∀ k, IsChain' (gCa s k)) ∧
    (gRb s ⊆ Finset.univ.biUnion (gCb s) ∧ ∀ k, IsChain' (gCb s k)) ∧
    (∀ (w : ℕ) (ca : Fin w → Finset (ℕ × ℕ)), gRa s ⊆ Finset.univ.biUnion ca →
      (∀ k, IsChain' (ca k)) → s ≤ w) ∧
    (∀ (w : ℕ) (cb : Fin w → Finset (ℕ × ℕ)), gRb s ⊆ Finset.univ.biUnion cb →
      (∀ k, IsChain' (cb k)) → s ≤ w) := by
  refine ⟨⟨gRa_cover s hs, gCa_chain s hs⟩, ⟨gRb_cover s hs, gCb_chain s hs⟩, ?_, ?_⟩
  · intro w ca hcov hch
    obtain ⟨A, hA, hcard, hanti⟩ := gRa_antichain s
    rw [← hcard]
    exact antichain_card_le (gRa s) ca hcov hch A hA hanti
  · intro w cb hcov hch
    obtain ⟨A, hA, hcard, hanti⟩ := gRb_antichain s hs
    rw [← hcard]
    exact antichain_card_le (gRb s) cb hcov hch A hA hanti

end BaseMonoidLattice
