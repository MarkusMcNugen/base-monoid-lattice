/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import Mathlib

/-!
# Erdős–Szekeres (for Lemma G and Corollary G1)

Indices come from a linear order `ι`, and `S` is a finite set of them. A
set `T ⊆ S` is rising for `f : ι → α` when `f` rises with the index along
it, and falling when `f` falls. If `f` is injective on `S`, every rising
set has at most `r` indices and every falling one at most `s`, then
`|S| ≤ r s`. Each `k ∈ S` is labelled by the largest rising and the
largest falling set ending at `k`; for `j < k` in `S`, `f j < f k` makes
the rising label of `k` exceed that of `j` and `f k < f j` does the same
for the falling label, so the labels are distinct and lie in
`[1, r] × [1, s]`.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

variable {ι α : Type*} [LinearOrder ι] [LinearOrder α]

/-- `f` rises along `T`. -/
def Rising (f : ι → α) (T : Finset ι) : Prop := ∀ a ∈ T, ∀ b ∈ T, a < b → f a < f b

/-- `f` falls along `T`. -/
def Falling (f : ι → α) (T : Finset ι) : Prop := ∀ a ∈ T, ∀ b ∈ T, a < b → f b < f a

/-- The subsets of `S` up to `k`, holding `k`, along which `f` rises. -/
noncomputable def risingEndingAt (f : ι → α) (S : Finset ι) (k : ι) : Finset (Finset ι) := by
  classical
  exact ((S.filter (fun i => i ≤ k)).powerset).filter (fun T => k ∈ T ∧ Rising f T)

lemma mem_risingEndingAt {f : ι → α} {S : Finset ι} {k : ι} {T : Finset ι} :
    T ∈ risingEndingAt f S k ↔ T ⊆ S.filter (fun i => i ≤ k) ∧ k ∈ T ∧ Rising f T := by
  classical
  unfold risingEndingAt
  rw [Finset.mem_filter, Finset.mem_powerset]

/-- The largest rising set ending at `k`. -/
noncomputable def incLen (f : ι → α) (S : Finset ι) (k : ι) : ℕ :=
  (risingEndingAt f S k).sup Finset.card

lemma singleton_mem_rising (f : ι → α) {S : Finset ι} {k : ι} (hk : k ∈ S) :
    {k} ∈ risingEndingAt f S k := by
  rw [mem_risingEndingAt]
  refine ⟨?_, Finset.mem_singleton_self k, ?_⟩
  · intro x hx
    rw [Finset.mem_singleton] at hx
    rw [hx]
    exact Finset.mem_filter.mpr ⟨hk, le_refl _⟩
  · intro a ha b hb hab
    rw [Finset.mem_singleton] at ha hb
    rw [ha, hb] at hab
    exact absurd hab (lt_irrefl _)

lemma one_le_incLen (f : ι → α) {S : Finset ι} {k : ι} (hk : k ∈ S) : 1 ≤ incLen f S k := by
  unfold incLen
  have := Finset.le_sup (f := Finset.card) (singleton_mem_rising f hk)
  rwa [Finset.card_singleton] at this

lemma exists_rising_witness (f : ι → α) {S : Finset ι} {k : ι} (hk : k ∈ S) :
    ∃ T ∈ risingEndingAt f S k, T.card = incLen f S k := by
  obtain ⟨T, hT, hcard⟩ :=
    Finset.exists_mem_eq_sup (risingEndingAt f S k) ⟨{k}, singleton_mem_rising f hk⟩ Finset.card
  exact ⟨T, hT, hcard.symm⟩

/-- The step: `j < k` in `S` with `f j < f k` gives `incLen f S j < incLen f S k`. -/
lemma incLen_lt (f : ι → α) {S : Finset ι} {j k : ι} (hj : j ∈ S) (hk : k ∈ S) (hjk : j < k)
    (hf : f j < f k) : incLen f S j < incLen f S k := by
  obtain ⟨T, hT, hcard⟩ := exists_rising_witness f hj
  rw [mem_risingEndingAt] at hT
  obtain ⟨hsub, hjT, hrise⟩ := hT
  have hleJ : ∀ x ∈ T, x ≤ j := fun x hx => (Finset.mem_filter.mp (hsub hx)).2
  have hkT : k ∉ T := fun hkT => absurd (hleJ k hkT) (not_le.mpr hjk)
  have hmem : insert k T ∈ risingEndingAt f S k := by
    rw [mem_risingEndingAt]
    refine ⟨?_, Finset.mem_insert_self _ _, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with hxk | hxT
      · rw [hxk]
        exact Finset.mem_filter.mpr ⟨hk, le_refl _⟩
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (hsub hxT)).1,
          le_trans (hleJ x hxT) (le_of_lt hjk)⟩
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with hak | haT
      · rcases Finset.mem_insert.mp hb with hbk | hbT
        · rw [hak, hbk] at hab
          exact absurd hab (lt_irrefl _)
        · rw [hak] at hab
          exact absurd (lt_trans (lt_of_lt_of_le hab (hleJ b hbT)) hjk) (lt_irrefl _)
      · rcases Finset.mem_insert.mp hb with hbk | hbT
        · rw [hbk]
          rcases eq_or_lt_of_le (hleJ a haT) with hea | hlt
          · rw [hea]
            exact hf
          · exact lt_trans (hrise a haT j hjT hlt) hf
        · exact hrise a haT b hbT hab
  have hle : (insert k T).card ≤ incLen f S k := Finset.le_sup (f := Finset.card) hmem
  rw [Finset.card_insert_of_notMem hkT] at hle
  omega

/-- The largest falling set ending at `k`: a rising set of `f` read in the
order dual. -/
noncomputable def decLen (f : ι → α) (S : Finset ι) (k : ι) : ℕ :=
  incLen (fun i => OrderDual.toDual (f i)) S k

lemma decLen_lt (f : ι → α) {S : Finset ι} {j k : ι} (hj : j ∈ S) (hk : k ∈ S) (hjk : j < k)
    (hf : f k < f j) : decLen f S j < decLen f S k :=
  incLen_lt (fun i => OrderDual.toDual (f i)) hj hk hjk (OrderDual.toDual_lt_toDual.mpr hf)

lemma one_le_decLen (f : ι → α) {S : Finset ι} {k : ι} (hk : k ∈ S) : 1 ≤ decLen f S k :=
  one_le_incLen _ hk

/-- Erdős–Szekeres: if `f` is injective on `S`, every rising set in `S`
has at most `r` indices and every falling one at most `s`, then
`|S| ≤ r s`. -/
theorem erdos_szekeres (f : ι → α) (S : Finset ι) (r s : ℕ)
    (hinj : ∀ i ∈ S, ∀ j ∈ S, f i = f j → i = j)
    (hinc : ∀ T ⊆ S, Rising f T → T.card ≤ r)
    (hdec : ∀ T ⊆ S, Falling f T → T.card ≤ s) : S.card ≤ r * s := by
  have hincS : ∀ k ∈ S, incLen f S k ≤ r := by
    intro k hk
    obtain ⟨T, hT, hcard⟩ := exists_rising_witness f hk
    rw [mem_risingEndingAt] at hT
    rw [← hcard]
    exact hinc T (fun x hx => (Finset.mem_filter.mp (hT.1 hx)).1) hT.2.2
  have hdecS : ∀ k ∈ S, decLen f S k ≤ s := by
    intro k hk
    obtain ⟨T, hT, hcard⟩ := exists_rising_witness (fun i => OrderDual.toDual (f i)) hk
    rw [mem_risingEndingAt] at hT
    unfold decLen
    rw [← hcard]
    apply hdec T (fun x hx => (Finset.mem_filter.mp (hT.1 hx)).1)
    intro a ha b hb hab
    exact OrderDual.toDual_lt_toDual.mp (hT.2.2 a ha b hb hab)
  have hmaps : ∀ k ∈ S, (incLen f S k, decLen f S k) ∈ Finset.Icc 1 r ×ˢ Finset.Icc 1 s := by
    intro k hk
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨one_le_incLen f hk, hincS k hk⟩, ⟨one_le_decLen f hk, hdecS k hk⟩⟩
  have hinj' : Set.InjOn (fun k => (incLen f S k, decLen f S k)) (S : Set ι) := by
    intro j hj k hk hjk
    have hjS : j ∈ S := Finset.mem_coe.mp hj
    have hkS : k ∈ S := Finset.mem_coe.mp hk
    have h1 : incLen f S j = incLen f S k := (Prod.mk.inj hjk).1
    have h2 : decLen f S j = decLen f S k := (Prod.mk.inj hjk).2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rcases lt_trichotomy (f j) (f k) with h | h | h
      · have := incLen_lt f hjS hkS hlt h
        omega
      · exact hne (hinj j hjS k hkS h)
      · have := decLen_lt f hjS hkS hlt h
        omega
    · rcases lt_trichotomy (f k) (f j) with h | h | h
      · have := incLen_lt f hkS hjS hgt h
        omega
      · exact hne (hinj k hkS j hjS h).symm
      · have := decLen_lt f hkS hjS hgt h
        omega
  calc S.card ≤ (Finset.Icc 1 r ×ˢ Finset.Icc 1 s).card :=
        Finset.card_le_card_of_injOn _ (fun k hk => hmaps k hk) hinj'
    _ = r * s := by simp

end BaseMonoidLattice
