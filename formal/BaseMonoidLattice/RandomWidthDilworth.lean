/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.BandCycles
public import BaseMonoidLattice.RandomWidthChains

/-!
# The width of a relation in the plane is its longest north-west run

`docs/MULTI_BASE_LATTICE.md`, the width paragraph: the width of a relation is the least number of
monotone chains covering it (`FlatCycles.width`). For a relation in the plane it is the most sites
in a run each strictly north-west of the next, `NW x y` when `x` is left of `y` and above it.

Two sites are incomparable in the product order exactly when one is north-west of the other
(`not_comparable_iff`), so a north-west run is an antichain and a monotone chain holds no two sites
of one. Mirsky's argument for `NW` then gives Dilworth's theorem here:

* `card_le_width`: a north-west run has at most `width R` sites, at most one in each chain of a
  cover;
* `coveredBy_nwLen`: grouping sites by the longest north-west run ending at them (`ht`) gives
  `nwLen R` monotone chains covering `R`, since a site north-west of another ends a shorter run
  (`ht_lt`);
* `width_eq_nwLen`: so `width R = nwLen R`.
-/

@[expose] public section

namespace BaseMonoidLattice

namespace RandomWidth

/-- `x` lies strictly north-west of `y`: left of it and above it. -/
def NW (x y : ℕ × ℕ) : Prop := x.1 < y.1 ∧ y.2 < x.2

/-- A north-west run: distinct sites are ordered by `NW`. -/
def NWChain (A : Finset (ℕ × ℕ)) : Prop := ∀ x ∈ A, ∀ y ∈ A, x ≠ y → NW x y ∨ NW y x

lemma not_comparable_iff (x y : ℕ × ℕ) : ¬ Comparable x y ↔ NW x y ∨ NW y x := by
  unfold Comparable NW
  omega

lemma NW_trans {x y z : ℕ × ℕ} (h1 : NW x y) (h2 : NW y z) : NW x z := by
  unfold NW at *
  omega

open Classical in
/-- The most sites in a north-west run inside `R`. -/
noncomputable def nwLen (R : Finset (ℕ × ℕ)) : ℕ :=
  (R.powerset.filter NWChain).sup Finset.card

open Classical in
/-- The most sites in a north-west run inside `R` ending at `x`: holding `x`, every other site
north-west of `x`. -/
noncomputable def ht (R : Finset (ℕ × ℕ)) (x : ℕ × ℕ) : ℕ :=
  (R.powerset.filter (fun A => NWChain A ∧ x ∈ A ∧ ∀ a ∈ A, a ≠ x → NW a x)).sup Finset.card

lemma nwChain_singleton (x : ℕ × ℕ) : NWChain {x} := by
  intro a ha b hb hab
  rw [Finset.mem_singleton] at ha hb
  exact absurd (ha.trans hb.symm) hab

/-- A north-west run inside `R` has at most `nwLen R` sites. -/
lemma card_le_nwLen {R A : Finset (ℕ × ℕ)} (hA : A ⊆ R) (hc : NWChain A) :
    A.card ≤ nwLen R := by
  classical
  unfold nwLen
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA, hc⟩)

lemma ht_attained {R : Finset (ℕ × ℕ)} {x : ℕ × ℕ} (hx : x ∈ R) :
    ∃ A, A ⊆ R ∧ NWChain A ∧ x ∈ A ∧ (∀ a ∈ A, a ≠ x → NW a x) ∧ A.card = ht R x := by
  classical
  unfold ht
  have hmem : {x} ∈ R.powerset.filter (fun A => NWChain A ∧ x ∈ A ∧ ∀ a ∈ A, a ≠ x → NW a x) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hx),
      nwChain_singleton x, Finset.mem_singleton_self x,
      fun a ha hax => absurd (Finset.mem_singleton.mp ha) hax⟩
  obtain ⟨A, hA, hsup⟩ := Finset.exists_mem_eq_sup _ ⟨_, hmem⟩ Finset.card
  obtain ⟨hAR, hc, hxA, hall⟩ := Finset.mem_filter.mp hA
  exact ⟨A, Finset.mem_powerset.mp hAR, hc, hxA, hall, hsup.symm⟩

lemma ht_pos {R : Finset (ℕ × ℕ)} {x : ℕ × ℕ} (hx : x ∈ R) : 1 ≤ ht R x := by
  obtain ⟨A, -, -, hxA, -, hcard⟩ := ht_attained hx
  rw [← hcard]
  exact Finset.card_pos.mpr ⟨x, hxA⟩

lemma ht_le (R : Finset (ℕ × ℕ)) {x : ℕ × ℕ} (hx : x ∈ R) : ht R x ≤ nwLen R := by
  obtain ⟨A, hAR, hc, -, -, hcard⟩ := ht_attained hx
  rw [← hcard]
  exact card_le_nwLen hAR hc

/-- A site north-west of another ends a shorter run: the longest run ending at it extends by the
other. -/
lemma ht_lt {R : Finset (ℕ × ℕ)} {x y : ℕ × ℕ} (hx : x ∈ R) (hy : y ∈ R) (hxy : NW x y) :
    ht R x < ht R y := by
  classical
  obtain ⟨A, hAR, hc, hxA, hall, hcard⟩ := ht_attained hx
  have hbelow : ∀ a ∈ A, NW a y := by
    intro a ha
    by_cases hax : a = x
    · rw [hax]; exact hxy
    · exact NW_trans (hall a ha hax) hxy
  have hyA : y ∉ A := fun h => by
    have := hbelow y h
    unfold NW at this
    omega
  have hle : (insert y A).card ≤ ht R y := by
    unfold ht
    refine Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨?_, ?_, ?_, ?_⟩)
    · exact Finset.mem_powerset.mpr (Finset.insert_subset hy hAR)
    · intro a ha b hb hab
      rw [Finset.mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hab
      · exact Or.inr (hbelow b hb)
      · exact Or.inl (hbelow a ha)
      · exact hc a ha b hb hab
    · exact Finset.mem_insert_self y A
    · intro a ha hay
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact absurd rfl hay
      · exact hbelow a ha
  rw [Finset.card_insert_of_notMem hyA, hcard] at hle
  omega

/-- A north-west run inside `R` has at most `width R` sites: a cover's chains each hold at most
one of its sites. -/
theorem card_le_width {R A : Finset (ℕ × ℕ)} (hA : A ⊆ R) (hc : NWChain A) :
    A.card ≤ FlatCycles.width R := by
  classical
  obtain ⟨chains, hcover, hchains⟩ := FlatCycles.coveredBy_width R
  have hsub : A ⊆ Finset.univ.biUnion (fun i => A.filter (· ∈ chains i)) := by
    intro a ha
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp (hcover (hA ha))
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_filter.mpr ⟨ha, hi⟩⟩
  have hone : ∀ i, (A.filter (· ∈ chains i)).card ≤ 1 := by
    intro i
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨haA, hai⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbA, hbi⟩ := Finset.mem_filter.mp hb
    by_contra hne
    exact (not_comparable_iff a b).mpr (hc a haA b hbA hne) (hchains i a hai b hbi)
  calc A.card ≤ (Finset.univ.biUnion (fun i => A.filter (· ∈ chains i))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ i, (A.filter (· ∈ chains i)).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin (FlatCycles.width R), 1 := Finset.sum_le_sum (fun i _ => hone i)
    _ = FlatCycles.width R := by simp

/-- Mirsky's levels: the sites at each height form a monotone chain, `nwLen R` of them covering
`R`. -/
theorem coveredBy_nwLen (R : Finset (ℕ × ℕ)) : FlatCycles.CoveredBy R (nwLen R) := by
  classical
  refine ⟨fun k => R.filter (fun x => ht R x = k.val + 1), ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_biUnion]
    have h1 := ht_pos hx
    have h2 := ht_le R hx
    exact ⟨⟨ht R x - 1, by omega⟩, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨hx, by dsimp only; omega⟩⟩
  · intro k x hx y hy
    obtain ⟨hxR, hxk⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyR, hyk⟩ := Finset.mem_filter.mp hy
    by_contra hnc
    rcases (not_comparable_iff x y).mp hnc with h | h
    · have := ht_lt hxR hyR h
      omega
    · have := ht_lt hyR hxR h
      omega

/-- Dilworth's theorem in the plane: the width of a relation is its longest north-west run. -/
theorem width_eq_nwLen (R : Finset (ℕ × ℕ)) : FlatCycles.width R = nwLen R := by
  classical
  apply le_antisymm (FlatCycles.width_le (coveredBy_nwLen R))
  unfold nwLen
  apply Finset.sup_le
  intro A hA
  obtain ⟨hAR, hc⟩ := Finset.mem_filter.mp hA
  exact card_le_width (Finset.mem_powerset.mp hAR) hc

end RandomWidth

end BaseMonoidLattice
