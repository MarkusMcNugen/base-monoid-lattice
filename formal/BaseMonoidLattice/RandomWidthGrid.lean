/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.UniformCycles
public import BaseMonoidLattice.RandomWidthDilworth

/-!
# The width of a relation as a last-passage value

`docs/MULTI_BASE_LATTICE.md`, the width paragraph; `RandomWidthDilworth.lean` for the width as
the longest north-west run, `RandomWidthChains.lean` for the last-passage value as the longest
increasing chain. Reflecting the second coordinate of a relation on `m` values turns north-west
runs into chains increasing in both coordinates, and a relation reads as `m` rows of `m` bits.

* `flipRel`: the reflection, an involution of the relations on `m` values keeping their size
  (`flipRel_flipRel`, `card_flipRel`).
* `nwLen_eq_incLen`: the longest north-west run of a relation is the longest increasing chain of
  its reflection (`incLen`).
* `incLen_eq_lastL`: the longest increasing chain of a relation is the last-passage value of its
  rows of bits (`grid`), the sites shifted up by one.
* `width_eq_lastL`: so the width of a relation on `m` values is the last-passage value of its
  reflection's rows of bits.
-/

@[expose] public section

namespace BaseMonoidLattice

namespace RandomWidth

open FlatCycles (pairs)

lemma mem_pairs {m : ℕ} {x : ℕ × ℕ} : x ∈ pairs m ↔ x.1 < m ∧ x.2 < m := by
  simp [pairs, Finset.mem_product]

/-- The reflection of the second coordinate within `m` values. -/
def flipPt (m : ℕ) (x : ℕ × ℕ) : ℕ × ℕ := (x.1, m - 1 - x.2)

/-- A relation reflected within `m` values. -/
def flipRel (m : ℕ) (R : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) := R.image (flipPt m)

lemma flipPt_flipPt {m : ℕ} {x : ℕ × ℕ} (hx : x.2 < m) : flipPt m (flipPt m x) = x :=
  Prod.ext rfl (by dsimp only [flipPt]; omega)

lemma flipPt_mem {m : ℕ} {x : ℕ × ℕ} (hx : x ∈ pairs m) : flipPt m x ∈ pairs m := by
  rw [mem_pairs] at hx ⊢
  dsimp only [flipPt]
  omega

lemma flipRel_subset {m : ℕ} {R : Finset (ℕ × ℕ)} (hR : R ⊆ pairs m) :
    flipRel m R ⊆ pairs m := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  exact flipPt_mem (hR hx)

lemma flipRel_flipRel {m : ℕ} {R : Finset (ℕ × ℕ)} (hR : R ⊆ pairs m) :
    flipRel m (flipRel m R) = R := by
  unfold flipRel
  rw [Finset.image_image]
  have h : Set.EqOn (flipPt m ∘ flipPt m) id R :=
    fun x hx => flipPt_flipPt (mem_pairs.mp (hR hx)).2
  rw [Finset.image_congr h, Finset.image_id]

lemma flipPt_injOn {m : ℕ} {R : Finset (ℕ × ℕ)} (hR : R ⊆ pairs m) :
    Set.InjOn (flipPt m) R := by
  intro x hx y hy h
  rw [← flipPt_flipPt (mem_pairs.mp (hR hx)).2, ← flipPt_flipPt (mem_pairs.mp (hR hy)).2, h]

lemma card_flipRel {m : ℕ} {R : Finset (ℕ × ℕ)} (hR : R ⊆ pairs m) :
    (flipRel m R).card = R.card :=
  Finset.card_image_of_injOn (flipPt_injOn hR)

open Classical in
/-- The most sites of `S` in a chain increasing strictly in both coordinates. -/
noncomputable def incLen (S : Finset (ℕ × ℕ)) : ℕ :=
  (S.powerset.filter StrictChain).sup Finset.card

lemma card_le_incLen {S C : Finset (ℕ × ℕ)} (hC : C ⊆ S) (hc : StrictChain C) :
    C.card ≤ incLen S := by
  classical
  unfold incLen
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hC, hc⟩)

lemma incLen_attained (S : Finset (ℕ × ℕ)) :
    ∃ C, C ⊆ S ∧ StrictChain C ∧ C.card = incLen S := by
  classical
  unfold incLen
  have hmem : (∅ : Finset (ℕ × ℕ)) ∈ S.powerset.filter StrictChain :=
    Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset S, by simp [StrictChain]⟩
  obtain ⟨C, hC, hsup⟩ := Finset.exists_mem_eq_sup _ ⟨_, hmem⟩ Finset.card
  obtain ⟨hCS, hc⟩ := Finset.mem_filter.mp hC
  exact ⟨C, Finset.mem_powerset.mp hCS, hc, hsup.symm⟩

lemma nwLen_attained (R : Finset (ℕ × ℕ)) : ∃ A, A ⊆ R ∧ NWChain A ∧ A.card = nwLen R := by
  classical
  unfold nwLen
  have hmem : (∅ : Finset (ℕ × ℕ)) ∈ R.powerset.filter NWChain :=
    Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset R, by simp [NWChain]⟩
  obtain ⟨A, hA, hsup⟩ := Finset.exists_mem_eq_sup _ ⟨_, hmem⟩ Finset.card
  obtain ⟨hAR, hc⟩ := Finset.mem_filter.mp hA
  exact ⟨A, Finset.mem_powerset.mp hAR, hc, hsup.symm⟩

/-- The longest north-west run of a relation on `m` values is the longest increasing chain of its
reflection. -/
theorem nwLen_eq_incLen {m : ℕ} {R : Finset (ℕ × ℕ)} (hR : R ⊆ pairs m) :
    nwLen R = incLen (flipRel m R) := by
  apply le_antisymm
  · obtain ⟨A, hAR, hc, hcard⟩ := nwLen_attained R
    have hAm : A ⊆ pairs m := hAR.trans hR
    rw [← hcard, ← card_flipRel hAm]
    apply card_le_incLen (Finset.image_subset_image hAR)
    intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    have hxy : x ≠ y := fun h => hab (by rw [h])
    have hxm := mem_pairs.mp (hAm hx)
    have hym := mem_pairs.mp (hAm hy)
    rcases hc x hx y hy hxy with h | h <;> unfold NW at h <;> dsimp only [flipPt] <;> omega
  · obtain ⟨C, hCR, hc, hcard⟩ := incLen_attained (flipRel m R)
    have hCm : C ⊆ pairs m := hCR.trans (flipRel_subset hR)
    rw [← hcard, ← card_flipRel hCm]
    apply card_le_nwLen
    · rw [← flipRel_flipRel hR]
      exact Finset.image_subset_image hCR
    · intro a ha b hb hab
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
      have hxy : x ≠ y := fun h => hab (by rw [h])
      have hxm := mem_pairs.mp (hCm hx)
      have hym := mem_pairs.mp (hCm hy)
      rcases hc x hx y hy hxy with h | h <;> dsimp only [NW, flipPt] <;> omega

/-- A relation as `m` rows of `m` bits: bit `i` of row `j` set when `(i, j)` is in it. -/
def grid (m : ℕ) (S : Finset (ℕ × ℕ)) : List (List Bool) :=
  (List.range m).map (fun j => (List.range m).map (fun i => decide ((i, j) ∈ S)))

lemma grid_length (m : ℕ) (S : Finset (ℕ × ℕ)) : (grid m S).length = m := by
  simp [grid]

lemma grid_rows (m : ℕ) (S : Finset (ℕ × ℕ)) : ∀ ws ∈ grid m S, ws.length = m := by
  intro ws hws
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hws
  simp

lemma getD_map_range {α : Type*} (m j : ℕ) (f : ℕ → α) (d : α) (hj : j < m) :
    ((List.range m).map f).getD j d = f j := by
  simp [List.getD_eq_getElem?_getD, hj]

lemma siteW_grid {m : ℕ} {S : Finset (ℕ × ℕ)} {i j : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ m) (hj1 : 1 ≤ j)
    (hj : j ≤ m) : siteW (grid m S) i j = 1 ↔ (i - 1, j - 1) ∈ S := by
  unfold siteW grid
  rw [getD_map_range m (j - 1) _ [] (by omega), getD_map_range m (i - 1) _ false (by omega)]
  simp

/-- The longest increasing chain of a relation on `m` values is the last-passage value of its rows
of bits. -/
theorem incLen_eq_lastL {m : ℕ} {S : Finset (ℕ × ℕ)} (hS : S ⊆ pairs m) :
    incLen S = lastL m (grid m S) := by
  obtain ⟨hle, C₀, hC₀, hbox₀, hcard₀⟩ := lastL_chain m (grid m S) (grid_rows m S)
  rw [grid_length] at hle hbox₀
  apply le_antisymm
  · obtain ⟨C, hCS, hc, hcard⟩ := incLen_attained S
    have hinj : Function.Injective (fun x : ℕ × ℕ => (x.1 + 1, x.2 + 1)) := by
      intro x y h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) (by omega)
    rw [← hcard, ← Finset.card_image_of_injective C hinj]
    apply hle
    · intro a ha b hb hab
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
      have hxy : x ≠ y := fun h => hab (by rw [h])
      rcases hc x hx y hy hxy with h | h
      · exact Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩
      · exact Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩
    · intro a ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      have hxm := mem_pairs.mp (hS (hCS hx))
      refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
        by dsimp only; omega, ?_⟩
      dsimp only
      rw [siteW_grid (by omega) (by omega) (by omega) (by omega)]
      simpa using hCS hx
  · have hinj : Set.InjOn (fun x : ℕ × ℕ => (x.1 - 1, x.2 - 1)) C₀ := by
      intro x hx y hy h
      have hx1 := (hbox₀ x hx).1
      have hx2 := (hbox₀ x hx).2.2.1
      have hy1 := (hbox₀ y hy).1
      have hy2 := (hbox₀ y hy).2.2.1
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (by omega) (by omega)
    rw [← hcard₀, ← Finset.card_image_of_injOn hinj]
    apply card_le_incLen
    · intro a ha
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨h1, h2, h3, h4, h5⟩ := hbox₀ x hx
      exact (siteW_grid h1 h2 h3 h4).mp h5
    · intro a ha b hb hab
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
      have hxy : x ≠ y := fun h => hab (by rw [h])
      have hx1 := (hbox₀ x hx).1
      have hx2 := (hbox₀ x hx).2.2.1
      have hy1 := (hbox₀ y hy).1
      have hy2 := (hbox₀ y hy).2.2.1
      rcases hC₀ x hx y hy hxy with h | h
      · exact Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩
      · exact Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩

/-- The width of a relation on `m` values is the last-passage value of its reflection's rows of
bits. -/
theorem width_eq_lastL {m : ℕ} {R : Finset (ℕ × ℕ)} (hR : R ⊆ pairs m) :
    FlatCycles.width R = lastL m (grid m (flipRel m R)) := by
  rw [width_eq_nwLen, nwLen_eq_incLen hR, incLen_eq_lastL (flipRel_subset hR)]

end RandomWidth

end BaseMonoidLattice
