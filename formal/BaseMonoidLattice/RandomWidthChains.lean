/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.RandomWidthExit

/-!
# The last-passage value is the longest chain

`docs/MULTI_BASE_LATTICE.md`, the width paragraph; `RandomWidthExit.lean` for the recursion. A
function obeying the last-passage recursion with weights in `{0, 1}` and vanishing on the axes is,
at `(i, j)`, the size of the longest chain of weight-one sites in `[1, i] × [1, j]` strictly
increasing in both coordinates.

* `StrictChain`, `InBox`: sites strictly ordered in both coordinates; sites in a box of weight
  one.
* `card_le_recur`: every such chain has at most that many sites. A chain that avoids the box's
  last column or last row lies in a smaller box; otherwise its sites in that column and that row
  are one site, the corner, and the rest lies in the box one smaller each way.
* `recur_attained`: some such chain has exactly that many, following the branch of the recursion
  that attains the maximum; the diagonal branch is taken only at a weight-one corner.
* `lastL_chain`: so the value with no boundary is the longest chain of set bits.
-/

@[expose] public section

namespace BaseMonoidLattice

namespace RandomWidth

/-- Distinct sites of `C` are strictly ordered in both coordinates. -/
def StrictChain (C : Finset (ℕ × ℕ)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → (x.1 < y.1 ∧ x.2 < y.2) ∨ (y.1 < x.1 ∧ y.2 < x.2)

/-- The sites of `C` lie in `[1, i] × [1, j]` and have weight one. -/
def InBox (w : ℕ → ℕ → ℕ) (i j : ℕ) (C : Finset (ℕ × ℕ)) : Prop :=
  ∀ x ∈ C, 1 ≤ x.1 ∧ x.1 ≤ i ∧ 1 ≤ x.2 ∧ x.2 ≤ j ∧ w x.1 x.2 = 1

lemma inBox_mono {w : ℕ → ℕ → ℕ} {i j i' j' : ℕ} {C : Finset (ℕ × ℕ)} (h : InBox w i j C)
    (hi : i ≤ i') (hj : j ≤ j') : InBox w i' j' C := by
  intro x hx
  obtain ⟨a, b, c, d, e⟩ := h x hx
  exact ⟨a, by omega, c, by omega, e⟩

lemma eq_empty_of_inBox_left {w : ℕ → ℕ → ℕ} {j : ℕ} {C : Finset (ℕ × ℕ)}
    (h : InBox w 0 j C) : C = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨a, b, -⟩ := h x hx
  omega

lemma eq_empty_of_inBox_right {w : ℕ → ℕ → ℕ} {i : ℕ} {C : Finset (ℕ × ℕ)}
    (h : InBox w i 0 C) : C = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨-, -, c, d, -⟩ := h x hx
  omega

lemma strictChain_erase {C : Finset (ℕ × ℕ)} (h : StrictChain C) (x : ℕ × ℕ) :
    StrictChain (C.erase x) :=
  fun a ha b hb => h a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)

/-- A chain of weight-one sites in a box has at most as many sites as the value there. -/
theorem card_le_recur {w : ℕ → ℕ → ℕ} {M N : ℕ} {F : ℕ → ℕ → ℕ} (hF : Recur w M N F) :
    ∀ j i, i ≤ M → j ≤ N → ∀ C, StrictChain C → InBox w i j C → C.card ≤ F i j := by
  intro j
  induction j with
  | zero =>
    intro i _ _ C _ hC
    rw [eq_empty_of_inBox_right hC]
    simp
  | succ j ihj =>
    intro i
    induction i with
    | zero =>
      intro _ _ C _ hC
      rw [eq_empty_of_inBox_left hC]
      simp
    | succ i ihi =>
      intro hi hj C hch hC
      rw [hF i j (by omega) (by omega)]
      by_cases hcol : ∀ x ∈ C, x.1 ≠ i + 1
      · have hC' : InBox w i (j + 1) C := by
          intro x hx
          obtain ⟨a, b, c, d, e⟩ := hC x hx
          have := hcol x hx
          exact ⟨a, by omega, c, d, e⟩
        have := ihi (by omega) hj C hch hC'
        omega
      · by_cases hrow : ∀ x ∈ C, x.2 ≠ j + 1
        · have hC' : InBox w (i + 1) j C := by
            intro x hx
            obtain ⟨a, b, c, d, e⟩ := hC x hx
            have := hrow x hx
            exact ⟨a, b, c, by omega, e⟩
          have := ihj (i + 1) hi (by omega) C hch hC'
          omega
        · simp only [not_forall, not_not, exists_prop] at hcol hrow
          obtain ⟨x, hx, hx1⟩ := hcol
          obtain ⟨y, hy, hy2⟩ := hrow
          have hxy : x = y := by
            by_contra hne
            rcases hch x hx y hy hne with ⟨h1, -⟩ | ⟨-, h2⟩
            · have := (hC y hy).2.1
              omega
            · have := (hC x hx).2.2.2.1
              omega
          subst hxy
          have hC' : InBox w i j (C.erase x) := by
            intro z hz
            obtain ⟨hzx, hzC⟩ := Finset.mem_erase.mp hz
            obtain ⟨a, b, c, d, e⟩ := hC z hzC
            rcases hch z hzC x hx hzx with ⟨h1, h2⟩ | ⟨h1, -⟩
            · exact ⟨a, by omega, c, by omega, e⟩
            · omega
          have h1 := ihj i (by omega) (by omega) (C.erase x) (strictChain_erase hch x) hC'
          have hw : w (i + 1) (j + 1) = 1 := by
            have := (hC x hx).2.2.2.2
            rwa [hx1, hy2] at this
          have hcard := Finset.card_erase_add_one hx
          omega

/-- Some chain of weight-one sites in a box has exactly as many sites as the value there. -/
theorem recur_attained {w : ℕ → ℕ → ℕ} {M N : ℕ} {F : ℕ → ℕ → ℕ} (hF : Recur w M N F)
    (hz : ZeroBd F) (hw : ∀ i j, w i j ≤ 1) :
    ∀ j i, i ≤ M → j ≤ N → ∃ C, StrictChain C ∧ InBox w i j C ∧ C.card = F i j := by
  intro j
  induction j with
  | zero =>
    intro i _ _
    exact ⟨∅, by simp [StrictChain], by simp [InBox], by simp [hz.2 i]⟩
  | succ j ihj =>
    intro i
    induction i with
    | zero =>
      intro _ _
      exact ⟨∅, by simp [StrictChain], by simp [InBox], by simp [hz.1 (j + 1)]⟩
    | succ i ihi =>
      intro hi hj
      have hrec := hF i j (by omega) (by omega)
      by_cases h1 : F (i + 1) (j + 1) = F i (j + 1)
      · obtain ⟨C, hch, hC, hcard⟩ := ihi (by omega) hj
        exact ⟨C, hch, inBox_mono hC (by omega) le_rfl, by rw [hcard, h1]⟩
      · by_cases h2 : F (i + 1) (j + 1) = F (i + 1) j
        · obtain ⟨C, hch, hC, hcard⟩ := ihj (i + 1) hi (by omega)
          exact ⟨C, hch, inBox_mono hC le_rfl (by omega), by rw [hcard, h2]⟩
        · have h3 : F (i + 1) (j + 1) = F i j + w (i + 1) (j + 1) := by omega
          have hm := recur_mono_j hF hz (i := i) (j := j) (by omega) (by omega)
          have hw1 : w (i + 1) (j + 1) = 1 := by
            have := hw (i + 1) (j + 1)
            by_contra hne
            omega
          obtain ⟨C, hch, hC, hcard⟩ := ihj i (by omega) (by omega)
          have hnot : (i + 1, j + 1) ∉ C := by
            intro hmem
            have := (hC _ hmem).2.1
            dsimp only at this
            omega
          refine ⟨insert (i + 1, j + 1) C, ?_, ?_, ?_⟩
          · intro a ha b hb hab
            rw [Finset.mem_insert] at ha hb
            rcases ha with rfl | ha <;> rcases hb with rfl | hb
            · exact absurd rfl hab
            · obtain ⟨-, hb1, -, hb2, -⟩ := hC b hb
              exact Or.inr ⟨by dsimp only; omega, by dsimp only; omega⟩
            · obtain ⟨-, ha1, -, ha2, -⟩ := hC a ha
              exact Or.inl ⟨by dsimp only; omega, by dsimp only; omega⟩
            · exact hch a ha b hb hab
          · intro a ha
            rw [Finset.mem_insert] at ha
            rcases ha with rfl | ha
            · exact ⟨by dsimp only; omega, le_rfl, by dsimp only; omega, le_rfl, hw1⟩
            · obtain ⟨a1, a2, a3, a4, a5⟩ := hC a ha
              exact ⟨a1, by omega, a3, by omega, a5⟩
          · rw [Finset.card_insert_of_notMem hnot, hcard, h3, hw1]

/-- The weight of a site of the rows `wss`: the bit at column `i`, row `j`, counted from one. -/
def siteW (wss : List (List Bool)) (i j : ℕ) : ℕ := ((wss.getD (j - 1) []).getD (i - 1) false).toNat

lemma siteW_le_one (wss : List (List Bool)) (i j : ℕ) : siteW wss i j ≤ 1 := by
  unfold siteW
  cases ((wss.getD (j - 1) []).getD (i - 1) false) <;> decide

/-- The value with no boundary on the rows `wss`, `m` columns to a row, is the longest chain of
set bits strictly increasing in both coordinates: every such chain has at most that many sites,
and one has exactly that many. -/
theorem lastL_chain (m : ℕ) (wss : List (List Bool)) (hw : ∀ ws ∈ wss, ws.length = m) :
    (∀ C, StrictChain C → InBox (siteW wss) m wss.length C → C.card ≤ lastL m wss) ∧
      ∃ C, StrictChain C ∧ InBox (siteW wss) m wss.length C ∧ C.card = lastL m wss := by
  have hge : ∀ ws ∈ wss, m ≤ ws.length := fun ws hws => (hw ws hws).ge
  have hF := Recur_gL m wss.length wss hge le_rfl
  rw [lastL_eq_gL m wss hge]
  exact ⟨fun C hch hC => card_le_recur hF wss.length m le_rfl le_rfl C hch hC,
    recur_attained hF (ZeroBd_gL m wss) (siteW_le_one wss) wss.length m le_rfl le_rfl⟩

end RandomWidth

end BaseMonoidLattice
