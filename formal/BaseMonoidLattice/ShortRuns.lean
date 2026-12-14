/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.BandCycles

/-!
# Short runs, high in-degree

`docs/MULTI_BASE_LATTICE.md`, "Short runs, high degree": a value can reach in-degree about `w R`
while every run of every chain has at most `R` values, so a bound on run lengths alone does not
bound the thin-start in-degree `D` of Theorem G. Take `w` copies of a staircase whose in-runs have
`R = r + 1` values, copy `c` shifted by `c r` (`stair`, `stairs`). Each copy is a chain
(`stair_chain`) whose in-runs have exactly `R` values (`card_inRun`) and whose out-runs have at most
two (`card_outRun_le`); the copies cover the union, and the anti-diagonal `(w r - i, i)` is an
antichain of `w` pairs in it, so its width is exactly `w` once `R ≥ w` (`width_stairs`): the cover
is a minimum one. Yet value `k` takes in-tuples from all of `k r, …, (k + w) r`: in-degree
`w (R - 1) + 1` (`indeg_ge`), `139` for `w = 6` and runs of `24`.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ShortRuns

open FlatCycles

/-- Copy `c` of the staircase: value `k < K` takes in-tuples from the `r + 1` values
`(k + c) r + t`, `t ≤ r`. -/
def stair (r K c : ℕ) : Finset (ℕ × ℕ) :=
  (range K ×ˢ range (r + 1)).image (fun p => ((p.1 + c) * r + p.2, p.1))

/-- The `w` copies together. -/
def stairs (w r K : ℕ) : Finset (ℕ × ℕ) := (range w).biUnion (stair r K)

variable {w r K : ℕ}

lemma mem_stair {c x k : ℕ} : (x, k) ∈ stair r K c ↔ k < K ∧ ∃ t ≤ r, x = (k + c) * r + t := by
  unfold stair
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨k', t⟩, hp, h⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    exact ⟨hp.1, t, by omega, h1.symm⟩
  · rintro ⟨hk, t, ht, rfl⟩
    exact ⟨(k, t), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk,
      Finset.mem_range.mpr (by omega)⟩, rfl⟩

/-- Each copy is a chain. -/
lemma stair_chain (c : ℕ) : IsChain' (stair r K c) := by
  rintro ⟨x, k⟩ hp ⟨x', k'⟩ hq
  obtain ⟨-, t, ht, rfl⟩ := mem_stair.mp hp
  obtain ⟨-, t', ht', rfl⟩ := mem_stair.mp hq
  unfold Comparable
  dsimp only
  rcases Nat.lt_trichotomy k k' with h | rfl | h
  · have : (k + c) * r + r ≤ (k' + c) * r := by
      have := Nat.mul_le_mul_right r (by omega : k + c + 1 ≤ k' + c)
      rw [Nat.add_mul, one_mul] at this
      exact this
    exact Or.inl ⟨by omega, h.le⟩
  · rcases le_total t t' with h | h
    · exact Or.inl ⟨by omega, le_refl _⟩
    · exact Or.inr ⟨by omega, le_refl _⟩
  · have : (k' + c) * r + r ≤ (k + c) * r := by
      have := Nat.mul_le_mul_right r (by omega : k' + c + 1 ≤ k + c)
      rw [Nat.add_mul, one_mul] at this
      exact this
    exact Or.inr ⟨by omega, h.le⟩

/-- Every in-run of a copy has `r + 1` values. -/
theorem card_inRun {c k : ℕ} (hk : k < K) :
    ((stair r K c).filter (fun e => e.2 = k)).card = r + 1 := by
  have e : (stair r K c).filter (fun e => e.2 = k) =
      (range (r + 1)).image (fun t => ((k + c) * r + t, k)) := by
    ext ⟨x, k'⟩
    rw [Finset.mem_filter, mem_stair, Finset.mem_image]
    constructor
    · rintro ⟨⟨-, t, ht, rfl⟩, rfl⟩
      exact ⟨t, Finset.mem_range.mpr (by omega), rfl⟩
    · rintro ⟨t, ht, h⟩
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨⟨hk, t, by rw [Finset.mem_range] at ht; omega, rfl⟩, rfl⟩
  rw [e, Finset.card_image_of_injective _ (fun t t' h => by simpa using h), Finset.card_range]

/-- Every out-run of a copy has at most two values. -/
theorem card_outRun_le (hr : 1 ≤ r) (c x : ℕ) :
    ((stair r K c).filter (fun e => e.1 = x)).card ≤ 2 := by
  have hsub : (stair r K c).filter (fun e => e.1 = x) ⊆
      {(x, x / r - c), (x, x / r - c - 1)} := by
    rintro ⟨x', k⟩ hp
    rw [Finset.mem_filter, mem_stair] at hp
    obtain ⟨⟨-, t, ht, h⟩, hx⟩ := hp
    dsimp only at hx
    rw [hx] at h
    rw [hx]
    have h1 := Nat.div_add_mod x r
    have h2 := Nat.mod_lt x (by omega : 0 < r)
    have lo : k + c ≤ x / r := by
      by_contra hlt
      have : (x / r + 1) * r ≤ (k + c) * r := Nat.mul_le_mul_right r (by omega)
      rw [Nat.add_mul, one_mul] at this
      have : r * (x / r) = x / r * r := Nat.mul_comm _ _
      omega
    have hi : x / r ≤ k + c + 1 := by
      by_contra hlt
      have : (k + c + 2) * r ≤ x / r * r := Nat.mul_le_mul_right r (by omega)
      rw [Nat.add_mul] at this
      have : r * (x / r) = x / r * r := Nat.mul_comm _ _
      omega
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases Nat.lt_or_ge (k + c) (x / r) with h3 | h3
    · right
      exact Prod.ext rfl (by dsimp only; omega)
    · left
      exact Prod.ext rfl (by dsimp only; omega)
  exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)

/-- The copies cover the union with `w` chains. -/
theorem stairs_coveredBy : CoveredBy (stairs w r K) w := by
  refine ⟨fun c => stair r K c.val, fun p hp => ?_, fun c => stair_chain c.val⟩
  obtain ⟨c, hc, hp'⟩ := Finset.mem_biUnion.mp hp
  exact Finset.mem_biUnion.mpr ⟨⟨c, Finset.mem_range.mp hc⟩, Finset.mem_univ _, hp'⟩

/-- The anti-diagonal `(w r - i, i)` is an antichain of `w` pairs, so every cover by chains has
at least `w` of them once `w ≤ r + 1` and `w ≤ K`. -/
theorem stairs_width_ge {n : ℕ} (hwr : w ≤ r + 1) (hK : w ≤ K)
    (h : CoveredBy (stairs w r K) n) : w ≤ n := by
  obtain ⟨chains, hcover, hchains⟩ := h
  have hmem : ∀ i < w, (w * r - i, i) ∈ stairs w r K := by
    intro i hi
    refine Finset.mem_biUnion.mpr ⟨w - 1 - i, Finset.mem_range.mpr (by omega), ?_⟩
    refine mem_stair.mpr ⟨by omega, r - i, by omega, ?_⟩
    have e : i + (w - 1 - i) = w - 1 := by omega
    rw [e]
    have : w * r = (w - 1) * r + r := by
      obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.add_mul, one_mul]
    omega
  have hex : ∀ i < w, ∃ c, (w * r - i, i) ∈ chains c := by
    intro i hi
    obtain ⟨c, -, hc⟩ := Finset.mem_biUnion.mp (hcover (hmem i hi))
    exact ⟨c, hc⟩
  let g : Fin w → Fin n := fun i => (hex i.val i.isLt).choose
  have hinj : Function.Injective g := by
    intro i j hij
    have hij' : (hex i.val i.isLt).choose = (hex j.val j.isLt).choose := hij
    have hs := (hex i.val i.isLt).choose_spec
    have hs' := (hex j.val j.isLt).choose_spec
    rw [hij'] at hs
    have hc := hchains _ _ hs _ hs'
    unfold Comparable at hc
    dsimp only at hc
    have hi := i.isLt
    have hj := j.isLt
    have hwr' : w * r ≥ w - 1 := by
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · omega
      · have := Nat.le_mul_of_pos_right w h0
        omega
    exact Fin.ext (by omega)
  simpa using Fintype.card_le_of_injective g hinj

/-- The union's width is exactly `w`: the copies are a minimum cover. -/
theorem width_stairs (hwr : w ≤ r + 1) (hK : w ≤ K) : width (stairs w r K) = w :=
  le_antisymm (width_le stairs_coveredBy) (stairs_width_ge hwr hK (coveredBy_width _))

/-- Every value `k < K` takes in-tuples from all of `k r, …, (k + w) r`: in-degree at least
`w r + 1`, that is `w (R - 1) + 1` with runs of `R = r + 1`. -/
theorem indeg_ge (hw : 1 ≤ w) (hr : 1 ≤ r) {k : ℕ} (hk : k < K) :
    w * r + 1 ≤ ((stairs w r K).filter (fun e => e.2 = k)).card := by
  have hsub : (range (w * r + 1)).image (fun j => (k * r + j, k)) ⊆
      (stairs w r K).filter (fun e => e.2 = k) := by
    intro p hp
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
    rw [Finset.mem_range] at hj
    rw [Finset.mem_filter]
    refine ⟨?_, rfl⟩
    have h1 := Nat.div_add_mod j r
    have h2 := Nat.mod_lt j (by omega : 0 < r)
    rcases Nat.lt_or_ge j (w * r) with hlt | hge
    · have hc : j / r < w := by
        by_contra hge'
        have : w * r ≤ j / r * r := Nat.mul_le_mul_right r (by omega)
        have : r * (j / r) = j / r * r := Nat.mul_comm _ _
        omega
      refine Finset.mem_biUnion.mpr ⟨j / r, Finset.mem_range.mpr hc, ?_⟩
      refine mem_stair.mpr ⟨hk, j % r, by omega, ?_⟩
      rw [Nat.add_mul]
      have : r * (j / r) = j / r * r := Nat.mul_comm _ _
      omega
    · refine Finset.mem_biUnion.mpr ⟨w - 1, Finset.mem_range.mpr (by omega), ?_⟩
      refine mem_stair.mpr ⟨hk, r, le_refl _, ?_⟩
      have : w * r = (w - 1) * r + r := by
        obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
        rw [Nat.add_sub_cancel, Nat.add_mul, one_mul]
      rw [Nat.add_mul]
      omega
  calc w * r + 1 = ((range (w * r + 1)).image (fun j => (k * r + j, k))).card := by
        rw [Finset.card_image_of_injective _ (fun j j' h => by simpa using h),
          Finset.card_range]
    _ ≤ _ := Finset.card_le_card hsub

end ShortRuns

end BaseMonoidLattice
