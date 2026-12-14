/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.BandMatching
public import BaseMonoidLattice.BipartiteWidth

/-!
# The order conflict caps the band family's rest starts

`docs/MULTI_BASE_LATTICE.md`, O4, case (c), on the band family (`BandCaseC.lean`): making every
rest start own every two-step value caps the rest starts near `2 W^2 / σ`, through the order
conflict between `R5` and `R0`'s fat cover. Take any chain cover `f` of `R0` (`CoverR0`) keeping
every holder fat, both its tuples in one chain (`KeepsFat`). Two holders of one class and group
in a chain come at an even place and then an odd one (`parity_of_lt`), so a chain holds at most
two of them; and a chain's holders climb in block and in class (`cell_mono`), so they sit in at
most `B + C - 1` cells of block and class (Lemma A, `chain_card_le`). A chain thus holds at most
`2 (b / σ) (B + C - 1)` holders (`card_chain_le`), and the cover needs at least
`B C σ / (2 (B + C - 1))` chains (`fat_cover_le`), about `B σ / 2` once the classes outnumber the
blocks. `R5` holds an antichain of `min b C` tuples (`le_width_r5`). So under a fat cover of `R0`
within `W` chains, every relation at most `W` wide and at least `b` classes,
`m σ C ≤ 2 W^2 (B + C - 1)` (`rest_starts_cap`): the rest starts are at most `2 W^2 / σ` times
`1 + (B - 1) / C`. The design's cover is such a cover (`design_cover`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace BandCaseC

open CaseCPairs FlatCycles

namespace Shape

/-- A chain cover of `R0`: tuples with one chain number are comparable. -/
def CoverR0 (S : Shape) (f : ℕ × ℕ → ℕ) : Prop :=
  ∀ t ∈ S.r0, ∀ t' ∈ S.r0, f t = f t' → Comparable t t'

/-- A cover keeping every holder fat: both of each holder's tuples in one chain. -/
def KeepsFat (S : Shape) (f : ℕ × ℕ → ℕ) : Prop :=
  ∀ k < S.m, ∀ c < S.C, f (S.hold k c, S.step c (k / S.σ) (S.slot k 1)) =
    f (S.hold k c, S.step c (k / S.σ) (S.slot k 0))

/-- The chain of holder `(k, c)`: the chain of its first tuple. -/
def chainOf (S : Shape) (f : ℕ × ℕ → ℕ) (x : ℕ × ℕ) : ℕ :=
  f (S.hold x.1 x.2, S.step x.2 (x.1 / S.σ) (S.slot x.1 0))

variable {S : Shape} {f : ℕ × ℕ → ℕ}

lemma slot_one (k : ℕ) : S.slot k 1 = S.dead k := by
  simp [Shape.slot]

lemma dead_cases (k : ℕ) :
    (S.dead k = 0 ∧ k % S.σ % 2 = 0) ∨ (S.dead k = 2 ∧ k % S.σ % 2 = 1) := by
  unfold Shape.dead
  split_ifs with h
  · exact Or.inl ⟨rfl, h⟩
  · exact Or.inr ⟨rfl, by omega⟩

lemma chain_tuple (hfat : S.KeepsFat f) {k c e : ℕ} (hk : k < S.m) (hc : c < S.C) (he : e < 2) :
    f (S.hold k c, S.step c (k / S.σ) (S.slot k e)) = S.chainOf f (k, c) := by
  rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
  · rfl
  · exact hfat k hk c hc

/-- In one chain of a cover keeping holders fat, a later holder's tuples step no lower. -/
lemma step_le_of_chain (hcov : S.CoverR0 f) (hfat : S.KeepsFat f) {k k' c c' e e' : ℕ}
    (hk : k < S.m) (hc : c < S.C) (hk' : k' < S.m) (hc' : c' < S.C) (he : e < 2) (he' : e' < 2)
    (hi : S.chainOf f (k, c) = S.chainOf f (k', c')) (hlt : S.hold k c < S.hold k' c') :
    S.step c (k / S.σ) (S.slot k e) ≤ S.step c' (k' / S.σ) (S.slot k' e') := by
  have hcmp := hcov _ (S.mem_r0.mpr ⟨k, hk, c, hc, e, he, rfl⟩) _
    (S.mem_r0.mpr ⟨k', hk', c', hc', e', he', rfl⟩)
    (by rw [chain_tuple hfat hk hc he, chain_tuple hfat hk' hc' he', hi])
  rcases hcmp with ⟨-, h⟩ | ⟨h, -⟩
  · exact h
  · exact absurd h (not_le.mpr hlt)

/-- A chain's holders climb in block and in class. -/
lemma cell_mono (hS : S.Valid) (hcov : S.CoverR0 f) (hfat : S.KeepsFat f) {k k' c c' : ℕ}
    (hk : k < S.m) (hc : c < S.C) (hk' : k' < S.m) (hc' : c' < S.C)
    (hi : S.chainOf f (k, c) = S.chainOf f (k', c')) (hlt : S.hold k c < S.hold k' c') :
    k / S.b ≤ k' / S.b ∧ c ≤ c' := by
  constructor
  · by_contra h
    exact absurd (hold_lt hS.b_pos hc' (Nat.lt_of_not_le h)) (not_lt.mpr hlt.le)
  · by_contra h
    have h1 := step_le_of_chain hcov hfat hk hc hk' hc' (e := 0) (e' := 0) (by norm_num)
      (by norm_num) hi hlt
    have h2 := S.step_lt (g' := k / S.σ) (e := S.slot k' 0) (e' := S.slot k 0)
      (group_lt hS hk') slot_lt (Or.inl (Nat.lt_of_not_le h))
    omega

/-- Two holders of one class and group in a chain: the earlier at an even place, the later at an
odd one. -/
lemma parity_of_lt (hcov : S.CoverR0 f) (hfat : S.KeepsFat f) {k k' c : ℕ}
    (hk : k < S.m) (hk' : k' < S.m) (hc : c < S.C) (hg : k / S.σ = k' / S.σ)
    (hi : S.chainOf f (k, c) = S.chainOf f (k', c)) (hlt : S.hold k c < S.hold k' c) :
    k % S.σ % 2 = 0 ∧ k' % S.σ % 2 = 1 := by
  have h1 := step_le_of_chain hcov hfat hk hc hk' hc (e := 0) (e' := 1) (by norm_num)
    (by norm_num) hi hlt
  have h2 := step_le_of_chain hcov hfat hk hc hk' hc (e := 1) (e' := 0) (by norm_num)
    (by norm_num) hi hlt
  unfold Shape.step at h1 h2
  rw [hg, slot_zero] at h1 h2
  have hd : S.slot k 1 ≤ 1 := by omega
  have hd' : 1 ≤ S.slot k' 1 := by omega
  rw [slot_one] at hd hd'
  rcases dead_cases (S := S) k with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
    rcases dead_cases (S := S) k' with ⟨e3, e4⟩ | ⟨e3, e4⟩ <;> omega

lemma div_σ (hS : S.Valid) (k : ℕ) : k / S.σ = k / S.b * (S.b / S.σ) + k % S.b / S.σ := by
  have hσ : 0 < S.σ := by
    have := hS.two_le_σ
    omega
  obtain ⟨q, hq⟩ := hS.σ_dvd
  have hbq : S.b / S.σ = q := by rw [hq, Nat.mul_div_cancel_left _ hσ]
  have hk : S.σ * (k / S.b * q) + k % S.b = k := by
    have h := Nat.div_add_mod' k S.b
    have e : k / S.b * S.b = S.σ * (k / S.b * q) := by
      rw [hq]
      ring
    omega
  conv_lhs => rw [← hk]
  rw [Nat.mul_add_div hσ, hbq]

/-- A chain of a cover keeping holders fat holds at most `2 (b / σ) (B + C - 1)` holders. -/
lemma card_chain_le (hS : S.Valid) (hcov : S.CoverR0 f) (hfat : S.KeepsFat f) (i : ℕ) :
    ((range S.m ×ˢ range S.C).filter (fun x => S.chainOf f x = i)).card ≤
      (S.B + S.C - 1) * (S.b / S.σ * 2) := by
  set H := (range S.m ×ˢ range S.C).filter (fun x => S.chainOf f x = i) with hH
  have hmem : ∀ x ∈ H, x.1 < S.m ∧ x.2 < S.C ∧ S.chainOf f x = i := by
    intro x hx
    rw [hH, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx
    exact ⟨hx.1.1, hx.1.2, hx.2⟩
  have hb := hS.b_pos
  have hσ : 0 < S.σ := by
    have := hS.two_le_σ
    omega
  set cells := H.image (fun x => (x.1 / S.b, x.2)) with hcells
  have hsub : cells ⊆ range S.B ×ˢ range S.C := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨h1, h2, -⟩ := hmem x hx
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hb).mpr h1),
      Finset.mem_range.mpr h2⟩
  have hchain : IsChain' cells := by
    intro p hp p' hp'
    obtain ⟨⟨k, c⟩, hx, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨⟨k', c'⟩, hx', rfl⟩ := Finset.mem_image.mp hp'
    obtain ⟨h1, h2, h3⟩ := hmem _ hx
    obtain ⟨h1', h2', h3'⟩ := hmem _ hx'
    have hi : S.chainOf f (k, c) = S.chainOf f (k', c') := h3.trans h3'.symm
    rcases lt_trichotomy (S.hold k c) (S.hold k' c') with hl | he | hl
    · exact Or.inl (cell_mono hS hcov hfat h1 h2 h1' h2' hi hl)
    · obtain ⟨rfl, rfl⟩ := hold_inj hb h2 h2' he
      exact Or.inl ⟨le_refl _, le_refl _⟩
    · exact Or.inr (cell_mono hS hcov hfat h1' h2' h1 h2 hi.symm hl)
  have hcard : cells.card ≤ S.B + S.C - 1 := by
    have := chain_card_le (range S.B) (range S.C) cells hsub hchain
    rwa [Finset.card_range, Finset.card_range] at this
  have hinj : Set.InjOn
      (fun x : ℕ × ℕ => ((x.1 / S.b, x.2), (x.1 % S.b / S.σ, x.1 % S.σ % 2))) H := by
    rintro ⟨k, c⟩ hx ⟨k', c'⟩ hx' h
    rw [Finset.mem_coe] at hx hx'
    obtain ⟨h1, h2, h3⟩ := hmem _ hx
    obtain ⟨h1', -, h3'⟩ := hmem _ hx'
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨hblk, rfl⟩, hgrp, hpar⟩ := h
    have hpar' : k % S.σ % 2 = k' % S.σ % 2 := hpar
    have hg : k / S.σ = k' / S.σ := by rw [div_σ hS, div_σ hS k', hblk, hgrp]
    have hi : S.chainOf f (k, c) = S.chainOf f (k', c) := h3.trans h3'.symm
    rcases lt_trichotomy (S.hold k c) (S.hold k' c) with hl | he | hl
    · obtain ⟨p1, p2⟩ := parity_of_lt hcov hfat h1 h1' h2 hg hi hl
      rw [p1, p2] at hpar'
      exact absurd hpar' (by norm_num)
    · obtain ⟨rfl, -⟩ := hold_inj hb h2 h2 he
      rfl
    · obtain ⟨p1, p2⟩ := parity_of_lt hcov hfat h1' h1 h2 hg.symm hi.symm hl
      rw [p1, p2] at hpar'
      exact absurd hpar' (by norm_num)
  calc H.card = (H.image
        (fun x : ℕ × ℕ => ((x.1 / S.b, x.2), (x.1 % S.b / S.σ, x.1 % S.σ % 2)))).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (cells ×ˢ (range (S.b / S.σ) ×ˢ range 2)).card := by
        apply Finset.card_le_card
        intro p hp
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
        refine Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨x, hx, rfl⟩,
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
            Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num))⟩⟩
        refine (Nat.div_lt_iff_lt_mul hσ).mpr ?_
        rw [Nat.div_mul_cancel hS.σ_dvd]
        exact Nat.mod_lt _ hb
    _ = cells.card * (S.b / S.σ * 2) := by
        rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range]
    _ ≤ (S.B + S.C - 1) * (S.b / S.σ * 2) := Nat.mul_le_mul_right _ hcard

/-- A cover of `R0` within `w` chains keeping every holder fat has
`B C σ ≤ 2 w (B + C - 1)`. -/
theorem fat_cover_le (hS : S.Valid) (hcov : S.CoverR0 f) (hfat : S.KeepsFat f) {w : ℕ}
    (hlt : ∀ t ∈ S.r0, f t < w) : S.B * S.C * S.σ ≤ 2 * w * (S.B + S.C - 1) := by
  have hb := hS.b_pos
  have hsum : S.m * S.C ≤ w * ((S.B + S.C - 1) * (S.b / S.σ * 2)) := by
    calc S.m * S.C = (range S.m ×ˢ range S.C).card := by
          rw [Finset.card_product, Finset.card_range, Finset.card_range]
      _ = ∑ i ∈ range w, ((range S.m ×ˢ range S.C).filter (fun x => S.chainOf f x = i)).card :=
          Finset.card_eq_sum_card_fiberwise (fun x hx => by
            rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx
            exact Finset.mem_coe.mpr (Finset.mem_range.mpr
              (hlt _ (S.mem_r0.mpr ⟨x.1, hx.1, x.2, hx.2, 0, by norm_num, rfl⟩))))
      _ ≤ ∑ _i ∈ range w, (S.B + S.C - 1) * (S.b / S.σ * 2) :=
          Finset.sum_le_sum (fun i _ => card_chain_le hS hcov hfat i)
      _ = w * ((S.B + S.C - 1) * (S.b / S.σ * 2)) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hbσ : S.b / S.σ * S.σ = S.b := Nat.div_mul_cancel hS.σ_dvd
  have h2 : S.B * S.C * S.σ * S.b ≤ 2 * w * (S.B + S.C - 1) * S.b :=
    calc S.B * S.C * S.σ * S.b = S.m * S.C * S.σ := by
          unfold Shape.m
          ring
      _ ≤ w * ((S.B + S.C - 1) * (S.b / S.σ * 2)) * S.σ := Nat.mul_le_mul_right _ hsum
      _ = 2 * w * (S.B + S.C - 1) * (S.b / S.σ * S.σ) := by ring
      _ = 2 * w * (S.B + S.C - 1) * S.b := by rw [hbσ]
  exact Nat.le_of_mul_le_mul_right h2 hb

/-- `R5` holds an antichain of `min b C` tuples: block `0`'s rest start `i` with its holder for
class `C - 1 - i`. -/
theorem le_width_r5 (hS : S.Valid) (hB : 0 < S.B) : min S.b S.C ≤ width S.r5 := by
  have hb := hS.b_pos
  have hval : ∀ i, i < min S.b S.C → S.hold i (S.C - 1 - i) = (S.C - 1 - i) * S.b + i := by
    intro i hi
    unfold Shape.hold
    rw [Nat.div_eq_of_lt (by omega : i < S.b), Nat.mod_eq_of_lt (by omega : i < S.b)]
    ring
  refine Bipartite.le_of_antichain (coveredBy_width S.r5)
    (fun i : Fin (min S.b S.C) => (i.val, S.hold i.val (S.C - 1 - i.val))) (fun i => ?_)
    (fun i j h => ?_)
  · have hi := i.isLt
    have hm : S.b ≤ S.m := Nat.le_mul_of_pos_left _ hB
    exact S.mem_r5.mpr ⟨i.val, by omega, S.C - 1 - i.val, by omega, rfl⟩
  · have hi := i.isLt
    have hj := j.isLt
    rw [Fin.ext_iff]
    unfold Comparable at h
    dsimp only at h
    rw [hval i.val hi, hval j.val hj] at h
    rcases lt_trichotomy i.val j.val with hl | hl | hl
    · exfalso
      have h3 : (S.C - 1 - j.val + 1) * S.b ≤ (S.C - 1 - i.val) * S.b :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_one_mul] at h3
      omega
    · exact hl
    · exfalso
      have h3 : (S.C - 1 - i.val + 1) * S.b ≤ (S.C - 1 - j.val) * S.b :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_one_mul] at h3
      omega

/-- The order conflict caps the rest starts: under a cover of `R0` within `W` chains keeping
every holder fat, with every relation at most `W` wide and at least `b` classes,
`m σ C ≤ 2 W^2 (B + C - 1)`. -/
theorem rest_starts_cap (hS : S.Valid) (hcov : S.CoverR0 f) (hfat : S.KeepsFat f)
    (hlt : ∀ t ∈ S.r0, f t < S.W) (hW : maxWidth S.rel ≤ S.W) (hbC : S.b ≤ S.C)
    (hB : 0 < S.B) : S.m * S.σ * S.C ≤ 2 * S.W ^ 2 * (S.B + S.C - 1) := by
  have h1 := fat_cover_le hS hcov hfat hlt
  have h5 : width S.r5 ≤ S.W :=
    (Finset.le_sup (f := fun j => width (S.rel j))
      (Finset.mem_range.mpr (by norm_num : 5 < 6))).trans hW
  have h2 : S.b ≤ S.W := by
    have := le_width_r5 hS hB
    rw [min_eq_left hbC] at this
    omega
  calc S.m * S.σ * S.C = S.B * S.C * S.σ * S.b := by
        unfold Shape.m
        ring
    _ ≤ 2 * S.W * (S.B + S.C - 1) * S.W := Nat.mul_le_mul h1 h2
    _ = 2 * S.W ^ 2 * (S.B + S.C - 1) := by ring

/-- The design's cover is a cover of `R0` within `W` chains keeping every holder fat. -/
lemma design_cover (hS : S.Valid) :
    S.CoverR0 (S.ch 0) ∧ S.KeepsFat (S.ch 0) ∧ ∀ t ∈ S.r0, S.ch 0 t < S.W :=
  ⟨fun _ ht _ ht' h => comparable_of_mono (r0_mono hS ht ht' h) (r0_mono hS ht' ht h.symm),
    fun _ _ _ _ => rfl, fun _ ht => (ch0_lt hS ht).trans_le hS.B_le⟩

end Shape

end BandCaseC

end BaseMonoidLattice
