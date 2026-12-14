/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.LemmaB
public import BaseMonoidLattice.TheoremN

/-!
# Corollary R: contents reached through one chain

`docs/MULTI_BASE_LATTICE.md`, appendix, O5's third bounded class and
Corollary R. In one chain `b` of `R2`, the B content of a two-step value
`y` reached through `b` alone is `y`'s run in `b` cut to the meeting values
`Z`. The distinct cut runs total at most `3 |Z|`: a meeting value `z` lies
in at most two distinct cut runs of two or more values (with three, the
middle value's run is squeezed between `z` and `z`, Lemma B), and in at
most one of at most one value, which is `{z}`. Over the `w` chains `b` and
the rest starts this is O5's `3 w^2 N`, which is Corollary R.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

variable {β γ : Type*} [LinearOrder β] [LinearOrder γ]

/-- `y`'s run in the chain `C`, cut to `Z`. -/
def cutRun (C : Finset (β × γ)) (Z : Finset γ) (y : β) : Finset γ :=
  ((C.filter (fun t => t.1 = y)).image Prod.snd).filter (fun z => z ∈ Z)

lemma mem_cutRun {C : Finset (β × γ)} {Z : Finset γ} {y : β} {z : γ} :
    z ∈ cutRun C Z y ↔ (y, z) ∈ C ∧ z ∈ Z := by
  unfold cutRun
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hz⟩
    obtain ⟨htC, ht1⟩ := Finset.mem_filter.mp ht
    have : (y, t.2) = t := Prod.ext ht1.symm rfl
    rw [this]
    exact ⟨htC, hz⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨(y, z), Finset.mem_filter.mpr ⟨h1, rfl⟩, rfl⟩, h2⟩

/-- A meeting value lies in the cut runs of at most two values whose cut
runs hold two or more values. -/
lemma card_long_cuts_le_two {C : Finset (β × γ)} (hC : IsChain' C) (Z : Finset γ) (z : γ)
    (Y : Finset β) (hY : ∀ y ∈ Y, z ∈ cutRun C Z y ∧ 2 ≤ (cutRun C Z y).card) :
    Y.card ≤ 2 := by
  classical
  by_contra hle
  have hcard : 2 < Y.card := not_le.mp hle
  have hne : Y.Nonempty := Finset.card_pos.mp (by omega)
  set m := Y.min' hne
  set M := Y.max' hne
  have hrest : ((Y.erase m).erase M).Nonempty := by
    apply Finset.card_pos.mp
    have h1 : (Y.erase m).card = Y.card - 1 := Finset.card_erase_of_mem (Y.min'_mem hne)
    have h2 : ((Y.erase m).erase M).card ≥ (Y.erase m).card - 1 := by
      have := Finset.card_erase_le (s := Y.erase m) (a := M)
      have := Finset.pred_card_le_card_erase (s := Y.erase m) (a := M)
      omega
    omega
  obtain ⟨x, hx⟩ := hrest
  have hxM : x ≠ M := (Finset.mem_erase.mp hx).1
  have hxm : x ≠ m := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
  have hxY : x ∈ Y := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
  have hlo : m < x := lt_of_le_of_ne (Y.min'_le x hxY) (Ne.symm hxm)
  have hhi : x < M := lt_of_le_of_ne (Y.le_max' x hxY) hxM
  have hmz := (mem_cutRun.mp (hY m (Y.min'_mem hne)).1).1
  have hMz := (mem_cutRun.mp (hY M (Y.max'_mem hne)).1).1
  -- the middle value's cut run lies in {z}
  have hsub : cutRun C Z x ⊆ {z} := by
    intro z' hz'
    have hxz' := (mem_cutRun.mp hz').1
    have h1 : z ≤ z' := run_le hC hmz hxz' hlo
    have h2 : z' ≤ z := run_le hC hxz' hMz hhi
    exact Finset.mem_singleton.mpr (le_antisymm h2 h1)
  have := Finset.card_le_card hsub
  rw [Finset.card_singleton] at this
  have h2 := (hY x hxY).2
  omega

/-- O5's third bounded class: the distinct cut runs of the values `Y` in
one chain total at most `3 |Z|`. -/
theorem sum_distinct_cutRuns_le {C : Finset (β × γ)} (hC : IsChain' C) (Z : Finset γ)
    (Y : Finset β) :
    ∑ c ∈ Y.image (cutRun C Z), c.card ≤ 3 * Z.card := by
  classical
  set D := Y.image (cutRun C Z) with hD
  have hsubZ : ∀ c ∈ D, c ⊆ Z := by
    intro c hc
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hc
    intro z hz
    exact (mem_cutRun.mp hz).2
  -- each content's size, counted over the meeting values
  have hcount : ∀ c ∈ D, c.card = ∑ z ∈ Z, if z ∈ c then 1 else 0 := by
    intro c hc
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext z
    rw [Finset.mem_filter]
    exact ⟨fun h => ⟨hsubZ c hc h, h⟩, fun h => h.2⟩
  have hper : ∀ z ∈ Z, (D.filter (fun c => z ∈ c)).card ≤ 3 := by
    intro z _
    have hlong : ((D.filter (fun c => z ∈ c)).filter (fun c => 2 ≤ c.card)).card ≤ 2 := by
      calc ((D.filter (fun c => z ∈ c)).filter (fun c => 2 ≤ c.card)).card
          ≤ ((Y.filter (fun y => z ∈ cutRun C Z y ∧ 2 ≤ (cutRun C Z y).card)).image
              (cutRun C Z)).card := by
            apply Finset.card_le_card
            intro c hc
            obtain ⟨hc1, hc2⟩ := Finset.mem_filter.mp hc
            obtain ⟨hcD, hzc⟩ := Finset.mem_filter.mp hc1
            obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hcD
            exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hzc, hc2⟩, rfl⟩
        _ ≤ (Y.filter (fun y => z ∈ cutRun C Z y ∧ 2 ≤ (cutRun C Z y).card)).card :=
            Finset.card_image_le
        _ ≤ 2 := card_long_cuts_le_two hC Z z _ (fun y hy => (Finset.mem_filter.mp hy).2)
    have hshort : ((D.filter (fun c => z ∈ c)).filter (fun c => ¬ 2 ≤ c.card)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
      obtain ⟨hb1, hb2⟩ := Finset.mem_filter.mp hb
      have hza := (Finset.mem_filter.mp ha1).2
      have hzb := (Finset.mem_filter.mp hb1).2
      have hal : a.card ≤ 1 := by omega
      have hbl : b.card ≤ 1 := by omega
      have h1 : a = {z} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hza, fun x hx => Finset.card_le_one.mp hal x hx z hza⟩
      have h2 : b = {z} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hzb, fun x hx => Finset.card_le_one.mp hbl x hx z hzb⟩
      rw [h1, h2]
    have hsplit := Finset.card_filter_add_card_filter_not (s := D.filter (fun c => z ∈ c))
      (fun c => 2 ≤ c.card)
    omega
  calc ∑ c ∈ D, c.card = ∑ c ∈ D, ∑ z ∈ Z, (if z ∈ c then 1 else 0) :=
        Finset.sum_congr rfl hcount
    _ = ∑ z ∈ Z, ∑ c ∈ D, (if z ∈ c then 1 else 0) := Finset.sum_comm
    _ = ∑ z ∈ Z, (D.filter (fun c => z ∈ c)).card := by
        apply Finset.sum_congr rfl
        intro z _
        rw [Finset.sum_boole, Nat.cast_id]
    _ ≤ ∑ _z ∈ Z, 3 := Finset.sum_le_sum hper
    _ = 3 * Z.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]

namespace ChainGraph

variable {V : Type*} [LinearOrder V] [Fintype V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

/-- The meeting values that reach `x5` through an `x4` joined thin at `x4`. -/
noncomputable def Zrest (x5 : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun z => (G.Rbase z x5).Nonempty)

/-- The meeting values of all rest starts total at most `w N`. -/
lemma sum_card_Zrest_le : ∑ x5, (G.Zrest x5).card ≤ w * G.E.card := by
  classical
  have hZ : ∀ x5, (G.Zrest x5).card ≤ ∑ z, (G.Rbase z x5).card := by
    intro x5
    calc (G.Zrest x5).card = ∑ z ∈ G.Zrest x5, 1 := by rw [Finset.card_eq_sum_ones]
      _ ≤ ∑ z ∈ G.Zrest x5, (G.Rbase z x5).card := by
          apply Finset.sum_le_sum
          intro z hz
          unfold Zrest at hz
          exact Finset.card_pos.mpr (Finset.mem_filter.mp hz).2
      _ ≤ ∑ z, (G.Rbase z x5).card := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  calc ∑ x5, (G.Zrest x5).card ≤ ∑ x5, ∑ z, (G.Rbase z x5).card :=
        Finset.sum_le_sum (fun x5 _ => hZ x5)
    _ = ∑ z, ∑ x5, (G.Rbase z x5).card := Finset.sum_comm
    _ ≤ w * G.E.card := G.sum_card_Rbase_le

omit [Fintype V] in
/-- O5's first bounded class: once `z` is processed it keeps at most `w`
live in-tuples at every later time (Lemma C), so at most `w` entries per
pair `(z, x5)`. -/
theorem o5_processed_le (pos : V → ℕ) (z : V) (t : ℕ) (ht : pos z < t) :
    ((G.liveAt pos t).filter (fun e => e.2 = z)).card ≤ w := by
  apply G.lemmaC_in (G.liveAt pos t)
  · intro e he
    exact G.pass_subset (G.mem_liveAt.mp he).1
  · intro e he hfat
    classical
    unfold liveAt at he
    exact (Finset.mem_filter.mp he).2 z ht hfat

/-- O5's first bounded class in all: `w` entries per pair `(z, x5)`, at
most `w (w N)`. -/
theorem o5_processed_total : ∑ x5, w * (G.Zrest x5).card ≤ w * (w * G.E.card) := by
  rw [← Finset.mul_sum]
  exact Nat.mul_le_mul_left w G.sum_card_Zrest_le

/-- O5's second bounded class: the one-entry contents `(z, R(z, x5))`, one
per pair `(z, x5)` with a first content, at most `w N`. -/
theorem o5_one_entry_total : ∑ x5, (G.Zrest x5).card ≤ w * G.E.card := G.sum_card_Zrest_le

/-- Corollary R: when each B content is reached through one chain `b` of
`R2`, it is a two-step value's run in `b` cut to the meeting values of its
rest start, and over the `w` chains and all rest starts the distinct ones
total at most `3 w (w N)`. -/
theorem corollaryR (R2chains : Fin w → Finset (V × V)) (hR2 : ∀ b, IsChain' (R2chains b))
    (Y : V → Fin w → Finset V) :
    ∑ x5, ∑ b, ∑ c ∈ (Y x5 b).image (cutRun (R2chains b) (G.Zrest x5)), c.card
      ≤ 3 * w * (w * G.E.card) := by
  classical
  have hZ : ∀ x5, (G.Zrest x5).card ≤ ∑ z, (G.Rbase z x5).card := by
    intro x5
    calc (G.Zrest x5).card = ∑ z ∈ G.Zrest x5, 1 := by rw [Finset.card_eq_sum_ones]
      _ ≤ ∑ z ∈ G.Zrest x5, (G.Rbase z x5).card := by
          apply Finset.sum_le_sum
          intro z hz
          unfold Zrest at hz
          exact Finset.card_pos.mpr (Finset.mem_filter.mp hz).2
      _ ≤ ∑ z, (G.Rbase z x5).card := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  calc ∑ x5, ∑ b, ∑ c ∈ (Y x5 b).image (cutRun (R2chains b) (G.Zrest x5)), c.card
      ≤ ∑ x5, ∑ _b : Fin w, 3 * (G.Zrest x5).card :=
        Finset.sum_le_sum (fun x5 _ => Finset.sum_le_sum (fun b _ =>
          sum_distinct_cutRuns_le (hR2 b) (G.Zrest x5) (Y x5 b)))
    _ = 3 * w * ∑ x5, (G.Zrest x5).card := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x5 _
        ring
    _ ≤ 3 * w * ∑ x5, ∑ z, (G.Rbase z x5).card :=
        Nat.mul_le_mul_left _ (Finset.sum_le_sum (fun x5 _ => hZ x5))
    _ = 3 * w * ∑ z, ∑ x5, (G.Rbase z x5).card := by rw [Finset.sum_comm]
    _ ≤ 3 * w * (w * G.E.card) := Nat.mul_le_mul_left _ G.sum_card_Rbase_le

end ChainGraph

end BaseMonoidLattice
