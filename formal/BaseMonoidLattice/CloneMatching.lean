/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.CloneCaseC
public import BaseMonoidLattice.Konig

/-!
# The clone family's largest matching

`docs/MULTI_BASE_LATTICE.md`, O4, case (c), on the clone family (`CloneCaseC.lean`). The case (c)
triples' pairs `(y2, x5)` are every two-step value with every rest start (`owned_eq`), so every
matching of the triples' joins has at most `L m` joins (`matching_le`). With `K = 2 W + 1`,
`W ≥ 3`, a two-step value `y` away from the band's ends (`interior`) lies in the windows
`win y - c` for every `c < E` (`window_back`), so the clones of each base can be matched to
distinct meeting values at `y`: a matching of `m |interior|` joins (`exists_matching`), and
`|interior| ≥ L - 2 E - K` (`card_interior`). The largest matching (`maxMatching`) lies between
`m (L - 2 E - K)` and `L m` (`maxMatching_bounds`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CloneCaseC

open CaseCPairs FlatCycles Konig

namespace Shape

variable {S : Shape}

/-- The pairs `(y2, x5)` of the case (c) triples: every two-step value with every rest
start. -/
theorem owned_eq (hS : S.Valid) :
    (joins S.rel S.ch).image Prod.snd = range S.band.L ×ˢ range S.m := by
  ext ⟨y, x5⟩
  rw [Finset.mem_image, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  constructor
  · rintro ⟨e, he, hek⟩
    rw [joins_eq hS] at he
    obtain ⟨⟨⟨x5', j⟩, o⟩, hx, rfl⟩ := Finset.mem_image.mp he
    simp only [Finset.mem_product, Finset.mem_range] at hx
    simp only [Prod.mk.injEq] at hek
    obtain ⟨rfl, rfl⟩ := hek
    exact ⟨S.band.lt_L hx.1.2 (show S.band.st j + o < S.band.st j + S.K by omega), hx.1.1⟩
  · rintro ⟨hy, hx⟩
    have h2 := S.band.win_spec hS.band hy
    refine ⟨((S.hold (x5 / S.E) (S.band.cls y), S.band.win y), (y, x5)), ?_, rfl⟩
    rw [mem_joins]
    exact ⟨caseC hS (S.mem_band_r2.mp h2).1 hx, (mem_users_iff hS hx).mpr ⟨y, h2, rfl⟩,
      (leastWitness_eq hS hx h2).symm⟩

/-- Every matching of the case (c) triples' joins has at most `L m` joins. -/
theorem matching_le (hS : S.Valid) {M : Finset ((ℕ × ℕ) × (ℕ × ℕ))}
    (hM : IsMatching (joins S.rel S.ch) M) : M.card ≤ S.band.L * S.m := by
  calc M.card ≤ ((joins S.rel S.ch).image Prod.snd).card := card_matching_le_snd hM
    _ = S.band.L * S.m := by
        rw [owned_eq hS, Finset.card_product, Finset.card_range, Finset.card_range]

lemma add_div_le (a b : ℕ) {d : ℕ} (hd : 0 < d) : (a + b) / d ≤ a / d + b / d + 1 := by
  have h1 := Nat.div_add_mod' a d
  have h2 := Nat.div_add_mod' b d
  have h3 := Nat.mod_lt a hd
  have h4 := Nat.mod_lt b hd
  have h5 : a + b < (a / d + b / d + 2) * d := by
    have e : (a / d + b / d + 2) * d = a / d * d + b / d * d + 2 * d := by ring
    omega
  have := (Nat.div_lt_iff_lt_mul hd).mpr h5
  omega

/-- With `K = 2 W + 1`, over at most `W` meeting values the band's start rises by at most
`W + 4`. -/
lemma st_add_W (hW : 3 ≤ S.W) (hK : S.K = 2 * S.W + 1) {j i : ℕ} (hi : i ≤ S.W) :
    S.band.st (j + i) ≤ S.band.st j + S.W + 4 := by
  change (j + i) * (S.K - S.W) / (S.W - 1) ≤ j * (S.K - S.W) / (S.W - 1) + S.W + 4
  have hd : 0 < S.W - 1 := by omega
  have h1 := add_div_le (j * (S.K - S.W)) (i * (S.K - S.W)) hd
  have h2 : i * (S.K - S.W) / (S.W - 1) < S.W + 4 := by
    rw [Nat.div_lt_iff_lt_mul hd]
    obtain ⟨v, hv⟩ : ∃ v, S.W = v + 3 := ⟨S.W - 3, by omega⟩
    have e1 : S.K - S.W = v + 4 := by omega
    have e2 : S.W - 1 = v + 2 := by omega
    rw [e1, e2, hv]
    rw [hv] at hi
    nlinarith
  rw [Nat.add_mul]
  omega

/-- The two-step values away from the band's ends: `E - 1` windows before their own and one
after. -/
def interior (S : Shape) : Finset ℕ :=
  (range S.band.L).filter (fun y => S.E - 1 ≤ S.band.win y ∧ S.band.win y + 1 < S.n)

lemma mem_interior {y : ℕ} :
    y ∈ S.interior ↔ y < S.band.L ∧ S.E - 1 ≤ S.band.win y ∧ S.band.win y + 1 < S.n := by
  unfold Shape.interior
  rw [Finset.mem_filter, Finset.mem_range]

/-- An interior two-step value lies in the window of `win y - c` for every `c < E`. -/
lemma window_back (hS : S.Valid) (hW : 3 ≤ S.W) (hK : S.K = 2 * S.W + 1) {y c : ℕ}
    (hy : y ∈ S.interior) (hc : c < S.E) : (y, S.band.win y - c) ∈ S.band.r2 := by
  obtain ⟨hyL, hlo, hhi⟩ := mem_interior.mp hy
  obtain ⟨hj, h21, -⟩ := S.mem_band_r2.mp (S.band.win_spec hS.band hyL)
  have hnot : ¬ S.band.st (S.band.win y + 1) ≤ y :=
    Nat.findGreatest_is_greatest (P := fun j => S.band.st j ≤ y) (k := S.band.win y + 1)
      (by
        change S.band.win y < S.band.win y + 1
        omega) (by
        change S.band.win y + 1 ≤ S.n - 1
        omega)
  have hmono : S.band.st (S.band.win y - c) ≤ S.band.st (S.band.win y) :=
    BandCaseC.Shape.st_mono (by omega)
  have hstep := st_add_W (S := S) hW hK (j := S.band.win y - c) (i := c + 1)
    (by have := hS.E_le; omega)
  rw [show S.band.win y - c + (c + 1) = S.band.win y + 1 by omega] at hstep
  exact S.mem_band_r2.mpr ⟨by omega, by omega, by omega⟩

/-- Base `β`'s clone `c` matched to `(hold β (cls y), win y - c)` at each interior `y`: a
matching of `m |interior|` joins. -/
theorem exists_matching (hS : S.Valid) (hW : 3 ≤ S.W) (hK : S.K = 2 * S.W + 1) :
    ∃ M, IsMatching (joins S.rel S.ch) M ∧ M.card = S.interior.card * S.m := by
  refine ⟨((S.interior ×ˢ range S.D) ×ˢ range S.E).image (fun x =>
    ((S.hold x.1.2 (S.band.cls x.1.1), S.band.win x.1.1 - x.2), (x.1.1, x.1.2 * S.E + x.2))),
    ⟨?_, ?_, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨⟨⟨y, β⟩, c⟩, hx, rfl⟩ := Finset.mem_image.mp he
    simp only [Finset.mem_product, Finset.mem_range] at hx
    obtain ⟨⟨hy, hβ⟩, hc⟩ := hx
    have h2 := window_back hS hW hK hy hc
    have hx5 : β * S.E + c < S.m := by
      have : (β + 1) * S.E ≤ S.D * S.E := Nat.mul_le_mul_right _ hβ
      rw [Nat.add_one_mul] at this
      change β * S.E + c < S.D * S.E
      omega
    have hdiv : (β * S.E + c) / S.E = β := radix_div hc
    rw [mem_joins]
    refine ⟨caseC hS (S.mem_band_r2.mp h2).1 hx5,
      (mem_users_iff hS hx5).mpr ⟨y, h2, by rw [hdiv]⟩, ?_⟩
    have := leastWitness_eq hS hx5 h2
    rw [hdiv] at this
    exact this.symm
  · intro e he f hf h
    obtain ⟨⟨⟨y, β⟩, c⟩, hx, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨⟨⟨y', β'⟩, c'⟩, hx', rfl⟩ := Finset.mem_image.mp hf
    simp only [Finset.mem_product, Finset.mem_range] at hx hx'
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h3⟩ := h
    have h2 := window_back hS hW hK hx.1.1 hx.2
    have h2' := window_back hS hW hK hx'.1.1 hx'.2
    obtain ⟨hj, h21, h22⟩ := S.mem_band_r2.mp h2
    obtain ⟨hj', h21', h22'⟩ := S.mem_band_r2.mp h2'
    have hc := cls_lt hS hj h22
    have hc' := cls_lt hS hj' h22'
    obtain ⟨rfl, h4⟩ := hold_inj hc hc' h1
    rw [h3] at h21 h22
    have hyy := cls_inj hS (a := S.band.st (S.band.win y' - c')) ⟨h21, h22⟩ ⟨h21', h22'⟩ h4
    subst hyy
    have hlo := (mem_interior.mp hx.1.1).2.1
    have hcc : c = c' := by omega
    subst hcc
    rfl
  · intro e he f hf h
    obtain ⟨⟨⟨y, β⟩, c⟩, hx, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨⟨⟨y', β'⟩, c'⟩, hx', rfl⟩ := Finset.mem_image.mp hf
    simp only [Finset.mem_product, Finset.mem_range] at hx hx'
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h5⟩ := h
    obtain ⟨rfl, rfl⟩ := radix_inj hx.2 hx'.2 h5
    rfl
  · rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_product, Finset.card_range,
      Finset.card_range]
    · unfold Shape.m
      ring
    · rintro ⟨⟨y, β⟩, c⟩ hx ⟨⟨y', β'⟩, c'⟩ hx' h
      rw [Finset.mem_coe] at hx hx'
      simp only [Finset.mem_product, Finset.mem_range] at hx hx'
      simp only [Prod.mk.injEq] at h
      obtain ⟨-, rfl, h5⟩ := h
      obtain ⟨rfl, rfl⟩ := radix_inj hx.2 hx'.2 h5
      rfl

/-- All but `2 E + K` two-step values are interior. -/
theorem card_interior (hW : 3 ≤ S.W) (hK : S.K = 2 * S.W + 1) :
    S.band.L ≤ S.interior.card + 2 * S.E + S.K := by
  set lo := S.band.st (S.n - 1) with hlo
  have hsub : range S.band.L ⊆ S.interior ∪ range (2 * S.E) ∪ Ico lo (lo + S.K) := by
    intro y hy
    rw [Finset.mem_range] at hy
    by_cases hin : y ∈ S.interior
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hin)
    · rw [mem_interior] at hin
      have hle : S.band.win y ≤ S.n - 1 := Nat.findGreatest_le _
      have hst : S.band.st (S.band.win y) ≤ y :=
        Nat.findGreatest_spec (P := fun j => S.band.st j ≤ y) (Nat.zero_le _)
          (by simp [BandCaseC.Shape.st])
      rcases Nat.lt_or_ge (S.band.win y + 1) S.n with hlt | hge
      · have hlo' : S.band.win y + 1 ≤ S.E - 1 := by
          by_contra h
          exact hin ⟨hy, by omega, hlt⟩
        have hnot : ¬ S.band.st (S.band.win y + 1) ≤ y :=
          Nat.findGreatest_is_greatest (P := fun j => S.band.st j ≤ y)
            (k := S.band.win y + 1) (by
              change S.band.win y < S.band.win y + 1
              omega) (by
              change S.band.win y + 1 ≤ S.n - 1
              omega)
        have hm : S.band.st (S.band.win y + 1) ≤ S.band.st (S.E - 1) :=
          BandCaseC.Shape.st_mono hlo'
        have h2 := S.band.st_le_two_mul (by change 3 ≤ S.W; omega)
          (by change S.K ≤ 2 * S.W + 1; omega) (S.E - 1)
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_range.mpr (by omega)))
      · have hw : S.band.win y = S.n - 1 := by omega
        rw [hw] at hst
        have hyL : y < S.band.st (S.n - 1) + S.K := hy
        exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨hst, hyL⟩)
  calc S.band.L = (range S.band.L).card := (Finset.card_range _).symm
    _ ≤ (S.interior ∪ range (2 * S.E) ∪ Ico lo (lo + S.K)).card := Finset.card_le_card hsub
    _ ≤ (S.interior ∪ range (2 * S.E)).card + (Ico lo (lo + S.K)).card :=
        Finset.card_union_le _ _
    _ ≤ S.interior.card + (range (2 * S.E)).card + (Ico lo (lo + S.K)).card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ = S.interior.card + 2 * S.E + S.K := by
        rw [Finset.card_range, Nat.card_Ico]
        omega

open Classical in
/-- The largest matching of the case (c) triples' joins. -/
noncomputable def maxMatching (S : Shape) : ℕ :=
  ((joins S.rel S.ch).powerset.filter (fun M => IsMatching (joins S.rel S.ch) M)).sup
    Finset.card

lemma le_maxMatching {M : Finset ((ℕ × ℕ) × (ℕ × ℕ))} (hM : IsMatching (joins S.rel S.ch) M) :
    M.card ≤ S.maxMatching := by
  classical
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM.1, hM⟩)

/-- The largest matching lies between `m (L - 2 E - K)` and `L m`. -/
theorem maxMatching_bounds (hS : S.Valid) (hW : 3 ≤ S.W) (hK : S.K = 2 * S.W + 1) :
    S.m * (S.band.L - 2 * S.E - S.K) ≤ S.maxMatching ∧ S.maxMatching ≤ S.band.L * S.m := by
  classical
  refine ⟨?_, ?_⟩
  · obtain ⟨M, hM, hcard⟩ := exists_matching hS hW hK
    have hI := card_interior hW hK
    calc S.m * (S.band.L - 2 * S.E - S.K) ≤ S.m * S.interior.card :=
          Nat.mul_le_mul_left _ (by omega)
      _ = M.card := by rw [hcard, mul_comm]
      _ ≤ S.maxMatching := le_maxMatching hM
  · unfold maxMatching
    exact Finset.sup_le (fun M hM => matching_le hS (Finset.mem_filter.mp hM).2)

end Shape

end CloneCaseC

end BaseMonoidLattice
