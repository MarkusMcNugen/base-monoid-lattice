/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.BandCaseC
public import BaseMonoidLattice.Konig

/-!
# The band family's case (c) triples and matchings

`docs/MULTI_BASE_LATTICE.md`, O4, case (c), on the band family (`BandCaseC.lean`) under its
design cover. Holder `hold k (cls y)` reaches meeting value `j` through `y` alone
(`witness_eq`), so the joins of the case (c) triples (`joins_eq`) number exactly the separated
pairs, `m n K` (`card_joins`): each holder holds one rest start, so start-keying's case (c) R
part equals the pairs. Each triple's pair `(y2, x5)` is `(y, k)`, and every two-step value lies
in some meeting value's window (`win_spec`), so those pairs are all `L m` of them (`owned_eq`);
the largest matching of the joins takes each once (`max_matching`). They are at most `σ N`,
`R1` alone holding `L m / σ` tuples (`Lm_le`).

Every result here and in `BandCaseC.lean` holds for every in-degree `K > 2 W`, the band of `K`
two-step values from `floor (j (K - W) / (W - 1))`: raising the in-degree keeps every width
within `W` (`maxWidth_le`) and the triples at most `2 W^2 N / σ` (`triples_le`), and a meeting
value's case (c) rest starts are exactly the `m` rest starts (`caseC_iff`), at most `W^2`
(`m_le`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace BandCaseC

open CaseCPairs FlatCycles Konig

namespace Shape

variable {S : Shape}

lemma witness_eq (hS : S.Valid) {k j y : ℕ} (hk : k < S.m) (h2 : (y, j) ∈ S.r2) :
    witness S.rel S.ch (S.hold k (S.cls y)) j = {y} := by
  obtain ⟨hj, h21, h22⟩ := S.mem_r2.mp h2
  have hc := cls_lt hS.K_pos (lt_L hj h22)
  ext y'
  rw [mem_witness_hold hS hk hc, Finset.mem_singleton]
  constructor
  · rintro ⟨hcls, h2'⟩
    obtain ⟨-, h21', h22'⟩ := S.mem_r2.mp h2'
    exact cls_inj hS.K_pos (a := S.st j) ⟨h21', h22'⟩ ⟨h21, h22⟩ hcls
  · rintro rfl
    exact ⟨rfl, h2⟩

lemma leastWitness_eq (hS : S.Valid) {k j y : ℕ} (hk : k < S.m) (h2 : (y, j) ∈ S.r2) :
    leastWitness S.rel S.ch (S.hold k (S.cls y)) j = y := by
  simp [leastWitness, witness_eq hS hk h2]

/-- The joins of the case (c) triples: rest start `k`'s holder for the class of `st j + o` with
meeting value `j`, joined to `(st j + o, k)`. -/
theorem joins_eq (hS : S.Valid) : joins S.rel S.ch =
    ((range S.m ×ˢ range S.n) ×ˢ range S.K).image (fun x =>
      ((S.hold x.1.1 (S.cls (S.st x.1.2 + x.2)), x.1.2), (S.st x.1.2 + x.2, x.1.1))) := by
  ext ⟨⟨v, z⟩, ⟨y, x5⟩⟩
  rw [mem_joins, Finset.mem_image]
  constructor
  · rintro ⟨hc, hu, rfl⟩
    obtain ⟨⟨t, -, -, -, hz⟩, -⟩ := hc.1
    have hzn : z < S.n := (S.mem_r3.mp hz).1
    obtain ⟨hv5, -, -⟩ := mem_holders.mp (mem_users.mp hu).1
    obtain ⟨k', hk', c, -, he⟩ := S.mem_r5.mp hv5
    obtain ⟨rfl, -⟩ := Prod.mk.inj he
    obtain ⟨y', h2, rfl⟩ := (mem_users_iff hS hk').mp hu
    obtain ⟨-, h21, h22⟩ := S.mem_r2.mp h2
    refine ⟨((x5, z), y' - S.st z), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨⟨hk', hzn⟩, by omega⟩
    · rw [leastWitness_eq hS hk' h2]
      simp only [Nat.add_sub_cancel' h21]
  · rintro ⟨⟨⟨k, j⟩, o⟩, hx, he⟩
    simp only [Finset.mem_product, Finset.mem_range] at hx
    simp only [Prod.mk.injEq] at he
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := he
    have h2 : (S.st j + o, j) ∈ S.r2 := S.mem_r2.mpr ⟨hx.1.2, by omega, by omega⟩
    exact ⟨caseC hS hx.1.2 hx.1.1, (mem_users_iff hS hx.1.1).mpr ⟨_, h2, rfl⟩,
      (leastWitness_eq hS hx.1.1 h2).symm⟩

/-- The case (c) triples number exactly the separated pairs, `m n K`. -/
theorem card_joins (hS : S.Valid) : (joins S.rel S.ch).card = S.m * S.n * S.K := by
  rw [joins_eq hS, Finset.card_image_of_injOn, Finset.card_product, Finset.card_product,
    Finset.card_range, Finset.card_range, Finset.card_range]
  rintro ⟨⟨k, j⟩, o⟩ hx ⟨⟨k', j'⟩, o'⟩ hx' h
  simp only [Prod.mk.injEq] at h
  obtain ⟨⟨-, rfl⟩, h3, rfl⟩ := h
  have ho : o = o' := by omega
  rw [ho]

lemma st_succ_le (hW : 2 ≤ S.W) (j : ℕ) : S.st (j + 1) ≤ S.st j + S.K := by
  unfold Shape.st
  have hd : 0 < S.W - 1 := by omega
  have h1 := Nat.div_add_mod' (j * (S.K - S.W)) (S.W - 1)
  have h2 := Nat.mod_lt (j * (S.K - S.W)) hd
  have h3 : S.K - S.W ≤ S.K * (S.W - 1) :=
    calc S.K - S.W ≤ S.K * 1 := by omega
      _ ≤ S.K * (S.W - 1) := Nat.mul_le_mul_left _ (by omega)
  have h4 : (j + 1) * (S.K - S.W) < (j * (S.K - S.W) / (S.W - 1) + S.K + 1) * (S.W - 1) := by
    have e1 : (j + 1) * (S.K - S.W) = j * (S.K - S.W) + (S.K - S.W) := by ring
    have e2 : (j * (S.K - S.W) / (S.W - 1) + S.K + 1) * (S.W - 1) =
        j * (S.K - S.W) / (S.W - 1) * (S.W - 1) + S.K * (S.W - 1) + (S.W - 1) := by ring
    rw [e1, e2]
    omega
  have := (Nat.div_lt_iff_lt_mul hd).mpr h4
  omega

variable (S) in
/-- The last meeting value whose window starts at or before `y`. -/
def win (y : ℕ) : ℕ := Nat.findGreatest (fun j => S.st j ≤ y) (S.n - 1)

/-- Every two-step value lies in the window of its `win`. -/
lemma win_spec (hS : S.Valid) {y : ℕ} (hy : y < S.L) : (y, S.win y) ∈ S.r2 := by
  have hn := hS.n_pos
  have hle : S.win y ≤ S.n - 1 := Nat.findGreatest_le _
  have hst : S.st (S.win y) ≤ y :=
    Nat.findGreatest_spec (P := fun j => S.st j ≤ y) (Nat.zero_le _) (by simp [Shape.st])
  refine S.mem_r2.mpr ⟨by omega, hst, ?_⟩
  rcases Nat.lt_or_ge (S.win y) (S.n - 1) with hlt | hge
  · have hnot : ¬ S.st (S.win y + 1) ≤ y :=
      Nat.findGreatest_is_greatest (P := fun j => S.st j ≤ y) (k := S.win y + 1) (by
        change S.win y < S.win y + 1
        omega) (by omega)
    have := st_succ_le (S := S) hS.two_le_W (S.win y)
    omega
  · have he : S.win y = S.n - 1 := le_antisymm hle hge
    rw [he]
    exact hy

/-- The pairs `(y2, x5)` of the case (c) triples: every two-step value with every rest
start. -/
theorem owned_eq (hS : S.Valid) :
    (joins S.rel S.ch).image Prod.snd = range S.L ×ˢ range S.m := by
  ext ⟨y, k⟩
  rw [Finset.mem_image, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  constructor
  · rintro ⟨e, he, hek⟩
    rw [joins_eq hS] at he
    obtain ⟨⟨⟨k', j⟩, o⟩, hx, rfl⟩ := Finset.mem_image.mp he
    simp only [Finset.mem_product, Finset.mem_range] at hx
    simp only [Prod.mk.injEq] at hek
    obtain ⟨rfl, rfl⟩ := hek
    exact ⟨lt_L hx.1.2 (by omega), hx.1.1⟩
  · rintro ⟨hy, hk⟩
    have h2 := win_spec hS hy
    refine ⟨((S.hold k (S.cls y), S.win y), (y, k)), ?_, rfl⟩
    rw [mem_joins]
    exact ⟨caseC hS (S.mem_r2.mp h2).1 hk, (mem_users_iff hS hk).mpr ⟨y, h2, rfl⟩,
      (leastWitness_eq hS hk h2).symm⟩

/-- The largest matching of the case (c) triples' joins is the pairs `(y2, x5)`: `L m`. -/
theorem max_matching (hS : S.Valid) :
    (∀ M, IsMatching (joins S.rel S.ch) M → M.card ≤ S.L * S.m) ∧
      ∃ M, IsMatching (joins S.rel S.ch) M ∧ M.card = S.L * S.m := by
  refine ⟨fun M hM => ?_, ?_⟩
  · calc M.card ≤ ((joins S.rel S.ch).image Prod.snd).card := card_matching_le_snd hM
      _ = S.L * S.m := by
          rw [owned_eq hS, Finset.card_product, Finset.card_range, Finset.card_range]
  · refine ⟨(range S.L ×ˢ range S.m).image
      (fun x => ((S.hold x.2 (S.cls x.1), S.win x.1), (x.1, x.2))), ⟨?_, ?_, ?_⟩, ?_⟩
    · intro e he
      obtain ⟨⟨y, k⟩, hx, rfl⟩ := Finset.mem_image.mp he
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx
      have h2 := win_spec hS hx.1
      rw [mem_joins]
      exact ⟨caseC hS (S.mem_r2.mp h2).1 hx.2, (mem_users_iff hS hx.2).mpr ⟨y, h2, rfl⟩,
        (leastWitness_eq hS hx.2 h2).symm⟩
    · intro e he f hf h
      obtain ⟨⟨y, k⟩, hx, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨⟨y', k'⟩, hx', rfl⟩ := Finset.mem_image.mp hf
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx hx'
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h3⟩ := h
      obtain ⟨hj, h21, h22⟩ := S.mem_r2.mp (win_spec hS hx.1)
      obtain ⟨hj', h21', h22'⟩ := S.mem_r2.mp (win_spec hS hx'.1)
      have hc := cls_lt hS.K_pos (lt_L hj h22)
      have hc' := cls_lt hS.K_pos (lt_L hj' h22')
      obtain ⟨rfl, h4⟩ := hold_inj hS.b_pos hc hc' h1
      rw [h3] at h21 h22
      have := cls_inj hS.K_pos (a := S.st (S.win y')) ⟨h21, h22⟩ ⟨h21', h22'⟩ h4
      rw [this]
    · intro e he f hf h
      obtain ⟨⟨y, k⟩, -, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨⟨y', k'⟩, -, rfl⟩ := Finset.mem_image.mp hf
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
    · rw [Finset.card_image_of_injective _ (fun x x' h => by
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.2.1 h.2.2), Finset.card_product, Finset.card_range, Finset.card_range]

/-- The pairs `(y2, x5)` are at most `σ N`: `R1` holds `G L = L m / σ` tuples. -/
theorem Lm_le (hS : S.Valid) : S.L * S.m ≤ S.σ * S.N := by
  have hR1 : S.G * S.L ≤ S.N := by
    rw [card_N hS]
    omega
  calc S.L * S.m = S.σ * (S.G * S.L) := by
        rw [← G_mul_σ hS]
        ring
    _ ≤ S.σ * S.N := Nat.mul_le_mul_left _ hR1

/-- For every in-degree the case (c) triples are at most `2 W^2 N / σ`: they are `m` times the
band, and `m σ ≤ 2 W^2`. -/
theorem triples_le (hS : S.Valid) : S.σ * (joins S.rel S.ch).card ≤ 2 * S.W ^ 2 * S.N := by
  rw [card_joins hS]
  have hR2 : S.n * S.K ≤ S.N := by
    rw [card_N hS]
    omega
  calc S.σ * (S.m * S.n * S.K) = S.m * S.σ * (S.n * S.K) := by ring
    _ ≤ 2 * S.W ^ 2 * S.N := Nat.mul_le_mul (m_mul_σ_le hS) hR2

/-- At most `W^2` rest starts. -/
theorem m_le (hS : S.Valid) : S.m ≤ S.W ^ 2 := by
  have h := m_mul_σ_le hS
  have h2 : S.m * 2 ≤ S.m * S.σ := Nat.mul_le_mul_left _ hS.two_le_σ
  omega

lemma reach_lt_m {z x5 : ℕ} (h : Reach S.rel S.ch z x5) : x5 < S.m := by
  obtain ⟨-, v, hv⟩ := h
  obtain ⟨hv5, -, -⟩ := mem_holders.mp hv
  obtain ⟨k, hk, c, -, he⟩ := S.mem_r5.mp hv5
  obtain ⟨rfl, -⟩ := Prod.mk.inj he
  exact hk

/-- A meeting value's case (c) rest starts are exactly the `m` rest starts. -/
theorem caseC_iff (hS : S.Valid) {z x5 : ℕ} (hz : z < S.n) :
    CaseC S.rel S.ch z x5 ↔ x5 < S.m :=
  ⟨fun h => reach_lt_m h.1, fun h => caseC hS hz h⟩

end Shape

end BandCaseC

end BaseMonoidLattice
