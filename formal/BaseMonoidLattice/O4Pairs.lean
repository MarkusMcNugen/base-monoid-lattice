/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.O2Split

/-!
# O3 and O4: the start-keyed R part split by holders

`docs/MULTI_BASE_LATTICE.md`, O3 and O4. Split the start-keyed R part by how many holders reach
each pair `(z, x5)` of a meeting value and a rest start. The pairs reached by at most `2 W` holders
cost at most `2 W` times the `Z(x5)` total, `2 w W N`, and counted once per `x4` joining them,
`2 W w |R3|`, since an `x4` joins at most `w` rest starts thin. Keying a rest start start-wise
when at most `W` values hold it pays at most `W w N`. In case (c) each pair a rest start's
start-keying pays has its own `R2` tuple between the two-step values `Y(x5)` and `Z(x5)`, so Lemma
A bounds it by `W (|Y(x5)| + |Z(x5)|)`, and the `Y(x5)` total is at most `w` times the holders'
two-step frontiers.

At a meeting value `z` the R part is the rest tuples of `R5` between the rest starts `X_z` that
`z` reaches and the holders `H_z` that reach `z`. Restricted to the heavy starts, those with more
than `2 W` holders, Lemma A bounds it by `W` times the heavy starts plus the holders holding one,
while each heavy start alone brings more than `2 W`: so it is at most `2 W` times those holders,
and the open quantity at most `2 W` times the (holder, meeting value) pairs in heavy pairs, which
Lemma E bounds by `4 w^2 N`. Applied once per holder to its meeting values in heavy pairs and the
`x4` behind its rest starts, Lemma A bounds fat-thin's heavy rest class by `W` times the same pairs
plus `W` times the sum of `w d(h)` over holders.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

section Heavy

variable {δ η : Type*} [LinearOrder δ] [LinearOrder η]

/-- The heavy starts among `X`: those with more than `2 W` holders of `H` in `R`. -/
def heavyStarts (R : Finset (δ × η)) (X : Finset δ) (H : Finset η) (W : ℕ) : Finset δ :=
  X.filter (fun x5 => 2 * W < (H.filter (fun h => (x5, h) ∈ R)).card)

/-- The holders of `H` holding a heavy start. -/
def heavyHolders (R : Finset (δ × η)) (X : Finset δ) (H : Finset η) (W : ℕ) : Finset η :=
  H.filter (fun h => ∃ x5 ∈ heavyStarts R X H W, (x5, h) ∈ R)

/-- At one meeting value: the rest tuples from the heavy starts to the holders number at most
`2 W` times the holders holding a heavy start. -/
theorem heavy_part_le {W : ℕ} (R : Finset (δ × η)) (chains : Fin W → Finset (δ × η))
    (hcover : R ⊆ Finset.univ.biUnion chains) (hchains : ∀ i, IsChain' (chains i))
    (X : Finset δ) (H : Finset η) :
    (R.filter (fun t => t.1 ∈ heavyStarts R X H W ∧ t.2 ∈ H)).card ≤
      2 * W * (heavyHolders R X H W).card := by
  classical
  have hT : R.filter (fun t => t.1 ∈ heavyStarts R X H W ∧ t.2 ∈ H) =
      R.filter (fun t => t ∈ heavyStarts R X H W ×ˢ heavyHolders R X H W) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨htR, h1, h2⟩
      exact ⟨htR, h1, Finset.mem_filter.mpr ⟨h2, t.1, h1, htR⟩⟩
    · rintro ⟨htR, h1, h2⟩
      exact ⟨htR, h1, (Finset.mem_filter.mp h2).1⟩
  have hA := lemmaA (heavyStarts R X H W) (heavyHolders R X H W) R chains hcover hchains
  rw [← hT] at hA
  have hfib : (R.filter (fun t => t.1 ∈ heavyStarts R X H W ∧ t.2 ∈ H)).card =
      ∑ x5 ∈ heavyStarts R X H W, (H.filter (fun h => (x5, h) ∈ R)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := heavyStarts R X H W)
      (fun t ht => (Finset.mem_filter.mp ht).2.1)]
    apply Finset.sum_congr rfl
    intro x5 hx5
    have hset : (R.filter (fun t => t.1 ∈ heavyStarts R X H W ∧ t.2 ∈ H)).filter
        (fun t => t.1 = x5) = (H.filter (fun h => (x5, h) ∈ R)).image (fun h => (x5, h)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨htR, _, htH⟩, rfl⟩
        exact ⟨t.2, ⟨htH, htR⟩, rfl⟩
      · rintro ⟨h, ⟨hH, hR⟩, rfl⟩
        exact ⟨⟨hR, hx5, hH⟩, rfl⟩
    rw [hset, Finset.card_image_of_injective _ (fun h h' e => (Prod.mk.inj e).2)]
  have hlow : (2 * W + 1) * (heavyStarts R X H W).card ≤
      (R.filter (fun t => t.1 ∈ heavyStarts R X H W ∧ t.2 ∈ H)).card := by
    rw [hfib]
    calc (2 * W + 1) * (heavyStarts R X H W).card
        = ∑ _x5 ∈ heavyStarts R X H W, (2 * W + 1) := by
          rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ x5 ∈ heavyStarts R X H W, (H.filter (fun h => (x5, h) ∈ R)).card :=
          Finset.sum_le_sum (fun x5 hx5 => (Finset.mem_filter.mp hx5).2)
  have e1 : (2 * W + 1) * (heavyStarts R X H W).card =
      2 * (W * (heavyStarts R X H W).card) + (heavyStarts R X H W).card := by ring
  have e2 : W * ((heavyStarts R X H W).card + (heavyHolders R X H W).card - 1) ≤
      W * (heavyStarts R X H W).card + W * (heavyHolders R X H W).card := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left W (Nat.sub_le _ _)
  rw [Nat.mul_assoc]
  omega

/-- Over the meeting values: the heavy part of the start-keyed R part is at most `2 W` times the
(holder, meeting value) pairs in heavy pairs. -/
theorem heavy_part_sum_le {β : Type*} {W : ℕ} (R : Finset (δ × η))
    (chains : Fin W → Finset (δ × η)) (hcover : R ⊆ Finset.univ.biUnion chains)
    (hchains : ∀ i, IsChain' (chains i)) (Z : Finset β) (Xz : β → Finset δ)
    (Hz : β → Finset η) :
    ∑ z ∈ Z, (R.filter (fun t => t.1 ∈ heavyStarts R (Xz z) (Hz z) W ∧ t.2 ∈ Hz z)).card ≤
      2 * W * ∑ z ∈ Z, (heavyHolders R (Xz z) (Hz z) W).card := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun z _ => heavy_part_le R chains hcover hchains (Xz z) (Hz z))

end Heavy

section Bounded

variable {α β γ δ η κ : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder γ] [LinearOrder δ]
  [LinearOrder η]

/-- O3's light pairs counted per `x4`: over the pairs `(z, x5)` reached by at most `2 W` holders,
each holder and each `x4` joining the pair, at most `2 W w |R3|`, since an `x4` joins at most `w`
rest starts thin. -/
theorem light_x4_le {W w : ℕ} (R3 : Finset (β × γ)) (D : Fin w → Finset (γ × δ))
    (Zs : Finset β) (Y : Finset δ) (c : β → δ → ℕ) :
    ∑ z ∈ Zs, ∑ x5 ∈ Y.filter (fun x5 => c z x5 ≤ 2 * W),
      c z x5 * ((R3.filter (fun t => t.1 = z)).filter (fun t => ∃ b, ThinOut (D b) t.2 x5)).card ≤
      2 * W * (w * R3.card) := by
  classical
  have h1 : ∀ z ∈ Zs, ∑ x5 ∈ Y.filter (fun x5 => c z x5 ≤ 2 * W),
      c z x5 * ((R3.filter (fun t => t.1 = z)).filter (fun t => ∃ b, ThinOut (D b) t.2 x5)).card ≤
      2 * W * ∑ x5 ∈ Y,
        ((R3.filter (fun t => t.1 = z)).filter (fun t => ∃ b, ThinOut (D b) t.2 x5)).card := by
    intro z _
    rw [Finset.mul_sum]
    calc _ ≤ ∑ x5 ∈ Y.filter (fun x5 => c z x5 ≤ 2 * W), 2 * W *
          ((R3.filter (fun t => t.1 = z)).filter (fun t => ∃ b, ThinOut (D b) t.2 x5)).card :=
          Finset.sum_le_sum (fun x5 hx5 => Nat.mul_le_mul_right _ (Finset.mem_filter.mp hx5).2)
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have h2 : ∑ z ∈ Zs, ∑ x5 ∈ Y,
      ((R3.filter (fun t => t.1 = z)).filter (fun t => ∃ b, ThinOut (D b) t.2 x5)).card ≤
      w * R3.card := by
    calc ∑ z ∈ Zs, ∑ x5 ∈ Y,
          ((R3.filter (fun t => t.1 = z)).filter (fun t => ∃ b, ThinOut (D b) t.2 x5)).card
        = ∑ z ∈ Zs, ∑ x5 ∈ Y, ∑ t ∈ R3,
            (if t.1 = z ∧ ∃ b, ThinOut (D b) t.2 x5 then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro z _
          apply Finset.sum_congr rfl
          intro x5 _
          rw [Finset.filter_filter, Finset.card_filter]
      _ = ∑ t ∈ R3, ∑ z ∈ Zs, ∑ x5 ∈ Y,
            (if t.1 = z ∧ ∃ b, ThinOut (D b) t.2 x5 then 1 else 0) := by
          rw [Finset.sum_congr rfl (fun z _ => Finset.sum_comm), Finset.sum_comm]
      _ ≤ ∑ _t ∈ R3, w := by
          apply Finset.sum_le_sum
          intro t _
          calc ∑ z ∈ Zs, ∑ x5 ∈ Y, (if t.1 = z ∧ ∃ b, ThinOut (D b) t.2 x5 then 1 else 0)
              ≤ ∑ z ∈ Zs, (if t.1 = z then 1 else 0) * (Y.filter
                  (fun x5 => ∃ b, ThinOut (D b) t.2 x5)).card := by
                apply Finset.sum_le_sum
                intro z _
                rw [Finset.card_filter, Finset.mul_sum]
                apply le_of_eq
                apply Finset.sum_congr rfl
                intro x5 _
                by_cases h1 : t.1 = z <;> by_cases h2 : ∃ b, ThinOut (D b) t.2 x5 <;>
                  simp [h1, h2]
            _ ≤ ∑ z ∈ Zs, (if t.1 = z then 1 else 0) * w :=
                Finset.sum_le_sum (fun z _ => Nat.mul_le_mul_left _ (card_thinOut_le D t.2 Y))
            _ ≤ w := by
                rw [← Finset.sum_mul, Finset.sum_ite_eq]
                split_ifs <;> simp
      _ = w * R3.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  calc _ ≤ ∑ z ∈ Zs, 2 * W * ∑ x5 ∈ Y,
          ((R3.filter (fun t => t.1 = z)).filter (fun t => ∃ b, ThinOut (D b) t.2 x5)).card :=
        Finset.sum_le_sum h1
    _ = 2 * W * ∑ z ∈ Zs, ∑ x5 ∈ Y,
          ((R3.filter (fun t => t.1 = z)).filter (fun t => ∃ b, ThinOut (D b) t.2 x5)).card := by
        rw [Finset.mul_sum]
    _ ≤ 2 * W * (w * R3.card) := Nat.mul_le_mul_left _ h2

/-- O4's case (c) by Lemma A: pairs a rest start's start-keying pays, each with its own `R2` tuple
between the two-step values `Y` and the meeting values `Zx`, number at most
`W (|Y| + |Zx| - 1)`. -/
theorem casec_le {W : ℕ} (R2 : Finset (α × β)) (chains : Fin W → Finset (α × β))
    (hcover : R2 ⊆ Finset.univ.biUnion chains) (hchains : ∀ i, IsChain' (chains i))
    (Y : Finset α) (Zx : Finset β) (S : Finset κ) (f : κ → α × β)
    (hf : Set.InjOn f (S : Set κ)) (hmaps : ∀ s ∈ S, f s ∈ R2 ∧ f s ∈ Y ×ˢ Zx) :
    S.card ≤ W * (Y.card + Zx.card - 1) := by
  classical
  calc S.card ≤ (R2.filter (fun t => t ∈ Y ×ˢ Zx)).card := by
        apply Finset.card_le_card_of_injOn f _ hf
        intro s hs
        obtain ⟨h1, h2⟩ := hmaps s (Finset.mem_coe.mp hs)
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨h1, h2⟩)
    _ ≤ W * (Y.card + Zx.card - 1) := lemmaA Y Zx R2 chains hcover hchains

omit [LinearOrder δ] in
/-- O4's case (c), the `Y(x5)` terms: when each rest start's two-step values lie in its holders'
frontiers and each holder holds at most `w` rest starts, they total at most `w` times the
frontiers. -/
theorem casec_Y_sum_le {w : ℕ} (X5 : Finset δ) (Hs : Finset η) (holders : δ → Finset η)
    (F : η → Finset α) (Y : δ → Finset α) (hY : ∀ x5 ∈ X5, Y x5 ⊆ (holders x5).biUnion F)
    (hH : ∀ x5 ∈ X5, holders x5 ⊆ Hs)
    (hw : ∀ h ∈ Hs, (X5.filter (fun x5 => h ∈ holders x5)).card ≤ w) :
    ∑ x5 ∈ X5, (Y x5).card ≤ w * ∑ h ∈ Hs, (F h).card := by
  classical
  calc ∑ x5 ∈ X5, (Y x5).card ≤ ∑ x5 ∈ X5, ∑ h ∈ holders x5, (F h).card :=
        Finset.sum_le_sum (fun x5 hx5 =>
          le_trans (Finset.card_le_card (hY x5 hx5)) Finset.card_biUnion_le)
    _ = ∑ x5 ∈ X5, ∑ h ∈ Hs, (if h ∈ holders x5 then (F h).card else 0) := by
        apply Finset.sum_congr rfl
        intro x5 hx5
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (hH x5 hx5)]
    _ = ∑ h ∈ Hs, (X5.filter (fun x5 => h ∈ holders x5)).card * (F h).card := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro h _
        rw [Finset.card_filter, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x5 _
        split_ifs <;> simp
    _ ≤ ∑ h ∈ Hs, w * (F h).card :=
        Finset.sum_le_sum (fun h hh => Nat.mul_le_mul_right _ (hw h hh))
    _ = w * ∑ h ∈ Hs, (F h).card := by rw [Finset.mul_sum]

omit [LinearOrder η] in
/-- O4's bound on fat-thin's heavy rest class: per holder, Lemma A on its meeting values in heavy
pairs `M h` and the `x4` behind its rest starts `X4 h`, at most `k d(h)` of them; over the
holders, `W` times the pairs plus `W k` times the degrees. -/
theorem fatthin_heavy_le {W : ℕ} (R3 : Finset (β × γ)) (chains : Fin W → Finset (β × γ))
    (hcover : R3 ⊆ Finset.univ.biUnion chains) (hchains : ∀ i, IsChain' (chains i))
    (Hs : Finset η) (M : η → Finset β) (X4 : η → Finset γ) (d : η → ℕ) (k : ℕ)
    (hX4 : ∀ h ∈ Hs, (X4 h).card ≤ k * d h) :
    ∑ h ∈ Hs, (R3.filter (fun t => t ∈ M h ×ˢ X4 h)).card ≤
      W * ∑ h ∈ Hs, (M h).card + W * (k * ∑ h ∈ Hs, d h) := by
  have hper : ∀ h ∈ Hs, (R3.filter (fun t => t ∈ M h ×ˢ X4 h)).card ≤
      W * (M h).card + W * (k * d h) := by
    intro h hh
    have hA := lemmaA (M h) (X4 h) R3 chains hcover hchains
    have hX := hX4 h hh
    have e : W * ((M h).card + (X4 h).card - 1) ≤ W * (M h).card + W * (X4 h).card := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left W (Nat.sub_le _ _)
    have e2 := Nat.mul_le_mul_left W hX
    omega
  calc _ ≤ ∑ h ∈ Hs, (W * (M h).card + W * (k * d h)) := Finset.sum_le_sum hper
    _ = W * ∑ h ∈ Hs, (M h).card + W * (k * ∑ h ∈ Hs, d h) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]

omit [LinearOrder δ] in
/-- The `x4` behind a holder's rest starts: at most `w` starts, each of in-degree at most `d`,
give at most `w d`. -/
theorem card_behind_starts_le {w : ℕ} (S : Finset δ) (hS : S.card ≤ w) (pred : δ → Finset γ)
    (d : ℕ) (hd : ∀ x5 ∈ S, (pred x5).card ≤ d) : (S.biUnion pred).card ≤ w * d :=
  calc (S.biUnion pred).card ≤ ∑ x5 ∈ S, (pred x5).card := Finset.card_biUnion_le
    _ ≤ ∑ _x5 ∈ S, d := Finset.sum_le_sum hd
    _ = S.card * d := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ w * d := Nat.mul_le_mul_right d hS

end Bounded

namespace ChainGraph

variable {V : Type*} [LinearOrder V] [Fintype V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

/-- O4's light pairs: the pairs `(z, x5)` reached by at most `2 W` holders, each holder counted,
cost at most `2 W` times the `Z(x5)` total, `2 W (w N)`. -/
theorem light_pairs_le (c : V → V → ℕ) (W : ℕ) :
    ∑ x5, ∑ z ∈ (G.Zrest x5).filter (fun z => c z x5 ≤ 2 * W), c z x5 ≤
      2 * W * (w * G.E.card) := by
  calc _ ≤ ∑ x5, 2 * W * (G.Zrest x5).card := by
        apply Finset.sum_le_sum
        intro x5 _
        calc ∑ z ∈ (G.Zrest x5).filter (fun z => c z x5 ≤ 2 * W), c z x5
            ≤ ∑ _z ∈ (G.Zrest x5).filter (fun z => c z x5 ≤ 2 * W), 2 * W :=
              Finset.sum_le_sum (fun z hz => (Finset.mem_filter.mp hz).2)
          _ ≤ ∑ _z ∈ G.Zrest x5, 2 * W :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ = 2 * W * (G.Zrest x5).card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    _ = 2 * W * ∑ x5, (G.Zrest x5).card := by rw [Finset.mul_sum]
    _ ≤ 2 * W * (w * G.E.card) := Nat.mul_le_mul_left _ G.sum_card_Zrest_le

/-- O4's multiplicity split: keying start-wise each rest start held by at most `W` values, at most
`m |Z(x5)|` R entries for a start held by `m`, pays at most `W (w N)`. -/
theorem multiplicity_le (m : V → ℕ) (W : ℕ) :
    ∑ x5 ∈ Finset.univ.filter (fun x5 => m x5 ≤ W), m x5 * (G.Zrest x5).card ≤
      W * (w * G.E.card) := by
  calc _ ≤ ∑ x5 ∈ Finset.univ.filter (fun x5 => m x5 ≤ W), W * (G.Zrest x5).card :=
        Finset.sum_le_sum (fun x5 hx5 => Nat.mul_le_mul_right _ (Finset.mem_filter.mp hx5).2)
    _ ≤ ∑ x5, W * (G.Zrest x5).card := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = W * ∑ x5, (G.Zrest x5).card := by rw [Finset.mul_sum]
    _ ≤ W * (w * G.E.card) := Nat.mul_le_mul_left _ G.sum_card_Zrest_le

end ChainGraph

end BaseMonoidLattice
