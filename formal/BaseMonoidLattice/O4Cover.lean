/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.O4Separated

/-!
# O4: case (c) triples split by a vertex cover

`docs/MULTI_BASE_LATTICE.md`, O4. Start-keying's case (c) R part counts the triples `(h, z, x5)`
of a heavy separated pair `(z, x5)` and a holder `h` of `x5` reaching `z` through the two-step
value `y h z`. Join each triple's pair `(h, z)` to its pair `(y h z, x5)`. For any cover of these
joins by pairs `CU` of the first kind and `CV` of the second, the triples number at most
`2 W |Pc| + W (|CU| + |CV|)`. Those whose `(h, z)` lies in `CU` are distinct tuples of `R5` between
the rest starts of `z` and its covered holders, so Lemma A at each meeting value bounds them. The
rest are distinct tuples of `R2` between the covered two-step values of `x5` and its meeting
values, separation making `y h z` determine `h` at `x5`, so Lemma A at each rest start bounds
them.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

/-- The fibers of `S` over the keys `Z` number at most `|S|` in all. -/
theorem sum_fiber_card_le {κ ι : Type*} [DecidableEq ι] (S : Finset κ) (f : κ → ι)
    (Z : Finset ι) : ∑ z ∈ Z, (S.filter (fun s => f s = z)).card ≤ S.card := by
  classical
  have hdisj : ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b →
      Disjoint (S.filter (fun s => f s = a)) (S.filter (fun s => f s = b)) :=
    fun a _ b _ hab => Finset.disjoint_filter.mpr (fun s _ h1 h2 => hab (h1.symm.trans h2))
  calc ∑ z ∈ Z, (S.filter (fun s => f s = z)).card
      = (Z.biUnion (fun z => S.filter (fun s => f s = z))).card :=
        (Finset.card_biUnion hdisj).symm
    _ ≤ S.card :=
        Finset.card_le_card (Finset.biUnion_subset.mpr (fun z _ => Finset.filter_subset _ _))

section Cover

variable {α β δ η : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder δ] [LinearOrder η]

omit [LinearOrder α] in
/-- At one meeting value `z`: the triples whose `(h, z)` lies in `CU` are distinct tuples of `R5`
between `z`'s rest starts in `Pc` and its holders in `CU`. -/
theorem triples_at_z_le {W : ℕ} (R5 : Finset (δ × η)) (c5 : Fin W → Finset (δ × η))
    (hc5 : R5 ⊆ Finset.univ.biUnion c5) (hch5 : ∀ i, IsChain' (c5 i))
    (T : Finset (η × β × δ)) (Pc : Finset (β × δ)) (CU : Finset (η × β))
    (hR5 : ∀ t ∈ T, (t.2.2, t.1) ∈ R5) (hP : ∀ t ∈ T, t.2 ∈ Pc) (z : β) :
    ((T.filter (fun t => (t.1, t.2.1) ∈ CU)).filter (fun t => t.2.1 = z)).card ≤
      W * ((Pc.filter (fun p => p.1 = z)).image Prod.snd).card +
        W * ((CU.filter (fun u => u.2 = z)).image Prod.fst).card := by
  classical
  have hinj : Set.InjOn (fun t : η × β × δ => (t.2.2, t.1))
      (((T.filter (fun t => (t.1, t.2.1) ∈ CU)).filter (fun t => t.2.1 = z) : Finset _) :
        Set (η × β × δ)) := by
    intro t ht t' ht' heq
    have hz := (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).2
    have hz' := (Finset.mem_filter.mp (Finset.mem_coe.mp ht')).2
    have h1 : t.2.2 = t'.2.2 := congrArg Prod.fst heq
    have h2 : t.1 = t'.1 := congrArg Prod.snd heq
    exact Prod.ext h2 (Prod.ext (hz.trans hz'.symm) h1)
  have hmaps : ∀ t ∈ (T.filter (fun t => (t.1, t.2.1) ∈ CU)).filter (fun t => t.2.1 = z),
      (t.2.2, t.1) ∈ R5 ∧ (t.2.2, t.1) ∈ (Pc.filter (fun p => p.1 = z)).image Prod.snd ×ˢ
        (CU.filter (fun u => u.2 = z)).image Prod.fst := by
    intro t ht
    obtain ⟨ht1, hz⟩ := Finset.mem_filter.mp ht
    obtain ⟨hT, hCU⟩ := Finset.mem_filter.mp ht1
    refine ⟨hR5 t hT, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_image.mpr ⟨t.2, Finset.mem_filter.mpr ⟨hP t hT, hz⟩, rfl⟩
    · exact Finset.mem_image.mpr ⟨(t.1, t.2.1), Finset.mem_filter.mpr ⟨hCU, hz⟩, rfl⟩
  have h := casec_le R5 c5 hc5 hch5 _ _ _ (fun t : η × β × δ => (t.2.2, t.1)) hinj hmaps
  have e : W * (((Pc.filter (fun p => p.1 = z)).image Prod.snd).card +
      ((CU.filter (fun u => u.2 = z)).image Prod.fst).card - 1) ≤
      W * ((Pc.filter (fun p => p.1 = z)).image Prod.snd).card +
        W * ((CU.filter (fun u => u.2 = z)).image Prod.fst).card := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left W (Nat.sub_le _ _)
  omega

omit [LinearOrder η] in
/-- At one rest start `x5`: triples of `S` whose `(y h z, x5)` lies in `CV` are distinct tuples of
`R2` between `x5`'s two-step values in `CV` and its meeting values in `Pc`, since separation makes
`y h z` determine `h` at `(z, x5)`. -/
theorem triples_at_x5_le {W : ℕ} (R2 : Finset (α × β)) (c2 : Fin W → Finset (α × β))
    (hc2 : R2 ⊆ Finset.univ.biUnion c2) (hch2 : ∀ i, IsChain' (c2 i))
    (T : Finset (η × β × δ)) (y : η → β → α) (Pc : Finset (β × δ)) (CV : Finset (α × δ))
    (hR2 : ∀ t ∈ T, (y t.1 t.2.1, t.2.1) ∈ R2) (hP : ∀ t ∈ T, t.2 ∈ Pc)
    (hsep : ∀ t ∈ T, ∀ t' ∈ T, t.2 = t'.2 → y t.1 t.2.1 = y t'.1 t'.2.1 → t.1 = t'.1)
    (S : Finset (η × β × δ)) (hS : S ⊆ T) (hcovS : ∀ t ∈ S, (y t.1 t.2.1, t.2.2) ∈ CV)
    (x5 : δ) :
    (S.filter (fun t => t.2.2 = x5)).card ≤
      W * ((CV.filter (fun v => v.2 = x5)).image Prod.fst).card +
        W * ((Pc.filter (fun p => p.2 = x5)).image Prod.fst).card := by
  classical
  have hinj : Set.InjOn (fun t : η × β × δ => (y t.1 t.2.1, t.2.1))
      ((S.filter (fun t => t.2.2 = x5) : Finset _) : Set (η × β × δ)) := by
    intro t ht t' ht' heq
    obtain ⟨htS, hx⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ht)
    obtain ⟨htS', hx'⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ht')
    have hy : y t.1 t.2.1 = y t'.1 t'.2.1 := congrArg Prod.fst heq
    have hz : t.2.1 = t'.2.1 := congrArg Prod.snd heq
    have h2 : t.2 = t'.2 := Prod.ext hz (hx.trans hx'.symm)
    exact Prod.ext (hsep t (hS htS) t' (hS htS') h2 hy) h2
  have hmaps : ∀ t ∈ S.filter (fun t => t.2.2 = x5),
      (y t.1 t.2.1, t.2.1) ∈ R2 ∧ (y t.1 t.2.1, t.2.1) ∈
        (CV.filter (fun v => v.2 = x5)).image Prod.fst ×ˢ
          (Pc.filter (fun p => p.2 = x5)).image Prod.fst := by
    intro t ht
    obtain ⟨htS, hx⟩ := Finset.mem_filter.mp ht
    refine ⟨hR2 t (hS htS), Finset.mem_product.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_image.mpr ⟨(y t.1 t.2.1, t.2.2), Finset.mem_filter.mpr ⟨hcovS t htS, hx⟩,
        rfl⟩
    · exact Finset.mem_image.mpr ⟨t.2, Finset.mem_filter.mpr ⟨hP t (hS htS), hx⟩, rfl⟩
  have h := casec_le R2 c2 hc2 hch2 _ _ _ (fun t : η × β × δ => (y t.1 t.2.1, t.2.1)) hinj hmaps
  have e : W * (((CV.filter (fun v => v.2 = x5)).image Prod.fst).card +
      ((Pc.filter (fun p => p.2 = x5)).image Prod.fst).card - 1) ≤
      W * ((CV.filter (fun v => v.2 = x5)).image Prod.fst).card +
        W * ((Pc.filter (fun p => p.2 = x5)).image Prod.fst).card := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left W (Nat.sub_le _ _)
  omega

/-- The case (c) triples split by a vertex cover: when every triple's `(h, z)` lies in `CU` or its
`(y h z, x5)` in `CV`, the triples number at most `2 W |Pc| + W |CU| + W |CV|`. -/
theorem triples_le_cover {W : ℕ} (R2 : Finset (α × β)) (c2 : Fin W → Finset (α × β))
    (hc2 : R2 ⊆ Finset.univ.biUnion c2) (hch2 : ∀ i, IsChain' (c2 i))
    (R5 : Finset (δ × η)) (c5 : Fin W → Finset (δ × η))
    (hc5 : R5 ⊆ Finset.univ.biUnion c5) (hch5 : ∀ i, IsChain' (c5 i))
    (T : Finset (η × β × δ)) (y : η → β → α) (Pc : Finset (β × δ))
    (CU : Finset (η × β)) (CV : Finset (α × δ))
    (hR5 : ∀ t ∈ T, (t.2.2, t.1) ∈ R5) (hR2 : ∀ t ∈ T, (y t.1 t.2.1, t.2.1) ∈ R2)
    (hP : ∀ t ∈ T, t.2 ∈ Pc)
    (hsep : ∀ t ∈ T, ∀ t' ∈ T, t.2 = t'.2 → y t.1 t.2.1 = y t'.1 t'.2.1 → t.1 = t'.1)
    (hcov : ∀ t ∈ T, (t.1, t.2.1) ∈ CU ∨ (y t.1 t.2.1, t.2.2) ∈ CV) :
    T.card ≤ 2 * W * Pc.card + W * CU.card + W * CV.card := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not (s := T) (fun t => (t.1, t.2.1) ∈ CU)
  have hA : (T.filter (fun t => (t.1, t.2.1) ∈ CU)).card ≤ W * Pc.card + W * CU.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun t => t.2.1) (t := Pc.image Prod.fst)
      (fun t ht => Finset.mem_image.mpr ⟨t.2, hP t (Finset.mem_filter.mp ht).1, rfl⟩)]
    calc ∑ z ∈ Pc.image Prod.fst,
          ((T.filter (fun t => (t.1, t.2.1) ∈ CU)).filter (fun t => t.2.1 = z)).card
        ≤ ∑ z ∈ Pc.image Prod.fst, (W * ((Pc.filter (fun p => p.1 = z)).image Prod.snd).card +
            W * ((CU.filter (fun u => u.2 = z)).image Prod.fst).card) :=
          Finset.sum_le_sum (fun z _ => triples_at_z_le R5 c5 hc5 hch5 T Pc CU hR5 hP z)
      _ ≤ ∑ z ∈ Pc.image Prod.fst, (W * (Pc.filter (fun p => p.1 = z)).card +
            W * (CU.filter (fun u => u.2 = z)).card) :=
          Finset.sum_le_sum (fun z _ => Nat.add_le_add
            (Nat.mul_le_mul_left W Finset.card_image_le)
            (Nat.mul_le_mul_left W Finset.card_image_le))
      _ = W * ∑ z ∈ Pc.image Prod.fst, (Pc.filter (fun p => p.1 = z)).card +
            W * ∑ z ∈ Pc.image Prod.fst, (CU.filter (fun u => u.2 = z)).card := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ W * Pc.card + W * CU.card :=
          Nat.add_le_add (Nat.mul_le_mul_left W (sum_fiber_card_le Pc Prod.fst _))
            (Nat.mul_le_mul_left W (sum_fiber_card_le CU Prod.snd _))
  have hcovS : ∀ t ∈ T.filter (fun t => ¬ (t.1, t.2.1) ∈ CU), (y t.1 t.2.1, t.2.2) ∈ CV := by
    intro t ht
    obtain ⟨hT, hn⟩ := Finset.mem_filter.mp ht
    exact (hcov t hT).resolve_left hn
  have hB : (T.filter (fun t => ¬ (t.1, t.2.1) ∈ CU)).card ≤ W * CV.card + W * Pc.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun t => t.2.2) (t := Pc.image Prod.snd)
      (fun t ht => Finset.mem_image.mpr ⟨t.2, hP t (Finset.mem_filter.mp ht).1, rfl⟩)]
    calc ∑ x5 ∈ Pc.image Prod.snd,
          ((T.filter (fun t => ¬ (t.1, t.2.1) ∈ CU)).filter (fun t => t.2.2 = x5)).card
        ≤ ∑ x5 ∈ Pc.image Prod.snd, (W * ((CV.filter (fun v => v.2 = x5)).image Prod.fst).card +
            W * ((Pc.filter (fun p => p.2 = x5)).image Prod.fst).card) :=
          Finset.sum_le_sum (fun x5 _ => triples_at_x5_le R2 c2 hc2 hch2 T y Pc CV hR2 hP hsep _
            (Finset.filter_subset _ _) hcovS x5)
      _ ≤ ∑ x5 ∈ Pc.image Prod.snd, (W * (CV.filter (fun v => v.2 = x5)).card +
            W * (Pc.filter (fun p => p.2 = x5)).card) :=
          Finset.sum_le_sum (fun x5 _ => Nat.add_le_add
            (Nat.mul_le_mul_left W Finset.card_image_le)
            (Nat.mul_le_mul_left W Finset.card_image_le))
      _ = W * ∑ x5 ∈ Pc.image Prod.snd, (CV.filter (fun v => v.2 = x5)).card +
            W * ∑ x5 ∈ Pc.image Prod.snd, (Pc.filter (fun p => p.2 = x5)).card := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ W * CV.card + W * Pc.card :=
          Nat.add_le_add (Nat.mul_le_mul_left W (sum_fiber_card_le CV Prod.snd _))
            (Nat.mul_le_mul_left W (sum_fiber_card_le Pc Prod.snd _))
  have e : 2 * W * Pc.card = W * Pc.card + W * Pc.card := by ring
  omega

omit [LinearOrder α] [LinearOrder β] [LinearOrder δ] [LinearOrder η] in
/-- Off the double hubs: over the meeting values `z` with at most `c W` in-neighbours `Y z` in `R2`
or at most `c W^2` heavy separated rest starts `X z`, the triples, each heavy pair's holders
`H z x5` injecting into `Y z`, number at most `c W^2` times the sum of `z`'s out-degree `o z` in
`R3` and its in-degree, when `|X z| <= W o z`. -/
theorem triples_off_double_hubs_le {W c : ℕ} (Zs : Finset β) (X : β → Finset δ)
    (Y : β → Finset α) (H : β → δ → Finset η) (o : β → ℕ)
    (hH : ∀ z ∈ Zs, ∀ x5 ∈ X z, (H z x5).card ≤ (Y z).card)
    (hX : ∀ z ∈ Zs, (X z).card ≤ W * o z)
    (hz : ∀ z ∈ Zs, (Y z).card ≤ c * W ∨ (X z).card ≤ c * W * W) :
    ∑ z ∈ Zs, ∑ x5 ∈ X z, (H z x5).card ≤ c * W * W * ∑ z ∈ Zs, (o z + (Y z).card) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z hzs
  have hsum : ∑ x5 ∈ X z, (H z x5).card ≤ (X z).card * (Y z).card :=
    calc ∑ x5 ∈ X z, (H z x5).card ≤ ∑ _x5 ∈ X z, (Y z).card :=
          Finset.sum_le_sum (fun x5 hx5 => hH z hzs x5 hx5)
      _ = (X z).card * (Y z).card := by rw [Finset.sum_const, smul_eq_mul]
  rcases hz z hzs with hY | hXc
  · have h1 : (X z).card * (Y z).card ≤ W * o z * (c * W) :=
      Nat.mul_le_mul (hX z hzs) hY
    have h2 : W * o z * (c * W) = c * W * W * o z := by ring
    have h3 : c * W * W * o z ≤ c * W * W * (o z + (Y z).card) :=
      Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    omega
  · have h1 : (X z).card * (Y z).card ≤ c * W * W * (Y z).card := Nat.mul_le_mul_right _ hXc
    have h3 : c * W * W * (Y z).card ≤ c * W * W * (o z + (Y z).card) :=
      Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    omega

omit [LinearOrder β] [LinearOrder η] in
/-- Fact A: when each holder's two-step witnesses at `z` are the union of `step y1` over its first
steps `F h`, each `step y1` nonempty, holders with pairwise disjoint witnesses have pairwise
disjoint first steps. -/
theorem first_steps_disjoint (H : Finset η) (F : η → Finset β) (S : η → Finset α)
    (step : β → Finset α) (hS : ∀ h ∈ H, S h = (F h).biUnion step)
    (hne : ∀ h ∈ H, ∀ y1 ∈ F h, (step y1).Nonempty)
    (hdisj : ∀ h ∈ H, ∀ h' ∈ H, h ≠ h' → Disjoint (S h) (S h')) :
    ∀ h ∈ H, ∀ h' ∈ H, h ≠ h' → Disjoint (F h) (F h') := by
  classical
  intro h hh h' hh' hne'
  rw [Finset.disjoint_left]
  intro y1 hy1 hy1'
  obtain ⟨y2, hy2⟩ := hne h hh y1 hy1
  have hin : y2 ∈ S h := by
    rw [hS h hh]
    exact Finset.mem_biUnion.mpr ⟨y1, hy1, hy2⟩
  have hin' : y2 ∈ S h' := by
    rw [hS h' hh']
    exact Finset.mem_biUnion.mpr ⟨y1, hy1', hy2⟩
  exact Finset.disjoint_left.mp (hdisj h hh h' hh' hne') hin hin'

omit [LinearOrder α] [LinearOrder η] in
/-- Double counting at a meeting value: if each rest start of `X` pairs in `P` with at least `m`
first steps of `Fs` and each first step with at most `M` rest starts, then `m |X| <= M |Fs|`.
With `m = 2 W + 1` holders on distinct first steps (Fact A) and `M = 2 W * W` (at most `2 W` fat
holders, of at most `W` rest starts each), a meeting value with `|X|` heavy separated rest starts
is fed by at least `(2 W + 1) |X| / (2 W^2)` first steps. -/
theorem hub_first_steps_le {m M : ℕ} (X : Finset δ) (Fs : Finset β) (P : Finset (δ × β))
    (hsub : P ⊆ X ×ˢ Fs) (hlo : ∀ x5 ∈ X, m ≤ (P.filter (fun p => p.1 = x5)).card)
    (hhi : ∀ y1 ∈ Fs, (P.filter (fun p => p.2 = y1)).card ≤ M) :
    m * X.card ≤ M * Fs.card := by
  classical
  have h1 : P.card = ∑ x5 ∈ X, (P.filter (fun p => p.1 = x5)).card :=
    Finset.card_eq_sum_card_fiberwise (fun p hp => (Finset.mem_product.mp (hsub hp)).1)
  have h2 : P.card = ∑ y1 ∈ Fs, (P.filter (fun p => p.2 = y1)).card :=
    Finset.card_eq_sum_card_fiberwise (fun p hp => (Finset.mem_product.mp (hsub hp)).2)
  have hl : m * X.card ≤ P.card := by
    rw [h1]
    calc m * X.card = ∑ _x5 ∈ X, m := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum hlo
  have hr : P.card ≤ M * Fs.card := by
    rw [h2]
    calc ∑ y1 ∈ Fs, (P.filter (fun p => p.2 = y1)).card ≤ ∑ _y1 ∈ Fs, M :=
          Finset.sum_le_sum hhi
      _ = M * Fs.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  exact le_trans hl hr

end Cover

end BaseMonoidLattice
