/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.O4Cover

/-!
# Kőnig's theorem, and start-keying's case (c) by a matching

`docs/MULTI_BASE_LATTICE.md`, O4: start-keying's case (c) costs at most `2 W |Pc|` plus `W` times
the largest set of triples with distinct `(h, z)` and distinct `(y2, x5)` (Kőnig), which is at most
both the case (c) pairs and the pairs `(y2, x5)`.

For a finite set `E` of edges between `α` and `β`, a matching is a set of edges no two of which
share an end (`IsMatching`), and a cover a set of left and right ends meeting every edge
(`IsCover`). Every matching is at most every cover (`matching_le_cover`), and some matching is as
large as some cover (`exists_matching_cover`, Kőnig's theorem): take the left ends `S` whose
deficiency `|S| - |N(S)|` is largest (`nbrs`); the other left ends with `N(S)` cover `E`, and
Hall's theorem (`Finset.all_card_le_biUnion_card_iff_exists_injective`) with that many dummy right
ends matches all left ends but at most that many. A matching is at most its left ends and its
right ends (`card_matching_le_fst`, `card_matching_le_snd`). Joining each case (c) triple's pair
`(h, z)` to its pair `(y h z, x5)`, `triples_le_cover` with Kőnig's cover bounds the triples by
`2 W |Pc|` plus `W` times a matching of those joins (`triples_le_matching`), and the heavy
separated pairs are at most `W |R3|`, each reached through an `R3` tuple and one of at most `W`
successors joined thin (`card_Pc_le`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace Konig

variable {α β : Type*}

/-- `M` is a matching of `E`: edges of `E`, no two sharing an end. -/
def IsMatching (E M : Finset (α × β)) : Prop :=
  M ⊆ E ∧ (∀ e ∈ M, ∀ f ∈ M, e.1 = f.1 → e = f) ∧ ∀ e ∈ M, ∀ f ∈ M, e.2 = f.2 → e = f

/-- `CA` and `CB` cover `E`: every edge has its left end in `CA` or its right end in `CB`. -/
def IsCover (E : Finset (α × β)) (CA : Finset α) (CB : Finset β) : Prop :=
  ∀ e ∈ E, e.1 ∈ CA ∨ e.2 ∈ CB

/-- Every matching is at most every cover. -/
theorem matching_le_cover {E M : Finset (α × β)} {CA : Finset α} {CB : Finset β}
    (hM : IsMatching E M) (hC : IsCover E CA CB) : M.card ≤ CA.card + CB.card := by
  classical
  let f : α × β → α ⊕ β := fun e => if e.1 ∈ CA then Sum.inl e.1 else Sum.inr e.2
  have hf : ∀ e ∈ M, f e ∈ CA.disjSum CB := by
    intro e he
    by_cases h : e.1 ∈ CA
    · simp [f, h]
    · have h2 := (hC e (hM.1 he)).resolve_left h
      simp [f, h, h2]
  have hinj : Set.InjOn f M := by
    intro e he e' he' heq
    simp only [f] at heq
    split_ifs at heq
    · exact hM.2.1 e he e' he' (Sum.inl_injective heq)
    · exact hM.2.2 e he e' he' (Sum.inr_injective heq)
  calc M.card ≤ (CA.disjSum CB).card := Finset.card_le_card_of_injOn f hf hinj
    _ = CA.card + CB.card := Finset.card_disjSum _ _

/-- A matching is at most its left ends. -/
theorem card_matching_le_fst [DecidableEq α] {E M : Finset (α × β)} (hM : IsMatching E M) :
    M.card ≤ (E.image Prod.fst).card :=
  Finset.card_le_card_of_injOn Prod.fst (fun _ he => Finset.mem_image_of_mem _ (hM.1 he))
    (fun e he e' he' h => hM.2.1 e he e' he' h)

/-- A matching is at most its right ends. -/
theorem card_matching_le_snd [DecidableEq β] {E M : Finset (α × β)} (hM : IsMatching E M) :
    M.card ≤ (E.image Prod.snd).card :=
  Finset.card_le_card_of_injOn Prod.snd (fun _ he => Finset.mem_image_of_mem _ (hM.1 he))
    (fun e he e' he' h => hM.2.2 e he e' he' h)

/-- The right ends of the edges from `S`. -/
def nbrs [DecidableEq α] [DecidableEq β] (E : Finset (α × β)) (S : Finset α) : Finset β :=
  (E.filter (fun e => e.1 ∈ S)).image Prod.snd

lemma mem_nbrs [DecidableEq α] [DecidableEq β] {E : Finset (α × β)} {S : Finset α} {b : β} :
    b ∈ nbrs E S ↔ ∃ a ∈ S, (a, b) ∈ E := by
  unfold nbrs
  rw [Finset.mem_image]
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨heE, heS⟩ := Finset.mem_filter.mp he
    exact ⟨e.1, heS, heE⟩
  · rintro ⟨a, ha, hab⟩
    exact ⟨(a, b), Finset.mem_filter.mpr ⟨hab, ha⟩, rfl⟩

/-- Kőnig's theorem: some matching of `E` is as large as some cover. -/
theorem exists_matching_cover (E : Finset (α × β)) :
    ∃ M : Finset (α × β), ∃ CA : Finset α, ∃ CB : Finset β,
      IsMatching E M ∧ IsCover E CA CB ∧ M.card = CA.card + CB.card := by
  classical
  rcases E.eq_empty_or_nonempty with hE | ⟨e0, he0⟩
  · refine ⟨∅, ∅, ∅, ⟨by simp, by simp, by simp⟩, fun e he => by simp [hE] at he, by simp⟩
  set A := E.image Prod.fst with hA
  obtain ⟨S0, hS0, hmax⟩ := Finset.exists_max_image A.powerset
    (fun S => (S.card : ℤ) - (nbrs E S).card) ⟨∅, Finset.empty_mem_powerset A⟩
  have hS0A : S0 ⊆ A := Finset.mem_powerset.mp hS0
  have h0 := hmax ∅ (Finset.empty_mem_powerset A)
  have hnbr0 : nbrs E ∅ = ∅ := by
    unfold nbrs
    simp
  rw [hnbr0] at h0
  simp only [Finset.card_empty, Nat.cast_zero, sub_zero] at h0
  set δ := S0.card - (nbrs E S0).card with hδ
  have hδ' : (δ : ℤ) = (S0.card : ℤ) - (nbrs E S0).card := by
    rw [hδ]
    push_cast [show (nbrs E S0).card ≤ S0.card by omega]
    ring
  let t : {a // a ∈ A} → Finset (β ⊕ Fin δ) := fun a =>
    (nbrs E {a.val}).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      (Finset.univ : Finset (Fin δ)).map ⟨Sum.inr, Sum.inr_injective⟩
  have hall : ∀ s : Finset {a // a ∈ A}, s.card ≤ (s.biUnion t).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨a1, ha1⟩
    · simp
    set s' := s.map ⟨Subtype.val, Subtype.val_injective⟩ with hs'
    have hs'A : s' ⊆ A := by
      intro a ha
      obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp ha
      exact b.2
    have hbu : s.biUnion t = (nbrs E s').map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (Finset.univ : Finset (Fin δ)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_map, t,
        Function.Embedding.coeFn_mk, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, ha, (⟨b, hb, rfl⟩ | ⟨i, rfl⟩)⟩
        · obtain ⟨a', ha', hab⟩ := mem_nbrs.mp hb
          rw [Finset.mem_singleton] at ha'
          subst ha'
          exact Or.inl ⟨b, mem_nbrs.mpr ⟨a.val, Finset.mem_map.mpr ⟨a, ha, rfl⟩, hab⟩, rfl⟩
        · exact Or.inr ⟨i, rfl⟩
      · rintro (⟨b, hb, rfl⟩ | ⟨i, rfl⟩)
        · obtain ⟨a', ha', hab⟩ := mem_nbrs.mp hb
          obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp ha'
          exact ⟨a, ha, Or.inl ⟨b, mem_nbrs.mpr ⟨a.val, Finset.mem_singleton_self _, hab⟩, rfl⟩⟩
        · exact ⟨a1, ha1, Or.inr ⟨i, rfl⟩⟩
    have hdisj : Disjoint ((nbrs E s').map ⟨Sum.inl, Sum.inl_injective⟩)
        ((Finset.univ : Finset (Fin δ)).map ⟨Sum.inr, Sum.inr_injective⟩) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨i, -, hi⟩ := Finset.mem_map.mp hx'
      exact Sum.inr_ne_inl hi
    have hm := hmax s' (Finset.mem_powerset.mpr hs'A)
    rw [hbu, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
      Finset.card_univ, Fintype.card_fin]
    have hcs : s'.card = s.card := Finset.card_map _
    rw [hcs] at hm
    omega
  obtain ⟨f, hfinj, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  let F : α → β ⊕ Fin δ := fun a => if h : a ∈ A then f ⟨a, h⟩ else Sum.inl e0.2
  have hF : ∀ a (h : a ∈ A), F a = f ⟨a, h⟩ := fun a h => by simp only [F, h, ↓reduceDIte]
  set M := E.filter (fun e => e.1 ∈ A ∧ F e.1 = Sum.inl e.2) with hMdef
  have hmatch : IsMatching E M := by
    refine ⟨Finset.filter_subset _ _, fun e he e' he' h1 => ?_, fun e he e' he' h2 => ?_⟩
    · obtain ⟨-, -, hFe⟩ := Finset.mem_filter.mp he
      obtain ⟨-, -, hFe'⟩ := Finset.mem_filter.mp he'
      rw [h1, hFe'] at hFe
      exact Prod.ext h1 (Sum.inl_injective hFe).symm
    · obtain ⟨-, hA1, hFe⟩ := Finset.mem_filter.mp he
      obtain ⟨-, hA1', hFe'⟩ := Finset.mem_filter.mp he'
      rw [hF _ hA1] at hFe
      rw [hF _ hA1'] at hFe'
      have := hfinj (hFe.trans (h2 ▸ hFe'.symm))
      exact Prod.ext (congrArg Subtype.val this) h2
  have hcover : IsCover E (A \ S0) (nbrs E S0) := by
    intro e he
    by_cases h : e.1 ∈ S0
    · exact Or.inr (mem_nbrs.mpr ⟨e.1, h, he⟩)
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ he, h⟩)
  set Lft := A.filter (fun a => (F a).isLeft) with hLft
  set Rgt := A.filter (fun a => ¬ (F a).isLeft) with hRgt
  have hLR : Lft.card + Rgt.card = A.card := Finset.card_filter_add_card_filter_not _
  have hR : Rgt.card ≤ δ := by
    have hmaps : ∀ a ∈ Rgt, F a ∈ (Finset.univ : Finset (Fin δ)).map
        ⟨Sum.inr, Sum.inr_injective⟩ := by
      intro a ha
      obtain ⟨-, hnl⟩ := Finset.mem_filter.mp ha
      rcases hFa : F a with b | i
      · rw [hFa] at hnl
        exact absurd rfl hnl
      · exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
    have hinj : Set.InjOn F Rgt := by
      intro a ha a' ha' h
      have hA1 := (Finset.mem_filter.mp ha).1
      have hA1' := (Finset.mem_filter.mp ha').1
      rw [hF _ hA1, hF _ hA1'] at h
      exact congrArg Subtype.val (hfinj h)
    calc Rgt.card ≤ ((Finset.univ : Finset (Fin δ)).map ⟨Sum.inr, Sum.inr_injective⟩).card :=
          Finset.card_le_card_of_injOn F hmaps hinj
      _ = δ := by rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hL : Lft.card ≤ M.card := by
    refine Finset.card_le_card_of_surjOn Prod.fst (fun a ha => ?_)
    obtain ⟨hA1, hl⟩ := Finset.mem_filter.mp ha
    rcases hFa : F a with b | i
    · have hb : Sum.inl b ∈ t ⟨a, hA1⟩ := by
        rw [← hFa, hF _ hA1]
        exact hft _
      simp only [t, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
        Finset.mem_univ, true_and] at hb
      rcases hb with ⟨b', hb', hbb⟩ | ⟨i, hi⟩
      · obtain ⟨a', ha', hab⟩ := mem_nbrs.mp hb'
        rw [Finset.mem_singleton] at ha'
        subst ha'
        have hbb' : b' = b := Sum.inl_injective hbb
        subst hbb'
        exact ⟨(a', b'), Finset.mem_filter.mpr ⟨hab, hA1, hFa⟩, rfl⟩
      · exact absurd hi Sum.inr_ne_inl
    · rw [hFa] at hl
      exact absurd hl (by simp)
  have hcard : (A \ S0).card + (nbrs E S0).card = A.card - δ := by
    rw [Finset.card_sdiff_of_subset hS0A]
    have := Finset.card_le_card hS0A
    omega
  refine ⟨M, A \ S0, nbrs E S0, hmatch, hcover, ?_⟩
  have hle := matching_le_cover hmatch hcover
  omega

/-- Start-keying's case (c) by a matching: joining each triple's pair `(h, z)` to its pair
`(y h z, x5)`, the triples number at most `2 W |Pc|` plus `W` times some matching of the joins,
a set of triples with distinct `(h, z)` and distinct `(y h z, x5)`. -/
theorem triples_le_matching {α' β' δ' η' : Type*} [LinearOrder α'] [LinearOrder β']
    [LinearOrder δ'] [LinearOrder η'] {W : ℕ}
    (R2 : Finset (α' × β')) (c2 : Fin W → Finset (α' × β'))
    (hc2 : R2 ⊆ Finset.univ.biUnion c2) (hch2 : ∀ i, IsChain' (c2 i))
    (R5 : Finset (δ' × η')) (c5 : Fin W → Finset (δ' × η'))
    (hc5 : R5 ⊆ Finset.univ.biUnion c5) (hch5 : ∀ i, IsChain' (c5 i))
    (T : Finset (η' × β' × δ')) (y : η' → β' → α') (Pc : Finset (β' × δ'))
    (hR5 : ∀ t ∈ T, (t.2.2, t.1) ∈ R5) (hR2 : ∀ t ∈ T, (y t.1 t.2.1, t.2.1) ∈ R2)
    (hP : ∀ t ∈ T, t.2 ∈ Pc)
    (hsep : ∀ t ∈ T, ∀ t' ∈ T, t.2 = t'.2 → y t.1 t.2.1 = y t'.1 t'.2.1 → t.1 = t'.1) :
    ∃ M, IsMatching (T.image (fun t => ((t.1, t.2.1), (y t.1 t.2.1, t.2.2)))) M ∧
      T.card ≤ 2 * W * Pc.card + W * M.card := by
  classical
  obtain ⟨M, CA, CB, hM, hC, hcard⟩ :=
    exists_matching_cover (T.image (fun t => ((t.1, t.2.1), (y t.1 t.2.1, t.2.2))))
  refine ⟨M, hM, ?_⟩
  have hcov : ∀ t ∈ T, (t.1, t.2.1) ∈ CA ∨ (y t.1 t.2.1, t.2.2) ∈ CB :=
    fun t ht => hC _ (Finset.mem_image_of_mem _ ht)
  have h := triples_le_cover R2 c2 hc2 hch2 R5 c5 hc5 hch5 T y Pc CA CB hR5 hR2 hP hsep hcov
  rw [hcard, Nat.mul_add]
  omega

/-- The heavy separated pairs are at most `W |R3|`: each pair `(z, x5)` is reached through a tuple
`(z, x4)` of `R3` and one of `x4`'s successors joined thin at `x4`, at most `W` of them. -/
theorem card_Pc_le {β' γ' δ' : Type*} {W : ℕ}
    (R3 : Finset (β' × γ')) (thin : γ' → Finset δ') (hthin : ∀ x4, (thin x4).card ≤ W)
    (Pc : Finset (β' × δ')) (hP : ∀ p ∈ Pc, ∃ x4, (p.1, x4) ∈ R3 ∧ p.2 ∈ thin x4) :
    Pc.card ≤ W * R3.card := by
  classical
  have hsub : Pc ⊆ R3.biUnion (fun e => (thin e.2).image (fun x5 => (e.1, x5))) := by
    intro p hp
    obtain ⟨x4, h3, hx⟩ := hP p hp
    exact Finset.mem_biUnion.mpr ⟨(p.1, x4), h3, Finset.mem_image.mpr ⟨p.2, hx, rfl⟩⟩
  calc Pc.card ≤ (R3.biUnion (fun e => (thin e.2).image (fun x5 => (e.1, x5)))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ e ∈ R3, ((thin e.2).image (fun x5 => (e.1, x5))).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ R3, W :=
        Finset.sum_le_sum (fun e _ => Finset.card_image_le.trans (hthin e.2))
    _ = W * R3.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]

end Konig

end BaseMonoidLattice
