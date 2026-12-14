/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.TheoremK

/-!
# Proposition O (wedge phase, third steps)

`docs/MULTI_BASE_LATTICE.md`, appendix. A two-step state is a value with
the chain the walk entered it by, useful when the walk's third step leads
from it into a meeting value; a meeting state is a meeting value with the
chain of the tuple entering it. The third-step tuples of one walk lie in
one relation, start at a useful two-step state and end at a meeting state.
For each chain `c` of the two-step states and each chain `c'` of the third
step, Lemma A on the one chain `c'` bounds the tuples by the useful states
of chain `c` plus the meeting states of chain `c'`; over the `w^2` pairs,
the third steps number at most `w |U| + w |M|`. A product pairs a meeting
state with one of at most `w` chains on the other side, so the products
number at most `w |M|`.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

variable {V : Type*} [LinearOrder V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

/-- The values of a set of states held with chain `c`. -/
def statesOf (U : Finset (V × Fin w)) (c : Fin w) : Finset V :=
  (U.filter (fun s => s.2 = c)).image Prod.fst

lemma sum_card_statesOf (U : Finset (V × Fin w)) : ∑ c, (statesOf U c).card = U.card := by
  classical
  have h : ∀ c, (statesOf U c).card = (U.filter (fun s => s.2 = c)).card := by
    intro c
    unfold statesOf
    apply Finset.card_image_of_injOn
    intro s hs s' hs' h
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hs)).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hs')).2
    exact Prod.ext h (h1.trans h2.symm)
  simp only [h]
  exact (Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := U) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)).symm

/-- Proposition O, third steps: tuples of one relation, each starting at a
useful two-step state and ending at a meeting state, number at most
`w |U| + w |M|`. -/
theorem propositionO_third (r : ι) (U M : Finset (V × Fin w)) (T : Finset (V × V))
    (hT : ∀ e ∈ T, e ∈ G.E ∧ G.rel e = r ∧ (∃ c, (e.1, c) ∈ U) ∧ (e.2, G.chainOf e) ∈ M) :
    T.card ≤ w * U.card + w * M.card := by
  classical
  set F : Fin w × Fin w → Finset (V × V) :=
    fun cc => T.filter (fun e => (e.1, cc.1) ∈ U ∧ G.chainOf e = cc.2) with hF
  have hsub : T ⊆ Finset.univ.biUnion F := by
    intro e he
    obtain ⟨_, _, ⟨c, hc⟩, _⟩ := hT e he
    exact Finset.mem_biUnion.mpr ⟨(c, G.chainOf e), Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨he, hc, rfl⟩⟩
  have hcls : ∀ cc : Fin w × Fin w,
      (F cc).card ≤ (statesOf U cc.1).card + (statesOf M cc.2).card := by
    intro cc
    have hle := chain_card_le (statesOf U cc.1) (statesOf M cc.2) (F cc)
      (by
        intro e he
        obtain ⟨heT, hU, hc⟩ := Finset.mem_filter.mp he
        obtain ⟨_, _, _, hM⟩ := hT e heT
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · exact Finset.mem_image.mpr ⟨(e.1, cc.1), Finset.mem_filter.mpr ⟨hU, rfl⟩, rfl⟩
        · exact Finset.mem_image.mpr ⟨(e.2, G.chainOf e), Finset.mem_filter.mpr ⟨hM, hc⟩, rfl⟩)
      (by
        intro a ha b hb
        obtain ⟨haT, _, hac⟩ := Finset.mem_filter.mp ha
        obtain ⟨hbT, _, hbc⟩ := Finset.mem_filter.mp hb
        obtain ⟨haE, har, _, _⟩ := hT a haT
        obtain ⟨hbE, hbr, _, _⟩ := hT b hbT
        exact G.isChain r cc.2 a (Finset.mem_filter.mpr ⟨haE, har, hac⟩) b
          (Finset.mem_filter.mpr ⟨hbE, hbr, hbc⟩))
    omega
  calc T.card ≤ (Finset.univ.biUnion F).card := Finset.card_le_card hsub
    _ ≤ ∑ cc, (F cc).card := Finset.card_biUnion_le
    _ ≤ ∑ cc : Fin w × Fin w, ((statesOf U cc.1).card + (statesOf M cc.2).card) :=
        Finset.sum_le_sum (fun cc _ => hcls cc)
    _ = w * U.card + w * M.card := by
        rw [Finset.sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type_right]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        rw [← Finset.mul_sum, ← Finset.mul_sum, sum_card_statesOf, sum_card_statesOf]

omit [LinearOrder V] [DecidableEq ι] in
/-- Proposition O, products: pairing each meeting state with one of at
most `w` chains on the other side gives at most `w |M|` products. -/
theorem propositionO_products (M : Finset (V × Fin w)) :
    (M ×ˢ (Finset.univ : Finset (Fin w))).card ≤ w * M.card := by
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.mul_comm]

end ChainGraph

end BaseMonoidLattice
