/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.LemmaG

/-!
# Corollary G1 (separated meeting values)

`docs/MULTI_BASE_LATTICE.md`, appendix: holders in `X0` reach meeting
values in `X3` along paths `x → y1 → y2 → z` through `R0`, `R1` and `R2`.
A meeting value `z` is separated among a set `H` of holders when the
two-step values through which they reach `z` are disjoint between
holders. Then a two-step value into a separated `z` lies in one holder's
frontier, two holders never share a first step into it, and if each of
`n` holders reaches each of `n` separated meeting values,
`n ≤ w0 w1 w2 ≤ W^3`. The proof is the document's: pair holder `i` with
meeting value `n - 1 - i`; the paths whose first tuple lies in one cover
chain of `R0` have first steps rising with the holders, and Lemma G's
argument on their two-step values, against `R1` and `R2`, bounds them by
`w1 w2`.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

variable {X0 X1 X2 X3 : Type*} [LinearOrder X0] [LinearOrder X1] [LinearOrder X2]
  [LinearOrder X3]

/-- `y2` is in holder `x`'s two-step frontier. -/
def InFrontier (R0 : Finset (X0 × X1)) (R1 : Finset (X1 × X2)) (x : X0) (y2 : X2) : Prop :=
  ∃ y1, (x, y1) ∈ R0 ∧ (y1, y2) ∈ R1

/-- `z` is separated among the holders `H`: no two-step value carries two
distinct holders of `H` into `z`. -/
def Separated (R0 : Finset (X0 × X1)) (R1 : Finset (X1 × X2)) (R2 : Finset (X2 × X3))
    (H : Finset X0) (z : X3) : Prop :=
  ∀ x ∈ H, ∀ x' ∈ H, x ≠ x' → ∀ y2,
    ¬ ((InFrontier R0 R1 x y2 ∧ (y2, z) ∈ R2) ∧ (InFrontier R0 R1 x' y2 ∧ (y2, z) ∈ R2))

omit [LinearOrder X1] [LinearOrder X2] [LinearOrder X3] in
/-- Every two-step value into a separated `z` lies in one holder's
frontier. -/
theorem separated_frontier_unique {R0 : Finset (X0 × X1)} {R1 : Finset (X1 × X2)}
    {R2 : Finset (X2 × X3)} {H : Finset X0} {z : X3} (hs : Separated R0 R1 R2 H z)
    {x x' : X0} (hx : x ∈ H) (hx' : x' ∈ H) {y2 : X2}
    (hf : InFrontier R0 R1 x y2) (hf' : InFrontier R0 R1 x' y2) (hz : (y2, z) ∈ R2) :
    x = x' := by
  by_contra hne
  exact hs x hx x' hx' hne y2 ⟨⟨hf, hz⟩, ⟨hf', hz⟩⟩

omit [LinearOrder X1] [LinearOrder X2] [LinearOrder X3] in
/-- Two holders never share a first step into a separated `z`. -/
theorem separated_first_step_unique {R0 : Finset (X0 × X1)} {R1 : Finset (X1 × X2)}
    {R2 : Finset (X2 × X3)} {H : Finset X0} {z : X3} (hs : Separated R0 R1 R2 H z)
    {x x' : X0} (hx : x ∈ H) (hx' : x' ∈ H) {y1 : X1} {y2 : X2}
    (h0 : (x, y1) ∈ R0) (h0' : (x', y1) ∈ R0) (h1 : (y1, y2) ∈ R1) (h2 : (y2, z) ∈ R2) :
    x = x' :=
  separated_frontier_unique hs hx hx' ⟨y1, h0, h1⟩ ⟨y1, h0', h1⟩ h2

/-- The count behind Corollary G1. Path `i` runs `h i → y1 i → y2 i →
z (rev i)` through `R0`, `R1` and `R2`, with `h` and `z` rising and the
first steps and two-step values injective. With covers of `w0`, `w1` and
`w2` chains, `n ≤ w0 (w2 w1)`. -/
theorem corollaryG1_paths {n w0 w1 w2 : ℕ}
    (h : Fin n → X0) (hh : StrictMono h) (z : Fin n → X3) (hz : StrictMono z)
    (y1 : Fin n → X1) (hy1 : Function.Injective y1)
    (y2 : Fin n → X2) (hy2 : Function.Injective y2)
    (R0 : Finset (X0 × X1)) (c0 : Fin w0 → Finset (X0 × X1))
    (hcov0 : R0 ⊆ Finset.univ.biUnion c0) (hch0 : ∀ i, IsChain' (c0 i))
    (R1 : Finset (X1 × X2)) (c1 : Fin w1 → Finset (X1 × X2))
    (hcov1 : R1 ⊆ Finset.univ.biUnion c1) (hch1 : ∀ i, IsChain' (c1 i))
    (R2 : Finset (X2 × X3)) (c2 : Fin w2 → Finset (X2 × X3))
    (hcov2 : R2 ⊆ Finset.univ.biUnion c2) (hch2 : ∀ i, IsChain' (c2 i))
    (hp0 : ∀ i, (h i, y1 i) ∈ R0) (hp1 : ∀ i, (y1 i, y2 i) ∈ R1)
    (hp2 : ∀ i, (y2 i, z i.rev) ∈ R2) :
    n ≤ w0 * (w2 * w1) := by
  classical
  -- the paths whose first tuple lies in chain `c` of `R0`
  set F : Fin w0 → Finset (Fin n) :=
    fun c => Finset.univ.filter (fun i => (h i, y1 i) ∈ c0 c) with hF
  have hsub : (Finset.univ : Finset (Fin n)) ⊆ Finset.univ.biUnion F := by
    intro i _
    obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp (hcov0 (hp0 i))
    exact Finset.mem_biUnion.mpr
      ⟨c, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
  -- along one chain of `R0` the first steps rise with the holders
  have hrise1 : ∀ c, ∀ i ∈ F c, ∀ j ∈ F c, i < j → y1 i < y1 j := by
    intro c i hi j hj hij
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    have hhij : h i < h j := hh hij
    rcases hch0 c _ hi' _ hj' with ⟨_, hle⟩ | ⟨hle', _⟩
    · exact lt_of_le_of_ne hle (fun heq => absurd (hy1 heq) (ne_of_lt hij))
    · exact absurd hle' (not_le.mpr hhij)
  have hfib : ∀ c, (F c).card ≤ w2 * w1 := by
    intro c
    apply erdos_szekeres y2 (F c) w2 w1 (fun i _ j _ hij => hy2 hij)
    · -- rising two-step values: their tuples into the meeting values form an antichain
      intro T _ hrise
      have hinjT : Set.InjOn (fun i => (y2 i, z i.rev)) T := by
        intro i _ j _ hij
        exact hy2 (Prod.mk.inj hij).1
      rw [← Finset.card_image_of_injOn hinjT]
      apply antichain_card_le R2 c2 hcov2 hch2
      · intro t ht
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
        exact hp2 i
      · intro x hx y hy hxy
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
        rcases lt_trichotomy i j with hij | rfl | hij
        · have h1 : y2 i < y2 j := hrise i hi j hj hij
          have h2 : z j.rev < z i.rev := hz (Fin.rev_lt_rev.mpr hij)
          rcases hxy with ⟨_, h'⟩ | ⟨h'', _⟩
          · exact absurd h' (not_le.mpr h2)
          · exact absurd h'' (not_le.mpr h1)
        · rfl
        · have h1 : y2 j < y2 i := hrise j hj i hi hij
          have h2 : z i.rev < z j.rev := hz (Fin.rev_lt_rev.mpr hij)
          rcases hxy with ⟨h'', _⟩ | ⟨_, h'⟩
          · exact absurd h'' (not_le.mpr h1)
          · exact absurd h' (not_le.mpr h2)
    · -- falling two-step values: their tuples from the first steps form an antichain
      intro T hT hfall
      have hinjT : Set.InjOn (fun i => (y1 i, y2 i)) T := by
        intro i _ j _ hij
        exact hy1 (Prod.mk.inj hij).1
      rw [← Finset.card_image_of_injOn hinjT]
      apply antichain_card_le R1 c1 hcov1 hch1
      · intro t ht
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
        exact hp1 i
      · intro x hx y hy hxy
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
        rcases lt_trichotomy i j with hij | rfl | hij
        · have h1 : y1 i < y1 j := hrise1 c i (hT hi) j (hT hj) hij
          have h2 : y2 j < y2 i := hfall i hi j hj hij
          rcases hxy with ⟨_, h'⟩ | ⟨h'', _⟩
          · exact absurd h' (not_le.mpr h2)
          · exact absurd h'' (not_le.mpr h1)
        · rfl
        · have h1 : y1 j < y1 i := hrise1 c j (hT hj) i (hT hi) hij
          have h2 : y2 i < y2 j := hfall j hj i hi hij
          rcases hxy with ⟨h'', _⟩ | ⟨_, h'⟩
          · exact absurd h'' (not_le.mpr h1)
          · exact absurd h' (not_le.mpr h2)
  calc n = (Finset.univ : Finset (Fin n)).card := by simp
    _ ≤ (Finset.univ.biUnion F).card := Finset.card_le_card hsub
    _ ≤ ∑ c, (F c).card := Finset.card_biUnion_le
    _ ≤ ∑ _c : Fin w0, w2 * w1 := Finset.sum_le_sum (fun c _ => hfib c)
    _ = w0 * (w2 * w1) := by simp

/-- Corollary G1: if each of `n` holders in `H` reaches each of `n`
meeting values in `Z`, every one separated among `H`, then
`n ≤ w0 (w2 w1)`. -/
theorem corollaryG1 {n w0 w1 w2 : ℕ}
    (R0 : Finset (X0 × X1)) (c0 : Fin w0 → Finset (X0 × X1))
    (hcov0 : R0 ⊆ Finset.univ.biUnion c0) (hch0 : ∀ i, IsChain' (c0 i))
    (R1 : Finset (X1 × X2)) (c1 : Fin w1 → Finset (X1 × X2))
    (hcov1 : R1 ⊆ Finset.univ.biUnion c1) (hch1 : ∀ i, IsChain' (c1 i))
    (R2 : Finset (X2 × X3)) (c2 : Fin w2 → Finset (X2 × X3))
    (hcov2 : R2 ⊆ Finset.univ.biUnion c2) (hch2 : ∀ i, IsChain' (c2 i))
    (H : Finset X0) (hH : H.card = n) (Z : Finset X3) (hZ : Z.card = n)
    (hreach : ∀ x ∈ H, ∀ z ∈ Z, ∃ y1 y2, (x, y1) ∈ R0 ∧ (y1, y2) ∈ R1 ∧ (y2, z) ∈ R2)
    (hsep : ∀ z ∈ Z, Separated R0 R1 R2 H z) :
    n ≤ w0 * (w2 * w1) := by
  set hE := H.orderEmbOfFin hH with hhE
  set zE := Z.orderEmbOfFin hZ with hzE
  have hmemH : ∀ i, hE i ∈ H := fun i => Finset.orderEmbOfFin_mem H hH i
  have hmemZ : ∀ i, zE i ∈ Z := fun i => Finset.orderEmbOfFin_mem Z hZ i
  have hpath : ∀ i : Fin n, ∃ y1 y2, (hE i, y1) ∈ R0 ∧ (y1, y2) ∈ R1 ∧ (y2, zE i.rev) ∈ R2 :=
    fun i => hreach (hE i) (hmemH i) (zE i.rev) (hmemZ i.rev)
  choose y1 y2 hp using hpath
  have hy1 : Function.Injective y1 := by
    intro i j hij
    have hj0 : (hE j, y1 i) ∈ R0 := by
      rw [hij]
      exact (hp j).1
    exact hE.injective (separated_first_step_unique (hsep _ (hmemZ i.rev)) (hmemH i)
      (hmemH j) (hp i).1 hj0 (hp i).2.1 (hp i).2.2)
  have hy2 : Function.Injective y2 := by
    intro i j hij
    have hfi : InFrontier R0 R1 (hE i) (y2 i) := ⟨y1 i, (hp i).1, (hp i).2.1⟩
    have hfj : InFrontier R0 R1 (hE j) (y2 i) := by
      refine ⟨y1 j, (hp j).1, ?_⟩
      rw [hij]
      exact (hp j).2.1
    exact hE.injective (separated_frontier_unique (hsep _ (hmemZ i.rev)) (hmemH i)
      (hmemH j) hfi hfj (hp i).2.2)
  exact corollaryG1_paths hE hE.strictMono zE zE.strictMono y1 hy1 y2 hy2
    R0 c0 hcov0 hch0 R1 c1 hcov1 hch1 R2 c2 hcov2 hch2
    (fun i => (hp i).1) (fun i => (hp i).2.1) (fun i => (hp i).2.2)

/-- The document's form, `n ≤ W^3` for `W` bounding the three widths. -/
theorem le_cube_of_le_mul {n w0 w1 w2 W : ℕ} (h : n ≤ w0 * (w2 * w1)) (h0 : w0 ≤ W)
    (h1 : w1 ≤ W) (h2 : w2 ≤ W) : n ≤ W * (W * W) :=
  le_trans h (Nat.mul_le_mul h0 (Nat.mul_le_mul h2 h1))

end BaseMonoidLattice
