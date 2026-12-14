/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.RandomWidthGrid

/-!
# The Bernoulli rows as a sum over relations

`docs/MULTI_BASE_LATTICE.md`, the width paragraph; `RandomWidthGrid.lean` for relations as rows of
bits. The mean over `m` rows of `m` independent bits of mean `q` is a sum over the relations on
`m` values, each weighted `q^|S| (1 - q)^(m^2 - |S|)`.

* `Ev_eq_sum`, `Ew_eq_sum`: the means are sums over all lists of bits (`allRows`) and all stacks
  of rows (`allGrids`), weighted by the product of `q` per set bit and `1 - q` per clear one
  (`rowWt`, `gridWt`).
* `grid` and `relOf`: inverse bijections between the relations on `m` values and the stacks of
  `m` rows of `m` bits (`relOf_grid`, `grid_relOf`).
* `gridWt_grid`: a relation's rows weigh `q^|S| (1 - q)^(m^2 - |S|)`.
* `Ew_eq_subsets`: so the mean is the sum over relations.
-/

@[expose] public section

namespace BaseMonoidLattice

namespace RandomWidth

open FlatCycles (pairs)

/-- The weight of one bit of mean `q`. -/
noncomputable def bw (q : ℝ) (b : Bool) : ℝ := if b then q else 1 - q

/-- All lists of `m` bits. -/
def allRows : ℕ → Finset (List Bool)
  | 0 => {[]}
  | m + 1 => ((Finset.univ : Finset Bool) ×ˢ allRows m).image (fun p => p.1 :: p.2)

/-- All stacks of `n` lists of `m` bits. -/
def allGrids (m : ℕ) : ℕ → Finset (List (List Bool))
  | 0 => {[]}
  | n + 1 => (allRows m ×ˢ allGrids m n).image (fun p => p.1 :: p.2)

/-- The weight of a list of bits: `q` per set bit, `1 - q` per clear one. -/
noncomputable def rowWt (q : ℝ) : List Bool → ℝ
  | [] => 1
  | b :: l => bw q b * rowWt q l

/-- The weight of a stack of rows. -/
noncomputable def gridWt (q : ℝ) : List (List Bool) → ℝ
  | [] => 1
  | r :: W => rowWt q r * gridWt q W

lemma mem_allRows : ∀ (m : ℕ) (r : List Bool), r ∈ allRows m ↔ r.length = m := by
  intro m
  induction m with
  | zero => intro r; simp [allRows, List.length_eq_zero_iff]
  | succ m ih =>
    intro r
    simp only [allRows, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨b, l⟩, hl, rfl⟩
      simp [(ih l).mp hl]
    · intro hr
      cases r with
      | nil => simp at hr
      | cons b l => exact ⟨(b, l), (ih l).mpr (by simpa using hr), rfl⟩

lemma mem_allGrids (m : ℕ) : ∀ (n : ℕ) (W : List (List Bool)),
    W ∈ allGrids m n ↔ W.length = n ∧ ∀ r ∈ W, r.length = m := by
  intro n
  induction n with
  | zero =>
    intro W
    simp only [allGrids, Finset.mem_singleton]
    constructor
    · rintro rfl
      simp
    · rintro ⟨hl, -⟩
      exact List.length_eq_zero_iff.mp hl
  | succ n ih =>
    intro W
    simp only [allGrids, Finset.mem_image, Finset.mem_product]
    constructor
    · rintro ⟨⟨r, V⟩, ⟨hr, hV⟩, rfl⟩
      obtain ⟨hVl, hVr⟩ := (ih V).mp hV
      refine ⟨by simp [hVl], ?_⟩
      intro r' hr'
      rcases List.mem_cons.mp hr' with rfl | h
      · exact (mem_allRows m _).mp hr
      · exact hVr r' h
    · rintro ⟨hl, hr⟩
      cases W with
      | nil => simp at hl
      | cons r V =>
        refine ⟨(r, V), ⟨(mem_allRows m r).mpr (hr r (by simp)), (ih V).mpr ⟨by simpa using hl,
          fun r' hr' => hr r' (List.mem_cons_of_mem _ hr')⟩⟩, rfl⟩

lemma Ev_eq_sum (q : ℝ) (m : ℕ) : ∀ g : List Bool → ℝ,
    Ev q m g = ∑ r ∈ allRows m, rowWt q r * g r := by
  induction m with
  | zero => intro g; simp [Ev, allRows, rowWt]
  | succ m ih =>
    intro g
    change Eb q (fun b => Ev q m (fun l => g (b :: l))) = _
    rw [allRows, Finset.sum_image (fun x _ y _ h => by
      simp only [List.cons.injEq] at h
      exact Prod.ext h.1 h.2), Finset.sum_product, Fintype.sum_bool]
    simp only [ih, rowWt, bw, Eb, ↓reduceIte, Bool.false_eq_true, Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro l _ <;> ring

lemma Ew_eq_sum (q : ℝ) (m n : ℕ) : ∀ F : List (List Bool) → ℝ,
    Ew q m n F = ∑ W ∈ allGrids m n, gridWt q W * F W := by
  induction n with
  | zero => intro F; simp [Ew, allGrids, gridWt]
  | succ n ih =>
    intro F
    change Ev q m (fun ws => Ew q m n (fun W => F (ws :: W))) = _
    rw [allGrids, Finset.sum_image (fun x _ y _ h => by
      simp only [List.cons.injEq] at h
      exact Prod.ext h.1 h.2), Finset.sum_product, Ev_eq_sum]
    simp only [ih, gridWt, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro W _
    ring

/-- The relation on `m` values read off a stack of rows of bits. -/
def relOf (m : ℕ) (W : List (List Bool)) : Finset (ℕ × ℕ) :=
  (pairs m).filter (fun x => (W.getD x.2 []).getD x.1 false = true)

lemma relOf_subset (m : ℕ) (W : List (List Bool)) : relOf m W ⊆ pairs m :=
  Finset.filter_subset _ _

lemma relOf_grid {m : ℕ} {S : Finset (ℕ × ℕ)} (hS : S ⊆ pairs m) : relOf m (grid m S) = S := by
  ext x
  unfold relOf
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hx, hb⟩
    have hxm := mem_pairs.mp hx
    unfold grid at hb
    rw [getD_map_range m x.2 _ [] hxm.2, getD_map_range m x.1 _ false hxm.1] at hb
    simpa using hb
  · intro hx
    have hxm := mem_pairs.mp (hS hx)
    refine ⟨hS hx, ?_⟩
    unfold grid
    rw [getD_map_range m x.2 _ [] hxm.2, getD_map_range m x.1 _ false hxm.1]
    simpa using hx

lemma grid_relOf {m : ℕ} {W : List (List Bool)} (hW : W ∈ allGrids m m) :
    grid m (relOf m W) = W := by
  obtain ⟨hl, hr⟩ := (mem_allGrids m m W).mp hW
  apply List.ext_getElem
  · rw [grid_length, hl]
  · intro j hj1 hj2
    have hjm : j < m := by rwa [grid_length] at hj1
    have hrow : (W[j]'hj2).length = m := hr _ (List.getElem_mem hj2)
    simp only [grid, List.getElem_map, List.getElem_range]
    apply List.ext_getElem
    · simp [hrow]
    · intro i hi1 hi2
      have him : i < m := by simpa using hi1
      simp only [List.getElem_map, List.getElem_range, relOf, Finset.mem_filter, mem_pairs]
      have h1 : W.getD j [] = W[j]'hj2 := by
        rw [List.getD_eq_getElem _ _ hj2]
      have h2 : (W[j]'hj2).getD i false = (W[j]'hj2)[i]'hi2 := by
        rw [List.getD_eq_getElem _ _ hi2]
      rw [h1, h2]
      simp [him, hjm]

lemma rowWt_eq_prod (q : ℝ) : ∀ r : List Bool, rowWt q r = (r.map (bw q)).prod := by
  intro r
  induction r with
  | nil => rfl
  | cons b l ih => simp [rowWt, ih]

lemma gridWt_eq_prod (q : ℝ) : ∀ W : List (List Bool), gridWt q W = (W.map (rowWt q)).prod := by
  intro W
  induction W with
  | nil => rfl
  | cons r V ih => simp [gridWt, ih]

lemma prod_map_range (m : ℕ) (f : ℕ → ℝ) :
    ((List.range m).map f).prod = ∏ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.prod_append, ih, Finset.prod_range_succ]
                 simp

/-- A relation's rows weigh `q` per pair in it and `1 - q` per pair out of it. -/
lemma gridWt_grid (q : ℝ) {m : ℕ} {S : Finset (ℕ × ℕ)} (hS : S ⊆ pairs m) :
    gridWt q (grid m S) = q ^ S.card * (1 - q) ^ (m * m - S.card) := by
  rw [gridWt_eq_prod, grid, List.map_map, Function.comp_def]
  simp only [rowWt_eq_prod, List.map_map, Function.comp_def]
  rw [prod_map_range]
  simp only [prod_map_range]
  rw [← Finset.prod_product_right' (f := fun i j => bw q (decide ((i, j) ∈ S)))]
  have hset : Finset.range m ×ˢ Finset.range m = pairs m := rfl
  rw [hset]
  simp only [bw, decide_eq_true_eq]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h1 : (pairs m).filter (fun x => x ∈ S) = S := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hS h, h⟩⟩
  have h2 : ((pairs m).filter (fun x => x ∉ S)).card = m * m - S.card := by
    have := Finset.card_filter_add_card_filter_not (s := pairs m) (fun x => x ∈ S)
    rw [h1, FlatCycles.card_pairs] at this
    omega
  rw [h1, h2]

/-- The mean over `m` rows of `m` bits of mean `q` is the sum over the relations on `m` values,
each weighted `q^|S| (1 - q)^(m^2 - |S|)`. -/
theorem Ew_eq_subsets (q : ℝ) (m : ℕ) (F : List (List Bool) → ℝ) :
    Ew q m m F = ∑ S ∈ (pairs m).powerset,
      q ^ S.card * (1 - q) ^ (m * m - S.card) * F (grid m S) := by
  rw [Ew_eq_sum]
  symm
  apply Finset.sum_nbij' (grid m) (relOf m)
  · intro S _
    rw [mem_allGrids]
    exact ⟨grid_length m S, grid_rows m S⟩
  · intro W _
    rw [Finset.mem_powerset]
    exact relOf_subset m W
  · intro S hS
    rw [Finset.mem_powerset] at hS
    exact relOf_grid hS
  · intro W hW
    exact grid_relOf hW
  · intro S hS
    rw [Finset.mem_powerset] at hS
    rw [gridWt_grid q hS]

end RandomWidth

end BaseMonoidLattice
