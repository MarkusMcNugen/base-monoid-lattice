/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.SquarePartitions

/-!
# The side a join expands from: fixed sides are quadratic where the chosen side is linear

`docs/MULTI_BASE_LATTICE.md`, the levels of choice made by measurement: the side a join expands
from at each pair. `tools/multi_base/multi_base_pyramid.py` counts the square's joins in
elementary steps (`square_generic`, `square_closing`, `square_adaptive`). With alpha and beta
bound, the cycles through a pair `(a, b)` are found by expanding gamma from `b` and checking each
delta against `a`'s, at `viaGamma b` steps, or by expanding delta from `a` and checking each gamma
against `b`'s, at `viaDelta a` steps. The adaptive join takes the smaller side at each pair
(`adaptiveWork`); a fixed side takes the same one at every pair (`gammaSideWork`,
`deltaSideWork`); and the tool's fixed variable orders bind gamma after beta (`genericWork`) or
delta after alpha (`closingWork`).

On an ordered input where beta idles while alpha and gamma advance, and then alpha idles while
beta and delta advance (`Phases`, each relation one chain: `width_le_one`), the first phase puts
`n` alphas on beta `0`, whose gamma side holds `n` steps, and the second puts `n` betas on alpha
`n`, whose delta side holds `n` steps. Each fixed side and each fixed order then costs at least
`n^2` (`gammaSide_ge`, `deltaSide_ge`, `generic_ge`, `closing_ge`), while every pair has a side of
one step and the adaptive join costs at most `4 n` (`adaptive_le`), against `N = 8 n` tuples
(`card_N`): the fixed choices are at least `N^2 / 64` (`fixed_quadratic`) and above every `C N`
(`fixed_not_linear`), the chosen side at most `N / 2` (`adaptive_linear`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace JoinSide

/-- The successors of `x` in `R`. -/
def out (R : Finset (ℕ × ℕ)) (x : ℕ) : Finset ℕ := (R.filter (fun t => t.1 = x)).image Prod.snd

/-- The predecessors of `y` in `R`. -/
def inn (R : Finset (ℕ × ℕ)) (y : ℕ) : Finset ℕ := (R.filter (fun t => t.2 = y)).image Prod.fst

lemma mem_out {R : Finset (ℕ × ℕ)} {x y : ℕ} : y ∈ out R x ↔ (x, y) ∈ R := by
  unfold out
  rw [Finset.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨htR, rfl⟩ := Finset.mem_filter.mp ht
    exact htR
  · intro h
    exact ⟨(x, y), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩

lemma mem_inn {R : Finset (ℕ × ℕ)} {x y : ℕ} : x ∈ inn R y ↔ (x, y) ∈ R := by
  unfold inn
  rw [Finset.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨htR, rfl⟩ := Finset.mem_filter.mp ht
    exact htR
  · intro h
    exact ⟨(x, y), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩

/-- Beta `b`'s gamma side: a step for each delta of each gamma of `b`. -/
def viaGamma (R2 R3 : Finset (ℕ × ℕ)) (b : ℕ) : ℕ := ∑ g ∈ out R2 b, (out R3 g).card

/-- Alpha `a`'s delta side: a step for each gamma of each delta of `a`. -/
def viaDelta (R0 R3 : Finset (ℕ × ℕ)) (a : ℕ) : ℕ := ∑ d ∈ inn R0 a, (inn R3 d).card

/-- The pairs `(a, b)` of `R1` whose alpha has a delta. -/
def pairs (R1 R0 : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  R1.filter (fun p => (inn R0 p.1).Nonempty)

/-- `square_adaptive`: a step per pair and the smaller side. -/
def adaptiveWork (R1 R2 R3 R0 : Finset (ℕ × ℕ)) : ℕ :=
  ∑ p ∈ pairs R1 R0, (1 + min (viaGamma R2 R3 p.2) (viaDelta R0 R3 p.1))

/-- The gamma side at every pair. -/
def gammaSideWork (R1 R2 R3 R0 : Finset (ℕ × ℕ)) : ℕ :=
  ∑ p ∈ pairs R1 R0, (1 + viaGamma R2 R3 p.2)

/-- The delta side at every pair. -/
def deltaSideWork (R1 R3 R0 : Finset (ℕ × ℕ)) : ℕ :=
  ∑ p ∈ pairs R1 R0, (1 + viaDelta R0 R3 p.1)

/-- `square_generic`: alpha, beta and gamma bound in turn, delta met from both sides. -/
def genericWork (R1 R2 R3 R0 : Finset (ℕ × ℕ)) : ℕ :=
  ∑ p ∈ pairs R1 R0, ∑ g ∈ out R2 p.2,
    (1 + if (out R3 g).Nonempty then min (inn R0 p.1).card (out R3 g).card else 0)

/-- `square_closing`: alpha, delta and beta bound in turn, gamma met from both sides. -/
def closingWork (R1 R2 R3 R0 : Finset (ℕ × ℕ)) : ℕ :=
  ∑ a ∈ (R0.image Prod.snd).filter (fun a => (out R1 a).Nonempty), ∑ d ∈ inn R0 a,
    (1 + if (inn R3 d).Nonempty then
      ∑ b ∈ out R1 a,
        (1 + if (out R2 b).Nonempty then min (out R2 b).card (inn R3 d).card else 0)
    else 0)

/-- A sum of one plus anything over `s` is at least the size of `s`. -/
lemma card_le_sum_one_add {α : Type*} (s : Finset α) (f : α → ℕ) :
    s.card ≤ ∑ x ∈ s, (1 + f x) := by
  calc s.card = ∑ _x ∈ s, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ x ∈ s, (1 + f x) := Finset.sum_le_sum (fun _ _ => Nat.le_add_right 1 _)

/-- `square_closing` at one alpha: each delta of `D` whose gammas are nonempty costs at least
the alpha's betas. -/
lemma closing_ge_of {R1 R2 R3 R0 : Finset (ℕ × ℕ)} {a : ℕ} (ha : a ∈ R0.image Prod.snd)
    (hb : (out R1 a).Nonempty) {D : Finset ℕ} (hD : D ⊆ inn R0 a)
    (hD3 : ∀ d ∈ D, (inn R3 d).Nonempty) :
    D.card * (out R1 a).card ≤ closingWork R1 R2 R3 R0 := by
  unfold closingWork
  refine le_trans ?_ (Finset.single_le_sum (fun x _ => Nat.zero_le _)
    (Finset.mem_filter.mpr ⟨ha, hb⟩))
  calc D.card * (out R1 a).card = ∑ _d ∈ D, (out R1 a).card := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ d ∈ D, (1 + if (inn R3 d).Nonempty then
          ∑ b ∈ out R1 a,
            (1 + if (out R2 b).Nonempty then min (out R2 b).card (inn R3 d).card else 0)
          else 0) := by
        refine Finset.sum_le_sum (fun d hd => ?_)
        rw [ite_eq_left (hD3 d hd)]
        exact le_trans (card_le_sum_one_add _ _) (Nat.le_add_left _ _)
    _ ≤ _ := Finset.sum_le_sum_of_subset hD

/-- A relation that is one chain is covered by one chain. -/
lemma coveredBy_one {R : Finset (ℕ × ℕ)} (h : IsChain' R) : FlatCycles.CoveredBy R 1 :=
  ⟨fun _ => R, fun _ hx => Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, hx⟩, fun _ => h⟩

/-- Two chains, every tuple of the first below every tuple of the second, form one chain. -/
lemma isChain_union {C1 C2 : Finset (ℕ × ℕ)} (h1 : IsChain' C1) (h2 : IsChain' C2)
    (h12 : ∀ x ∈ C1, ∀ y ∈ C2, x.1 ≤ y.1 ∧ x.2 ≤ y.2) : IsChain' (C1 ∪ C2) := by
  intro x hx y hy
  rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
  · exact h1 x hx y hy
  · exact Or.inl (h12 x hx y hy)
  · exact Or.inr (h12 y hy x hx)
  · exact h2 x hx y hy

/-- Two injective images of `range n` that never meet hold `2 n` tuples. -/
lemma card_two {f g : ℕ → ℕ × ℕ} {n : ℕ} (hf : Function.Injective f)
    (hg : Function.Injective g) (hd : ∀ a < n, ∀ b < n, f a ≠ g b) :
    ((range n).image f ∪ (range n).image g).card = 2 * n := by
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ hf,
    Finset.card_image_of_injective _ hg, Finset.card_range]
  · ring
  · rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, hb'⟩ := Finset.mem_image.mp hx'
    exact hd a (Finset.mem_range.mp ha) b (Finset.mem_range.mp hb) hb'.symm

namespace Phases

/-- `R1 ⊆ alpha × beta`: alphas `0 .. n - 1` on beta `0` while beta idles, then betas `1 .. n`
on alpha `n` while alpha idles. -/
def R1 (n : ℕ) : Finset (ℕ × ℕ) :=
  (range n).image (fun a => (a, 0)) ∪ (range n).image (fun j => (n, 1 + j))

/-- `R2 ⊆ beta × gamma`: beta `0` to gammas `0 .. n - 1`, then beta `1 + j` to gamma `n + j`. -/
def R2 (n : ℕ) : Finset (ℕ × ℕ) :=
  (range n).image (fun g => (0, g)) ∪ (range n).image (fun j => (1 + j, n + j))

/-- `R3 ⊆ gamma × delta`: gamma `g` to delta `g`. -/
def R3 (n : ℕ) : Finset (ℕ × ℕ) := (range (2 * n)).image (fun g => (g, g))

/-- `R0 ⊆ delta × alpha`: delta `a` to alpha `a`, then deltas `n .. 2 n - 1` to alpha `n`. -/
def R0 (n : ℕ) : Finset (ℕ × ℕ) :=
  (range n).image (fun a => (a, a)) ∪ (range n).image (fun j => (n + j, n))

/-- The instance's tuples. -/
def N (n : ℕ) : ℕ := (R1 n).card + (R2 n).card + (R3 n).card + (R0 n).card

lemma r1_lo {n a : ℕ} (ha : a < n) : (a, 0) ∈ R1 n :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr ha, rfl⟩)

lemma r1_hi {n j : ℕ} (hj : j < n) : (n, 1 + j) ∈ R1 n :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)

lemma r2_lo {n g : ℕ} (hg : g < n) : (0, g) ∈ R2 n :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨g, Finset.mem_range.mpr hg, rfl⟩)

lemma r3_diag {n g : ℕ} (hg : g < 2 * n) : (g, g) ∈ R3 n :=
  Finset.mem_image.mpr ⟨g, Finset.mem_range.mpr hg, rfl⟩

lemma r0_lo {n a : ℕ} (ha : a < n) : (a, a) ∈ R0 n :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr ha, rfl⟩)

lemma r0_hi {n j : ℕ} (hj : j < n) : (n + j, n) ∈ R0 n :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)

/-- `R3` is the diagonal. -/
lemma r3_eq {n g d : ℕ} (h : (g, d) ∈ R3 n) : g = d := by
  obtain ⟨x, -, hx⟩ := Finset.mem_image.mp h
  have h1 : x = g := congrArg Prod.fst hx
  have h2 : x = d := congrArg Prod.snd hx
  omega

/-- Below `n`, alpha `a` has only delta `a`. -/
lemma r0_lo_only {n a d : ℕ} (ha : a < n) (h : (d, a) ∈ R0 n) : d = a := by
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨x, -, hx⟩ := Finset.mem_image.mp h
    have h1 : x = d := congrArg Prod.fst hx
    have h2 : x = a := congrArg Prod.snd hx
    omega
  · obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h
    have h2 : n = a := congrArg Prod.snd hj
    omega

/-- Beta `1 + j` has only gamma `n + j`. -/
lemma r2_hi_only {n j g : ℕ} (h : (1 + j, g) ∈ R2 n) : g = n + j := by
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨x, -, hx⟩ := Finset.mem_image.mp h
    have h1 : (0 : ℕ) = 1 + j := congrArg Prod.fst hx
    omega
  · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
    have h1 : 1 + i = 1 + j := congrArg Prod.fst hi
    have h2 : n + i = g := congrArg Prod.snd hi
    omega

/-- A pair of `R1` has its alpha below `n`, or its beta a successor. -/
lemma r1_cases {n : ℕ} {p : ℕ × ℕ} (h : p ∈ R1 n) : p.1 < n ∨ ∃ j, p.2 = 1 + j := by
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
    exact Or.inl (Finset.mem_range.mp ha)
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp h
    exact Or.inr ⟨j, rfl⟩

lemma card_inn_R3 (n d : ℕ) : (inn (R3 n) d).card ≤ 1 :=
  SquarePartition.card_le_one_of_sub
    (fun _ hg => Finset.mem_singleton.mpr (r3_eq (mem_inn.mp hg)))

lemma card_out_R3 (n g : ℕ) : (out (R3 n) g).card ≤ 1 :=
  SquarePartition.card_le_one_of_sub
    (fun _ hd => Finset.mem_singleton.mpr (r3_eq (mem_out.mp hd)).symm)

/-- Below `n`, alpha `a`'s delta side is one step. -/
lemma viaDelta_lo {n a : ℕ} (ha : a < n) : viaDelta (R0 n) (R3 n) a ≤ 1 := by
  have hsub : inn (R0 n) a ⊆ {a} :=
    fun d hd => Finset.mem_singleton.mpr (r0_lo_only ha (mem_inn.mp hd))
  unfold viaDelta
  calc ∑ d ∈ inn (R0 n) a, (inn (R3 n) d).card ≤ ∑ _d ∈ inn (R0 n) a, 1 :=
        Finset.sum_le_sum (fun d _ => card_inn_R3 n d)
    _ = (inn (R0 n) a).card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ 1 := SquarePartition.card_le_one_of_sub hsub

/-- Beta `1 + j`'s gamma side is one step. -/
lemma viaGamma_hi {n j : ℕ} : viaGamma (R2 n) (R3 n) (1 + j) ≤ 1 := by
  have hsub : out (R2 n) (1 + j) ⊆ {n + j} :=
    fun g hg => Finset.mem_singleton.mpr (r2_hi_only (mem_out.mp hg))
  unfold viaGamma
  calc ∑ g ∈ out (R2 n) (1 + j), (out (R3 n) g).card ≤ ∑ _g ∈ out (R2 n) (1 + j), 1 :=
        Finset.sum_le_sum (fun g _ => card_out_R3 n g)
    _ = (out (R2 n) (1 + j)).card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ 1 := SquarePartition.card_le_one_of_sub hsub

/-- Beta `0`'s gamma side holds `n` steps. -/
lemma viaGamma_zero {n : ℕ} : n ≤ viaGamma (R2 n) (R3 n) 0 := by
  unfold viaGamma
  calc n = ∑ _g ∈ range n, 1 := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    _ ≤ ∑ g ∈ range n, (out (R3 n) g).card := Finset.sum_le_sum (fun g hg =>
        Finset.one_le_card.mpr ⟨g, mem_out.mpr (r3_diag (by
          have := Finset.mem_range.mp hg
          omega))⟩)
    _ ≤ ∑ g ∈ out (R2 n) 0, (out (R3 n) g).card := Finset.sum_le_sum_of_subset
        (fun g hg => mem_out.mpr (r2_lo (Finset.mem_range.mp hg)))

/-- Alpha `n`'s delta side holds `n` steps. -/
lemma viaDelta_n {n : ℕ} : n ≤ viaDelta (R0 n) (R3 n) n := by
  have hinj : Set.InjOn (fun j : ℕ => n + j) (range n) := fun a _ b _ h => by
    have h' : n + a = n + b := h
    omega
  unfold viaDelta
  calc n = ∑ _j ∈ range n, 1 := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
    _ ≤ ∑ j ∈ range n, (inn (R3 n) (n + j)).card := Finset.sum_le_sum (fun j hj =>
        Finset.one_le_card.mpr ⟨n + j, mem_inn.mpr (r3_diag (by
          have := Finset.mem_range.mp hj
          omega))⟩)
    _ = ∑ d ∈ (range n).image (fun j => n + j), (inn (R3 n) d).card :=
        (Finset.sum_image (f := fun d => (inn (R3 n) d).card) hinj).symm
    _ ≤ ∑ d ∈ inn (R0 n) n, (inn (R3 n) d).card := Finset.sum_le_sum_of_subset (fun d hd => by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
        exact mem_inn.mpr (r0_hi (Finset.mem_range.mp hj)))

lemma pairs_lo {n a : ℕ} (ha : a < n) : (a, 0) ∈ pairs (R1 n) (R0 n) :=
  Finset.mem_filter.mpr ⟨r1_lo ha, ⟨a, mem_inn.mpr (r0_lo ha)⟩⟩

lemma pairs_hi {n j : ℕ} (hj : j < n) : (n, 1 + j) ∈ pairs (R1 n) (R0 n) :=
  Finset.mem_filter.mpr ⟨r1_hi hj, ⟨n + 0, mem_inn.mpr (r0_hi (by omega))⟩⟩

/-- The first phase's pairs. -/
lemma lo_sub (n : ℕ) : (range n).image (fun a => (a, 0)) ⊆ pairs (R1 n) (R0 n) := by
  intro p hp
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
  exact pairs_lo (Finset.mem_range.mp ha)

/-- The second phase's pairs. -/
lemma hi_sub (n : ℕ) : (range n).image (fun j => (n, 1 + j)) ⊆ pairs (R1 n) (R0 n) := by
  intro p hp
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
  exact pairs_hi (Finset.mem_range.mp hj)

lemma lo_inj (n : ℕ) : Set.InjOn (fun a : ℕ => ((a, 0) : ℕ × ℕ)) (range n) :=
  fun _ _ _ _ h => congrArg Prod.fst h

lemma hi_inj (n : ℕ) : Set.InjOn (fun j : ℕ => ((n, 1 + j) : ℕ × ℕ)) (range n) :=
  fun a _ b _ h => by
    have h' : 1 + a = 1 + b := congrArg Prod.snd h
    omega

/-- The gamma side at every pair costs at least `n^2`. -/
theorem gammaSide_ge (n : ℕ) : n * n ≤ gammaSideWork (R1 n) (R2 n) (R3 n) (R0 n) := by
  unfold gammaSideWork
  calc n * n ≤ ∑ _a ∈ range n, (1 + viaGamma (R2 n) (R3 n) 0) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        exact Nat.mul_le_mul_left n (by have := viaGamma_zero (n := n); omega)
    _ = ∑ p ∈ (range n).image (fun a => (a, 0)), (1 + viaGamma (R2 n) (R3 n) p.2) :=
        (Finset.sum_image (f := fun p : ℕ × ℕ => 1 + viaGamma (R2 n) (R3 n) p.2)
          (lo_inj n)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (lo_sub n)

/-- The delta side at every pair costs at least `n^2`. -/
theorem deltaSide_ge (n : ℕ) : n * n ≤ deltaSideWork (R1 n) (R3 n) (R0 n) := by
  unfold deltaSideWork
  calc n * n ≤ ∑ _j ∈ range n, (1 + viaDelta (R0 n) (R3 n) n) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        exact Nat.mul_le_mul_left n (by have := viaDelta_n (n := n); omega)
    _ = ∑ p ∈ (range n).image (fun j => (n, 1 + j)), (1 + viaDelta (R0 n) (R3 n) p.1) :=
        (Finset.sum_image (f := fun p : ℕ × ℕ => 1 + viaDelta (R0 n) (R3 n) p.1)
          (hi_inj n)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (hi_sub n)

/-- Binding gamma after beta costs at least `n^2`: the first phase's `n` alphas each meet the
`n` gammas of beta `0`. -/
theorem generic_ge (n : ℕ) : n * n ≤ genericWork (R1 n) (R2 n) (R3 n) (R0 n) := by
  have hout : n ≤ (out (R2 n) 0).card := by
    calc n = (range n).card := (Finset.card_range n).symm
      _ ≤ _ := Finset.card_le_card (fun g hg => mem_out.mpr (r2_lo (Finset.mem_range.mp hg)))
  unfold genericWork
  calc n * n ≤ ∑ _a ∈ range n, (out (R2 n) 0).card := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        exact Nat.mul_le_mul_left n hout
    _ = ∑ p ∈ (range n).image (fun a => (a, 0)), (out (R2 n) p.2).card :=
        (Finset.sum_image (f := fun p : ℕ × ℕ => (out (R2 n) p.2).card) (lo_inj n)).symm
    _ ≤ ∑ p ∈ pairs (R1 n) (R0 n), (out (R2 n) p.2).card :=
        Finset.sum_le_sum_of_subset (lo_sub n)
    _ ≤ _ := Finset.sum_le_sum (fun p _ => card_le_sum_one_add _ _)

/-- Binding delta after alpha costs at least `n^2`: alpha `n`'s `n` deltas each meet its `n`
betas. -/
theorem closing_ge (n : ℕ) : n * n ≤ closingWork (R1 n) (R2 n) (R3 n) (R0 n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  have hD : (range n).image (fun j => n + j) ⊆ inn (R0 n) n := fun d hd => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
    exact mem_inn.mpr (r0_hi (Finset.mem_range.mp hj))
  have hD3 : ∀ d ∈ (range n).image (fun j => n + j), (inn (R3 n) d).Nonempty := fun d hd => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
    exact ⟨n + j, mem_inn.mpr (r3_diag (by
      have := Finset.mem_range.mp hj
      omega))⟩
  have hc1 : ((range n).image (fun j => n + j)).card = n := by
    rw [Finset.card_image_of_injective _ (fun a b h => by
      have h' : n + a = n + b := h
      omega), Finset.card_range]
  have hc2 : n ≤ (out (R1 n) n).card := by
    calc n = ((range n).image (fun j => 1 + j)).card := by
          rw [Finset.card_image_of_injective _ (fun a b h => by
            have h' : 1 + a = 1 + b := h
            omega), Finset.card_range]
      _ ≤ _ := Finset.card_le_card (fun b hb => by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
          exact mem_out.mpr (r1_hi (Finset.mem_range.mp hj)))
  have h := closing_ge_of (R2 := R2 n) (Finset.mem_image.mpr ⟨(n + 0, n), r0_hi hn, rfl⟩)
    ⟨1 + 0, mem_out.mpr (r1_hi hn)⟩ hD hD3
  rw [hc1] at h
  calc n * n ≤ n * (out (R1 n) n).card := Nat.mul_le_mul_left n hc2
    _ ≤ _ := h

/-- Choosing the smaller side costs at most `4 n`: each pair has a side of one step. -/
theorem adaptive_le (n : ℕ) : adaptiveWork (R1 n) (R2 n) (R3 n) (R0 n) ≤ 4 * n := by
  have hR1 : (R1 n).card ≤ 2 * n := by
    unfold R1
    calc _ ≤ ((range n).image (fun a => ((a, 0) : ℕ × ℕ))).card +
          ((range n).image (fun j => ((n, 1 + j) : ℕ × ℕ))).card := Finset.card_union_le _ _
      _ ≤ (range n).card + (range n).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * n := by rw [Finset.card_range]; ring
  have hp : ∀ p ∈ pairs (R1 n) (R0 n),
      1 + min (viaGamma (R2 n) (R3 n) p.2) (viaDelta (R0 n) (R3 n) p.1) ≤ 2 := by
    intro p hp
    rcases r1_cases (Finset.mem_filter.mp hp).1 with h | ⟨j, hj⟩
    · have := viaDelta_lo (n := n) h
      have := min_le_right (viaGamma (R2 n) (R3 n) p.2) (viaDelta (R0 n) (R3 n) p.1)
      omega
    · have h1 := viaGamma_hi (n := n) (j := j)
      rw [← hj] at h1
      have := min_le_left (viaGamma (R2 n) (R3 n) p.2) (viaDelta (R0 n) (R3 n) p.1)
      omega
  unfold adaptiveWork
  calc _ ≤ ∑ _p ∈ pairs (R1 n) (R0 n), 2 := Finset.sum_le_sum hp
    _ = 2 * (pairs (R1 n) (R0 n)).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ 2 * (R1 n).card :=
        Nat.mul_le_mul_left 2 (Finset.card_le_card (Finset.filter_subset _ _))
    _ ≤ 4 * n := by omega

/-- The instance has `8 n` tuples. -/
theorem card_N (n : ℕ) : N n = 8 * n := by
  have h1 : (R1 n).card = 2 * n := card_two (fun a b h => congrArg Prod.fst h)
    (fun a b h => by
      have h' : 1 + a = 1 + b := congrArg Prod.snd h
      omega)
    (fun a ha b _ h => by
      have h' : a = n := congrArg Prod.fst h
      omega)
  have h2 : (R2 n).card = 2 * n := card_two (fun a b h => congrArg Prod.snd h)
    (fun a b h => by
      have h' : 1 + a = 1 + b := congrArg Prod.fst h
      omega)
    (fun a _ b _ h => by
      have h' : (0 : ℕ) = 1 + b := congrArg Prod.fst h
      omega)
  have h3 : (R3 n).card = 2 * n := by
    unfold R3
    rw [Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h), Finset.card_range]
  have h0 : (R0 n).card = 2 * n := card_two (fun a b h => congrArg Prod.fst h)
    (fun a b h => by
      have h' : n + a = n + b := congrArg Prod.fst h
      omega)
    (fun a ha b _ h => by
      have h' : a = n + b := congrArg Prod.fst h
      omega)
  unfold N
  omega

/-- Each relation of the instance is one chain. -/
theorem width_le_one (n : ℕ) : FlatCycles.width (R1 n) ≤ 1 ∧ FlatCycles.width (R2 n) ≤ 1 ∧
    FlatCycles.width (R3 n) ≤ 1 ∧ FlatCycles.width (R0 n) ≤ 1 := by
  refine ⟨FlatCycles.width_le (coveredBy_one ?_), FlatCycles.width_le (coveredBy_one ?_),
    FlatCycles.width_le (coveredBy_one ?_), FlatCycles.width_le (coveredBy_one ?_)⟩
  · unfold R1
    refine isChain_union (SquarePartition.isChain_of_fst _ _ (fun _ _ _ _ _ => le_rfl))
      (SquarePartition.isChain_of_snd _ _ (fun _ _ _ _ _ => le_rfl)) ?_
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨le_of_lt (Finset.mem_range.mp ha), Nat.zero_le _⟩
  · unfold R2
    refine isChain_union (SquarePartition.isChain_of_snd _ _ (fun _ _ _ _ _ => le_rfl))
      (SquarePartition.isChain_of_fst _ _ (fun p _ q _ h => ?_)) ?_
    · have h' : 1 + p ≤ 1 + q := h
      change n + p ≤ n + q
      omega
    · intro x hx y hy
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
      have := Finset.mem_range.mp hg
      refine ⟨Nat.zero_le _, ?_⟩
      change g ≤ n + j
      omega
  · unfold R3
    exact SquarePartition.isChain_of_fst _ _ (fun _ _ _ _ h => h)
  · unfold R0
    refine isChain_union (SquarePartition.isChain_of_fst _ _ (fun _ _ _ _ h => h))
      (SquarePartition.isChain_of_fst _ _ (fun _ _ _ _ _ => le_rfl)) ?_
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    have := Finset.mem_range.mp ha
    refine ⟨?_, ?_⟩
    · change a ≤ n + j
      omega
    · change a ≤ n
      omega

/-- Both fixed sides and both fixed orders are at least `N^2 / 64`. -/
theorem fixed_quadratic (n : ℕ) :
    N n ^ 2 ≤ 64 * gammaSideWork (R1 n) (R2 n) (R3 n) (R0 n) ∧
      N n ^ 2 ≤ 64 * deltaSideWork (R1 n) (R3 n) (R0 n) ∧
      N n ^ 2 ≤ 64 * genericWork (R1 n) (R2 n) (R3 n) (R0 n) ∧
      N n ^ 2 ≤ 64 * closingWork (R1 n) (R2 n) (R3 n) (R0 n) := by
  have e : N n ^ 2 = 64 * (n * n) := by rw [card_N]; ring
  rw [e]
  exact ⟨Nat.mul_le_mul_left 64 (gammaSide_ge n), Nat.mul_le_mul_left 64 (deltaSide_ge n),
    Nat.mul_le_mul_left 64 (generic_ge n), Nat.mul_le_mul_left 64 (closing_ge n)⟩

/-- Choosing the smaller side at each pair is at most `N / 2`. -/
theorem adaptive_linear (n : ℕ) : 2 * adaptiveWork (R1 n) (R2 n) (R3 n) (R0 n) ≤ N n := by
  have := adaptive_le n
  rw [card_N]
  omega

/-- No constant `C` bounds a fixed side or a fixed order by `C N`. -/
theorem fixed_not_linear (C : ℕ) :
    C * N (8 * C + 1) < gammaSideWork (R1 (8 * C + 1)) (R2 (8 * C + 1)) (R3 (8 * C + 1))
        (R0 (8 * C + 1)) ∧
      C * N (8 * C + 1) < deltaSideWork (R1 (8 * C + 1)) (R3 (8 * C + 1)) (R0 (8 * C + 1)) ∧
      C * N (8 * C + 1) < genericWork (R1 (8 * C + 1)) (R2 (8 * C + 1)) (R3 (8 * C + 1))
        (R0 (8 * C + 1)) ∧
      C * N (8 * C + 1) < closingWork (R1 (8 * C + 1)) (R2 (8 * C + 1)) (R3 (8 * C + 1))
        (R0 (8 * C + 1)) := by
  have e : C * N (8 * C + 1) < (8 * C + 1) * (8 * C + 1) := by
    rw [card_N]
    nlinarith
  exact ⟨lt_of_lt_of_le e (gammaSide_ge _), lt_of_lt_of_le e (deltaSide_ge _),
    lt_of_lt_of_le e (generic_ge _), lt_of_lt_of_le e (closing_ge _)⟩

end Phases

end JoinSide

end BaseMonoidLattice
