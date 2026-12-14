/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.BandCycles

/-!
# The checker's case (c) pairs

`start_share_split` (`tools/multi_base/multi_base_hexagon_probe.py`) reads six relations `R 0` to
`R 5`, relation `j` from domain `j` to domain `j + 1`, each under a chain function `ch j`. A
tuple's out-run (`outRun`) is the number of tuples of its relation from its first value in its
chain, its in-run (`inRun`) the number into its second value. The holders of a rest start `x5`
(`holders`, `mem_holders`) are the values `v` whose tuple `(x5, v)` of `R 5` has in-run `1` and
out-run at least `2`: thin at `v`, fat at `x5`. A value `v` reaches a meeting value `z` through
the two-step values `y2` of `witness` (`mem_witness`): `(v, y1)` in `R 0` with out-run at least
`2`, `(y1, y2)` in `R 1` and `(y2, z)` in `R 2`. A pair `(z, x5)` is reached (`Reach`) when an
`x4` with `(z, x4)` in `R 3` has a tuple `(x4, x5)` of `R 4` with out-run `1` and `x5` has a
holder; its users (`users`) are the holders of `x5` that reach `z`. The pair is in case (c)
(`CaseC`) when it is reached by more than `2 W` users, `W` the largest width of the six relations
(`maxWidth`), whose sets of two-step values are pairwise disjoint: their sizes sum to the size of
their union. The separated pairs (`sepPairs`) are the pairs `(v, z)` with `v` a user of a pair
`(z, x5)` in case (c) (`mem_sepPairs`); dropping the disjointness, the heavy pairs (`heavyPairs`,
`mem_heavyPairs`). Each user of a case (c) pair is a case (c) triple `(v, z, x5)`, which
the checker's matching (`cmatch`) reads as a join of `(v, z)` to `(y2, x5)`, `y2` the least
two-step value through which `v` reaches `z` (`leastWitness`, `joins`, `mem_joins`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CaseCPairs

open FlatCycles

variable (R : ℕ → Finset (ℕ × ℕ)) (ch : ℕ → ℕ × ℕ → ℕ)

/-- The tuples of relation `j` from `t`'s first value in `t`'s chain. -/
def outRun (j : ℕ) (t : ℕ × ℕ) : ℕ := ((R j).filter (fun u => u.1 = t.1 ∧ ch j u = ch j t)).card

/-- The tuples of relation `j` into `t`'s second value in `t`'s chain. -/
def inRun (j : ℕ) (t : ℕ × ℕ) : ℕ := ((R j).filter (fun u => u.2 = t.2 ∧ ch j u = ch j t)).card

/-- The holders of rest start `x5`: the values `v` with `(x5, v)` in `R 5` thin at `v` and fat at
`x5`. -/
def holders (x5 : ℕ) : Finset ℕ :=
  ((R 5).filter (fun t => t.1 = x5 ∧ inRun R ch 5 t = 1 ∧ 2 ≤ outRun R ch 5 t)).image Prod.snd

/-- The two-step values through which `v` reaches meeting value `z`, its first tuple fat at `v`. -/
def witness (v z : ℕ) : Finset ℕ :=
  ((R 1).filter (fun t => (∃ t0 ∈ R 0, t0.1 = v ∧ t0.2 = t.1 ∧ 2 ≤ outRun R ch 0 t0) ∧
    (t.2, z) ∈ R 2)).image Prod.snd

/-- `(z, x5)` is reached: some `x4` joined to `z` has a tuple to `x5` thin at `x4`, and `x5` has a
holder. -/
def Reach (z x5 : ℕ) : Prop :=
  (∃ t ∈ R 4, t.2 = x5 ∧ outRun R ch 4 t = 1 ∧ (z, t.1) ∈ R 3) ∧ (holders R ch x5).Nonempty

/-- The holders of `x5` that reach `z`. -/
def users (z x5 : ℕ) : Finset ℕ := (holders R ch x5).filter (fun v => (witness R ch v z).Nonempty)

/-- `W`: the largest width among the six relations. -/
noncomputable def maxWidth : ℕ := (range 6).sup (fun j => width (R j))

/-- Case (c): `(z, x5)` is reached by more than `2 W` users through pairwise disjoint sets of
two-step values. -/
def CaseC (z x5 : ℕ) : Prop :=
  Reach R ch z x5 ∧ 2 * maxWidth R < (users R ch z x5).card ∧
    ∑ v ∈ users R ch z x5, (witness R ch v z).card =
      ((users R ch z x5).biUnion (fun v => witness R ch v z)).card

/-- The separated pairs: `(v, z)` with `v` a user of a pair `(z, x5)` in case (c). -/
noncomputable def sepPairs : Finset (ℕ × ℕ) := by
  classical
  exact ((R 5).image Prod.snd ×ˢ (R 3).image Prod.fst).filter
    (fun p => ∃ x5 ∈ (R 4).image Prod.snd, CaseC R ch p.2 x5 ∧ p.1 ∈ users R ch p.2 x5)

/-- The heavy pairs: `(v, z)` with `v` a user of a reached pair `(z, x5)` with more than `2 W`
users. -/
noncomputable def heavyPairs : Finset (ℕ × ℕ) := by
  classical
  exact ((R 5).image Prod.snd ×ˢ (R 3).image Prod.fst).filter
    (fun p => ∃ x5 ∈ (R 4).image Prod.snd, Reach R ch p.2 x5 ∧
      2 * maxWidth R < (users R ch p.2 x5).card ∧ p.1 ∈ users R ch p.2 x5)

/-- The least two-step value through which `v` reaches `z`. -/
def leastWitness (v z : ℕ) : ℕ :=
  if h : (witness R ch v z).Nonempty then (witness R ch v z).min' h else 0

/-- The joins of the case (c) triples: each user `v` of a pair `(z, x5)` in case (c) joins
`(v, z)` to `(y2, x5)`, `y2` the least two-step value through which `v` reaches `z`. -/
noncomputable def joins : Finset ((ℕ × ℕ) × (ℕ × ℕ)) := by
  classical
  exact ((((R 5).image Prod.snd ×ˢ (R 3).image Prod.fst) ×ˢ (R 4).image Prod.snd).filter
    (fun x => CaseC R ch x.1.2 x.2 ∧ x.1.1 ∈ users R ch x.1.2 x.2)).image
      (fun x => ((x.1.1, x.1.2), (leastWitness R ch x.1.1 x.1.2, x.2)))

variable {R ch}

lemma mem_holders {x5 v : ℕ} : v ∈ holders R ch x5 ↔
    (x5, v) ∈ R 5 ∧ inRun R ch 5 (x5, v) = 1 ∧ 2 ≤ outRun R ch 5 (x5, v) := by
  unfold holders
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨x, y⟩, ht, rfl⟩
    obtain ⟨hR, h1, h2, h3⟩ := Finset.mem_filter.mp ht
    dsimp only at h1
    subst h1
    exact ⟨hR, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(x5, v), Finset.mem_filter.mpr ⟨h1, rfl, h2, h3⟩, rfl⟩

lemma mem_witness {v z y2 : ℕ} : y2 ∈ witness R ch v z ↔
    ∃ y1, (v, y1) ∈ R 0 ∧ 2 ≤ outRun R ch 0 (v, y1) ∧ (y1, y2) ∈ R 1 ∧ (y2, z) ∈ R 2 := by
  unfold witness
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨y1, y⟩, ht, rfl⟩
    obtain ⟨hR, ⟨t0, h0, e1, e2, hfat⟩, h2⟩ := Finset.mem_filter.mp ht
    dsimp only at e2 h2
    have ht0 : (v, y1) = t0 := Prod.ext e1.symm e2.symm
    rw [← ht0] at h0 hfat
    exact ⟨y1, h0, hfat, hR, h2⟩
  · rintro ⟨y1, h0, hfat, h1, h2⟩
    exact ⟨(y1, y2), Finset.mem_filter.mpr ⟨h1, ⟨(v, y1), h0, rfl, rfl, hfat⟩, h2⟩, rfl⟩

lemma mem_users {z x5 v : ℕ} :
    v ∈ users R ch z x5 ↔ v ∈ holders R ch x5 ∧ (witness R ch v z).Nonempty :=
  Finset.mem_filter

lemma mem_sepPairs {v z : ℕ} :
    (v, z) ∈ sepPairs R ch ↔ ∃ x5, CaseC R ch z x5 ∧ v ∈ users R ch z x5 := by
  classical
  unfold sepPairs
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨-, x5, -, h⟩
    exact ⟨x5, h⟩
  · rintro ⟨x5, hc, hu⟩
    obtain ⟨t, ht, ht2, -, ht3⟩ := hc.1.1
    obtain ⟨hv5, -, -⟩ := mem_holders.mp (mem_users.mp hu).1
    exact ⟨Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨_, hv5, rfl⟩,
      Finset.mem_image.mpr ⟨_, ht3, rfl⟩⟩, x5, Finset.mem_image.mpr ⟨t, ht, ht2⟩, hc, hu⟩

lemma mem_heavyPairs {v z : ℕ} : (v, z) ∈ heavyPairs R ch ↔
    ∃ x5, Reach R ch z x5 ∧ 2 * maxWidth R < (users R ch z x5).card ∧ v ∈ users R ch z x5 := by
  classical
  unfold heavyPairs
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨-, x5, -, h⟩
    exact ⟨x5, h⟩
  · rintro ⟨x5, hr, hc, hu⟩
    obtain ⟨t, ht, ht2, -, ht3⟩ := hr.1
    obtain ⟨hv5, -, -⟩ := mem_holders.mp (mem_users.mp hu).1
    exact ⟨Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨_, hv5, rfl⟩,
      Finset.mem_image.mpr ⟨_, ht3, rfl⟩⟩, x5, Finset.mem_image.mpr ⟨t, ht, ht2⟩, hr, hc, hu⟩

lemma mem_joins {v z y x5 : ℕ} : ((v, z), (y, x5)) ∈ joins R ch ↔
    CaseC R ch z x5 ∧ v ∈ users R ch z x5 ∧ y = leastWitness R ch v z := by
  classical
  unfold joins
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨v', z'⟩, x5'⟩, hx, he⟩
    rw [Finset.mem_filter] at hx
    simp only [Prod.mk.injEq] at he
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := he
    exact ⟨hx.2.1, hx.2.2, rfl⟩
  · rintro ⟨hc, hu, rfl⟩
    obtain ⟨t, ht, ht2, -, ht3⟩ := hc.1.1
    obtain ⟨hv5, -, -⟩ := mem_holders.mp (mem_users.mp hu).1
    exact ⟨((v, z), x5), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_image.mpr ⟨_, hv5, rfl⟩, Finset.mem_image.mpr ⟨_, ht3, rfl⟩⟩,
      Finset.mem_image.mpr ⟨t, ht, ht2⟩⟩, hc, hu⟩, rfl⟩

end CaseCPairs

end BaseMonoidLattice
