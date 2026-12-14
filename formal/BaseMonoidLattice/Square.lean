/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.FatThin

/-!
# The square of width-w relations: a value of size at most 16 N w

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings, the width-w
construction. Values are taken in non-increasing degree; taking `v` keys
every cycle still through it by the value `u` opposite `v`, storing `v`'s
live neighbours on its two paths of length two to `u`, and then deletes
`v`. So the tuples live when `v` is taken are those with no end taken
before `v`, a cycle lands under the key of its first value and of no
other, and the key `(v, u)` stores `S1(v, u)`, the `x` with `(v, x)` and
`(x, u)` live, and `S2(v, u)`, the `x` with `(u, x)` and `(x, v)` live.
Summed over `u`, the sides count the live two-step paths from and into
`v`; a live neighbour `x` of `v` is taken later, so it has at most
`min(d(x), d(v))` live tuples, and each tuple is charged once, at its first
end. The chain charge (`sum_min_le`) bounds the total by `4 w N`, within
the stated `16 N w`.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

variable {V : Type*} [LinearOrder V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

/-- The tuples live when `v` is taken: no end taken before `v`. -/
def elimLive (pos : V → ℕ) (v : V) : Finset (V × V) :=
  G.E.filter (fun e => pos v ≤ pos e.1 ∧ pos v ≤ pos e.2)

/-- A cycle's tuples are all live when `v` is taken exactly when no value
of the cycle is taken before `v`. -/
lemma cycle_live_iff (pos : V → ℕ) (v : V) (C : Finset (V × V)) (hC : C ⊆ G.E) :
    C ⊆ G.elimLive pos v ↔ ∀ e ∈ C, pos v ≤ pos e.1 ∧ pos v ≤ pos e.2 := by
  constructor
  · intro h e he
    exact (Finset.mem_filter.mp (h he)).2
  · intro h e he
    exact Finset.mem_filter.mpr ⟨hC he, h e he⟩

omit [LinearOrder V] in
/-- A cycle lands under the key of exactly one of its values, its first:
the only value of the cycle with no value of the cycle taken before it. -/
lemma first_value_unique (pos : V → ℕ) (hpos : Function.Injective pos) (S : Finset V)
    (hS : S.Nonempty) : ∃! v, v ∈ S ∧ ∀ x ∈ S, pos v ≤ pos x := by
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image S pos hS
  refine ⟨v, ⟨hv, hmin⟩, ?_⟩
  rintro v' ⟨hv', hmin'⟩
  exact hpos (le_antisymm (hmin' v hv) (hmin v' hv'))

variable [Fintype V]

/-- The forward side of the key `(v, u)`. -/
def S1 (pos : V → ℕ) (v u : V) : Finset V :=
  Finset.univ.filter (fun x => (v, x) ∈ G.elimLive pos v ∧ (x, u) ∈ G.elimLive pos v)

/-- The backward side of the key `(v, u)`. -/
def S2 (pos : V → ℕ) (v u : V) : Finset V :=
  Finset.univ.filter (fun x => (u, x) ∈ G.elimLive pos v ∧ (x, v) ∈ G.elimLive pos v)

/-- The size of the square's value: every key stores its two sides. -/
def squareSize (pos : V → ℕ) : ℕ := ∑ v, ∑ u, ((G.S1 pos v u).card + (G.S2 pos v u).card)

omit [Fintype V] in
lemma card_out_live_le (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u) (v x : V) (hvx : v ≠ x)
    (hx : pos v ≤ pos x) :
    ((G.elimLive pos v).filter (fun e => e.1 = x)).card ≤ min (G.deg v) (G.deg x) ∧
    ((G.elimLive pos v).filter (fun e => e.2 = x)).card ≤ min (G.deg v) (G.deg x) := by
  have hlt : pos v < pos x := lt_of_le_of_ne hx (fun h => hvx (hpos h))
  have hdx : G.deg x ≤ G.deg v := hdeg v x hlt
  have hmin : min (G.deg v) (G.deg x) = G.deg x := min_eq_right hdx
  rw [hmin]
  have hsub : G.elimLive pos v ⊆ G.E := Finset.filter_subset _ _
  constructor
  · calc ((G.elimLive pos v).filter (fun e => e.1 = x)).card ≤ G.outdeg x :=
          Finset.card_le_card (Finset.filter_subset_filter _ hsub)
      _ ≤ G.deg x := Nat.le_add_right _ _
  · calc ((G.elimLive pos v).filter (fun e => e.2 = x)).card ≤ G.indeg x :=
          Finset.card_le_card (Finset.filter_subset_filter _ hsub)
      _ ≤ G.deg x := Nat.le_add_left _ _

/-- The forward side, summed over `u`, is at most the sum over `v`'s live
out-tuples `(v, x)` of `min(d(v), d(x))`. -/
lemma sum_S1_le (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u) (hloop : ∀ e ∈ G.E, e.1 ≠ e.2) (v : V) :
    ∑ u, (G.S1 pos v u).card
      ≤ ∑ e ∈ G.E, (if e.1 = v ∧ pos e.1 ≤ pos e.2 then min (G.deg e.1) (G.deg e.2) else 0) := by
  classical
  calc ∑ u, (G.S1 pos v u).card
      = ∑ u, ∑ x, (if (v, x) ∈ G.elimLive pos v ∧ (x, u) ∈ G.elimLive pos v then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro u _
        unfold S1
        rw [Finset.card_filter]
    _ = ∑ x, ∑ u, (if (v, x) ∈ G.elimLive pos v ∧ (x, u) ∈ G.elimLive pos v then 1 else 0) :=
        Finset.sum_comm
    _ ≤ ∑ x, (if (v, x) ∈ G.elimLive pos v then min (G.deg v) (G.deg x) else 0) := by
        apply Finset.sum_le_sum
        intro x _
        by_cases hvx : (v, x) ∈ G.elimLive pos v
        · simp only [hvx, true_and, ↓reduceIte]
          obtain ⟨hvxE, _, hxle⟩ := Finset.mem_filter.mp hvx
          have hne : v ≠ x := hloop _ hvxE
          have hb := (G.card_out_live_le pos hpos hdeg v x hne hxle).1
          calc ∑ u, (if (x, u) ∈ G.elimLive pos v then 1 else 0)
              = ((G.elimLive pos v).filter (fun e => e.1 = x)).card := by
                rw [← Finset.card_filter]
                apply Finset.card_bij (fun u _ => (x, u))
                · intro u hu
                  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2, rfl⟩
                · intro u _ u' _ h
                  exact (Prod.mk.inj h).2
                · intro e he
                  obtain ⟨heL, he1⟩ := Finset.mem_filter.mp he
                  refine ⟨e.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
                  · have : (x, e.2) = e := Prod.ext he1.symm rfl
                    rw [this]
                    exact heL
                  · exact Prod.ext he1.symm rfl
            _ ≤ min (G.deg v) (G.deg x) := hb
        · simp only [hvx, false_and, ↓reduceIte, Finset.sum_const_zero, le_refl]
    _ = ∑ e ∈ G.E, (if e.1 = v ∧ pos e.1 ≤ pos e.2 then
          min (G.deg e.1) (G.deg e.2) else 0) := by
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        apply Finset.sum_bij (fun x _ => (v, x))
        · intro x hx
          obtain ⟨_, hvx⟩ := Finset.mem_filter.mp hx
          obtain ⟨hE, _, hle⟩ := Finset.mem_filter.mp hvx
          exact Finset.mem_filter.mpr ⟨hE, rfl, hle⟩
        · intro x _ x' _ h
          exact (Prod.mk.inj h).2
        · intro e he
          obtain ⟨hE, h1, hle⟩ := Finset.mem_filter.mp he
          refine ⟨e.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · have : (v, e.2) = e := Prod.ext h1.symm rfl
            rw [this]
            exact Finset.mem_filter.mpr ⟨hE, by rw [← h1], by rw [← h1]; exact hle⟩
          · exact Prod.ext h1.symm rfl
        · intro x _
          rfl

/-- The backward side, summed over `u`, is at most the sum over `v`'s live
in-tuples `(x, v)` of `min(d(x), d(v))`. -/
lemma sum_S2_le (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u) (hloop : ∀ e ∈ G.E, e.1 ≠ e.2) (v : V) :
    ∑ u, (G.S2 pos v u).card
      ≤ ∑ e ∈ G.E, (if e.2 = v ∧ pos e.2 ≤ pos e.1 then min (G.deg e.1) (G.deg e.2) else 0) := by
  classical
  calc ∑ u, (G.S2 pos v u).card
      = ∑ u, ∑ x, (if (u, x) ∈ G.elimLive pos v ∧ (x, v) ∈ G.elimLive pos v then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro u _
        unfold S2
        rw [Finset.card_filter]
    _ = ∑ x, ∑ u, (if (u, x) ∈ G.elimLive pos v ∧ (x, v) ∈ G.elimLive pos v then 1 else 0) :=
        Finset.sum_comm
    _ ≤ ∑ x, (if (x, v) ∈ G.elimLive pos v then min (G.deg x) (G.deg v) else 0) := by
        apply Finset.sum_le_sum
        intro x _
        by_cases hxv : (x, v) ∈ G.elimLive pos v
        · simp only [hxv, and_true, ↓reduceIte]
          obtain ⟨hxvE, hxle, _⟩ := Finset.mem_filter.mp hxv
          have hne : v ≠ x := fun h => hloop _ hxvE h.symm
          have hb := (G.card_out_live_le pos hpos hdeg v x hne hxle).2
          calc ∑ u, (if (u, x) ∈ G.elimLive pos v then 1 else 0)
              = ((G.elimLive pos v).filter (fun e => e.2 = x)).card := by
                rw [← Finset.card_filter]
                apply Finset.card_bij (fun u _ => (u, x))
                · intro u hu
                  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2, rfl⟩
                · intro u _ u' _ h
                  exact (Prod.mk.inj h).1
                · intro e he
                  obtain ⟨heL, he2⟩ := Finset.mem_filter.mp he
                  refine ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
                  · have : (e.1, x) = e := Prod.ext rfl he2.symm
                    rw [this]
                    exact heL
                  · exact Prod.ext rfl he2.symm
            _ ≤ min (G.deg v) (G.deg x) := hb
            _ = min (G.deg x) (G.deg v) := min_comm _ _
        · simp only [hxv, and_false, ↓reduceIte, Finset.sum_const_zero, le_refl]
    _ = ∑ e ∈ G.E, (if e.2 = v ∧ pos e.2 ≤ pos e.1 then
          min (G.deg e.1) (G.deg e.2) else 0) := by
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        apply Finset.sum_bij (fun x _ => (x, v))
        · intro x hx
          obtain ⟨_, hxv⟩ := Finset.mem_filter.mp hx
          obtain ⟨hE, hle, _⟩ := Finset.mem_filter.mp hxv
          exact Finset.mem_filter.mpr ⟨hE, rfl, hle⟩
        · intro x _ x' _ h
          exact (Prod.mk.inj h).1
        · intro e he
          obtain ⟨hE, h2, hle⟩ := Finset.mem_filter.mp he
          refine ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · have : (e.1, v) = e := Prod.ext rfl h2.symm
            rw [this]
            exact Finset.mem_filter.mpr ⟨hE, by rw [← h2]; exact hle, by rw [← h2]⟩
          · exact Prod.ext rfl h2.symm
        · intro x _
          rfl

/-- The square's value has size at most `4 w N`, within the stated
`16 N w`. -/
theorem squareSize_le [Finite ι] (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u) (hloop : ∀ e ∈ G.E, e.1 ≠ e.2) :
    G.squareSize pos ≤ 4 * w * G.E.card := by
  classical
  have hA : ∀ e : V × V, ∑ v, (if e.1 = v ∧ pos e.1 ≤ pos e.2 then
      min (G.deg e.1) (G.deg e.2) else 0)
      = if pos e.1 ≤ pos e.2 then min (G.deg e.1) (G.deg e.2) else 0 := by
    intro e
    simp only [ite_and, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hB : ∀ e : V × V, ∑ v, (if e.2 = v ∧ pos e.2 ≤ pos e.1 then
      min (G.deg e.1) (G.deg e.2) else 0)
      = if pos e.2 ≤ pos e.1 then min (G.deg e.1) (G.deg e.2) else 0 := by
    intro e
    simp only [ite_and, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hsA : ∑ v, ∑ e ∈ G.E, (if e.1 = v ∧ pos e.1 ≤ pos e.2 then
      min (G.deg e.1) (G.deg e.2) else 0)
      = ∑ e ∈ G.E, (if pos e.1 ≤ pos e.2 then min (G.deg e.1) (G.deg e.2) else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun e _ => hA e)
  have hsB : ∑ v, ∑ e ∈ G.E, (if e.2 = v ∧ pos e.2 ≤ pos e.1 then
      min (G.deg e.1) (G.deg e.2) else 0)
      = ∑ e ∈ G.E, (if pos e.2 ≤ pos e.1 then min (G.deg e.1) (G.deg e.2) else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun e _ => hB e)
  have hone : ∀ e ∈ G.E, (if pos e.1 ≤ pos e.2 then min (G.deg e.1) (G.deg e.2) else 0)
      + (if pos e.2 ≤ pos e.1 then min (G.deg e.1) (G.deg e.2) else 0)
      ≤ min (G.deg e.1) (G.deg e.2) := by
    intro e he
    have hne := hloop e he
    by_cases h1 : pos e.1 ≤ pos e.2
    · by_cases h2 : pos e.2 ≤ pos e.1
      · exact absurd (hpos (le_antisymm h1 h2)) hne
      · simp only [h1, h2, ↓reduceIte, Nat.add_zero, le_refl]
    · simp only [h1, ↓reduceIte, Nat.zero_add]
      split_ifs
      · exact le_refl _
      · exact Nat.zero_le _
  calc G.squareSize pos
      ≤ ∑ v, (∑ e ∈ G.E, (if e.1 = v ∧ pos e.1 ≤ pos e.2 then
            min (G.deg e.1) (G.deg e.2) else 0)
          + ∑ e ∈ G.E, (if e.2 = v ∧ pos e.2 ≤ pos e.1 then
            min (G.deg e.1) (G.deg e.2) else 0)) := by
        unfold squareSize
        apply Finset.sum_le_sum
        intro v _
        rw [Finset.sum_add_distrib]
        exact Nat.add_le_add (G.sum_S1_le pos hpos hdeg hloop v)
          (G.sum_S2_le pos hpos hdeg hloop v)
    _ = ∑ e ∈ G.E, (if pos e.1 ≤ pos e.2 then min (G.deg e.1) (G.deg e.2) else 0)
          + ∑ e ∈ G.E, (if pos e.2 ≤ pos e.1 then min (G.deg e.1) (G.deg e.2) else 0) := by
        rw [Finset.sum_add_distrib, hsA, hsB]
    _ = ∑ e ∈ G.E, ((if pos e.1 ≤ pos e.2 then min (G.deg e.1) (G.deg e.2) else 0)
          + (if pos e.2 ≤ pos e.1 then min (G.deg e.1) (G.deg e.2) else 0)) :=
        (Finset.sum_add_distrib).symm
    _ ≤ ∑ e ∈ G.E, min (G.deg e.1) (G.deg e.2) := Finset.sum_le_sum hone
    _ ≤ 2 * w * ∑ v, G.deg v := G.sum_min_le G.deg
    _ = 4 * w * G.E.card := by
        rw [G.sum_deg]
        ring

/-- The stated bound: at most `16 N w`. -/
theorem squareSize_le_16 [Finite ι] (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u) (hloop : ∀ e ∈ G.E, e.1 ≠ e.2) :
    G.squareSize pos ≤ 16 * G.E.card * w := by
  have := G.squareSize_le pos hpos hdeg hloop
  have h : 4 * w * G.E.card ≤ 16 * G.E.card * w := by
    have : 4 * w * G.E.card = 4 * (G.E.card * w) := by ring
    have h2 : 16 * G.E.card * w = 16 * (G.E.card * w) := by ring
    omega
  omega

end ChainGraph

end BaseMonoidLattice
