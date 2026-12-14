/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.TheoremLM

/-!
# Theorem N, the R nodes

`docs/MULTI_BASE_LATTICE.md`, appendix, Theorem N. For a rest start `x5`
and a meeting value `z`, the node `R(z, x5)` holds the `x4` between them
joined thin at `x4`. A tuple is live at time `t` when it is fat at no
value at a position below `t`, so a tuple `(z, x4)` dies only when `z` is
processed, if it is fat at `z`, or when `x4` is, if it is fat at `x4`; and
`(x4, x5)`, thin at `x4`, does not die while `x5` is unprocessed. So while
`x5` is unprocessed every content of `R(z, x5)` is fixed by whether `z`'s
turn has passed and by which of the tuples fat at `x4` have died, which
the processing order makes a prefix: at most `2 (|fat part| + 1)` versions.
The first contents list 2-paths `z, x4, x5` joined thin at `x4`, at most
`w` per tuple into `x4`, so they number at most `w N` in all.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

variable {V : Type*} [LinearOrder V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

/-- The tuples of the pass live at time `t`: fat at no value at a position
below `t`. -/
noncomputable def liveAt (pos : V → ℕ) (t : ℕ) : Finset (V × V) := by
  classical
  exact G.pass.filter (fun e => ∀ u, pos u < t → ¬ G.FatAt u e)

/-- A tuple is live at `t` unless its first value has been processed and it
is fat there, or its second value has and it is fat there. -/
lemma mem_liveAt {pos : V → ℕ} {t : ℕ} {e : V × V} :
    e ∈ G.liveAt pos t ↔
      e ∈ G.pass ∧ ¬ (pos e.1 < t ∧ G.FatOut e) ∧ ¬ (pos e.2 < t ∧ G.FatIn e) := by
  classical
  unfold liveAt
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨he, h⟩
    refine ⟨he, fun ⟨h1, h2⟩ => h e.1 h1 (Or.inl ⟨rfl, h2⟩),
      fun ⟨h1, h2⟩ => h e.2 h1 (Or.inr ⟨rfl, h2⟩)⟩
  · rintro ⟨he, h1, h2⟩
    refine ⟨he, ?_⟩
    intro u hu hfat
    rcases hfat with ⟨hu1, hf⟩ | ⟨hu2, hf⟩
    · exact h1 ⟨hu1 ▸ hu, hf⟩
    · exact h2 ⟨hu2 ▸ hu, hf⟩

variable [Fintype V]

/-- The content of `R(z, x5)` at time `t`: the `x4` with `(z, x4)` and
`(x4, x5)` live, joined thin at `x4`. -/
noncomputable def Rnode (pos : V → ℕ) (t : ℕ) (z x5 : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun x4 => (z, x4) ∈ G.liveAt pos t ∧ (x4, x5) ∈ G.liveAt pos t ∧
    ¬ G.FatOut (x4, x5))

/-- The first content of `R(z, x5)`: its candidates in the pass. -/
noncomputable def Rbase (z x5 : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun x4 => (z, x4) ∈ G.pass ∧ (x4, x5) ∈ G.pass ∧
    ¬ G.FatOut (x4, x5))

/-- The candidates whose tuple from `z` is fat at `x4`: the ones that die
when `x4` is processed. -/
noncomputable def Rfat (z x5 : V) : Finset V := by
  classical
  exact (G.Rbase z x5).filter (fun x4 => G.FatIn (z, x4))

lemma mem_Rnode_iff {pos : V → ℕ} {t : ℕ} {z x5 x4 : V} :
    x4 ∈ G.Rnode pos t z x5 ↔ (z, x4) ∈ G.liveAt pos t ∧ (x4, x5) ∈ G.liveAt pos t ∧
      ¬ G.FatOut (x4, x5) := by
  classical
  unfold Rnode
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma mem_Rbase_iff {z x5 x4 : V} :
    x4 ∈ G.Rbase z x5 ↔ (z, x4) ∈ G.pass ∧ (x4, x5) ∈ G.pass ∧ ¬ G.FatOut (x4, x5) := by
  classical
  unfold Rbase
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma mem_Rfat_iff {z x5 x4 : V} :
    x4 ∈ G.Rfat z x5 ↔ x4 ∈ G.Rbase z x5 ∧ G.FatIn (z, x4) := by
  classical
  unfold Rfat
  rw [Finset.mem_filter]

/-- While `x5` is unprocessed, `R(z, x5)` holds its candidates except those
whose tuple from `z` was fat at `z` once `z`'s turn has passed, and those
whose tuple from `z` was fat at `x4` once `x4`'s turn has passed. -/
lemma mem_Rnode {pos : V → ℕ} {t : ℕ} {z x5 x4 : V} (ht : t ≤ pos x5) :
    x4 ∈ G.Rnode pos t z x5 ↔ x4 ∈ G.Rbase z x5 ∧ ¬ (pos z < t ∧ G.FatOut (z, x4)) ∧
      ¬ (pos x4 < t ∧ G.FatIn (z, x4)) := by
  rw [G.mem_Rnode_iff, G.mem_liveAt, G.mem_liveAt, G.mem_Rbase_iff]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, ⟨h4, _, _⟩, h7⟩
    exact ⟨⟨h1, h4, h7⟩, h2, h3⟩
  · rintro ⟨⟨h1, h4, h7⟩, h2, h3⟩
    refine ⟨⟨h1, h2, h3⟩, ⟨h4, fun h => h7 h.2, fun h => ?_⟩, h7⟩
    have : pos x5 < t := h.1
    omega

/-- The rank of a fat candidate among the fat candidates, by position. -/
noncomputable def Rrank (pos : V → ℕ) (z x5 x4 : V) : ℕ :=
  ((G.Rfat z x5).filter (fun x => pos x < pos x4)).card

/-- A fat candidate has died by time `t` exactly when its rank is below
the number of fat candidates processed before `t`. -/
lemma lt_iff_Rrank_lt (pos : V → ℕ) (z x5 x4 : V) (hx4 : x4 ∈ G.Rfat z x5) (t : ℕ) :
    pos x4 < t ↔ G.Rrank pos z x5 x4 < ((G.Rfat z x5).filter (fun x => pos x < t)).card := by
  classical
  unfold Rrank
  constructor
  · intro h
    apply Finset.card_lt_card
    refine ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨hm, hp⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hm, lt_trans hp h⟩
    · intro hsub
      have := hsub (Finset.mem_filter.mpr ⟨hx4, h⟩)
      exact lt_irrefl _ (Finset.mem_filter.mp this).2
  · intro h
    by_contra hge
    have hle : t ≤ pos x4 := not_lt.mp hge
    have hsub : (G.Rfat z x5).filter (fun x => pos x < t)
        ⊆ (G.Rfat z x5).filter (fun x => pos x < pos x4) := by
      intro x hx
      obtain ⟨hm, hp⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hm, lt_of_lt_of_le hp hle⟩
    exact absurd (Finset.card_le_card hsub) (not_le.mpr h)

/-- The content of `R(z, x5)` given whether `z`'s turn has passed and how
many fat candidates have died. -/
noncomputable def Rcontent (pos : V → ℕ) (z x5 : V) (b : Bool) (k : ℕ) : Finset V := by
  classical
  exact (G.Rbase z x5).filter (fun x4 => ¬ (b = true ∧ G.FatOut (z, x4)) ∧
    ¬ (x4 ∈ G.Rfat z x5 ∧ G.Rrank pos z x5 x4 < k))

lemma Rnode_eq (pos : V → ℕ) (z x5 : V) {t : ℕ} (ht : t ≤ pos x5) :
    G.Rnode pos t z x5 = G.Rcontent pos z x5 (decide (pos z < t))
      ((G.Rfat z x5).filter (fun x => pos x < t)).card := by
  classical
  ext x4
  rw [G.mem_Rnode ht]
  unfold Rcontent
  rw [Finset.mem_filter, decide_eq_true_iff]
  constructor
  · rintro ⟨hb, h1, h2⟩
    refine ⟨hb, h1, ?_⟩
    rintro ⟨hf, hr⟩
    exact h2 ⟨(G.lt_iff_Rrank_lt pos z x5 x4 hf t).mpr hr, (G.mem_Rfat_iff.mp hf).2⟩
  · rintro ⟨hb, h1, h2⟩
    refine ⟨hb, h1, ?_⟩
    rintro ⟨hp, hfat⟩
    have hf : x4 ∈ G.Rfat z x5 := G.mem_Rfat_iff.mpr ⟨hb, hfat⟩
    exact h2 ⟨hf, (G.lt_iff_Rrank_lt pos z x5 x4 hf t).mp hp⟩

/-- The versions of `R(z, x5)` over any times before `x5`'s turn: at most
`2 (|Rfat| + 1)`. -/
theorem card_Rnode_versions (pos : V → ℕ) (z x5 : V) (T : Finset ℕ)
    (hT : ∀ t ∈ T, t ≤ pos x5) :
    (T.image (fun t => G.Rnode pos t z x5)).card ≤ 2 * ((G.Rfat z x5).card + 1) := by
  classical
  calc (T.image (fun t => G.Rnode pos t z x5)).card
      ≤ (((Finset.univ : Finset Bool) ×ˢ Finset.range ((G.Rfat z x5).card + 1)).image
          (fun bk => G.Rcontent pos z x5 bk.1 bk.2)).card := by
        apply Finset.card_le_card
        intro c hc
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hc
        rw [G.Rnode_eq pos z x5 (hT t ht)]
        refine Finset.mem_image.mpr ⟨(decide (pos z < t),
          ((G.Rfat z x5).filter (fun x => pos x < t)).card), ?_, rfl⟩
        refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr ?_⟩
        exact Nat.lt_succ_of_le (Finset.card_filter_le _ _)
    _ ≤ ((Finset.univ : Finset Bool) ×ˢ Finset.range ((G.Rfat z x5).card + 1)).card :=
        Finset.card_image_le
    _ = 2 * ((G.Rfat z x5).card + 1) := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, Finset.card_range]

/-- The first contents number at most `w N` in all: each lists 2-paths
`z, x4, x5` joined thin at `x4`, at most `w` per tuple into `x4`. -/
theorem sum_card_Rbase_le :
    ∑ z, ∑ x5, (G.Rbase z x5).card ≤ w * G.E.card := by
  classical
  have hcount : ∀ z, ∑ x5, (G.Rbase z x5).card
      = ∑ x4, if (z, x4) ∈ G.pass then
          (Finset.univ.filter (fun x5 => (x4, x5) ∈ G.pass ∧ ¬ G.FatOut (x4, x5))).card
        else 0 := by
    intro z
    have h1 : ∀ x5, (G.Rbase z x5).card = ∑ x4, if (z, x4) ∈ G.pass ∧ (x4, x5) ∈ G.pass ∧
        ¬ G.FatOut (x4, x5) then 1 else 0 := by
      intro x5
      rw [Finset.sum_boole]
      congr 1
    simp only [h1]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x4 _
    by_cases hz : (z, x4) ∈ G.pass
    · simp only [hz, true_and, ↓reduceIte]
      rw [Finset.sum_boole]
      simp
    · simp [hz]
  have hthin : ∀ x4, (Finset.univ.filter
      (fun x5 => (x4, x5) ∈ G.pass ∧ ¬ G.FatOut (x4, x5))).card ≤ w := by
    intro x4
    apply G.card_thin_out_le x4
    intro x5 hx5
    obtain ⟨_, hp, hf⟩ := Finset.mem_filter.mp hx5
    exact ⟨G.pass_subset hp, hf⟩
  calc ∑ z, ∑ x5, (G.Rbase z x5).card
      = ∑ z, ∑ x4, (if (z, x4) ∈ G.pass then
          (Finset.univ.filter (fun x5 => (x4, x5) ∈ G.pass ∧ ¬ G.FatOut (x4, x5))).card
        else 0) := Finset.sum_congr rfl (fun z _ => hcount z)
    _ ≤ ∑ z, ∑ x4, (if (z, x4) ∈ G.pass then w else 0) := by
        apply Finset.sum_le_sum
        intro z _
        apply Finset.sum_le_sum
        intro x4 _
        split_ifs
        · exact hthin x4
        · exact le_refl _
    _ = w * G.pass.card := by
        rw [← Finset.sum_product' (f := fun z x4 => if (z, x4) ∈ G.pass then w else 0)]
        rw [Finset.sum_ite_mem, Finset.univ_product_univ, Finset.univ_inter,
          Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ w * G.E.card := Nat.mul_le_mul_left w (Finset.card_le_card G.pass_subset)

/-- The R nodes are `O(w N)`: kept as a fixed part and a shared suffix list,
`R(z, x5)` costs its first content twice plus one per version, over any
times before `x5`'s turn, at most `6 w N` in all. -/
theorem R_nodes_cost (pos : V → ℕ) (T : V → V → Finset ℕ)
    (hT : ∀ z x5, ∀ t ∈ T z x5, t ≤ pos x5) :
    ∑ z, ∑ x5, (if (G.Rbase z x5).Nonempty then
      2 * (G.Rbase z x5).card + ((T z x5).image (fun t => G.Rnode pos t z x5)).card else 0)
      ≤ 6 * w * G.E.card := by
  have hkey : ∀ z x5, (if (G.Rbase z x5).Nonempty then
      2 * (G.Rbase z x5).card + ((T z x5).image (fun t => G.Rnode pos t z x5)).card else 0)
      ≤ 6 * (G.Rbase z x5).card := by
    intro z x5
    split_ifs with hne
    · have hv := G.card_Rnode_versions pos z x5 (T z x5) (hT z x5)
      have hf : (G.Rfat z x5).card ≤ (G.Rbase z x5).card :=
        Finset.card_le_card (fun x hx => (G.mem_Rfat_iff.mp hx).1)
      have h1 : 1 ≤ (G.Rbase z x5).card := Finset.card_pos.mpr hne
      omega
    · exact Nat.zero_le _
  calc ∑ z, ∑ x5, (if (G.Rbase z x5).Nonempty then
        2 * (G.Rbase z x5).card + ((T z x5).image (fun t => G.Rnode pos t z x5)).card else 0)
      ≤ ∑ z, ∑ x5, 6 * (G.Rbase z x5).card :=
        Finset.sum_le_sum (fun z _ => Finset.sum_le_sum (fun x5 _ => hkey z x5))
    _ = 6 * ∑ z, ∑ x5, (G.Rbase z x5).card := by simp only [Finset.mul_sum]
    _ ≤ 6 * (w * G.E.card) := Nat.mul_le_mul_left 6 G.sum_card_Rbase_le
    _ = 6 * w * G.E.card := by ring

end ChainGraph

end BaseMonoidLattice
