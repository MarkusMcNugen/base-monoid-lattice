/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.O4Reach
public import BaseMonoidLattice.OppositeRest
public import BaseMonoidLattice.TheoremNU
public import BaseMonoidLattice.TheoremQ

/-!
# Theorem V, the per-pair keyed value

`docs/MULTI_BASE_LATTICE.md`, appendix, Theorem V. The per-pair keyed value
(`startkey_value` of `tools/multi_base/multi_base_hexagon_startkey.py` with a `PairKeying`
whose `death` is set) keys each rest pair `(z, x5)`, a meeting value `z` joined to a rest start
`x5` through an `x4` joined thin at `x4`, start-wise, through `R(z, x5)` in `U(z)`, or
opposite-wise, through `B(y2, x5)` under each two-step value `y2` before `z`. It keys a pair
opposite-wise (`Opp`) when the pair's two-step values `Y`, times one plus its joining values
whose tuple from `z` is fat at them (`pairS`), are fewer than its holders `H`, all counted in
the instance.

Its B nodes are lists ordered by when their entries die. A tuple is live at `t` unless an end
fat on it was processed before `t`, so an entry's presence is a window of time fixed by the
order: before `x5`'s turn, `R_F(z, x5)` (the values of `R(z, x5)` that do not die on their own)
changes only at `z`'s turn (`rF_eq_pre`, `rF_eq_post`); the F entries of unprocessed `z` are
present up to a fixed bound and the S cells `(z, x4)` likewise (`mem_fPre_iff`,
`mem_sCells_iff`), each version a suffix in the order of those bounds; and the F entries of
processed `z` are born at `z`'s turn and leave together at `y2`'s or never (`mem_fPost_iff`),
two stacks. Together they hold exactly `B(y2, x5)`'s live paths (`bPaths_eq`).

A value `z` has at most two out-tuples per chain fat at their second value, the first and the
last of its out-run (`card_fat_from_le`, Lemma B read backward), so at most `2 w^2` pairs
`(x4, x5)` with `(z, x4)` fat at `x4` and `(x4, x5)` thin at `x4` (`card_fat_thin_from_le`), and
the S cells number at most `2 w^2 N` (`sum_sCellCount_le`). The F cells are at most twice the
two-step values of the pairs keyed opposite-wise (`sum_fCells_le`), the start pairs' R entries at
most their holders (`sum_start_le`); keyed per pair, a pair costs at most twice the smaller of
`H` and `Y` plus `Y` times `pairS` (`pair_cost_le`), the smaller of the two sums to at most
`2 w^2 N` through the thin reach, one domain of `z` at a time (`sum_pairMin_le`, O4's
`casec_reach_le`), and `Y` times `pairS` to at most `2 w^2 N` (`sum_pairY_pairS_le`). So the
rest class is at most `8 w^2 N` (`theoremV_rest`, and its mirror `theoremV_rest_reverse`), and
with Theorem N's bounded parts, Theorem Q's count of the B nodes' uses (`sum_uses_le`) and the
`R_F` nodes, the whole value is at most `59 w^2 N + 18 w N` (`theoremV`, `theoremV_reverse`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

variable {V : Type*} [LinearOrder V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

/-- Fat heads: at most `2 w` values are reached from `z` by a tuple fat at the value reached. -/
lemma card_fat_from_le (z : V) (S : Finset V)
    (hS : ∀ x4 ∈ S, (z, x4) ∈ G.E ∧ G.FatIn (z, x4)) : S.card ≤ 2 * w :=
  G.reverse.card_fat_into_le z S (fun x4 hx4 =>
    ⟨G.mem_reverse_E.mpr (hS x4 hx4).1, G.reverse_fatOut.mpr (hS x4 hx4).2⟩)

/-- The pairs `(x4, x5)` with `(z, x4)` fat at `x4` and `(x4, x5)` thin at `x4` number at most
`2 w^2`. -/
lemma card_fat_thin_from_le (z : V) (P : Finset (V × V))
    (hP : ∀ p ∈ P, (z, p.1) ∈ G.E ∧ G.FatIn (z, p.1) ∧ p ∈ G.E ∧ ¬ G.FatOut p) :
    P.card ≤ 2 * w * w := by
  classical
  have hfib : ∀ x4 ∈ P.image Prod.fst, (P.filter (fun p => p.1 = x4)).card ≤ w := by
    intro x4 _
    calc (P.filter (fun p => p.1 = x4)).card
        = ((P.filter (fun p => p.1 = x4)).image Prod.snd).card := by
          rw [Finset.card_image_of_injOn]
          intro a ha b hb hab
          have h1 := (Finset.mem_filter.mp ha).2
          have h2 := (Finset.mem_filter.mp hb).2
          exact Prod.ext (h1.trans h2.symm) hab
      _ ≤ w := by
          apply G.card_thin_out_le x4
          intro x5 hx5
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx5
          obtain ⟨hpP, hp1⟩ := Finset.mem_filter.mp hp
          obtain ⟨_, _, hpE, hthin⟩ := hP p hpP
          have hp' : p = (x4, p.2) := Prod.ext hp1 rfl
          rw [hp'] at hpE hthin
          exact ⟨hpE, hthin⟩
  have himg : (P.image Prod.fst).card ≤ 2 * w := by
    apply G.card_fat_from_le z
    intro x4 hx4
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx4
    exact ⟨(hP p hp).1, (hP p hp).2.1⟩
  calc P.card = ∑ x4 ∈ P.image Prod.fst, (P.filter (fun p => p.1 = x4)).card :=
        Finset.card_eq_sum_card_image Prod.fst P
    _ ≤ ∑ _x4 ∈ P.image Prod.fst, w := Finset.sum_le_sum hfib
    _ = (P.image Prod.fst).card * w := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 * w * w := Nat.mul_le_mul_right w himg

lemma fwd1_mono {A B : Finset (V × V)} {F F' : Finset V} (hA : A ⊆ B) (hF : F ⊆ F') :
    fwd1 A F ⊆ fwd1 B F' := by
  intro y hy
  obtain ⟨x, hx, hxy⟩ := mem_fwd1.mp hy
  exact mem_fwd1.mpr ⟨x, hF hx, hA hxy⟩

lemma fwdTwo_mono {A B : Finset (V × V)} (h : A ⊆ B) (v : V) :
    G.fwdTwo A v ⊆ G.fwdTwo B v := by
  classical
  unfold fwdTwo
  refine fwd1_mono h ?_
  intro y1 hy1
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy1
  obtain ⟨heA, h1⟩ := Finset.mem_filter.mp he
  exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨h heA, h1⟩, rfl⟩

lemma fwdMeet_mono {A B : Finset (V × V)} (h : A ⊆ B) (v : V) :
    G.fwdMeet A v ⊆ G.fwdMeet B v := by
  classical
  unfold fwdMeet
  refine fwd1_mono h (fwd1_mono h ?_)
  intro y1 hy1
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy1
  obtain ⟨heA, h1⟩ := Finset.mem_filter.mp he
  exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨h heA, h1⟩, rfl⟩

lemma restStarts_mono {A B : Finset (V × V)} (h : A ⊆ B) (v : V) :
    G.restStarts A v ⊆ G.restStarts B v := by
  intro x5 hx5
  obtain ⟨h1, h2, h3⟩ := G.mem_restStarts.mp hx5
  exact G.mem_restStarts.mpr ⟨h h1, h2, h3⟩

lemma liveAt_subset_E (pos : V → ℕ) (t : ℕ) : G.liveAt pos t ⊆ G.E :=
  fun _ he => G.pass_subset (G.mem_liveAt.mp he).1

/-- `R_F(z, x5)` at time `t`: the values of `R(z, x5)` over the tuples live at `t` whose tuple
from `z` is thin at them or whose turn comes after `x5`'s. -/
noncomputable def rF (pos : V → ℕ) (t : ℕ) (z x5 : V) : Finset V := by
  classical
  exact (G.rIn (G.liveAt pos t) z x5).filter (fun x4 => ¬ (G.FatIn (z, x4) ∧ pos x4 < pos x5))

lemma mem_rF {pos : V → ℕ} {t : ℕ} {z x5 x4 : V} :
    x4 ∈ G.rF pos t z x5 ↔
      x4 ∈ G.rIn (G.liveAt pos t) z x5 ∧ ¬ (G.FatIn (z, x4) ∧ pos x4 < pos x5) := by
  classical
  unfold rF
  rw [Finset.mem_filter]

section Keyed

variable [Fintype V]

/-- The holders of `x5` reaching `z` in the instance: `x5` is their rest start and `z` a meeting
value of their walk from their fat forward starts. Start-keying pays at most one R entry per
holder reaching `z`, so at most these. -/
noncomputable def pairH (z x5 : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => x5 ∈ G.restStarts G.E v ∧ z ∈ G.fwdMeet G.E v)

lemma mem_pairH {z x5 v : V} :
    v ∈ G.pairH z x5 ↔ x5 ∈ G.restStarts G.E v ∧ z ∈ G.fwdMeet G.E v := by
  classical
  unfold pairH
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- The two-step values into `z` that holders of `x5` reach in the instance. -/
noncomputable def pairY (z x5 : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun y2 => (y2, z) ∈ G.E ∧
    ∃ v, x5 ∈ G.restStarts G.E v ∧ y2 ∈ G.fwdTwo G.E v)

lemma mem_pairY {z x5 y2 : V} :
    y2 ∈ G.pairY z x5 ↔
      (y2, z) ∈ G.E ∧ ∃ v, x5 ∈ G.restStarts G.E v ∧ y2 ∈ G.fwdTwo G.E v := by
  classical
  unfold pairY
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- The values joining `z` to `x5`, joined thin at themselves, whose tuple from `z` is fat at
them: each a version of `R(z, x5)` when it is processed. -/
noncomputable def pairS (z x5 : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun x4 => (z, x4) ∈ G.E ∧ G.FatIn (z, x4) ∧ (x4, x5) ∈ G.E ∧
    ¬ G.FatOut (x4, x5))

lemma mem_pairS {z x5 x4 : V} :
    x4 ∈ G.pairS z x5 ↔
      (z, x4) ∈ G.E ∧ G.FatIn (z, x4) ∧ (x4, x5) ∈ G.E ∧ ¬ G.FatOut (x4, x5) := by
  classical
  unfold pairS
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- The per-pair keying: opposite-wise where the two-step values times one plus `pairS` are
fewer than the holders, start-wise otherwise. -/
abbrev Opp (z x5 : V) : Prop :=
  (G.pairY z x5).card * (1 + (G.pairS z x5).card) < (G.pairH z x5).card

/-- The F entries of `B(y2, x5)` at time `t` whose meeting value is not processed: `z` after
`y2`, the pair keyed opposite, `R_F(z, x5)` not empty. -/
noncomputable def fPre (pos : V → ℕ) (t : ℕ) (y2 x5 : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun z => (y2, z) ∈ G.liveAt pos t ∧ G.Opp z x5 ∧ t ≤ pos z ∧
    (G.rF pos t z x5).Nonempty)

lemma mem_fPre {pos : V → ℕ} {t : ℕ} {y2 x5 z : V} :
    z ∈ G.fPre pos t y2 x5 ↔ (y2, z) ∈ G.liveAt pos t ∧ G.Opp z x5 ∧ t ≤ pos z ∧
      (G.rF pos t z x5).Nonempty := by
  classical
  unfold fPre
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- The F entries of `B(y2, x5)` at time `t` whose meeting value is processed. -/
noncomputable def fPost (pos : V → ℕ) (t : ℕ) (y2 x5 : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun z => (y2, z) ∈ G.liveAt pos t ∧ G.Opp z x5 ∧ pos z < t ∧
    (G.rF pos t z x5).Nonempty)

lemma mem_fPost {pos : V → ℕ} {t : ℕ} {y2 x5 z : V} :
    z ∈ G.fPost pos t y2 x5 ↔ (y2, z) ∈ G.liveAt pos t ∧ G.Opp z x5 ∧ pos z < t ∧
      (G.rF pos t z x5).Nonempty := by
  classical
  unfold fPost
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- The S cells of `B(y2, x5)` at time `t`: `(z, x4)` with `z` after `y2`, the pair keyed
opposite, `x4` in `R(z, x5)` outside `R_F`. -/
noncomputable def sCells (pos : V → ℕ) (t : ℕ) (y2 x5 : V) : Finset (V × V) := by
  classical
  exact (Finset.univ ×ˢ Finset.univ).filter (fun p => (y2, p.1) ∈ G.liveAt pos t ∧
    G.Opp p.1 x5 ∧ p.2 ∈ G.rIn (G.liveAt pos t) p.1 x5 ∧ G.FatIn p ∧ pos p.2 < pos x5)

lemma mem_sCells {pos : V → ℕ} {t : ℕ} {y2 x5 : V} {p : V × V} :
    p ∈ G.sCells pos t y2 x5 ↔ (y2, p.1) ∈ G.liveAt pos t ∧ G.Opp p.1 x5 ∧
      p.2 ∈ G.rIn (G.liveAt pos t) p.1 x5 ∧ G.FatIn p ∧ pos p.2 < pos x5 := by
  classical
  unfold sCells
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
    h⟩⟩

/-- The live paths `(z, x4)` that `B(y2, x5)` stands for at time `t`. -/
noncomputable def bPaths (pos : V → ℕ) (t : ℕ) (y2 x5 : V) : Finset (V × V) := by
  classical
  exact (Finset.univ ×ˢ Finset.univ).filter (fun p => (y2, p.1) ∈ G.liveAt pos t ∧
    G.Opp p.1 x5 ∧ p.2 ∈ G.rIn (G.liveAt pos t) p.1 x5)

lemma mem_bPaths {pos : V → ℕ} {t : ℕ} {y2 x5 : V} {p : V × V} :
    p ∈ G.bPaths pos t y2 x5 ↔ (y2, p.1) ∈ G.liveAt pos t ∧ G.Opp p.1 x5 ∧
      p.2 ∈ G.rIn (G.liveAt pos t) p.1 x5 := by
  classical
  unfold bPaths
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
    h⟩⟩

/-- The lists hold exactly `B(y2, x5)`'s live paths: the F entries, each with its `R_F`, and the
S cells. -/
theorem bPaths_eq (pos : V → ℕ) (t : ℕ) (y2 x5 : V) :
    G.bPaths pos t y2 x5 = (G.fPre pos t y2 x5 ∪ G.fPost pos t y2 x5).biUnion
      (fun z => (G.rF pos t z x5).image (fun x4 => (z, x4))) ∪ G.sCells pos t y2 x5 := by
  classical
  ext ⟨z, x4⟩
  rw [G.mem_bPaths, Finset.mem_union, Finset.mem_biUnion, G.mem_sCells]
  constructor
  · rintro ⟨hl, ho, hr⟩
    by_cases hs : G.FatIn (z, x4) ∧ pos x4 < pos x5
    · exact Or.inr ⟨hl, ho, hr, hs⟩
    · left
      have hx : x4 ∈ G.rF pos t z x5 := G.mem_rF.mpr ⟨hr, hs⟩
      refine ⟨z, ?_, Finset.mem_image.mpr ⟨x4, hx, rfl⟩⟩
      rcases le_or_gt t (pos z) with h | h
      · exact Finset.mem_union.mpr (Or.inl (G.mem_fPre.mpr ⟨hl, ho, h, ⟨x4, hx⟩⟩))
      · exact Finset.mem_union.mpr (Or.inr (G.mem_fPost.mpr ⟨hl, ho, h, ⟨x4, hx⟩⟩))
  · rintro (⟨z', hz', hp⟩ | ⟨hl, ho, hr, -⟩)
    · obtain ⟨x4', hx4', he⟩ := Finset.mem_image.mp hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      have hr := (G.mem_rF.mp hx4').1
      rcases Finset.mem_union.mp hz' with h | h
      · obtain ⟨hl, ho, -, -⟩ := G.mem_fPre.mp h
        exact ⟨hl, ho, hr⟩
      · obtain ⟨hl, ho, -, -⟩ := G.mem_fPost.mp h
        exact ⟨hl, ho, hr⟩
    · exact ⟨hl, ho, hr⟩

/-- `R_F(z, x5)` before `z`'s turn: its candidates in the pass. -/
noncomputable def rFpre (pos : V → ℕ) (z x5 : V) : Finset V := by
  classical
  exact (G.Rbase z x5).filter (fun x4 => ¬ (G.FatIn (z, x4) ∧ pos x4 < pos x5))

lemma mem_rFpre {pos : V → ℕ} {z x5 x4 : V} :
    x4 ∈ G.rFpre pos z x5 ↔ (z, x4) ∈ G.pass ∧ (x4, x5) ∈ G.pass ∧ ¬ G.FatOut (x4, x5) ∧
      ¬ (G.FatIn (z, x4) ∧ pos x4 < pos x5) := by
  classical
  unfold rFpre
  rw [Finset.mem_filter, G.mem_Rbase_iff, and_assoc, and_assoc]

/-- `R_F(z, x5)` after `z`'s turn: the candidates whose tuple from `z` is thin at `z` too. -/
noncomputable def rFpost (pos : V → ℕ) (z x5 : V) : Finset V := by
  classical
  exact (G.rFpre pos z x5).filter (fun x4 => ¬ G.FatOut (z, x4))

lemma mem_rFpost {pos : V → ℕ} {z x5 x4 : V} :
    x4 ∈ G.rFpost pos z x5 ↔ x4 ∈ G.rFpre pos z x5 ∧ ¬ G.FatOut (z, x4) := by
  classical
  unfold rFpost
  rw [Finset.mem_filter]

/-- Before `x5`'s turn and `z`'s, `R_F(z, x5)` is its first content. -/
lemma rF_eq_pre {pos : V → ℕ} {t : ℕ} {z x5 : V} (ht : t ≤ pos x5) (hz : t ≤ pos z) :
    G.rF pos t z x5 = G.rFpre pos z x5 := by
  ext x4
  rw [G.mem_rF, G.mem_rIn, G.mem_liveAt, G.mem_liveAt, G.mem_rFpre]
  constructor
  · rintro ⟨⟨⟨h1, -, -⟩, ⟨h4, -, -⟩, h7⟩, h8⟩
    exact ⟨h1, h4, h7, h8⟩
  · rintro ⟨h1, h4, h7, h8⟩
    refine ⟨⟨⟨h1, fun h => absurd hz (not_le.mpr h.1), fun h => h8 ⟨h.2, ?_⟩⟩,
      ⟨h4, fun h => h7 h.2, fun h => absurd ht (not_le.mpr h.1)⟩, h7⟩, h8⟩
    exact lt_of_lt_of_le h.1 ht

/-- After `z`'s turn and before `x5`'s, `R_F(z, x5)` is its content after `z`'s turn. -/
lemma rF_eq_post {pos : V → ℕ} {t : ℕ} {z x5 : V} (ht : t ≤ pos x5) (hz : pos z < t) :
    G.rF pos t z x5 = G.rFpost pos z x5 := by
  ext x4
  rw [G.mem_rF, G.mem_rIn, G.mem_liveAt, G.mem_liveAt, G.mem_rFpost, G.mem_rFpre]
  constructor
  · rintro ⟨⟨⟨h1, h2, -⟩, ⟨h4, -, -⟩, h7⟩, h8⟩
    exact ⟨⟨h1, h4, h7, h8⟩, fun h => h2 ⟨hz, h⟩⟩
  · rintro ⟨⟨h1, h4, h7, h8⟩, h9⟩
    refine ⟨⟨⟨h1, fun h => h9 h.2, fun h => h8 ⟨h.2, ?_⟩⟩,
      ⟨h4, fun h => h7 h.2, fun h => absurd ht (not_le.mpr h.1)⟩, h7⟩, h8⟩
    exact lt_of_lt_of_le h.1 ht

/-- F-pre, a list ordered by death: before `x5`'s turn an entry is present at `t` exactly when
it is an entry over the pass and `t` is at most `z`'s turn and, if `(y2, z)` is fat at `y2`,
`y2`'s turn. Each bound is a fixed position, so the entries present at `t` are those whose least
bound is at least `t`: a suffix of the entries in that order. -/
theorem mem_fPre_iff {pos : V → ℕ} {t : ℕ} {y2 x5 z : V} (ht : t ≤ pos x5) :
    z ∈ G.fPre pos t y2 x5 ↔ ((y2, z) ∈ G.pass ∧ G.Opp z x5 ∧ (G.rFpre pos z x5).Nonempty) ∧
      t ≤ pos z ∧ (G.FatOut (y2, z) → t ≤ pos y2) := by
  rw [G.mem_fPre, G.mem_liveAt]
  constructor
  · rintro ⟨⟨hp, h1, -⟩, ho, hz, hne⟩
    rw [G.rF_eq_pre ht hz] at hne
    exact ⟨⟨hp, ho, hne⟩, hz, fun hf => not_lt.mp (fun h => h1 ⟨h, hf⟩)⟩
  · rintro ⟨⟨hp, ho, hne⟩, hz, hf⟩
    refine ⟨⟨hp, fun h => absurd (hf h.2) (not_le.mpr h.1),
      fun h => absurd hz (not_le.mpr h.1)⟩, ho, hz, ?_⟩
    rwa [G.rF_eq_pre ht hz]

/-- F-post, two stacks: before `x5`'s turn an entry is present at `t` exactly when it is an
entry over the pass, `(y2, z)` thin at `z`, born at `z`'s turn before `t`, and, if `(y2, z)` is
fat at `y2`, `t` is at most `y2`'s turn. The entries thin at `y2` never leave and those fat at
`y2` all leave together, so each stack holds its entries in birth order and every version is
its top. -/
theorem mem_fPost_iff {pos : V → ℕ} {t : ℕ} {y2 x5 z : V} (ht : t ≤ pos x5) :
    z ∈ G.fPost pos t y2 x5 ↔ ((y2, z) ∈ G.pass ∧ ¬ G.FatIn (y2, z) ∧ G.Opp z x5 ∧
      (G.rFpost pos z x5).Nonempty) ∧ pos z < t ∧ (G.FatOut (y2, z) → t ≤ pos y2) := by
  rw [G.mem_fPost, G.mem_liveAt]
  constructor
  · rintro ⟨⟨hp, h1, h2⟩, ho, hz, hne⟩
    rw [G.rF_eq_post ht hz] at hne
    exact ⟨⟨hp, fun h => h2 ⟨hz, h⟩, ho, hne⟩, hz, fun hf => not_lt.mp (fun h => h1 ⟨h, hf⟩)⟩
  · rintro ⟨⟨hp, hin, ho, hne⟩, hz, hf⟩
    refine ⟨⟨hp, fun h => absurd (hf h.2) (not_le.mpr h.1), fun h => hin h.2⟩, ho, hz, ?_⟩
    rwa [G.rF_eq_post ht hz]

/-- S, a list ordered by death: before `x5`'s turn a cell `(z, x4)` is present at `t` exactly
when it is a cell over the pass and `t` is at most `x4`'s turn, `z`'s if either tuple through
`z` is fat at `z`, and `y2`'s if `(y2, z)` is fat at `y2`: again a suffix in the order of the
least bound. -/
theorem mem_sCells_iff {pos : V → ℕ} {t : ℕ} {y2 x5 : V} {p : V × V} (ht : t ≤ pos x5) :
    p ∈ G.sCells pos t y2 x5 ↔ ((y2, p.1) ∈ G.pass ∧ G.Opp p.1 x5 ∧ p ∈ G.pass ∧
      (p.2, x5) ∈ G.pass ∧ ¬ G.FatOut (p.2, x5) ∧ G.FatIn p ∧ pos p.2 < pos x5) ∧
      t ≤ pos p.2 ∧ (G.FatOut (y2, p.1) → t ≤ pos y2) ∧
      (G.FatIn (y2, p.1) ∨ G.FatOut p → t ≤ pos p.1) := by
  obtain ⟨z, x4⟩ := p
  rw [G.mem_sCells, G.mem_rIn, G.mem_liveAt, G.mem_liveAt, G.mem_liveAt]
  constructor
  · rintro ⟨⟨hp, h1, h2⟩, ho, ⟨⟨hq, h3, h4⟩, ⟨hr, -, -⟩, h7⟩, hfat, hlt⟩
    refine ⟨⟨hp, ho, hq, hr, h7, hfat, hlt⟩, not_lt.mp (fun h => h4 ⟨h, hfat⟩),
      fun hf => not_lt.mp (fun h => h1 ⟨h, hf⟩), ?_⟩
    rintro (hf | hf)
    · exact not_lt.mp (fun h => h2 ⟨h, hf⟩)
    · exact not_lt.mp (fun h => h3 ⟨h, hf⟩)
  · rintro ⟨⟨hp, ho, hq, hr, h7, hfat, hlt⟩, hx4, hy, hzb⟩
    refine ⟨⟨hp, fun h => absurd (hy h.2) (not_le.mpr h.1),
      fun h => absurd (hzb (Or.inl h.2)) (not_le.mpr h.1)⟩, ho,
      ⟨⟨hq, fun h => absurd (hzb (Or.inr h.2)) (not_le.mpr h.1),
        fun h => absurd hx4 (not_le.mpr h.1)⟩,
       ⟨hr, fun h => h7 h.2, fun h => absurd ht (not_le.mpr h.1)⟩, h7⟩, hfat, hlt⟩

/-- The turns that use `B(y2, x5)`: values with `x5` a rest start and `y2` a forward two-step
value of their walk, both over the tuples live at their turn. -/
noncomputable def uses (pos : V → ℕ) (y2 x5 : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => x5 ∈ G.restStarts (G.liveAt pos (pos v)) v ∧
    y2 ∈ G.fwdTwo (G.liveAt pos (pos v)) v)

lemma mem_uses {pos : V → ℕ} {y2 x5 v : V} :
    v ∈ G.uses pos y2 x5 ↔ x5 ∈ G.restStarts (G.liveAt pos (pos v)) v ∧
      y2 ∈ G.fwdTwo (G.liveAt pos (pos v)) v := by
  classical
  unfold uses
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- A turn using `B(y2, x5)` comes no later than `x5`'s, since `x5` holds a live tuple fat at
`x5`, so the characterizations above apply at every use. -/
lemma pos_le_of_mem_uses {pos : V → ℕ} {y2 x5 v : V} (hv : v ∈ G.uses pos y2 x5) :
    pos v ≤ pos x5 := by
  obtain ⟨hx5, -⟩ := G.mem_uses.mp hv
  obtain ⟨hl, -, hf⟩ := G.mem_restStarts.mp hx5
  obtain ⟨-, h1, -⟩ := G.mem_liveAt.mp hl
  exact not_lt.mp (fun h => h1 ⟨h, hf⟩)

/-- The cells of `B(y2, x5)`'s F lists: every entry they hold at a turn using `B(y2, x5)`. Each
version is a suffix of the F-pre list or the top of an F-post stack (`mem_fPre_iff`,
`mem_fPost_iff`), so the lists hold every version with one cell per entry. -/
noncomputable def fCells (pos : V → ℕ) (y2 x5 : V) : ℕ :=
  ((G.uses pos y2 x5).biUnion (fun v => G.fPre pos (pos v) y2 x5)).card +
    ((G.uses pos y2 x5).biUnion (fun v => G.fPost pos (pos v) y2 x5)).card

/-- The cells of `B(y2, x5)`'s S list (`mem_sCells_iff`). -/
noncomputable def sCellCount (pos : V → ℕ) (y2 x5 : V) : ℕ :=
  ((G.uses pos y2 x5).biUnion (fun v => G.sCells pos (pos v) y2 x5)).card

/-- The S incidences through `y2`: `(z, x4)` with `(y2, z)` a tuple, `(z, x4)` fat at `x4`, and
`(x4, x5)` thin at `x4`. -/
noncomputable def sInc (y2 x5 : V) : Finset (V × V) := by
  classical
  exact (Finset.univ ×ˢ Finset.univ).filter (fun p => (y2, p.1) ∈ G.E ∧ p ∈ G.E ∧ G.FatIn p ∧
    (p.2, x5) ∈ G.E ∧ ¬ G.FatOut (p.2, x5))

lemma mem_sInc {y2 x5 : V} {p : V × V} :
    p ∈ G.sInc y2 x5 ↔ (y2, p.1) ∈ G.E ∧ p ∈ G.E ∧ G.FatIn p ∧ (p.2, x5) ∈ G.E ∧
      ¬ G.FatOut (p.2, x5) := by
  classical
  unfold sInc
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
    h⟩⟩

/-- The F lists hold, at turns using `B(y2, x5)`, meeting values `z` with `y2 ∈ Y(z, x5)`, the
pair keyed opposite and reached thin: at most two cells for each. -/
lemma fCells_le (pos : V → ℕ) (y2 x5 : V) :
    G.fCells pos y2 x5 ≤ 2 * (Finset.univ.filter (fun z => y2 ∈ G.pairY z x5 ∧ G.Opp z x5 ∧
      (G.Rbase z x5).Nonempty)).card := by
  classical
  set T := Finset.univ.filter (fun z => y2 ∈ G.pairY z x5 ∧ G.Opp z x5 ∧
    (G.Rbase z x5).Nonempty) with hT
  have key : ∀ v ∈ G.uses pos y2 x5, ∀ z, (y2, z) ∈ G.liveAt pos (pos v) → G.Opp z x5 →
      (G.rF pos (pos v) z x5).Nonempty → z ∈ T := by
    intro v hv z hl ho hne
    obtain ⟨hx5, hy2⟩ := G.mem_uses.mp hv
    obtain ⟨x4, hx4⟩ := hne
    obtain ⟨hr, -⟩ := G.mem_rF.mp hx4
    obtain ⟨h1, h2, h3⟩ := G.mem_rIn.mp hr
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.mem_pairY.mpr ⟨G.liveAt_subset_E pos _ hl,
      v, G.restStarts_mono (G.liveAt_subset_E pos _) v hx5,
      G.fwdTwo_mono (G.liveAt_subset_E pos _) v hy2⟩, ho, ⟨x4, ?_⟩⟩
    exact G.mem_Rbase_iff.mpr ⟨(G.mem_liveAt.mp h1).1, (G.mem_liveAt.mp h2).1, h3⟩
  have h1 : (G.uses pos y2 x5).biUnion (fun v => G.fPre pos (pos v) y2 x5) ⊆ T := by
    intro z hz
    obtain ⟨v, hv, hz⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨hl, ho, -, hne⟩ := G.mem_fPre.mp hz
    exact key v hv z hl ho hne
  have h2 : (G.uses pos y2 x5).biUnion (fun v => G.fPost pos (pos v) y2 x5) ⊆ T := by
    intro z hz
    obtain ⟨v, hv, hz⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨hl, ho, -, hne⟩ := G.mem_fPost.mp hz
    exact key v hv z hl ho hne
  have c1 := Finset.card_le_card h1
  have c2 := Finset.card_le_card h2
  unfold fCells
  omega

/-- The S list holds, at turns using `B(y2, x5)`, S incidences through `y2`. -/
lemma sCellCount_le (pos : V → ℕ) (y2 x5 : V) :
    G.sCellCount pos y2 x5 ≤ (G.sInc y2 x5).card := by
  classical
  unfold sCellCount
  apply Finset.card_le_card
  intro p hp
  obtain ⟨v, -, hp⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨hl, -, hr, hfat, -⟩ := G.mem_sCells.mp hp
  obtain ⟨h1, h2, h3⟩ := G.mem_rIn.mp hr
  exact G.mem_sInc.mpr ⟨G.liveAt_subset_E pos _ hl, G.liveAt_subset_E pos _ h1, hfat,
    G.liveAt_subset_E pos _ h2, h3⟩

/-- Over all rest starts, a meeting value's fat-headed joining values number at most `2 w^2`
(`card_fat_thin_from_le`). -/
lemma sum_pairS_le (z : V) : ∑ x5, (G.pairS z x5).card ≤ 2 * w * w := by
  classical
  have hdisj : ∀ a ∈ (Finset.univ : Finset V), ∀ b ∈ (Finset.univ : Finset V), a ≠ b →
      Disjoint ((G.pairS z a).image (fun x4 => (x4, a)))
        ((G.pairS z b).image (fun x4 => (x4, b))) := by
    intro a _ b _ hab
    rw [Finset.disjoint_left]
    intro q hqa hqb
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hqa
    obtain ⟨y, -, hy⟩ := Finset.mem_image.mp hqb
    exact hab (congrArg Prod.snd hy).symm
  have hsum : (Finset.univ.biUnion (fun x5 => (G.pairS z x5).image (fun x4 => (x4, x5)))).card
      = ∑ x5, (G.pairS z x5).card := by
    rw [Finset.card_biUnion hdisj]
    apply Finset.sum_congr rfl
    intro x5 _
    exact Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)
  rw [← hsum]
  apply G.card_fat_thin_from_le z
  intro q hq
  obtain ⟨x5, -, hq⟩ := Finset.mem_biUnion.mp hq
  obtain ⟨x4, hx4, rfl⟩ := Finset.mem_image.mp hq
  exact G.mem_pairS.mp hx4

/-- The S incidences through `y2`, over all rest starts: at most `2 w^2` per meeting value after
`y2`. -/
lemma sum_sInc_le (y2 : V) : ∑ x5, (G.sInc y2 x5).card ≤ 2 * w * w * G.outdeg y2 := by
  classical
  set O := (G.E.filter (fun e => e.1 = y2)).image Prod.snd with hO
  have hsub : ∀ x5, (G.sInc y2 x5).card ≤ ∑ z ∈ O, (G.pairS z x5).card := by
    intro x5
    calc (G.sInc y2 x5).card
        ≤ (O.biUnion (fun z => (G.pairS z x5).image (fun x4 => (z, x4)))).card := by
          apply Finset.card_le_card
          intro p hp
          obtain ⟨h1, h2, h3, h4, h5⟩ := G.mem_sInc.mp hp
          refine Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_image.mpr ⟨(y2, p.1),
            Finset.mem_filter.mpr ⟨h1, rfl⟩, rfl⟩, Finset.mem_image.mpr ⟨p.2, ?_, rfl⟩⟩
          exact G.mem_pairS.mpr ⟨h2, h3, h4, h5⟩
      _ ≤ ∑ z ∈ O, ((G.pairS z x5).image (fun x4 => (z, x4))).card := Finset.card_biUnion_le
      _ ≤ ∑ z ∈ O, (G.pairS z x5).card := Finset.sum_le_sum (fun z _ => Finset.card_image_le)
  calc ∑ x5, (G.sInc y2 x5).card ≤ ∑ x5, ∑ z ∈ O, (G.pairS z x5).card :=
        Finset.sum_le_sum (fun x5 _ => hsub x5)
    _ = ∑ z ∈ O, ∑ x5, (G.pairS z x5).card := Finset.sum_comm
    _ ≤ ∑ _z ∈ O, 2 * w * w := Finset.sum_le_sum (fun z _ => G.sum_pairS_le z)
    _ = O.card * (2 * w * w) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ G.outdeg y2 * (2 * w * w) := Nat.mul_le_mul_right _ Finset.card_image_le
    _ = 2 * w * w * G.outdeg y2 := Nat.mul_comm _ _

/-- The S lists' cells over every `B(y2, x5)`: at most `2 w^2 N`. -/
theorem sum_sCellCount_le (pos : V → ℕ) :
    ∑ y2, ∑ x5, G.sCellCount pos y2 x5 ≤ 2 * w * w * G.E.card := by
  calc ∑ y2, ∑ x5, G.sCellCount pos y2 x5 ≤ ∑ y2, ∑ x5, (G.sInc y2 x5).card :=
        Finset.sum_le_sum (fun y2 _ => Finset.sum_le_sum (fun x5 _ => G.sCellCount_le pos y2 x5))
    _ ≤ ∑ y2, 2 * w * w * G.outdeg y2 := Finset.sum_le_sum (fun y2 _ => G.sum_sInc_le y2)
    _ = 2 * w * w * G.E.card := by rw [← Finset.mul_sum, G.sum_outdeg]

end Keyed

/-- Counting membership by its set's index or by its member gives the same total. -/
lemma sum_card_filter_mem_and {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] (S : β → γ → Finset α) (Q : β → γ → Prop) [∀ b c, Decidable (Q b c)] :
    ∑ a, ∑ c, (Finset.univ.filter (fun b => a ∈ S b c ∧ Q b c)).card
      = ∑ b, ∑ c, (if Q b c then (S b c).card else 0) := by
  have h1 : ∀ a c, (Finset.univ.filter (fun b => a ∈ S b c ∧ Q b c)).card
      = ∑ b, (if a ∈ S b c ∧ Q b c then 1 else 0) := fun a c => Finset.card_filter _ _
  have h2 : ∀ b c, ∑ a, (if a ∈ S b c ∧ Q b c then 1 else 0)
      = (if Q b c then (S b c).card else 0) := by
    intro b c
    by_cases hq : Q b c
    · simp only [hq, and_true, ↓reduceIte]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
    · simp only [hq, and_false, ↓reduceIte, Finset.sum_const_zero]
  calc ∑ a, ∑ c, (Finset.univ.filter (fun b => a ∈ S b c ∧ Q b c)).card
      = ∑ a, ∑ c, ∑ b, (if a ∈ S b c ∧ Q b c then 1 else 0) := by simp only [h1]
    _ = ∑ c, ∑ a, ∑ b, (if a ∈ S b c ∧ Q b c then 1 else 0) := Finset.sum_comm
    _ = ∑ c, ∑ b, ∑ a, (if a ∈ S b c ∧ Q b c then 1 else 0) :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ b, ∑ c, ∑ a, (if a ∈ S b c ∧ Q b c then 1 else 0) := Finset.sum_comm
    _ = ∑ b, ∑ c, (if Q b c then (S b c).card else 0) := by simp only [h2]

section Sums

variable [Fintype V]

/-- The F lists' cells over every `B(y2, x5)`: at most twice the two-step values of the pairs
keyed opposite. -/
theorem sum_fCells_le (pos : V → ℕ) :
    ∑ y2, ∑ x5, G.fCells pos y2 x5 ≤
      2 * ∑ z, ∑ x5, (if G.Opp z x5 ∧ (G.Rbase z x5).Nonempty then (G.pairY z x5).card else 0) := by
  classical
  calc ∑ y2, ∑ x5, G.fCells pos y2 x5
      ≤ ∑ y2, ∑ x5, 2 * (Finset.univ.filter (fun z => y2 ∈ G.pairY z x5 ∧ G.Opp z x5 ∧
          (G.Rbase z x5).Nonempty)).card :=
        Finset.sum_le_sum (fun y2 _ => Finset.sum_le_sum (fun x5 _ => G.fCells_le pos y2 x5))
    _ = 2 * ∑ y2, ∑ x5, (Finset.univ.filter (fun z => y2 ∈ G.pairY z x5 ∧
          (G.Opp z x5 ∧ (G.Rbase z x5).Nonempty))).card := by
        simp only [Finset.mul_sum]
    _ = 2 * ∑ z, ∑ x5, (if G.Opp z x5 ∧ (G.Rbase z x5).Nonempty then (G.pairY z x5).card
          else 0) := by
        rw [sum_card_filter_mem_and (fun z x5 => G.pairY z x5)
          (fun z x5 => G.Opp z x5 ∧ (G.Rbase z x5).Nonempty)]

/-- The start pairs' R entries in U contents, one per holder, meeting value and rest start:
at most the holders of the pairs keyed start-wise. -/
theorem sum_start_le (pos : V → ℕ) :
    ∑ v, ∑ z ∈ G.fwdMeet (G.liveAt pos (pos v)) v,
      ((G.rset (G.liveAt pos (pos v)) v z).filter (fun x5 => ¬ G.Opp z x5)).card
      ≤ ∑ z, ∑ x5, (if ¬ G.Opp z x5 ∧ (G.Rbase z x5).Nonempty then (G.pairH z x5).card
        else 0) := by
  classical
  have hpt : ∀ v, ∑ z ∈ G.fwdMeet (G.liveAt pos (pos v)) v,
      ((G.rset (G.liveAt pos (pos v)) v z).filter (fun x5 => ¬ G.Opp z x5)).card
      ≤ ∑ z, (Finset.univ.filter (fun x5 => v ∈ G.pairH z x5 ∧
        (¬ G.Opp z x5 ∧ (G.Rbase z x5).Nonempty))).card := by
    intro v
    calc ∑ z ∈ G.fwdMeet (G.liveAt pos (pos v)) v,
          ((G.rset (G.liveAt pos (pos v)) v z).filter (fun x5 => ¬ G.Opp z x5)).card
        ≤ ∑ z ∈ G.fwdMeet (G.liveAt pos (pos v)) v, (Finset.univ.filter (fun x5 =>
            v ∈ G.pairH z x5 ∧ (¬ G.Opp z x5 ∧ (G.Rbase z x5).Nonempty))).card := by
          apply Finset.sum_le_sum
          intro z hz
          apply Finset.card_le_card
          intro x5 hx5
          obtain ⟨hr, ho⟩ := Finset.mem_filter.mp hx5
          obtain ⟨hrs, x4, hx4⟩ := G.mem_rset.mp hr
          obtain ⟨h1, h2, h3⟩ := G.mem_rIn.mp hx4
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.mem_pairH.mpr
            ⟨G.restStarts_mono (G.liveAt_subset_E pos _) v hrs,
             G.fwdMeet_mono (G.liveAt_subset_E pos _) v hz⟩, ho, x4, ?_⟩
          exact G.mem_Rbase_iff.mpr ⟨(G.mem_liveAt.mp h1).1, (G.mem_liveAt.mp h2).1, h3⟩
      _ ≤ ∑ z, (Finset.univ.filter (fun x5 => v ∈ G.pairH z x5 ∧
            (¬ G.Opp z x5 ∧ (G.Rbase z x5).Nonempty))).card :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  calc ∑ v, ∑ z ∈ G.fwdMeet (G.liveAt pos (pos v)) v,
        ((G.rset (G.liveAt pos (pos v)) v z).filter (fun x5 => ¬ G.Opp z x5)).card
      ≤ ∑ v, ∑ z, (Finset.univ.filter (fun x5 => v ∈ G.pairH z x5 ∧
          (¬ G.Opp z x5 ∧ (G.Rbase z x5).Nonempty))).card := Finset.sum_le_sum (fun v _ => hpt v)
    _ = ∑ x5, ∑ z, (if ¬ G.Opp z x5 ∧ (G.Rbase z x5).Nonempty then (G.pairH z x5).card
          else 0) :=
        sum_card_filter_mem_and (fun x5 z => G.pairH z x5)
          (fun x5 z => ¬ G.Opp z x5 ∧ (G.Rbase z x5).Nonempty)
    _ = ∑ z, ∑ x5, (if ¬ G.Opp z x5 ∧ (G.Rbase z x5).Nonempty then (G.pairH z x5).card
          else 0) := Finset.sum_comm

/-- The pairs' two-step values times their fat-headed joining values: at most `2 w^2 N`. -/
lemma sum_pairY_pairS_le :
    ∑ z, ∑ x5, (G.pairY z x5).card * (G.pairS z x5).card ≤ 2 * w * w * G.E.card := by
  classical
  have hY : ∀ z x5, (G.pairY z x5).card ≤ G.indeg z := by
    intro z x5
    calc (G.pairY z x5).card ≤ ((G.E.filter (fun e => e.2 = z)).image Prod.fst).card := by
          apply Finset.card_le_card
          intro y2 hy2
          exact Finset.mem_image.mpr ⟨(y2, z), Finset.mem_filter.mpr ⟨(G.mem_pairY.mp hy2).1, rfl⟩,
            rfl⟩
      _ ≤ G.indeg z := Finset.card_image_le
  calc ∑ z, ∑ x5, (G.pairY z x5).card * (G.pairS z x5).card
      ≤ ∑ z, ∑ x5, G.indeg z * (G.pairS z x5).card :=
        Finset.sum_le_sum (fun z _ => Finset.sum_le_sum (fun x5 _ =>
          Nat.mul_le_mul_right _ (hY z x5)))
    _ = ∑ z, G.indeg z * ∑ x5, (G.pairS z x5).card := by simp only [Finset.mul_sum]
    _ ≤ ∑ z, G.indeg z * (2 * w * w) :=
        Finset.sum_le_sum (fun z _ => Nat.mul_le_mul_left _ (G.sum_pairS_le z))
    _ = 2 * w * w * G.E.card := by rw [← Finset.sum_mul, G.sum_indeg, Nat.mul_comm]

/-- One pair's cost under the keying: start-wise its holders, at most its two-step values times
one plus `pairS`; opposite-wise twice its two-step values, fewer than its holders. -/
lemma pair_cost_le (z x5 : V) :
    (if ¬ G.Opp z x5 then (G.pairH z x5).card else 0)
      + 2 * (if G.Opp z x5 then (G.pairY z x5).card else 0)
      ≤ 2 * min (G.pairH z x5).card (G.pairY z x5).card
        + (G.pairY z x5).card * (G.pairS z x5).card := by
  have e : (G.pairY z x5).card * (1 + (G.pairS z x5).card)
      = (G.pairY z x5).card + (G.pairY z x5).card * (G.pairS z x5).card := by ring
  by_cases ho : G.Opp z x5
  · have hlt : (G.pairY z x5).card + (G.pairY z x5).card * (G.pairS z x5).card
        < (G.pairH z x5).card := e ▸ ho
    simp only [ho, not_true_eq_false, ↓reduceIte]
    rw [min_eq_right (le_of_lt (lt_of_le_of_lt (Nat.le_add_right _ _) hlt))]
    omega
  · have hle : (G.pairH z x5).card
        ≤ (G.pairY z x5).card + (G.pairY z x5).card * (G.pairS z x5).card :=
      e ▸ not_lt.mp ho
    simp only [ho, not_false_eq_true, ↓reduceIte]
    rcases le_total (G.pairH z x5).card (G.pairY z x5).card with h | h
    · rw [min_eq_left h]
      omega
    · rw [min_eq_right h]
      omega

/-- The pairs reached thin, each at the smaller of its holders and its two-step values: at most
`2 w^2 N` (`casec_reach_le` once per domain of the meeting value, the domain fixing the
relations of the chains). -/
theorem sum_pairMin_le (dom : V → ZMod 6) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (hrel : ∀ e ∈ G.E, ∀ e' ∈ G.E, dom e.1 = dom e'.1 → G.rel e = G.rel e') :
    ∑ z, ∑ x5, (if (G.Rbase z x5).Nonempty then
      min (G.pairH z x5).card (G.pairY z x5).card else 0) ≤ 2 * w * w * G.E.card := by
  classical
  set Pc : Finset (V × V) := (Finset.univ ×ˢ Finset.univ).filter
    (fun p => (G.Rbase p.1 p.2).Nonempty) with hPcdef
  set m : V → V → ℕ := fun z x5 => min (G.pairH z x5).card (G.pairY z x5).card with hm
  have hLHS : ∑ z, ∑ x5, (if (G.Rbase z x5).Nonempty then m z x5 else 0)
      = ∑ p ∈ Pc, m p.1 p.2 := by
    rw [hPcdef, Finset.sum_filter, Finset.sum_product]
  have hpair : ∀ p ∈ Pc, ∃ x4, (p.1, x4) ∈ G.E ∧ (x4, p.2) ∈ G.E ∧ ¬ G.FatOut (x4, p.2) := by
    intro p hp
    obtain ⟨-, x4, hx4⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1, h2, h3⟩ := G.mem_Rbase_iff.mp hx4
    exact ⟨x4, G.pass_subset h1, G.pass_subset h2, h3⟩
  have hchain : ∀ (k : ZMod 6) (c : Fin w),
      IsChain' (G.E.filter (fun e => dom e.1 = k ∧ G.chainOf e = c)) := by
    intro k c a ha b hb
    obtain ⟨haE, hda, hca⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbE, hdb, hcb⟩ := Finset.mem_filter.mp hb
    exact G.isChain (G.rel a) c a (Finset.mem_filter.mpr ⟨haE, rfl, hca⟩) b
      (Finset.mem_filter.mpr ⟨hbE, (hrel a haE b hbE (hda.trans hdb.symm)).symm, hcb⟩)
  have hfib : ∀ d : ZMod 6, ∑ p ∈ Pc.filter (fun p => dom p.1 = d), m p.1 p.2
      ≤ w * w * ((G.E.filter (fun e => dom e.2 = d)).card
        + (G.E.filter (fun e => dom e.1 - 2 = d)).card) := by
    intro d
    refine casec_reach_le (W3 := w) (W4 := w) (G.E.filter (fun e => dom e.2 = d))
      (G.E.filter (fun e => dom e.1 = d))
      (fun c => G.E.filter (fun e => dom e.1 = d ∧ G.chainOf e = c)) ?_ (hchain d)
      (fun c => G.E.filter (fun e => dom e.1 = d + 1 ∧ G.chainOf e = c)) (hchain (d + 1))
      (G.E.filter (fun e => dom e.1 - 2 = d)) (Pc.filter (fun p => dom p.1 = d)) ?_ m ?_ ?_
    · intro e he
      obtain ⟨heE, hd⟩ := Finset.mem_filter.mp he
      exact Finset.mem_biUnion.mpr ⟨G.chainOf e, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨heE, hd, rfl⟩⟩
    · intro p hp
      obtain ⟨hpPc, hd⟩ := Finset.mem_filter.mp hp
      obtain ⟨x4, h1, h2, h3⟩ := hpair p hpPc
      have e1 : dom x4 = dom p.1 + 1 := hdom _ h1
      refine ⟨x4, Finset.mem_filter.mpr ⟨h1, hd⟩, G.chainOf (x4, p.2),
        Finset.mem_filter.mpr ⟨h2, by rw [e1, hd], rfl⟩, ?_⟩
      intro q hq hq1
      by_contra hne
      exact h3 ⟨q, (Finset.mem_filter.mp hq).1, hq1, hne, (Finset.mem_filter.mp hq).2.2⟩
    · intro p hp
      obtain ⟨-, hd⟩ := Finset.mem_filter.mp hp
      calc m p.1 p.2 ≤ (G.pairY p.1 p.2).card := min_le_right _ _
        _ ≤ (((G.E.filter (fun e => dom e.2 = d)).filter (fun t => t.2 = p.1)).image
              Prod.fst).card := by
            apply Finset.card_le_card
            intro y2 hy2
            exact Finset.mem_image.mpr ⟨(y2, p.1), Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨(G.mem_pairY.mp hy2).1, hd⟩, rfl⟩, rfl⟩
        _ ≤ _ := Finset.card_image_le
    · intro p hp
      obtain ⟨hpPc, hd⟩ := Finset.mem_filter.mp hp
      obtain ⟨x4, h1, h2, -⟩ := hpair p hpPc
      have e1 : dom x4 = dom p.1 + 1 := hdom _ h1
      have e2 : dom p.2 = dom x4 + 1 := hdom _ h2
      have hd5 : dom p.2 - 2 = d := by
        rw [e2, e1, hd]
        ring
      calc m p.1 p.2 ≤ (G.pairH p.1 p.2).card := min_le_left _ _
        _ ≤ (((G.E.filter (fun e => dom e.1 - 2 = d)).filter (fun t => t.1 = p.2)).image
              Prod.snd).card := by
            apply Finset.card_le_card
            intro v hv
            obtain ⟨hx5, -⟩ := G.mem_pairH.mp hv
            obtain ⟨hE, -, -⟩ := G.mem_restStarts.mp hx5
            exact Finset.mem_image.mpr ⟨(p.2, v), Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨hE, hd5⟩, rfl⟩, rfl⟩
        _ ≤ _ := Finset.card_image_le
  have hsplit : ∑ p ∈ Pc, m p.1 p.2
      = ∑ d : ZMod 6, ∑ p ∈ Pc.filter (fun p => dom p.1 = d), m p.1 p.2 :=
    (Finset.sum_fiberwise Pc (fun p => dom p.1) (fun p => m p.1 p.2)).symm
  have hE2 : ∑ d : ZMod 6, (G.E.filter (fun e => dom e.2 = d)).card = G.E.card :=
    (Finset.card_eq_sum_card_fiberwise (f := fun e : V × V => dom e.2) (s := G.E)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
  have hE5 : ∑ d : ZMod 6, (G.E.filter (fun e => dom e.1 - 2 = d)).card = G.E.card :=
    (Finset.card_eq_sum_card_fiberwise (f := fun e : V × V => dom e.1 - 2) (s := G.E)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
  calc ∑ z, ∑ x5, (if (G.Rbase z x5).Nonempty then
        min (G.pairH z x5).card (G.pairY z x5).card else 0)
      = ∑ p ∈ Pc, m p.1 p.2 := hLHS
    _ = ∑ d : ZMod 6, ∑ p ∈ Pc.filter (fun p => dom p.1 = d), m p.1 p.2 := hsplit
    _ ≤ ∑ d : ZMod 6, w * w * ((G.E.filter (fun e => dom e.2 = d)).card
          + (G.E.filter (fun e => dom e.1 - 2 = d)).card) := Finset.sum_le_sum (fun d _ => hfib d)
    _ = w * w * (∑ d : ZMod 6, (G.E.filter (fun e => dom e.2 = d)).card
          + ∑ d : ZMod 6, (G.E.filter (fun e => dom e.1 - 2 = d)).card) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ = 2 * w * w * G.E.card := by
        rw [hE2, hE5]
        ring

/-- Theorem V, the rest class: under the per-pair keying (`Opp`), the start pairs' R entries in
U contents and the cells of the death-ordered B lists, F and S, number at most `8 w^2 N`. -/
theorem theoremV_rest (pos : V → ℕ) (dom : V → ZMod 6) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (hrel : ∀ e ∈ G.E, ∀ e' ∈ G.E, dom e.1 = dom e'.1 → G.rel e = G.rel e') :
    (∑ v, ∑ z ∈ G.fwdMeet (G.liveAt pos (pos v)) v,
        ((G.rset (G.liveAt pos (pos v)) v z).filter (fun x5 => ¬ G.Opp z x5)).card)
      + (∑ y2, ∑ x5, G.fCells pos y2 x5) + (∑ y2, ∑ x5, G.sCellCount pos y2 x5)
      ≤ 8 * w ^ 2 * G.E.card := by
  classical
  have s1 := G.sum_start_le pos
  have s2 := G.sum_fCells_le pos
  have s3 := G.sum_sCellCount_le pos
  have s4 := G.sum_pairMin_le dom hdom hrel
  have s5 := G.sum_pairY_pairS_le
  have hpair : ∑ z, ∑ x5, (if ¬ G.Opp z x5 ∧ (G.Rbase z x5).Nonempty then
        (G.pairH z x5).card else 0)
      + 2 * ∑ z, ∑ x5, (if G.Opp z x5 ∧ (G.Rbase z x5).Nonempty then
        (G.pairY z x5).card else 0)
      ≤ 2 * ∑ z, ∑ x5, (if (G.Rbase z x5).Nonempty then
          min (G.pairH z x5).card (G.pairY z x5).card else 0)
        + ∑ z, ∑ x5, (G.pairY z x5).card * (G.pairS z x5).card := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro z _
    apply Finset.sum_le_sum
    intro x5 _
    have hc := G.pair_cost_le z x5
    by_cases hne : (G.Rbase z x5).Nonempty
    · by_cases ho : G.Opp z x5
      · simp only [hne, ho, not_true_eq_false, and_true, ↓reduceIte] at hc ⊢
        omega
      · simp only [hne, ho, not_false_eq_true, and_true, ↓reduceIte] at hc ⊢
        omega
    · simp only [hne, and_false, ↓reduceIte]
      omega
  have hw : 2 * w * w * G.E.card = 2 * (w ^ 2 * G.E.card) := by ring
  have hw8 : 8 * w ^ 2 * G.E.card = 8 * (w ^ 2 * G.E.card) := by ring
  omega

/-- The B nodes' uses, one per turn, forward two-step value and rest start: at most the forward
two-step frontier times the thin backward starts, summed over the turns. -/
lemma sum_uses_le (pos : V → ℕ) :
    ∑ y2, ∑ x5, (G.uses pos y2 x5).card ≤ ∑ v, (G.F2 pos v).card * (G.thinIn pos v).card := by
  classical
  have hv : ∀ v, ∑ y2, ∑ x5, (if x5 ∈ G.restStarts (G.liveAt pos (pos v)) v ∧
      y2 ∈ G.fwdTwo (G.liveAt pos (pos v)) v then 1 else 0)
      = (G.fwdTwo (G.liveAt pos (pos v)) v).card
        * (G.restStarts (G.liveAt pos (pos v)) v).card := by
    intro v
    have hin : ∀ y2, ∑ x5, (if x5 ∈ G.restStarts (G.liveAt pos (pos v)) v ∧
        y2 ∈ G.fwdTwo (G.liveAt pos (pos v)) v then 1 else 0)
        = if y2 ∈ G.fwdTwo (G.liveAt pos (pos v)) v then
          (G.restStarts (G.liveAt pos (pos v)) v).card else 0 := by
      intro y2
      by_cases hy : y2 ∈ G.fwdTwo (G.liveAt pos (pos v)) v
      · simp only [hy, and_true, ↓reduceIte]
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
      · simp only [hy, and_false, ↓reduceIte, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl (fun y2 _ => hin y2), Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, smul_eq_mul]
  have hFT : ∀ v, (G.fwdTwo (G.liveAt pos (pos v)) v).card ≤ (G.F2 pos v).card := by
    intro v
    apply Finset.card_le_card
    intro y2 hy2
    unfold fwdTwo at hy2
    obtain ⟨y1, hy1, h12⟩ := mem_fwd1.mp hy2
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy1
    obtain ⟨heL, he1, -⟩ := Finset.mem_filter.mp he
    have hev : e = (v, e.2) := Prod.ext he1 rfl
    rw [hev] at heL
    exact G.mem_F2.mpr ⟨e.2, heL, h12⟩
  have hRS : ∀ v, (G.restStarts (G.liveAt pos (pos v)) v).card ≤ (G.thinIn pos v).card := by
    intro v
    apply Finset.card_le_card_of_injOn (fun x5 => (x5, v))
    · intro x5 hx5
      obtain ⟨hl, hthin, -⟩ := G.mem_restStarts.mp (Finset.mem_coe.mp hx5)
      exact Finset.mem_coe.mpr (G.mem_thinIn.mpr ⟨hl, rfl, hthin⟩)
    · intro a _ b _ hab
      exact (Prod.mk.inj hab).1
  calc ∑ y2, ∑ x5, (G.uses pos y2 x5).card
      = ∑ y2, ∑ x5, ∑ v, (if x5 ∈ G.restStarts (G.liveAt pos (pos v)) v ∧
          y2 ∈ G.fwdTwo (G.liveAt pos (pos v)) v then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro y2 _
        apply Finset.sum_congr rfl
        intro x5 _
        unfold uses
        rw [Finset.card_filter]
    _ = ∑ y2, ∑ v, ∑ x5, (if x5 ∈ G.restStarts (G.liveAt pos (pos v)) v ∧
          y2 ∈ G.fwdTwo (G.liveAt pos (pos v)) v then 1 else 0) :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ v, ∑ y2, ∑ x5, (if x5 ∈ G.restStarts (G.liveAt pos (pos v)) v ∧
          y2 ∈ G.fwdTwo (G.liveAt pos (pos v)) v then 1 else 0) := Finset.sum_comm
    _ = ∑ v, (G.fwdTwo (G.liveAt pos (pos v)) v).card
          * (G.restStarts (G.liveAt pos (pos v)) v).card := Finset.sum_congr rfl (fun v _ => hv v)
    _ ≤ ∑ v, (G.F2 pos v).card * (G.thinIn pos v).card :=
        Finset.sum_le_sum (fun v _ => Nat.mul_le_mul (hFT v) (hRS v))

omit [Fintype V] in
/-- Read backward, a tuple steps one domain down: with the domains numbered backward it steps
one up again. -/
lemma reverse_dom (dom : V → ZMod 6) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) :
    ∀ e ∈ G.reverse.E, -dom e.2 = -dom e.1 + 1 := by
  intro e he
  have h : dom e.1 = dom e.2 + 1 := hdom e.swap (G.mem_reverse_E.mp he)
  rw [h]
  ring

omit [Fintype V] in
/-- Read backward, a domain still fixes the relation of the tuples leaving it. -/
lemma reverse_rel (dom : V → ZMod 6) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (hrel : ∀ e ∈ G.E, ∀ e' ∈ G.E, dom e.1 = dom e'.1 → G.rel e = G.rel e') :
    ∀ e ∈ G.reverse.E, ∀ e' ∈ G.reverse.E, -dom e.1 = -dom e'.1 →
      G.reverse.rel e = G.reverse.rel e' := by
  intro e he e' he' hd
  have h1 : dom e.1 = dom e.2 + 1 := hdom e.swap (G.mem_reverse_E.mp he)
  have h2 : dom e'.1 = dom e'.2 + 1 := hdom e'.swap (G.mem_reverse_E.mp he')
  have hd' : dom e.1 = dom e'.1 := neg_injective hd
  have h3 : dom e.2 = dom e'.2 := add_right_cancel (h1.symm.trans (hd'.trans h2))
  exact hrel e.swap (G.mem_reverse_E.mp he) e'.swap (G.mem_reverse_E.mp he') h3

/-- The mirror: the forward rest class (thin forward starts joined fat at their own end) is the
backward rest class of the relations read backward, with the domains numbered backward, so it
is at most `8 w^2 N` too. -/
theorem theoremV_rest_reverse (pos : V → ℕ) (dom : V → ZMod 6)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (hrel : ∀ e ∈ G.E, ∀ e' ∈ G.E, dom e.1 = dom e'.1 → G.rel e = G.rel e') :
    (∑ v, ∑ z ∈ G.reverse.fwdMeet (G.reverse.liveAt pos (pos v)) v,
        ((G.reverse.rset (G.reverse.liveAt pos (pos v)) v z).filter
          (fun x5 => ¬ G.reverse.Opp z x5)).card)
      + (∑ y2, ∑ x5, G.reverse.fCells pos y2 x5) + (∑ y2, ∑ x5, G.reverse.sCellCount pos y2 x5)
      ≤ 8 * w ^ 2 * G.E.card := by
  have h := G.reverse.theoremV_rest pos (fun x => -dom x) (G.reverse_dom dom hdom)
    (G.reverse_rel dom hdom hrel)
  rwa [G.reverse_E_card] at h

end Sums

end ChainGraph

namespace ChainGraph

variable {V : Type*} [LinearOrder V] [Fintype V] {w : ℕ}
variable (G : ChainGraph V (ZMod 6) w)

/-- Theorem V: the per-pair keyed value is `O(w^2 N)`, at most `59 w^2 N + 18 w N`. Its parts:
the start-keyed value's bounded parts (Theorem N: G nodes and their mirror, joins and P nodes,
plain U entries, the first R entry of each U content, the R nodes as a fixed part and a shared
suffix list); the R entries of the pairs keyed start-wise; at each use of a B node a G entry and
one B node of at most four list heads, five entries in all (`sum_uses_le`, Theorem Q's count);
the `R_F` nodes, two contents per pair within its candidates; and the cells of the
death-ordered lists. -/
theorem theoremV (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u) (hloop : ∀ e ∈ G.E, e.1 ≠ e.2)
    (dom : V → ZMod 6) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (hrel : ∀ e ∈ G.E, ∀ e' ∈ G.E, dom e.1 = dom e'.1 → G.rel e = G.rel e')
    (T : V → V → Finset ℕ) (hT : ∀ z x5, ∀ t ∈ T z x5, t ≤ pos x5) :
    (∑ v, ∑ y2 ∈ G.FF2 pos v, ((G.live pos v).filter (fun e => e.1 = y2)).card)
    + (∑ v, ∑ x4 ∈ G.BF2 pos v, ((G.live pos v).filter (fun e => e.2 = x4)).card)
    + (∑ v, (G.F2 pos v).card)
    + (∑ v, ∑ e ∈ (G.live pos v).filter (fun e => e.2 = v),
        ((G.live pos v).filter (fun e' => e'.2 = e.1)).card)
    + (∑ v, ∑ x4 ∈ G.BF2 pos v, G.rcount pos v (G.meet pos v) x4)
    + (∑ v, ∑ x4 ∈ G.nonRest pos v (G.meet pos v), G.rcount pos v (G.meet pos v) x4)
    + (∑ v, (G.meet pos v).card)
    + (∑ z, ∑ x5, (if (G.Rbase z x5).Nonempty then
        2 * (G.Rbase z x5).card + ((T z x5).image (fun t => G.Rnode pos t z x5)).card else 0))
    + (∑ v, ∑ z ∈ G.fwdMeet (G.liveAt pos (pos v)) v,
        ((G.rset (G.liveAt pos (pos v)) v z).filter (fun x5 => ¬ G.Opp z x5)).card)
    + (∑ y2, ∑ x5, G.fCells pos y2 x5) + (∑ y2, ∑ x5, G.sCellCount pos y2 x5)
    + 5 * (∑ y2, ∑ x5, (G.uses pos y2 x5).card)
    + 2 * (∑ z, ∑ x5, (G.Rbase z x5).card)
    ≤ 59 * w ^ 2 * G.E.card + 18 * w * G.E.card := by
  have hN := G.theoremN pos hpos hdeg hloop dom hdom hrel T hT
  have hV := G.theoremV_rest pos dom hdom hrel
  have hU := G.sum_uses_le pos
  have hQ := G.theoremQ_rest_entries pos hpos hdeg hloop
  have hR := G.sum_card_Rbase_le
  linarith

/-- Theorem V read backward: the value's mirror parts, through the thin forward starts joined fat
at their own end, are Theorem V's parts of the relations read backward, with the domains
numbered backward, and so at most `59 w^2 N + 18 w N` as well. -/
theorem theoremV_reverse (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u) (hloop : ∀ e ∈ G.E, e.1 ≠ e.2)
    (dom : V → ZMod 6) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (hrel : ∀ e ∈ G.E, ∀ e' ∈ G.E, dom e.1 = dom e'.1 → G.rel e = G.rel e')
    (T : V → V → Finset ℕ) (hT : ∀ z x5, ∀ t ∈ T z x5, t ≤ pos x5) :
    (∑ v, ∑ y2 ∈ G.reverse.FF2 pos v, ((G.reverse.live pos v).filter (fun e => e.1 = y2)).card)
    + (∑ v, ∑ x4 ∈ G.reverse.BF2 pos v, ((G.reverse.live pos v).filter (fun e => e.2 = x4)).card)
    + (∑ v, (G.reverse.F2 pos v).card)
    + (∑ v, ∑ e ∈ (G.reverse.live pos v).filter (fun e => e.2 = v),
        ((G.reverse.live pos v).filter (fun e' => e'.2 = e.1)).card)
    + (∑ v, ∑ x4 ∈ G.reverse.BF2 pos v, G.reverse.rcount pos v (G.reverse.meet pos v) x4)
    + (∑ v, ∑ x4 ∈ G.reverse.nonRest pos v (G.reverse.meet pos v),
        G.reverse.rcount pos v (G.reverse.meet pos v) x4)
    + (∑ v, (G.reverse.meet pos v).card)
    + (∑ z, ∑ x5, (if (G.reverse.Rbase z x5).Nonempty then
        2 * (G.reverse.Rbase z x5).card
          + ((T z x5).image (fun t => G.reverse.Rnode pos t z x5)).card else 0))
    + (∑ v, ∑ z ∈ G.reverse.fwdMeet (G.reverse.liveAt pos (pos v)) v,
        ((G.reverse.rset (G.reverse.liveAt pos (pos v)) v z).filter
          (fun x5 => ¬ G.reverse.Opp z x5)).card)
    + (∑ y2, ∑ x5, G.reverse.fCells pos y2 x5) + (∑ y2, ∑ x5, G.reverse.sCellCount pos y2 x5)
    + 5 * (∑ y2, ∑ x5, (G.reverse.uses pos y2 x5).card)
    + 2 * (∑ z, ∑ x5, (G.reverse.Rbase z x5).card)
    ≤ 59 * w ^ 2 * G.E.card + 18 * w * G.E.card := by
  have hdeg' : ∀ u v, pos u < pos v → G.reverse.deg v ≤ G.reverse.deg u := by
    intro u v h
    rw [G.reverse_deg, G.reverse_deg]
    exact hdeg u v h
  have hloop' : ∀ e ∈ G.reverse.E, e.1 ≠ e.2 :=
    fun e he h => hloop e.swap (G.mem_reverse_E.mp he) h.symm
  have h := G.reverse.theoremV pos hpos hdeg' hloop' (fun x => -dom x) (G.reverse_dom dom hdom)
    (G.reverse_rel dom hdom hrel) T hT
  rwa [G.reverse_E_card] at h

end ChainGraph

end BaseMonoidLattice
