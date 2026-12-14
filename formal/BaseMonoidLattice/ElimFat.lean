/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.LemmaE
public import BaseMonoidLattice.Square

/-!
# Fat-side frontiers under degree-ordered elimination (the width-1 bound)

`docs/MULTI_BASE_LATTICE.md`, the hexagon, second bullet: at width 1 the
degree order expands a side's three-step frontier when its run there has
two or more values, and those frontiers sum to at most `6 N` per side.
Under degree-ordered elimination, Lemma E's charge applies: witness each
pair `(v, y2)` by the chain `c` of `(v, y1)` and `c'` of `(y1, y2)`; the
least and greatest `v` of `M(y2, c, c')` pay `y2`'s out-degree, at most
`2 w^2 N` in all; any other `v` is a middle value for at most one `y2` per
`(c, c')` and pays `d(y2) ≤ d(v)`, since a live `y2` is taken no earlier
than `v`: `2 w^2 N` in all. So the fat-side frontiers number at most
`4 w^2 N`, `4 N` at width 1.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

variable {V : Type*} [LinearOrder V] [Fintype V] {w : ℕ}
variable (G : ChainGraph V (ZMod 6) w)

/-- The values two live steps from `v` under elimination, along a first
tuple whose run at `v` has two or more values. -/
noncomputable def FF2e (pos : V → ℕ) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun y2 => ∃ y1, (v, y1) ∈ G.elimLive pos v ∧ G.FatOut (v, y1) ∧
    (y1, y2) ∈ G.elimLive pos v)

lemma mem_FF2e {pos : V → ℕ} {v y2 : V} :
    y2 ∈ G.FF2e pos v ↔ ∃ y1, (v, y1) ∈ G.elimLive pos v ∧ G.FatOut (v, y1) ∧
      (y1, y2) ∈ G.elimLive pos v := by
  classical
  unfold FF2e
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- The fat-side three-step frontier of `v` under elimination. -/
noncomputable def M3fat (pos : V → ℕ) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun z => ∃ y2 ∈ G.FF2e pos v, (y2, z) ∈ G.elimLive pos v)

set_option maxHeartbeats 2000000 in
-- elaborating this proof takes more than the default 200000 heartbeats
/-- The fat-side charge under elimination: the live out-degrees of the fat
two-step values sum to at most `4 w^2 N`. -/
theorem elim_fat_charge (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u)
    (dom : V → ZMod 6) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (hrel : ∀ e ∈ G.E, ∀ e' ∈ G.E, dom e.1 = dom e'.1 → G.rel e = G.rel e') :
    ∑ v, ∑ y2 ∈ G.FF2e pos v, ((G.elimLive pos v).filter (fun e => e.1 = y2)).card
      ≤ 4 * w ^ 2 * G.E.card := by
  classical
  have hsubE : ∀ v, G.elimLive pos v ⊆ G.E := fun v => Finset.filter_subset _ _
  have hW' : ∀ v y2, ∃ y1, y2 ∈ G.FF2e pos v →
      (v, y1) ∈ G.elimLive pos v ∧ G.FatOut (v, y1) ∧ (y1, y2) ∈ G.elimLive pos v := by
    intro v y2
    by_cases h : y2 ∈ G.FF2e pos v
    · obtain ⟨y1, hy1⟩ := G.mem_FF2e.mp h
      exact ⟨y1, fun _ => hy1⟩
    · exact ⟨v, fun h' => absurd h' h⟩
  choose W hW using hW'
  obtain ⟨κ, hκ⟩ : ∃ κ : V → V → Fin w × Fin w,
      ∀ v y2, κ v y2 = (G.chainOf (v, W v y2), G.chainOf (W v y2, y2)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : V → Fin w × Fin w → Finset V,
      ∀ y2 cc u, u ∈ M y2 cc ↔ G.Meets y2 cc.1 cc.2 u :=
    ⟨fun y2 cc => Finset.univ.filter (fun u => G.Meets y2 cc.1 cc.2 u), fun y2 cc u => by simp⟩
  have hvM : ∀ v y2, y2 ∈ G.FF2e pos v → v ∈ M y2 (κ v y2) := by
    intro v y2 h
    obtain ⟨h1, h2, h3⟩ := hW v y2 h
    rw [hM, hκ]
    exact ⟨W v y2, hsubE v h1, rfl, h2, hsubE v h3, rfl⟩
  obtain ⟨End, hEnd⟩ : ∃ End : V → V → Prop, ∀ v y2,
      End v y2 ↔ ((∀ u ∈ M y2 (κ v y2), v ≤ u) ∨ (∀ u ∈ M y2 (κ v y2), u ≤ v)) :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have hmid : ∀ v y2, ¬ End v y2 →
      (∃ u ∈ M y2 (κ v y2), u < v) ∧ (∃ u ∈ M y2 (κ v y2), v < u) := by
    intro v y2 hE
    rw [hEnd] at hE
    constructor
    · by_contra hno
      apply hE
      left
      intro u hu
      by_contra hlt
      exact hno ⟨u, hu, not_le.mp hlt⟩
    · by_contra hno
      apply hE
      right
      intro u hu
      by_contra hlt
      exact hno ⟨u, hu, not_le.mp hlt⟩
  set S : Finset (V × V) := Finset.univ.filter (fun p : V × V => p.2 ∈ G.FF2e pos p.1) with hS
  have hpt : ∀ p ∈ S, ((G.elimLive pos p.1).filter (fun e => e.1 = p.2)).card
      ≤ if End p.1 p.2 then G.outdeg p.2 else G.deg p.1 := by
    intro p hp
    have hFF : p.2 ∈ G.FF2e pos p.1 := (Finset.mem_filter.mp hp).2
    have hlo : ((G.elimLive pos p.1).filter (fun e => e.1 = p.2)).card ≤ G.outdeg p.2 :=
      Finset.card_le_card (Finset.filter_subset_filter _ (hsubE p.1))
    by_cases hE : End p.1 p.2
    · simp only [hE, ↓reduceIte]
      exact hlo
    · simp only [hE, ↓reduceIte]
      obtain ⟨_, _, hl2⟩ := hW p.1 p.2 hFF
      have hle : pos p.1 ≤ pos p.2 := (Finset.mem_filter.mp hl2).2.2
      have hdy : G.deg p.2 ≤ G.deg p.1 := by
        rcases lt_or_eq_of_le hle with h | h
        · exact hdeg p.1 p.2 h
        · rw [hpos h]
      have hod : G.outdeg p.2 ≤ G.deg p.2 := Nat.le_add_right _ _
      omega
  have hAfib : ∀ y2, ((S.filter (fun p => End p.1 p.2)).filter (fun p => p.2 = y2)).card
      ≤ 2 * (w * w) := by
    intro y2
    have := card_le_of_fibers ((S.filter (fun p => End p.1 p.2)).filter (fun p => p.2 = y2))
      (fun p => κ p.1 p.2) 2 (by
        intro cc
        refine le_trans ?_ (card_least_or_greatest_le_two (M y2 cc))
        apply Finset.card_le_card_of_injOn (fun p : V × V => p.1)
        · intro p hp
          have hp' := Finset.mem_coe.mp hp
          obtain ⟨hp1, hpc⟩ := Finset.mem_filter.mp hp'
          obtain ⟨hp2, hpy⟩ := Finset.mem_filter.mp hp1
          obtain ⟨hpS, hpE⟩ := Finset.mem_filter.mp hp2
          have hFF : p.2 ∈ G.FF2e pos p.1 := (Finset.mem_filter.mp hpS).2
          have hmem := hvM p.1 p.2 hFF
          have hE := (hEnd p.1 p.2).mp hpE
          rw [hpc, hpy] at hmem hE
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hmem, hE⟩)
        · intro p hp q hq hpq
          have hp' := Finset.mem_coe.mp hp
          have hq' := Finset.mem_coe.mp hq
          have hpy := (Finset.mem_filter.mp (Finset.mem_filter.mp hp').1).2
          have hqy := (Finset.mem_filter.mp (Finset.mem_filter.mp hq').1).2
          exact Prod.ext hpq (hpy.trans hqy.symm))
    rw [Fintype.card_prod, Fintype.card_fin] at this
    linarith
  have hBfib : ∀ v, ((S.filter (fun p => ¬ End p.1 p.2)).filter (fun p => p.1 = v)).card
      ≤ 1 * (w * w) := by
    intro v
    have := card_le_of_fibers ((S.filter (fun p => ¬ End p.1 p.2)).filter (fun p => p.1 = v))
      (fun p => κ p.1 p.2) 1 (by
        intro cc
        apply Finset.card_le_one.mpr
        intro p hp q hq
        obtain ⟨hp1, hpc⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp2, hpv⟩ := Finset.mem_filter.mp hp1
        obtain ⟨hpS, hpE⟩ := Finset.mem_filter.mp hp2
        obtain ⟨hq1, hqc⟩ := Finset.mem_filter.mp hq
        obtain ⟨hq2, hqv⟩ := Finset.mem_filter.mp hq1
        obtain ⟨hqS, hqE⟩ := Finset.mem_filter.mp hq2
        have hpF : p.2 ∈ G.FF2e pos p.1 := (Finset.mem_filter.mp hpS).2
        have hqF : q.2 ∈ G.FF2e pos q.1 := (Finset.mem_filter.mp hqS).2
        have hpm := (hM _ _ _).mp (hvM p.1 p.2 hpF)
        have hqm := (hM _ _ _).mp (hvM q.1 q.2 hqF)
        obtain ⟨⟨pu1, hpu1, hpu1v⟩, ⟨puk, hpuk, hpvuk⟩⟩ := hmid p.1 p.2 hpE
        obtain ⟨⟨qu1, hqu1, hqu1v⟩, ⟨quk, hquk, hqvuk⟩⟩ := hmid q.1 q.2 hqE
        have hpc' : κ p.1 p.2 = cc := hpc
        have hqc' : κ q.1 q.2 = cc := hqc
        rw [hpc'] at hpm hpu1 hpuk
        rw [hqc'] at hqm hqu1 hquk
        rw [hpv] at hpm hpu1v hpvuk
        rw [hqv] at hqm hqu1v hqvuk
        have hpuk' := (hM _ _ _).mp hpuk
        have hpu1' := (hM _ _ _).mp hpu1
        have hquk' := (hM _ _ _).mp hquk
        have hqu1' := (hM _ _ _).mp hqu1
        rcases lt_trichotomy p.2 q.2 with hlt | heq | hgt
        · exact absurd (G.middle_unique dom hdom hrel hpm hqm hpvuk hpuk' hqu1v hqu1' hlt)
            not_false
        · exact Prod.ext (hpv.trans hqv.symm) heq
        · exact absurd (G.middle_unique dom hdom hrel hqm hpm hqvuk hquk' hpu1v hpu1' hgt)
            not_false)
    rw [Fintype.card_prod, Fintype.card_fin] at this
    linarith
  calc ∑ v, ∑ y2 ∈ G.FF2e pos v, ((G.elimLive pos v).filter (fun e => e.1 = y2)).card
      = ∑ p ∈ S, ((G.elimLive pos p.1).filter (fun e => e.1 = p.2)).card :=
        (Finset.sum_finset_product S Finset.univ (fun v => G.FF2e pos v)
          (fun p => by simp [hS])
          (f := fun p => ((G.elimLive pos p.1).filter (fun e => e.1 = p.2)).card)).symm
    _ ≤ ∑ p ∈ S, (if End p.1 p.2 then G.outdeg p.2 else G.deg p.1) := Finset.sum_le_sum hpt
    _ = ∑ p ∈ S.filter (fun p => End p.1 p.2), G.outdeg p.2
          + ∑ p ∈ S.filter (fun p => ¬ End p.1 p.2), G.deg p.1 := Finset.sum_ite _ _
    _ ≤ 2 * (w * w) * ∑ y, G.outdeg y + 1 * (w * w) * ∑ x, G.deg x :=
        Nat.add_le_add
          (sum_comp_le_of_fibers _ Prod.snd G.outdeg _ hAfib)
          (sum_comp_le_of_fibers _ Prod.fst G.deg _ hBfib)
    _ = 4 * w ^ 2 * G.E.card := by
        rw [G.sum_outdeg, G.sum_deg]
        ring

/-- The width-1 bound, in general width: the fat-side three-step frontiers
under elimination number at most `4 w^2 N`, so `4 N` at width 1. -/
theorem elim_fat_frontiers_le (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u)
    (dom : V → ZMod 6) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (hrel : ∀ e ∈ G.E, ∀ e' ∈ G.E, dom e.1 = dom e'.1 → G.rel e = G.rel e') :
    ∑ v, (G.M3fat pos v).card ≤ 4 * w ^ 2 * G.E.card := by
  classical
  refine le_trans (Finset.sum_le_sum (fun v _ => ?_))
    (G.elim_fat_charge pos hpos hdeg dom hdom hrel)
  calc (G.M3fat pos v).card
      ≤ ((G.FF2e pos v).biUnion
          (fun y2 => ((G.elimLive pos v).filter (fun e => e.1 = y2)).image Prod.snd)).card := by
        apply Finset.card_le_card
        intro z hz
        unfold M3fat at hz
        obtain ⟨y2, hy2, hzl⟩ := (Finset.mem_filter.mp hz).2
        exact Finset.mem_biUnion.mpr ⟨y2, hy2, Finset.mem_image.mpr
          ⟨(y2, z), Finset.mem_filter.mpr ⟨hzl, rfl⟩, rfl⟩⟩
    _ ≤ ∑ y2 ∈ G.FF2e pos v,
          (((G.elimLive pos v).filter (fun e => e.1 = y2)).image Prod.snd).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ y2 ∈ G.FF2e pos v, ((G.elimLive pos v).filter (fun e => e.1 = y2)).card :=
        Finset.sum_le_sum (fun _ _ => Finset.card_image_le)

end ChainGraph

end BaseMonoidLattice
