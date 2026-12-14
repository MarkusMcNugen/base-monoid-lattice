/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.O5Bounds
public import BaseMonoidLattice.LemmaB

/-!
# O5's open entries are of order `w^3 N`

`docs/MULTI_BASE_LATTICE.md`, appendix, O5. The entries of the opposite-rest value's `B` contents
whose tuple `(y2, z)` is fat at `z` are counted here as distinct triples `(y2, z, x5)` over all the
turns using `B(y2, x5)` (`openTriples`). The pairs `(z, x5)` reached through one chain of the
relation out of `z`'s domain and the thin tuples of one chain of the next form a chain
(`compChain`, Lemma P). Either `z` is `x5`'s only value in one of those chains (`Inner`), and then
`x5` has at most `w^2` such `z` (`card_innerZ_le`), each unprocessed at the turn since a live tuple
is fat at it, so of degree at most `d(v)`, while a value has at most `w` rest starts: at most
`w^3 d(v)` per value, `2 w^3 N` in all. Or `x5` is the first or last value of `z`'s run in every
such chain, since a value strictly inside `z`'s run has `z` as its only value there (Lemma B), and
then `z` has at most `2 w^2` such `x5` (`card_endX_le`), `2 w^2 N` in all with `z`'s in-tuples. So
the open entries are at most `2 w^3 N + 2 w^2 N` (`card_openTriples_le`), the order R9 attains.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

/-- Lemma B read along a run: a value strictly inside `x`'s out-run has `x` as its only
in-neighbour in the chain. -/
theorem inside_out_run_single {β γ : Type*} [LinearOrder β] [LinearOrder γ]
    {c : Finset (β × γ)} (hc : IsChain' c) {x x' : β} {y₁ y y₂ : γ}
    (h1 : (x, y₁) ∈ c) (h2 : (x, y₂) ∈ c) (hlo : y₁ < y) (hhi : y < y₂) (h : (x', y) ∈ c) :
    x' = x :=
  le_antisymm (in_run_le hc h h2 hhi) (in_run_le hc h1 h hlo)

namespace ChainGraph

section Chains

variable {V : Type*} [LinearOrder V] {w : ℕ}
variable (G : ChainGraph V (ZMod 6) w)

/-- The chain `c` of the relation out of domain `d`. -/
noncomputable def dchain (dom : V → ZMod 6) (d : ZMod 6) (c : Fin w) : Finset (V × V) := by
  classical
  exact G.E.filter (fun e => dom e.1 = d ∧ G.chainOf e = c)

lemma mem_dchain {dom : V → ZMod 6} {d : ZMod 6} {c : Fin w} {e : V × V} :
    e ∈ G.dchain dom d c ↔ e ∈ G.E ∧ dom e.1 = d ∧ G.chainOf e = c := by
  classical
  unfold dchain
  rw [Finset.mem_filter]

lemma dchain_isChain (dom : V → ZMod 6)
    (hrel : ∀ e ∈ G.E, ∀ e' ∈ G.E, dom e.1 = dom e'.1 → G.rel e = G.rel e') (d : ZMod 6)
    (c : Fin w) : IsChain' (G.dchain dom d c) := by
  intro a ha b hb
  obtain ⟨haE, hda, hca⟩ := G.mem_dchain.mp ha
  obtain ⟨hbE, hdb, hcb⟩ := G.mem_dchain.mp hb
  exact G.isChain (G.rel a) c a (G.mem_cls.mpr ⟨haE, rfl, hca⟩) b
    (G.mem_cls.mpr ⟨hbE, (hrel a haE b hbE (hda.trans hdb.symm)).symm, hcb⟩)

/-- The composite chain `(c3, c4)` out of domain `d`: the pairs `(z, x5)` reached through an `x4`
with `(z, x4)` in chain `c3` and `(x4, x5)` thin at `x4` in chain `c4` of the next relation. -/
noncomputable def compChain (dom : V → ZMod 6) (d : ZMod 6) (c3 c4 : Fin w) : Finset (V × V) :=
  thinReach (G.dchain dom d c3) (G.dchain dom (d + 1) c4)

lemma compChain_isChain (dom : V → ZMod 6)
    (hrel : ∀ e ∈ G.E, ∀ e' ∈ G.E, dom e.1 = dom e'.1 → G.rel e = G.rel e') (d : ZMod 6)
    (c3 c4 : Fin w) : IsChain' (G.compChain dom d c3 c4) :=
  thinReach_isChain (G.dchain_isChain dom hrel d c3) (G.dchain_isChain dom hrel (d + 1) c4)

/-- `z` is `x5`'s only value in some composite chain through which it reaches `x5`. -/
def Inner (dom : V → ZMod 6) (z x5 : V) : Prop :=
  ∃ c3 c4 : Fin w, (z, x5) ∈ G.compChain dom (dom z) c3 c4 ∧
    ∀ z', (z', x5) ∈ G.compChain dom (dom z) c3 c4 → z' = z

/-- A meeting value reaching `x5` thin through `x4` lies, with `x5`, in the composite chain of its
tuples' chains. -/
lemma mem_compChain_of_thin (dom : V → ZMod 6) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    {z x4 x5 : V} (h1 : (z, x4) ∈ G.E) (h2 : (x4, x5) ∈ G.E) (h3 : ¬ G.FatOut (x4, x5)) :
    (z, x5) ∈ G.compChain dom (dom z) (G.chainOf (z, x4)) (G.chainOf (x4, x5)) := by
  have e1 : dom x4 = dom z + 1 := hdom _ h1
  refine mem_thinReach.mpr ⟨x4, G.mem_dchain.mpr ⟨h1, rfl, rfl⟩, G.mem_dchain.mpr ⟨h2, e1, rfl⟩, ?_⟩
  intro q hq hq1
  obtain ⟨hqE, -, hqc⟩ := G.mem_dchain.mp hq
  by_contra hne
  exact h3 ⟨q, hqE, hq1, hne, hqc⟩

/-- `z`'s run in the composite chain `(c3, c4)`. -/
noncomputable def compRun (dom : V → ZMod 6) (z : V) (c3 c4 : Fin w) : Finset V := by
  classical
  exact ((G.compChain dom (dom z) c3 c4).filter (fun p => p.1 = z)).image Prod.snd

end Chains

section Counts

variable {V : Type*} [LinearOrder V] [Fintype V] {w : ℕ}
variable (G : ChainGraph V (ZMod 6) w)

/-- The first and last values of a set. -/
noncomputable def ends (S : Finset V) : Finset V := by
  classical
  exact S.filter (fun x => ∀ y ∈ S, x ≤ y) ∪ S.filter (fun x => ∀ y ∈ S, y ≤ x)

lemma card_ends_le (S : Finset V) : (ends S).card ≤ 2 := by
  classical
  unfold ends
  have h1 : (S.filter (fun x => ∀ y ∈ S, x ≤ y)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    exact le_antisymm ((Finset.mem_filter.mp ha).2 b (Finset.mem_filter.mp hb).1)
      ((Finset.mem_filter.mp hb).2 a (Finset.mem_filter.mp ha).1)
  have h2 : (S.filter (fun x => ∀ y ∈ S, y ≤ x)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    exact le_antisymm ((Finset.mem_filter.mp hb).2 a (Finset.mem_filter.mp ha).1)
      ((Finset.mem_filter.mp ha).2 b (Finset.mem_filter.mp hb).1)
  calc _ ≤ _ := Finset.card_union_le _ _
    _ ≤ 2 := by omega

/-- The domain of a meeting value reaching `x5` thin: two steps before `x5`'s. -/
lemma dom_of_mem_Zset (dom : V → ZMod 6) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) {z x5 : V}
    (hz : z ∈ G.Zset x5) : dom z = dom x5 - 2 := by
  obtain ⟨x4, hx4⟩ := G.mem_Zset.mp hz
  obtain ⟨h1, h2, -⟩ := G.mem_Rbase_iff.mp hx4
  have e1 : dom x4 = dom z + 1 := hdom _ (G.pass_subset h1)
  have e2 : dom x5 = dom x4 + 1 := hdom _ (G.pass_subset h2)
  rw [e2, e1]
  ring

/-- The values `z` that are `x5`'s only value in a composite chain. -/
noncomputable def innerZ (dom : V → ZMod 6) (x5 : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun z => z ∈ G.Zset x5 ∧ G.Inner dom z x5)

/-- At most one `z` per composite chain is `x5`'s only value there, so at most `w^2` in all. -/
theorem card_innerZ_le (dom : V → ZMod 6) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (x5 : V) :
    (G.innerZ dom x5).card ≤ w * w := by
  classical
  set d := dom x5 - 2
  set piece : Fin w × Fin w → Finset V := fun k => Finset.univ.filter (fun z =>
    (z, x5) ∈ G.compChain dom d k.1 k.2 ∧ ∀ z', (z', x5) ∈ G.compChain dom d k.1 k.2 → z' = z)
  have hpiece : ∀ k, (piece k).card ≤ 1 := by
    intro k
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    exact (ha'.2 b hb'.1).symm
  calc (G.innerZ dom x5).card ≤ (Finset.univ.biUnion piece).card := by
        apply Finset.card_le_card
        intro z hz
        unfold innerZ at hz
        obtain ⟨hzZ, c3, c4, hmem, huniq⟩ := (Finset.mem_filter.mp hz).2
        have hd : dom z = d := G.dom_of_mem_Zset dom hdom hzZ
        rw [hd] at hmem huniq
        exact Finset.mem_biUnion.mpr ⟨(c3, c4), Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem, huniq⟩⟩
    _ ≤ ∑ k, (piece k).card := Finset.card_biUnion_le
    _ ≤ ∑ _k : Fin w × Fin w, 1 := Finset.sum_le_sum (fun k _ => hpiece k)
    _ = w * w := by simp

/-- The rest starts `x5` reached thin from `z` of which `z` is never the only value in a
composite chain. -/
noncomputable def endX (dom : V → ZMod 6) (z : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun x5 => z ∈ G.Zset x5 ∧ ¬ G.Inner dom z x5)

/-- Such an `x5` is the first or last value of `z`'s run in a composite chain through which `z`
reaches it (Lemma B), so `z` has at most `2 w^2` of them. -/
theorem card_endX_le (dom : V → ZMod 6) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (hrel : ∀ e ∈ G.E, ∀ e' ∈ G.E, dom e.1 = dom e'.1 → G.rel e = G.rel e') (z : V) :
    (G.endX dom z).card ≤ 2 * (w * w) := by
  classical
  calc (G.endX dom z).card
      ≤ (Finset.univ.biUnion (fun k : Fin w × Fin w => ends (G.compRun dom z k.1 k.2))).card := by
        apply Finset.card_le_card
        intro x5 hx5
        unfold endX at hx5
        obtain ⟨hzZ, hnot⟩ := (Finset.mem_filter.mp hx5).2
        obtain ⟨x4, hx4⟩ := G.mem_Zset.mp hzZ
        obtain ⟨h1, h2, h3⟩ := G.mem_Rbase_iff.mp hx4
        have hK := G.mem_compChain_of_thin dom hdom (G.pass_subset h1) (G.pass_subset h2) h3
        set c3 := G.chainOf (z, x4)
        set c4 := G.chainOf (x4, x5)
        have hrun : x5 ∈ G.compRun dom z c3 c4 := by
          unfold compRun
          exact Finset.mem_image.mpr ⟨(z, x5), Finset.mem_filter.mpr ⟨hK, rfl⟩, rfl⟩
        refine Finset.mem_biUnion.mpr ⟨(c3, c4), Finset.mem_univ _, ?_⟩
        unfold ends
        by_contra hout
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hout
        push Not at hout
        obtain ⟨y1, hy1, hlt1⟩ := hout.1 hrun
        obtain ⟨y2, hy2, hlt2⟩ := hout.2 hrun
        have hrun' : ∀ y ∈ G.compRun dom z c3 c4, (z, y) ∈ G.compChain dom (dom z) c3 c4 := by
          intro y hy
          unfold compRun at hy
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
          obtain ⟨hpK, hp1⟩ := Finset.mem_filter.mp hp
          have : (z, p.2) = p := Prod.ext hp1.symm rfl
          rw [this]
          exact hpK
        apply hnot
        refine ⟨c3, c4, hK, ?_⟩
        intro z' hz'
        exact inside_out_run_single (G.compChain_isChain dom hrel (dom z) c3 c4)
          (hrun' y1 hy1) (hrun' y2 hy2) hlt1 hlt2 hz'
    _ ≤ ∑ k : Fin w × Fin w, (ends (G.compRun dom z k.1 k.2)).card := Finset.card_biUnion_le
    _ ≤ ∑ _k : Fin w × Fin w, 2 := Finset.sum_le_sum (fun k _ => card_ends_le _)
    _ = 2 * (w * w) := by simp [mul_comm]

/-- O5's open entries: the triples `(y2, z, x5)` of `B(y2, x5)` at a turn using it whose tuple
`(y2, z)` is fat at `z`, over all turns. -/
noncomputable def openTriples (pos : V → ℕ) : Finset (V × V × V) := by
  classical
  exact Finset.univ.biUnion (fun v => (Finset.univ : Finset (V × V × V)).filter (fun t =>
    t.2.2 ∈ G.restStarts (G.live pos v) v ∧ (t.1, t.2.1) ∈ G.live pos v ∧
      G.FatIn (t.1, t.2.1) ∧ t.2.1 ∈ G.Zset t.2.2))

/-- O5's open entries are at most `2 w^3 N + 2 w^2 N`: through a `z` that is `x5`'s only value
in a composite chain, at most `w^3 d(v)` at each turn; otherwise `x5` ends `z`'s run there, at most
`2 w^2` per `z` and so `2 w^2 N` with `z`'s in-tuples. -/
theorem card_openTriples_le (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u)
    (dom : V → ZMod 6) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (hrel : ∀ e ∈ G.E, ∀ e' ∈ G.E, dom e.1 = dom e'.1 → G.rel e = G.rel e') :
    (G.openTriples pos).card ≤ 2 * w ^ 3 * G.E.card + 2 * w ^ 2 * G.E.card := by
  classical
  set yfat : V → V → Finset V := fun v z =>
    Finset.univ.filter (fun y2 => (y2, z) ∈ G.live pos v ∧ G.FatIn (y2, z)) with hyfat
  set perV : V → Finset (V × V × V) := fun v =>
    (G.restStarts (G.live pos v) v).biUnion (fun x5 => (G.innerZ dom x5).biUnion
      (fun z => (yfat v z).image (fun y2 => (y2, z, x5)))) with hperV
  set OE : Finset (V × V × V) := Finset.univ.biUnion (fun z => (G.endX dom z).biUnion
    (fun x5 => (Finset.univ.filter (fun y2 => (y2, z) ∈ G.E)).image (fun y2 => (y2, z, x5))))
    with hOE
  have hsub : G.openTriples pos ⊆ Finset.univ.biUnion perV ∪ OE := by
    intro t ht
    unfold openTriples at ht
    obtain ⟨v, -, hv⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨hx5, hl, hf, hz⟩ := (Finset.mem_filter.mp hv).2
    by_cases hin : G.Inner dom t.2.1 t.2.2
    · refine Finset.mem_union.mpr (Or.inl (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, ?_⟩))
      refine Finset.mem_biUnion.mpr ⟨t.2.2, hx5, Finset.mem_biUnion.mpr ⟨t.2.1, ?_, ?_⟩⟩
      · unfold innerZ
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz, hin⟩
      · exact Finset.mem_image.mpr ⟨t.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl, hf⟩, rfl⟩
    · refine Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨t.2.1, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨t.2.2, ?_, Finset.mem_image.mpr ⟨t.1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, G.live_subset pos v hl⟩, rfl⟩⟩⟩))
      unfold endX
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz, hin⟩
  have hyfat_le : ∀ v z, (yfat v z).card ≤ G.deg v := by
    intro v z
    rcases (yfat v z).eq_empty_or_nonempty with h0 | ⟨y2, hy2⟩
    · rw [h0, Finset.card_empty]
      exact Nat.zero_le _
    · obtain ⟨hl, hf⟩ := (Finset.mem_filter.mp hy2).2
      have hnot : ¬ pos z < pos v := fun h => (G.mem_liveAt.mp hl).2.2 ⟨h, hf⟩
      have hdz : G.deg z ≤ G.deg v := by
        rcases lt_or_eq_of_le (not_lt.mp hnot) with h | h
        · exact hdeg v z h
        · rw [hpos h]
      calc (yfat v z).card ≤ G.indeg z := by
            rw [ChainGraph.indeg, card_in_eq]
            apply Finset.card_le_card
            intro y hy
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              G.live_subset pos v (Finset.mem_filter.mp hy).2.1⟩
        _ ≤ G.deg z := Nat.le_add_left _ _
        _ ≤ G.deg v := hdz
  have hperV : ∀ v, (perV v).card ≤ w * (w * w) * G.deg v := by
    intro v
    calc (perV v).card
        ≤ ∑ x5 ∈ G.restStarts (G.live pos v) v, ((G.innerZ dom x5).biUnion
            (fun z => (yfat v z).image (fun y2 => (y2, z, x5)))).card := Finset.card_biUnion_le
      _ ≤ ∑ x5 ∈ G.restStarts (G.live pos v) v, ∑ z ∈ G.innerZ dom x5, (yfat v z).card := by
          apply Finset.sum_le_sum
          intro x5 _
          exact le_trans Finset.card_biUnion_le
            (Finset.sum_le_sum (fun z _ => Finset.card_image_le))
      _ ≤ ∑ x5 ∈ G.restStarts (G.live pos v) v, ∑ _z ∈ G.innerZ dom x5, G.deg v :=
          Finset.sum_le_sum (fun x5 _ => Finset.sum_le_sum (fun z _ => hyfat_le v z))
      _ = ∑ x5 ∈ G.restStarts (G.live pos v) v, (G.innerZ dom x5).card * G.deg v := by
          simp only [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ _x5 ∈ G.restStarts (G.live pos v) v, w * w * G.deg v :=
          Finset.sum_le_sum (fun x5 _ => Nat.mul_le_mul_right _ (G.card_innerZ_le dom hdom x5))
      _ = (G.restStarts (G.live pos v) v).card * (w * w * G.deg v) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ w * (w * w * G.deg v) := Nat.mul_le_mul_right _
          (le_trans (G.card_restStarts_le_thinIn pos v) (G.card_thinIn_le pos v))
      _ = w * (w * w) * G.deg v := by ring
  have hI : (Finset.univ.biUnion perV).card ≤ 2 * w ^ 3 * G.E.card :=
    calc (Finset.univ.biUnion perV).card ≤ ∑ v, (perV v).card := Finset.card_biUnion_le
      _ ≤ ∑ v, w * (w * w) * G.deg v := Finset.sum_le_sum (fun v _ => hperV v)
      _ = w * (w * w) * (2 * G.E.card) := by rw [← Finset.mul_sum, G.sum_deg]
      _ = 2 * w ^ 3 * G.E.card := by ring
  have hE : OE.card ≤ 2 * w ^ 2 * G.E.card :=
    calc OE.card ≤ ∑ z, ((G.endX dom z).biUnion (fun x5 =>
          (Finset.univ.filter (fun y2 => (y2, z) ∈ G.E)).image (fun y2 => (y2, z, x5)))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ z, ∑ _x5 ∈ G.endX dom z, G.indeg z := by
          apply Finset.sum_le_sum
          intro z _
          refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum (fun x5 _ => ?_))
          refine le_trans Finset.card_image_le ?_
          rw [ChainGraph.indeg, card_in_eq]
      _ = ∑ z, (G.endX dom z).card * G.indeg z := by
          simp only [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ z, 2 * (w * w) * G.indeg z :=
          Finset.sum_le_sum (fun z _ => Nat.mul_le_mul_right _ (G.card_endX_le dom hdom hrel z))
      _ = 2 * (w * w) * G.E.card := by rw [← Finset.mul_sum, G.sum_indeg]
      _ = 2 * w ^ 2 * G.E.card := by ring
  calc (G.openTriples pos).card ≤ (Finset.univ.biUnion perV ∪ OE).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.biUnion perV).card + OE.card := Finset.card_union_le _ _
    _ ≤ 2 * w ^ 3 * G.E.card + 2 * w ^ 2 * G.E.card := Nat.add_le_add hI hE

end Counts

end ChainGraph

end BaseMonoidLattice
