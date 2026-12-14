/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.RunTypeTwo
public import BaseMonoidLattice.RunCharges

/-!
# The `Shape2233` classes of ten-cycles

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`, here `N w^4`. A `Shape2233` class read from `p` has run valleys `a` at `p`,
`b` at `p + 2`, `s` at `p + 4` and `m` at `p + 7`. Its cycles of type one, whose arc set over
`[0, 2)` is left-fat and over `[2, 4)` right-fat, have a value with no rank
(`exists_typeOne_value`). The others have their arc set over `[0, 2)` not left-fat, or left-fat
with their arc set over `[2, 4)` not right-fat. For each kind, under the rank `runRank10`, those
whose top among `a`, `s` and `m` is `m` are valued by the far plan's charge
(`exists_runFarTop_value`), and those whose top is `s` or `a` by a plan whose window through `b`
is glued from the run's two windows (`exists_runSTop_value`, `exists_runATop_value`): the middles
`b` number at most one per class per arc set on their thin side, and Lemma A over the thin
compositions charges the side across the glued window. The values sum to one of every cycle of the
class, of size `shape2233Bound`, which is `O(w^4 N)` (`exists_shape2233_class_value`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

section Sums

variable {V : Type*} [LinearOrder V] [Fintype V] {k : ℕ} [NeZero k]

/-- Values of the cycles meeting two predicates never met together sum to a value of the cycles
meeting either. -/
theorem exists_add_filter {dom : V → ZMod k} {A : Finset (V × V)}
    (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) {P Q : (ZMod k → V) → Prop} [DecidablePred P]
    [DecidablePred Q] {t1 t2 : FVal (V × V)} (hv1 : t1.Valid (fun e : V × V => dom e.1))
    (hv2 : t2.Valid (fun e : V × V => dom e.1))
    (he1 : t1.exp = ((cycles dom A).filter P).image tupleSet)
    (he2 : t2.exp = ((cycles dom A).filter Q).image tupleSet)
    (hPQ : ∀ x ∈ cycles dom A, P x → ¬ Q x) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom A).filter (fun x => P x ∨ Q x)).image tupleSet ∧
      t.size ≤ t1.size + t2.size + 1 := by
  have hdisj : Disjoint t1.exp t2.exp := by
    rw [he1, he2, Finset.disjoint_left]
    intro X hX hX'
    obtain ⟨x, hxP, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨x', hx'Q, hxx⟩ := Finset.mem_image.mp hX'
    obtain ⟨hx, hP⟩ := Finset.mem_filter.mp hxP
    obtain ⟨hx', hQ⟩ := Finset.mem_filter.mp hx'Q
    have heq : x' = x := tupleSet_injOn hA hx' hx hxx
    rw [heq] at hQ
    exact hPQ x hx hP hQ
  refine ⟨FVal.add t1 t2, FVal.valid_add.mpr ⟨hv1, hv2, hdisj⟩, ?_, ?_⟩
  · rw [FVal.exp_add, he1, he2, Finset.filter_or, Finset.image_union]
  · have := FVal.size_add_le t1 t2
    omega

/-- A cycle's values at three distinct positions have exactly one top, so values of the cycles
meeting a predicate with each top sum to a value of all the cycles meeting it. -/
theorem exists_sum_tops_filter {dom : V → ZMod k} {A : Finset (V × V)}
    (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) (deg : V → ℕ) {a b c : ZMod k} (hab : a ≠ b)
    (hbc : b ≠ c) (hca : c ≠ a) (Ψ : (ZMod k → V) → Prop) [DecidablePred Ψ]
    {t0 t1 t2 : FVal (V × V)}
    (hv0 : t0.Valid (fun e : V × V => dom e.1)) (hv1 : t1.Valid (fun e : V × V => dom e.1))
    (hv2 : t2.Valid (fun e : V × V => dom e.1))
    (he0 : t0.exp = ((cycles dom A).filter
      (fun x => (Below deg (x b) (x a) ∧ Below deg (x c) (x a)) ∧ Ψ x)).image tupleSet)
    (he1 : t1.exp = ((cycles dom A).filter
      (fun x => (Below deg (x c) (x b) ∧ Below deg (x a) (x b)) ∧ Ψ x)).image tupleSet)
    (he2 : t2.exp = ((cycles dom A).filter
      (fun x => (Below deg (x a) (x c) ∧ Below deg (x b) (x c)) ∧ Ψ x)).image tupleSet) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom A).filter Ψ).image tupleSet ∧
      t.size ≤ t0.size + t1.size + t2.size + 2 := by
  have hdist : ∀ x ∈ cycles dom A, ∀ i j : ZMod k, i ≠ j → x i ≠ x j := by
    intro x hx i j hij h
    have hd := dom_of_mem_cycles hA hx
    exact hij ((hd i).symm.trans (by rw [h, hd j]))
  obtain ⟨t01, hv01, he01, hs01⟩ := exists_add_filter hA hv0 hv1 he0 he1
    (fun x _ h0 h1 => below_asymm h0.1.1 h1.1.2)
  obtain ⟨t, hv, he, hs⟩ := exists_add_filter hA hv01 hv2 he01 he2
    (fun x _ h01 h2 => by
      rcases h01 with h0 | h1
      · exact below_asymm h0.1.2 h2.1.1
      · exact below_asymm h1.1.1 h2.1.2)
  refine ⟨t, hv, ?_, by omega⟩
  rw [he]
  congr 1
  apply Finset.filter_congr
  intro x hx
  constructor
  · rintro ((h | h) | h)
    · exact h.2
    · exact h.2
    · exact h.2
  · intro hΨ
    rcases below_total deg (hdist x hx b a hab.symm) with hba | hab'
    · rcases below_total deg (hdist x hx c a hca) with hca' | hac
      · exact Or.inl (Or.inl ⟨⟨hba, hca'⟩, hΨ⟩)
      · exact Or.inr ⟨⟨hac, below_trans hba hac⟩, hΨ⟩
    · rcases below_total deg (hdist x hx c b hbc.symm) with hcb | hbc'
      · exact Or.inl (Or.inr ⟨⟨hcb, hab'⟩, hΨ⟩)
      · exact Or.inr ⟨⟨below_trans hab' hbc', hbc'⟩, hΨ⟩

end Sums

section RunPred

variable {V : Type*}

/-- On a run plan's windows: `ψL` over window `0` and `ψR` over window `1`. -/
def runPred (ψL ψR : Finset (V × V) → Prop) (t : ZMod 4) (X : Finset (V × V)) : Prop :=
  (t = 0 → ψL X) ∧ (t = 1 → ψR X)

instance (ψL ψR : Finset (V × V) → Prop) [DecidablePred ψL] [DecidablePred ψR] (t : ZMod 4) :
    DecidablePred (runPred ψL ψR t) := fun X => by
  unfold runPred
  infer_instance

lemma runPred_zero {ψL ψR : Finset (V × V) → Prop} {X : Finset (V × V)} :
    runPred ψL ψR 0 X ↔ ψL X :=
  ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, fun h' => absurd h' (by decide)⟩⟩

lemma runPred_one {ψL ψR : Finset (V × V) → Prop} {X : Finset (V × V)} :
    runPred ψL ψR 1 X ↔ ψR X :=
  ⟨fun h => h.2 rfl, fun h => ⟨fun h' => absurd h' (by decide), fun _ => h⟩⟩

end RunPred

section Plans

variable {k : ℕ} [NeZero k]

/-- The plan cut at `p + 4`, `p + 7`, `p + 9` and `p`. -/
noncomputable def sPlan10 (hk10 : k = 10) (p : ZMod k) : CutPlan k 4 :=
  mirPlan (p + 4) (show (0 : ℕ) < 3 by norm_num) (show (0 : ℕ) < 2 by norm_num)
    (show (0 : ℕ) < 1 by norm_num) (by omega)

/-- The plan cut at `p`, `p + 4`, `p + 5` and `p + 7`. -/
noncomputable def aPlan10 (hk10 : k = 10) (p : ZMod k) : CutPlan k 4 :=
  mirPlan p (show (0 : ℕ) < 4 by norm_num) (show (0 : ℕ) < 1 by norm_num)
    (show (0 : ℕ) < 2 by norm_num) (by omega)

/-- The cuts and lengths of the plan cut at `p + 4`. -/
lemma sPlan10_facts (hk10 : k = 10) (p : ZMod k) :
    (sPlan10 hk10 p).c 0 = p + 4 ∧ (sPlan10 hk10 p).c 1 = p + 7 ∧
    (sPlan10 hk10 p).c 2 = p + 9 ∧ (sPlan10 hk10 p).c 3 = p ∧
    (sPlan10 hk10 p).len 0 = 3 ∧ (sPlan10 hk10 p).len 1 = 2 ∧
    (sPlan10 hk10 p).len 2 = 1 ∧ (sPlan10 hk10 p).len 3 = 4 := by
  have h10 : ((10 : ℕ) : ZMod k) = 0 := by
    subst hk10
    exact ZMod.natCast_self 10
  push_cast at h10
  refine ⟨mirPlan_c0, ?_, ?_, ?_, mirPlan_len0, mirPlan_len1, mirPlan_len2, ?_⟩
  · rw [sPlan10, mirPlan_c1]
    push_cast
    ring
  · rw [sPlan10, mirPlan_c2]
    push_cast
    ring
  · rw [sPlan10, mirPlan_c3]
    push_cast
    linear_combination h10
  · rw [sPlan10, mirPlan_len3]
    omega

/-- The cuts and lengths of the plan cut at `p`, `p + 4`, `p + 5` and `p + 7`. -/
lemma aPlan10_facts (hk10 : k = 10) (p : ZMod k) :
    (aPlan10 hk10 p).c 0 = p ∧ (aPlan10 hk10 p).c 1 = p + 4 ∧
    (aPlan10 hk10 p).c 2 = p + 5 ∧ (aPlan10 hk10 p).c 3 = p + 7 ∧
    (aPlan10 hk10 p).len 0 = 4 ∧ (aPlan10 hk10 p).len 1 = 1 ∧
    (aPlan10 hk10 p).len 2 = 2 ∧ (aPlan10 hk10 p).len 3 = 3 := by
  refine ⟨mirPlan_c0, ?_, ?_, ?_, mirPlan_len0, mirPlan_len1, mirPlan_len2, ?_⟩
  · rw [aPlan10, mirPlan_c1]
    norm_num
  · rw [aPlan10, mirPlan_c2]
    norm_num
  · rw [aPlan10, mirPlan_c3]
    norm_num
  · rw [aPlan10, mirPlan_len3]
    omega

end Plans

/-- The classes of a window `l` long under chains and run labels number `(16 w)^l`. -/
lemma card_runClass (w l : ℕ) :
    Fintype.card (Fin l → Fin w × (Bool × Bool × Bool × Bool)) = (16 * w) ^ l := by
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  simp only [Fintype.card_prod, Fintype.card_bool]
  ring

/-- A sum of quotients by `D` is at most `B` when the sum is at most `D B`. -/
lemma sum_div_le_of_sum_le {ι : Type*} (X : Finset ι) (f : ι → ℕ) {D B : ℕ}
    (h : ∑ v ∈ X, f v ≤ D * B) : ∑ v ∈ X, f v / D ≤ B := by
  rcases Nat.eq_zero_or_pos D with hD | hD
  · simp [hD]
  · have h' : (∑ v ∈ X, f v / D) * D ≤ B * D := by
      rw [Finset.sum_mul, mul_comm B D]
      exact (Finset.sum_le_sum fun v _ => Nat.div_mul_le_self (f v) D).trans h
    exact Nat.le_of_mul_le_mul_right h' hD

section Tops

variable {V : Type*} [LinearOrder V] [Fintype V] {k w : ℕ} [NeZero k]

/-- The bound of the two-step paths on either side of a run top. -/
def runTopB (w T n : ℕ) : ℕ :=
  65536 * (w ^ 4 * (T + n + n)) + (16 * w) ^ 2 * (16 * w) ^ 2 * (2 * T)

omit [Fintype V] [NeZero k] in
/-- A window at most three long carries at most `(4 w)^2 |A|` arc sets when it carries at most
`(4 w)^(l - 1) |A|`. -/
lemma pow_mul_le_sq_mul (G : ChainGraph V (ZMod k) w) {A : Finset (V × V)}
    {l : ℕ} (hl : l ≤ 3) : (4 * w) ^ (l - 1) * A.card ≤ (4 * w) ^ 2 * A.card := by
  rcases Nat.eq_zero_or_pos A.card with h0 | hApos
  · rw [h0, mul_zero, mul_zero]
  · obtain ⟨e0, he0⟩ := Finset.card_pos.mp hApos
    have hw : 1 ≤ 4 * w := by
      have := (G.chainOf e0).pos
      omega
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hw (by omega))

/-- The run's windows `[0, 2)` and `[2, 4)` of a `Shape2233` class carry at most `(4 w)^2 |A|` arc
sets each, and their classes of chains and run labels are chains. -/
lemma run_windows_facts (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hrel : ∀ e ∈ G.E, G.rel e = dom e.1) (hk10 : k = 10) (ε : ZMod k → Bool × Bool)
    (p : ZMod k) (hs : Shape2233 ε p) :
    (arcsOver dom (runPlan10 hk10 p) (aloneSet G dom ε) 0).card ≤
        (4 * w) ^ 2 * (aloneSet G dom ε).card ∧
      (arcsOver dom (runPlan10 hk10 p) (aloneSet G dom ε) 1).card ≤
        (4 * w) ^ 2 * (aloneSet G dom ε).card ∧
      (∀ σ, IsChain' (chainClass G dom (runPlan10 hk10 p) (aloneSet G dom ε) (runLabel G) 0 σ)) ∧
      ∀ σ, IsChain' (chainClass G dom (runPlan10 hk10 p) (aloneSet G dom ε) (runLabel G)
        (0 + 1) σ) := by
  obtain ⟨hf0, hf1, -, -, -, -⟩ := hs
  have hAE : aloneSet G dom ε ⊆ G.E := aloneSet_subset ε
  obtain ⟨hR0, hR1, hRl0, hRl1, -⟩ := runPlans_facts hk10 p
  have h01 : (0 : ZMod 4) + 1 = 1 := by decide
  refine ⟨?_, ?_, fun σ => ?_, fun σ => ?_⟩
  · have h := card_arcsOver_le_of_freeOn_exp G dom ε (runPlan10 hk10 p) 0 p 0
      (by rw [hR0]; simp) (by rw [hRl0]; exact hf0)
    rw [hRl0] at h
    exact h.trans (pow_mul_le_sq_mul G (by norm_num))
  · have h := card_arcsOver_le_of_freeOn_exp G dom ε (runPlan10 hk10 p) 1 p 2 hR1
      (by rw [hRl1]; exact hf1)
    rw [hRl1] at h
    exact h.trans (pow_mul_le_sq_mul G (by norm_num))
  · exact isChain_chainClass_runLabel G dom hrel ε (runPlan10 hk10 p) 0 p 0 (by rw [hR0]; simp)
      (by rw [hRl0]; exact hf0) σ
  · exact isChain_chainClass_runLabel G dom hrel ε (runPlan10 hk10 p) (0 + 1) p 2
      (by rw [h01, hR1]) (by rw [h01, hRl1]; exact hf1) σ

open Classical in
/-- The cycles of a `Shape2233` class read from `p` whose values at `p + 7` and `p` rank below
their value at `p + 4`, and whose arc sets over `[0, 2)` and `[2, 4)` meet predicates `ψL` and `ψR`
never met by a left-fat and a right-fat arc set together, have a value of size at most
`compBound k ((4 w)^2 |A|) Tri B B`, `B = runTopB w T |A|`, under a rank at least the degree with
the top-`s` plan's charge fact. -/
theorem exists_runSTop_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk10 : k = 10) (ε : ZMod k → Bool × Bool) (p : ZMod k) (hs : Shape2233 ε p)
    (ψL ψR : Finset (V × V) → Prop)
    (hψ : ∀ X Y, ψL X → ψR Y →
      ¬ (LFat G dom (runPlan10 hk10 p) (aloneSet G dom ε) (runLabel G) 0 X ∧
        RFat G dom (runPlan10 hk10 p) (aloneSet G dom ε) (runLabel G) 1 Y))
    {Tri : ℕ} (hTri : ∑ q : V × V, (midSet dom (aloneSet G dom ε) (runPlan10 hk10 p)
      (runPred ψL ψR) q.1 q.2).card ≤ Tri)
    (τ : V → ℕ) {T : ℕ} (hT : ∀ X : Finset V, ∑ v ∈ X, τ v ≤ T) (hτ : ∀ v, G.deg v ≤ τ v)
    (hout_div : ∀ v, (outOf (winPairs dom (sPlan10 hk10 p) (aloneSet G dom ε) 1) v).card /
      w ^ ((sPlan10 hk10 p).len 1 - 1) ≤ τ v) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        (Below τ (x (p + 7)) (x (p + 4)) ∧ Below τ (x p) (x (p + 4))) ∧
          ψL (arcOf dom (runPlan10 hk10 p) x 0) ∧ ψR (arcOf dom (runPlan10 hk10 p) x 1))).image
        tupleSet ∧
      t.size ≤ compBound k ((4 * w) ^ 2 * (aloneSet G dom ε).card) Tri
        (runTopB w T (aloneSet G dom ε).card) (runTopB w T (aloneSet G dom ε).card) := by
  have hAE : aloneSet G dom ε ⊆ G.E := aloneSet_subset ε
  have hA : ∀ e ∈ aloneSet G dom ε, dom e.2 = dom e.1 + 1 := fun e he => hdom e (hAE he)
  obtain ⟨hR0b, hR1b, hC0, hC1⟩ := run_windows_facts G dom hrel hk10 ε p hs
  obtain ⟨-, -, hf2, hf3, -, -⟩ := hs
  obtain ⟨hR0, -, hRl0, hRl1, -⟩ := runPlans_facts hk10 p
  obtain ⟨hP0, hP1, hP2, hP3, hPl0, hPl1, hPl2, hPl3⟩ := sPlan10_facts hk10 p
  have h01 : (0 : ZMod 4) + 1 = 1 := by decide
  have hc : (sPlan10 hk10 p).c 3 = (runPlan10 hk10 p).c 0 := hP3.trans hR0.symm
  have hl : (sPlan10 hk10 p).len 3 = (runPlan10 hk10 p).len 0 + (runPlan10 hk10 p).len 1 := by
    rw [hPl3, hRl0, hRl1]
  have hψ' : ∀ X Y, runPred ψL ψR 0 X → runPred ψL ψR 1 Y →
      ¬ (LFat G dom (runPlan10 hk10 p) (aloneSet G dom ε) (runLabel G) 0 X ∧
        RFat G dom (runPlan10 hk10 p) (aloneSet G dom ε) (runLabel G) (0 + 1) Y) := by
    intro X Y hX hY
    rw [h01]
    exact hψ X Y (runPred_zero.mp hX) (runPred_one.mp hY)
  have hU : ∀ t, t ≠ 3 → (arcsOver dom (sPlan10 hk10 p) (aloneSet G dom ε) t).card ≤
      (4 * w) ^ 2 * (aloneSet G dom ε).card := by
    intro t ht
    have hle : ∀ (o l : ℕ), (sPlan10 hk10 p).c t = p + (o : ZMod k) →
        (sPlan10 hk10 p).len t = l → l ≤ 3 → FreeOn ε p o (o + l) →
        (arcsOver dom (sPlan10 hk10 p) (aloneSet G dom ε) t).card ≤
          (4 * w) ^ 2 * (aloneSet G dom ε).card := by
      intro o l hco hlo hl3 hfo
      have h := card_arcsOver_le_of_freeOn_exp G dom ε (sPlan10 hk10 p) t p o hco
        (by rw [hlo]; exact hfo)
      rw [hlo] at h
      exact h.trans (pow_mul_le_sq_mul G hl3)
    fin_cases t
    · exact hle 4 3 (hP0.trans (by norm_num)) hPl0 (by norm_num) hf2
    · refine hle 7 2 (hP1.trans (by norm_num)) hPl1 (by norm_num) ?_
      intro a b h1 h2 h3
      exact hf3 a b h1 h2 (by omega)
    · refine hle 9 1 (hP2.trans (by norm_num)) hPl2 (by norm_num) ?_
      intro a b h1 h2 h3
      exact hf3 a b (by omega) h2 (by omega)
    · exact (ht rfl).elim
  have hE'C : topE (centerF dom (sPlan10 hk10 p) (aloneSet G dom ε)
      (compPred dom (runPlan10 hk10 p) 3 (runPred ψL ψR))) (cdom dom (sPlan10 hk10 p)) τ ⊆
      centerE dom (sPlan10 hk10 p) (aloneSet G dom ε) := topE_subset.trans centerF_subset
  have hp0 : (pathsFrom (topE (centerF dom (sPlan10 hk10 p) (aloneSet G dom ε)
      (compPred dom (runPlan10 hk10 p) 3 (runPred ψL ψR))) (cdom dom (sPlan10 hk10 p)) τ)
      (cdom dom (sPlan10 hk10 p)) 0).card ≤ runTopB w T (aloneSet G dom ε).card := by
    have hf1' : FreeOn ε p 7 (7 + (sPlan10 hk10 p).len 1) := by
      rw [hPl1]
      intro a b h1 h2 h3
      exact hf3 a b h1 h2 (by omega)
    have h := card_pathsFrom_top_le G dom hdom hrel ε (sPlan10 hk10 p) p (o0 := 4) (o1 := 7)
      (hP0.trans (by norm_num)) (by rw [hPl0]; exact hf2) (hP1.trans (by norm_num)) hf1'
      (L := 3) (e := 4) hPl0.le (hPl1.le.trans (by norm_num)) (by omega) τ hT hout_div _ hE'C
      (fun x hx hx0 => (Finset.mem_filter.mp hx).2.1 hx0)
    have h' : 16 ^ 3 * 4 ^ (3 - 1) * (w ^ 4 * (T + (aloneSet G dom ε).card +
        (aloneSet G dom ε).card)) =
        65536 * (w ^ 4 * (T + (aloneSet G dom ε).card + (aloneSet G dom ε).card)) := by norm_num
    unfold runTopB
    omega
  have hp2 : (pathsFrom (topE (centerF dom (sPlan10 hk10 p) (aloneSet G dom ε)
      (compPred dom (runPlan10 hk10 p) 3 (runPred ψL ψR))) (cdom dom (sPlan10 hk10 p)) τ)
      (cdom dom (sPlan10 hk10 p)) 2).card ≤ runTopB w T (aloneSet G dom ε).card := by
    have h := card_pathsFrom_two_glued_le G dom hdom (aloneSet G dom ε) hAE (sPlan10 hk10 p)
      (runPlan10 hk10 p) hc hl hPl2 (runPred ψL ψR) hψ' hC0 hC1 τ hT hτ
    rw [card_runClass, card_runClass, h01, hRl0, hRl1] at h
    unfold runTopB
    omega
  obtain ⟨t, hv, hex, hsz⟩ := exists_compTop_value hA (sPlan10 hk10 p) (runPlan10 hk10 p) hc hl
    (runPred ψL ψR) τ hU hR0b hR1b hTri hp0 hp2
  refine ⟨t, hv, ?_, hsz⟩
  rw [hex, hP0, hP1, hP3]
  congr 1
  apply Finset.filter_congr
  intro x _
  rw [runPred_zero, runPred_one]

open Classical in
/-- The cycles of a `Shape2233` class read from `p` whose values at `p + 4` and `p + 7` rank below
their value at `p`, and whose arc sets over `[0, 2)` and `[2, 4)` meet predicates `ψL` and `ψR`
never met by a left-fat and a right-fat arc set together, have a value of size at most
`compBound k ((4 w)^2 |A|) Tri B B`, `B = runTopB w T |A|`, under a rank at least the degree with
the top-`a` plan's charge fact. -/
theorem exists_runATop_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk10 : k = 10) (ε : ZMod k → Bool × Bool) (p : ZMod k) (hs : Shape2233 ε p)
    (ψL ψR : Finset (V × V) → Prop)
    (hψ : ∀ X Y, ψL X → ψR Y →
      ¬ (LFat G dom (runPlan10 hk10 p) (aloneSet G dom ε) (runLabel G) 0 X ∧
        RFat G dom (runPlan10 hk10 p) (aloneSet G dom ε) (runLabel G) 1 Y))
    {Tri : ℕ} (hTri : ∑ q : V × V, (midSet dom (aloneSet G dom ε) (runPlan10 hk10 p)
      (runPred ψL ψR) q.1 q.2).card ≤ Tri)
    (τ : V → ℕ) {T : ℕ} (hT : ∀ X : Finset V, ∑ v ∈ X, τ v ≤ T) (hτ : ∀ v, G.deg v ≤ τ v)
    (hin_div : ∀ v, (inTo (winPairs dom (aPlan10 hk10 p) (aloneSet G dom ε) 2) v).card /
      w ^ ((aPlan10 hk10 p).len 2 - 1) ≤ τ v) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        (Below τ (x (p + 4)) (x p) ∧ Below τ (x (p + 7)) (x p)) ∧
          ψL (arcOf dom (runPlan10 hk10 p) x 0) ∧ ψR (arcOf dom (runPlan10 hk10 p) x 1))).image
        tupleSet ∧
      t.size ≤ compBound k ((4 * w) ^ 2 * (aloneSet G dom ε).card) Tri
        (runTopB w T (aloneSet G dom ε).card) (runTopB w T (aloneSet G dom ε).card) := by
  have hAE : aloneSet G dom ε ⊆ G.E := aloneSet_subset ε
  have hA : ∀ e ∈ aloneSet G dom ε, dom e.2 = dom e.1 + 1 := fun e he => hdom e (hAE he)
  obtain ⟨hR0b, hR1b, hC0, hC1⟩ := run_windows_facts G dom hrel hk10 ε p hs
  obtain ⟨-, -, hf2, hf3, -, -⟩ := hs
  obtain ⟨hR0, -, hRl0, hRl1, -⟩ := runPlans_facts hk10 p
  obtain ⟨hP0, hP1, hP2, hP3, hPl0, hPl1, hPl2, hPl3⟩ := aPlan10_facts hk10 p
  have h01 : (0 : ZMod 4) + 1 = 1 := by decide
  have hc : (aPlan10 hk10 p).c 0 = (runPlan10 hk10 p).c 0 := hP0.trans hR0.symm
  have hl : (aPlan10 hk10 p).len 0 = (runPlan10 hk10 p).len 0 + (runPlan10 hk10 p).len 1 := by
    rw [hPl0, hRl0, hRl1]
  have hψ' : ∀ X Y, runPred ψL ψR 0 X → runPred ψL ψR 1 Y →
      ¬ (LFat G dom (runPlan10 hk10 p) (aloneSet G dom ε) (runLabel G) 0 X ∧
        RFat G dom (runPlan10 hk10 p) (aloneSet G dom ε) (runLabel G) (0 + 1) Y) := by
    intro X Y hX hY
    rw [h01]
    exact hψ X Y (runPred_zero.mp hX) (runPred_one.mp hY)
  have hU : ∀ t, t ≠ 0 → (arcsOver dom (aPlan10 hk10 p) (aloneSet G dom ε) t).card ≤
      (4 * w) ^ 2 * (aloneSet G dom ε).card := by
    intro t ht
    have hle : ∀ (o l : ℕ), (aPlan10 hk10 p).c t = p + (o : ZMod k) →
        (aPlan10 hk10 p).len t = l → l ≤ 3 → FreeOn ε p o (o + l) →
        (arcsOver dom (aPlan10 hk10 p) (aloneSet G dom ε) t).card ≤
          (4 * w) ^ 2 * (aloneSet G dom ε).card := by
      intro o l hco hlo hl3 hfo
      have h := card_arcsOver_le_of_freeOn_exp G dom ε (aPlan10 hk10 p) t p o hco
        (by rw [hlo]; exact hfo)
      rw [hlo] at h
      exact h.trans (pow_mul_le_sq_mul G hl3)
    fin_cases t
    · exact (ht rfl).elim
    · refine hle 4 1 (hP1.trans (by norm_num)) hPl1 (by norm_num) ?_
      intro a b h1 h2 h3
      exact hf2 a b h1 h2 (by omega)
    · refine hle 5 2 (hP2.trans (by norm_num)) hPl2 (by norm_num) ?_
      intro a b h1 h2 h3
      exact hf2 a b (by omega) h2 (by omega)
    · exact hle 7 3 (hP3.trans (by norm_num)) hPl3 (by norm_num) hf3
  have hE'C : topE (centerF dom (aPlan10 hk10 p) (aloneSet G dom ε)
      (compPred dom (runPlan10 hk10 p) 0 (runPred ψL ψR))) (cdom dom (aPlan10 hk10 p)) τ ⊆
      centerE dom (aPlan10 hk10 p) (aloneSet G dom ε) := topE_subset.trans centerF_subset
  have hp0 : (pathsFrom (topE (centerF dom (aPlan10 hk10 p) (aloneSet G dom ε)
      (compPred dom (runPlan10 hk10 p) 0 (runPred ψL ψR))) (cdom dom (aPlan10 hk10 p)) τ)
      (cdom dom (aPlan10 hk10 p)) 0).card ≤ runTopB w T (aloneSet G dom ε).card := by
    have h := card_pathsFrom_zero_glued_le G dom hdom (aloneSet G dom ε) hAE (aPlan10 hk10 p)
      (runPlan10 hk10 p) hc hl hPl1 (runPred ψL ψR) hψ' hC0 hC1 τ hT hτ
    rw [card_runClass, card_runClass, h01, hRl0, hRl1] at h
    unfold runTopB
    omega
  have hp2 : (pathsFrom (topE (centerF dom (aPlan10 hk10 p) (aloneSet G dom ε)
      (compPred dom (runPlan10 hk10 p) 0 (runPred ψL ψR))) (cdom dom (aPlan10 hk10 p)) τ)
      (cdom dom (aPlan10 hk10 p)) 2).card ≤ runTopB w T (aloneSet G dom ε).card := by
    have hf2' : FreeOn ε p 5 (5 + (aPlan10 hk10 p).len 2) := by
      rw [hPl2]
      intro a b h1 h2 h3
      exact hf2 a b (by omega) h2 (by omega)
    have h := card_pathsFrom_top_three_le G dom hdom hrel ε (aPlan10 hk10 p) p (o3 := 7)
      (o2 := 5) (hP3.trans (by norm_num)) (by rw [hPl3]; exact hf3) (hP2.trans (by norm_num))
      hf2' (L := 3) (e := 4) hPl3.le (hPl2.le.trans (by norm_num)) (by omega) τ hT hin_div _
      hE'C (fun x hx hx3 => (Finset.mem_filter.mp hx).2.2 hx3)
    have h' : 16 ^ 3 * 4 ^ (3 - 1) * (w ^ 4 * (T + (aloneSet G dom ε).card +
        (aloneSet G dom ε).card)) =
        65536 * (w ^ 4 * (T + (aloneSet G dom ε).card + (aloneSet G dom ε).card)) := by norm_num
    unfold runTopB
    omega
  obtain ⟨t, hv, hex, hsz⟩ := exists_compTop_value hA (aPlan10 hk10 p) (runPlan10 hk10 p) hc hl
    (runPred ψL ψR) τ hU hR0b hR1b hTri hp0 hp2
  refine ⟨t, hv, ?_, hsz⟩
  rw [hex, hP0, hP1, hP3]
  congr 1
  apply Finset.filter_congr
  intro x _
  rw [runPred_zero, runPred_one]

end Tops

section Rank

variable {V : Type*} [LinearOrder V] [Fintype V] {k w : ℕ} [NeZero k]

/-- The rank of a `Shape2233` class: the plan rank over the far plan, plus a value's pairs out over
the top-`s` plan's window `1` and in over the top-`a` plan's window `2`, each divided by `w` to the
window's length less one. -/
noncomputable def runRank10 (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (A : Finset (V × V)) (hk10 : k = 10) (p : ZMod k) (v : V) : ℕ :=
  planRank G dom A ![farPlan10 hk10 p] v +
    (outOf (winPairs dom (sPlan10 hk10 p) A 1) v).card / w ^ ((sPlan10 hk10 p).len 1 - 1) +
    (inTo (winPairs dom (aPlan10 hk10 p) A 2) v).card / w ^ ((aPlan10 hk10 p).len 2 - 1)

/-- The bound of the rank's sums for `N` tuples of which `n` are alone. -/
def runRankBound (N n : ℕ) : ℕ := 2 * N + 128 * 1 * n + 8 * n + 8 * n

lemma planRank_le_runRank10 (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (A : Finset (V × V)) (hk10 : k = 10) (p : ZMod k) (v : V) :
    planRank G dom A ![farPlan10 hk10 p] v ≤ runRank10 G dom A hk10 p v := by
  unfold runRank10
  exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

/-- The rank's charge facts: the degree, the far plan's pairs out over window `1` and in over window
`2`, the top-`s` plan's pairs out over window `1`, and the top-`a` plan's pairs in over window `2`,
each divided by `w` to the window's length less one. -/
lemma runRank10_facts (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k) (A : Finset (V × V))
    (hk10 : k = 10) (p : ZMod k) :
    (∀ v, G.deg v ≤ runRank10 G dom A hk10 p v) ∧
    (∀ v, (outOf (winPairs dom (farPlan10 hk10 p) A 1) v).card /
      w ^ ((farPlan10 hk10 p).len 1 - 1) ≤ runRank10 G dom A hk10 p v) ∧
    (∀ v, (inTo (winPairs dom (farPlan10 hk10 p) A 2) v).card /
      w ^ ((farPlan10 hk10 p).len 2 - 1) ≤ runRank10 G dom A hk10 p v) ∧
    (∀ v, (outOf (winPairs dom (sPlan10 hk10 p) A 1) v).card /
      w ^ ((sPlan10 hk10 p).len 1 - 1) ≤ runRank10 G dom A hk10 p v) ∧
    (∀ v, (inTo (winPairs dom (aPlan10 hk10 p) A 2) v).card /
      w ^ ((aPlan10 hk10 p).len 2 - 1) ≤ runRank10 G dom A hk10 p v) := by
  refine ⟨fun v => (deg_le_planRank G dom A ![farPlan10 hk10 p] v).trans
      (planRank_le_runRank10 G dom A hk10 p v),
    fun v => (out_div_le_planRank G dom A ![farPlan10 hk10 p] 0 1 v).trans
      (planRank_le_runRank10 G dom A hk10 p v),
    fun v => (in_div_le_planRank G dom A ![farPlan10 hk10 p] 0 2 v).trans
      (planRank_le_runRank10 G dom A hk10 p v), fun v => ?_, fun v => ?_⟩
  · unfold runRank10
    exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  · unfold runRank10
    exact Nat.le_add_left _ _

/-- In a `Shape2233` class the rank sums over any values to at most `runRankBound |E| |A|`. -/
theorem sum_runRank10_le (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hk10 : k = 10) (ε : ZMod k → Bool × Bool)
    (p : ZMod k) (hs : Shape2233 ε p) (X : Finset V) :
    ∑ v ∈ X, runRank10 G dom (aloneSet G dom ε) hk10 p v ≤
      runRankBound G.E.card (aloneSet G dom ε).card := by
  have hAE : aloneSet G dom ε ⊆ G.E := aloneSet_subset ε
  have hA : ∀ e ∈ aloneSet G dom ε, dom e.2 = dom e.1 + 1 := fun e he => hdom e (hAE he)
  obtain ⟨hfree, hlen, -, -⟩ := farPlan10_free hk10 hs
  obtain ⟨-, -, hf2, hf3, -, -⟩ := hs
  obtain ⟨-, hS1, -, -, -, hSl1, -, -⟩ := sPlan10_facts hk10 p
  obtain ⟨-, -, hA2, -, -, -, hAl2, -⟩ := aPlan10_facts hk10 p
  have hW : ∀ (i : Fin 1) (t : ZMod 4),
      (winPairs dom (![farPlan10 hk10 p] i) (aloneSet G dom ε) t).card ≤
        w ^ ((![farPlan10 hk10 p] i).len t - 1) * (16 * (aloneSet G dom ε).card) := by
    intro i t
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    change (winPairs dom (farPlan10 hk10 p) (aloneSet G dom ε) t).card ≤
      w ^ ((farPlan10 hk10 p).len t - 1) * (16 * (aloneSet G dom ε).card)
    obtain ⟨o, hco, hfo⟩ := hfree t
    have h1 := card_winPairs_le (farPlan10 hk10 p) hA t
    have h2 := card_arcsOver_le_of_freeOn_exp G dom ε (farPlan10 hk10 p) t p o hco hfo
    have hl := hlen t
    have h4 : 4 ^ ((farPlan10 hk10 p).len t - 1) ≤ 16 :=
      (Nat.pow_le_pow_right (by norm_num) (by omega : (farPlan10 hk10 p).len t - 1 ≤ 2)).trans
        (by norm_num)
    calc (winPairs dom (farPlan10 hk10 p) (aloneSet G dom ε) t).card
        ≤ (4 * w) ^ ((farPlan10 hk10 p).len t - 1) * (aloneSet G dom ε).card := h1.trans h2
      _ = 4 ^ ((farPlan10 hk10 p).len t - 1) *
            (w ^ ((farPlan10 hk10 p).len t - 1) * (aloneSet G dom ε).card) := by
          rw [mul_pow, mul_assoc]
      _ ≤ 16 * (w ^ ((farPlan10 hk10 p).len t - 1) * (aloneSet G dom ε).card) :=
          Nat.mul_le_mul_right _ h4
      _ = w ^ ((farPlan10 hk10 p).len t - 1) * (16 * (aloneSet G dom ε).card) := by ring
  have h1 := sum_planRank_le G dom (aloneSet G dom ε) ![farPlan10 hk10 p] hW X
  have h2 : ∑ v ∈ X, (outOf (winPairs dom (sPlan10 hk10 p) (aloneSet G dom ε) 1) v).card /
      w ^ ((sPlan10 hk10 p).len 1 - 1) ≤ 8 * (aloneSet G dom ε).card := by
    apply sum_div_le_of_sum_le
    have hp1 : (sPlan10 hk10 p).len 1 - 1 = 1 := by rw [hSl1]
    have hw1 := card_winPairs_le (sPlan10 hk10 p) hA 1
    have hw2 := card_arcsOver_le_of_freeOn_exp G dom ε (sPlan10 hk10 p) 1 p 7
      (hS1.trans (by norm_num)) (by
        rw [hSl1]
        intro a b h1 h2 h3
        exact hf3 a b h1 h2 (by omega))
    have hsum := sum_card_outOf_add_inTo_le
      (winPairs dom (sPlan10 hk10 p) (aloneSet G dom ε) 1) X
    rw [hp1, pow_one] at hw2 ⊢
    calc ∑ v ∈ X, (outOf (winPairs dom (sPlan10 hk10 p) (aloneSet G dom ε) 1) v).card
        ≤ ∑ v ∈ X, ((outOf (winPairs dom (sPlan10 hk10 p) (aloneSet G dom ε) 1) v).card +
            (inTo (winPairs dom (sPlan10 hk10 p) (aloneSet G dom ε) 1) v).card) :=
          Finset.sum_le_sum fun v _ => Nat.le_add_right _ _
      _ ≤ 2 * (winPairs dom (sPlan10 hk10 p) (aloneSet G dom ε) 1).card := hsum
      _ ≤ 2 * (4 * w * (aloneSet G dom ε).card) := Nat.mul_le_mul_left _ (hw1.trans hw2)
      _ = w * (8 * (aloneSet G dom ε).card) := by ring
  have h3 : ∑ v ∈ X, (inTo (winPairs dom (aPlan10 hk10 p) (aloneSet G dom ε) 2) v).card /
      w ^ ((aPlan10 hk10 p).len 2 - 1) ≤ 8 * (aloneSet G dom ε).card := by
    apply sum_div_le_of_sum_le
    have hp2 : (aPlan10 hk10 p).len 2 - 1 = 1 := by rw [hAl2]
    have hw1 := card_winPairs_le (aPlan10 hk10 p) hA 2
    have hw2 := card_arcsOver_le_of_freeOn_exp G dom ε (aPlan10 hk10 p) 2 p 5
      (hA2.trans (by norm_num)) (by
        rw [hAl2]
        intro a b h1 h2 h3
        exact hf2 a b (by omega) h2 (by omega))
    have hsum := sum_card_outOf_add_inTo_le
      (winPairs dom (aPlan10 hk10 p) (aloneSet G dom ε) 2) X
    rw [hp2, pow_one] at hw2 ⊢
    calc ∑ v ∈ X, (inTo (winPairs dom (aPlan10 hk10 p) (aloneSet G dom ε) 2) v).card
        ≤ ∑ v ∈ X, ((outOf (winPairs dom (aPlan10 hk10 p) (aloneSet G dom ε) 2) v).card +
            (inTo (winPairs dom (aPlan10 hk10 p) (aloneSet G dom ε) 2) v).card) :=
          Finset.sum_le_sum fun v _ => Nat.le_add_left _ _
      _ ≤ 2 * (winPairs dom (aPlan10 hk10 p) (aloneSet G dom ε) 2).card := hsum
      _ ≤ 2 * (4 * w * (aloneSet G dom ε).card) := Nat.mul_le_mul_left _ (hw1.trans hw2)
      _ = w * (8 * (aloneSet G dom ε).card) := by ring
  unfold runRank10 runRankBound
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  omega

end Rank

section Class

variable {V : Type*} [LinearOrder V] [Fintype V] {k w : ℕ} [NeZero k]

/-- An arc set over a run's window `0` that is not left-fat. -/
def NotLFat (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k) (R : CutPlan k 4)
    (A : Finset (V × V)) (X : Finset (V × V)) : Prop :=
  ¬ LFat G dom R A (runLabel G) 0 X

/-- An arc set over a run's window `1` that is not right-fat. -/
def NotRFat (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k) (R : CutPlan k 4)
    (A : Finset (V × V)) (X : Finset (V × V)) : Prop :=
  ¬ RFat G dom R A (runLabel G) 1 X

/-- Any arc set. -/
def AnyArc (_X : Finset (V × V)) : Prop := True

/-- The size bound of a `Shape2233` class with `n` alone tuples among `N`. -/
def shape2233Bound (k w n N : ℕ) : ℕ :=
  typeOneBound k w n + 2 * (2 * compBound k ((4 * w) ^ 2 * n) ((16 * w) ^ 2 * ((4 * w) ^ 2 * n))
    (runTopB w (runRankBound N n) n) (runTopB w (runRankBound N n) n) +
    chargedBound k w 4 3 (runRankBound N n) n + 2) + 2

open Classical in
/-- Every `Shape2233` class of ten-cycles has a value of size at most `shape2233Bound`, which is
`O(w^4 N)`. -/
theorem exists_shape2233_class_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk10 : k = 10) (ε : ZMod k → Bool × Bool) (p : ZMod k) (hs : Shape2233 ε p) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ shape2233Bound k w (aloneSet G dom ε).card G.E.card := by
  have hAE : aloneSet G dom ε ⊆ G.E := aloneSet_subset ε
  have hA : ∀ e ∈ aloneSet G dom ε, dom e.2 = dom e.1 + 1 := fun e he => hdom e (hAE he)
  obtain ⟨hR0b, hR1b, -, -⟩ := run_windows_facts G dom hrel hk10 ε p hs
  obtain ⟨-, -, hRl0, hRl1, -⟩ := runPlans_facts hk10 p
  have hT := sum_runRank10_le G dom hdom hk10 ε p hs
  obtain ⟨hτ, hfo, hfi, hso, hai⟩ := runRank10_facts G dom (aloneSet G dom ε) hk10 p
  have h04 : p ≠ p + 4 := by
    intro h
    have h' : (4 : ZMod k) = 0 := by linear_combination -h
    subst hk10
    exact absurd h' (by decide)
  have h47 : p + 4 ≠ p + 7 := by
    intro h
    have h' : (3 : ZMod k) = 0 := by linear_combination -h
    subst hk10
    exact absurd h' (by decide)
  have h70 : p + 7 ≠ p := by
    intro h
    have h' : (7 : ZMod k) = 0 := by linear_combination h
    subst hk10
    exact absurd h' (by decide)
  -- the cycles of either kind of type two, summed over their three tops
  have htwo : ∀ ψL ψR : Finset (V × V) → Prop, (∀ X Y, ψL X → ψR Y →
      ¬ (LFat G dom (runPlan10 hk10 p) (aloneSet G dom ε) (runLabel G) 0 X ∧
        RFat G dom (runPlan10 hk10 p) (aloneSet G dom ε) (runLabel G) 1 Y)) →
      ∑ q : V × V, (midSet dom (aloneSet G dom ε) (runPlan10 hk10 p) (runPred ψL ψR)
        q.1 q.2).card ≤ (16 * w) ^ 2 * ((4 * w) ^ 2 * (aloneSet G dom ε).card) →
      ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
        t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
          ψL (arcOf dom (runPlan10 hk10 p) x 0) ∧
            ψR (arcOf dom (runPlan10 hk10 p) x 1))).image tupleSet ∧
        t.size ≤ 2 * compBound k ((4 * w) ^ 2 * (aloneSet G dom ε).card)
          ((16 * w) ^ 2 * ((4 * w) ^ 2 * (aloneSet G dom ε).card))
          (runTopB w (runRankBound G.E.card (aloneSet G dom ε).card) (aloneSet G dom ε).card)
          (runTopB w (runRankBound G.E.card (aloneSet G dom ε).card) (aloneSet G dom ε).card) +
          chargedBound k w 4 3 (runRankBound G.E.card (aloneSet G dom ε).card)
            (aloneSet G dom ε).card + 2 := by
    intro ψL ψR hψ hTri
    obtain ⟨ts, hvs, hes, hss⟩ := exists_runSTop_value G dom hdom hrel hk10 ε p hs ψL ψR hψ hTri
      _ hT hτ hso
    obtain ⟨ta, hva, hea, hsa⟩ := exists_runATop_value G dom hdom hrel hk10 ε p hs ψL ψR hψ hTri
      _ hT hτ hai
    obtain ⟨tm, hvm, hem, hsm⟩ := exists_runFarTop_value G dom hdom hrel hk10 ε p hs ψL ψR _ hT
      hfo hfi
    obtain ⟨t, hv, he, hsz⟩ := exists_sum_tops_filter hA _ h04 h47 h70
      (fun x => ψL (arcOf dom (runPlan10 hk10 p) x 0) ∧ ψR (arcOf dom (runPlan10 hk10 p) x 1))
      hva hvs hvm hea hes hem
    exact ⟨t, hv, he, by omega⟩
  -- the kind not left-fat over `[0, 2)`
  obtain ⟨tA, hvA, heA, hsA⟩ := htwo
    (NotLFat G dom (runPlan10 hk10 p) (aloneSet G dom ε)) AnyArc
    (fun X Y hX _ h => hX h.1) (by
      refine (sum_card_midSet_le_left (runPlan10 hk10 p) (M := (16 * w) ^ 2)
        fun b => ?_).trans (Nat.mul_le_mul_left _ hR1b)
      refine (Finset.card_le_card fun a ha => ?_).trans
        ((card_lthin_starts_le G dom (runPlan10 hk10 p) (aloneSet G dom ε) (runLabel G) 0
          b).trans (le_of_eq (by rw [card_runClass, hRl0])))
      obtain ⟨X, hX⟩ := (Finset.mem_filter.mp ha).2
      obtain ⟨hXa, hXφ⟩ := mem_arcSetsF.mp hX
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, X, mem_arcSets.mpr hXa,
        runPred_zero.mp hXφ⟩)
  -- the kind left-fat over `[0, 2)` and not right-fat over `[2, 4)`
  obtain ⟨tB, hvB, heB, hsB⟩ := htwo
    (LFat G dom (runPlan10 hk10 p) (aloneSet G dom ε) (runLabel G) 0)
    (NotRFat G dom (runPlan10 hk10 p) (aloneSet G dom ε))
    (fun X Y _ hY h => hY h.2) (by
      refine (sum_card_midSet_le_right (runPlan10 hk10 p) (M := (16 * w) ^ 2)
        fun b => ?_).trans (Nat.mul_le_mul_left _ hR0b)
      refine (Finset.card_le_card fun s hsm => ?_).trans
        ((card_rthin_ends_le G dom (runPlan10 hk10 p) (aloneSet G dom ε) (runLabel G) 1
          b).trans (le_of_eq (by rw [card_runClass, hRl1])))
      obtain ⟨Y, hY⟩ := (Finset.mem_filter.mp hsm).2
      obtain ⟨hYa, hYφ⟩ := mem_arcSetsF.mp hY
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Y, mem_arcSets.mpr hYa,
        runPred_one.mp hYφ⟩)
  -- the cycles of type one
  obtain ⟨t1, hv1, he1, hs1⟩ := exists_typeOne_value G dom hdom hrel hk10 ε p hs
  obtain ⟨t12, hv12, he12, hs12⟩ := exists_add_filter hA hv1 hvA he1 heA
    (fun x _ h1 h2 => by
      unfold TypeOne at h1
      exact h2.1 h1.1)
  obtain ⟨t, hv, he, hsz⟩ := exists_add_filter hA hv12 hvB he12 heB
    (fun x _ h12 h3 => by
      rcases h12 with h1 | h2
      · unfold TypeOne at h1
        exact h3.2 h1.2
      · exact h2.1 h3.1)
  refine ⟨t, hv, ?_, ?_⟩
  · rw [he]
    congr 1
    apply Finset.filter_true_of_mem
    intro x _
    by_cases hL : LFat G dom (runPlan10 hk10 p) (aloneSet G dom ε) (runLabel G) 0
      (arcOf dom (runPlan10 hk10 p) x 0)
    · by_cases hR : RFat G dom (runPlan10 hk10 p) (aloneSet G dom ε) (runLabel G) 1
        (arcOf dom (runPlan10 hk10 p) x 1)
      · exact Or.inl (Or.inl ⟨hL, hR⟩)
      · exact Or.inr ⟨hL, hR⟩
    · exact Or.inl (Or.inr ⟨hL, trivial⟩)
  · unfold shape2233Bound
    omega

end Class

end CutValue

end BaseMonoidLattice
