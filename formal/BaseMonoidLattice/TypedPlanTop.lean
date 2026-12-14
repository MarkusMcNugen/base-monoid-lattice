/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.TypedDiag
public import BaseMonoidLattice.PlanRank

/-!
# Tops charged under any rank, with a predicate on each window's arc set

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`. The plan-top charge of `PlanRank.lean` uses of its rank only three facts: the
rank sums to at most `T` over any values, and a value's center pairs out over window `1` and in over
window `2`, divided by `w` to the window's length less one, are at most its rank. Under any rank
`τ` with those facts, and keeping only the arc sets a predicate `φ` keeps on each window, the
cycles whose top among a plan's four free cuts is cut `0` have a value of size at most
`chargedBound` (`exists_planTopF_rank`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

variable {V : Type*} [LinearOrder V] [Fintype V] {k w : ℕ} [NeZero k]

/-- The size bound of a charged top: arc sets over windows at most `L` long and two-step paths
charged at `16^L 4^(L-1) w^e (T + 2 n)`. -/
def chargedBound (k w e L T n : ℕ) : ℕ :=
  2 * (4 * ((4 * w) ^ (L - 1) * n) + 1 + 6 * (16 ^ L * 4 ^ (L - 1) * (w ^ e * (T + n + n))) +
    2 * (16 ^ L * 4 ^ (L - 1) * (w ^ e * (T + n + n)))) +
    (2 * k + 2) * (4 * ((4 * w) ^ (L - 1) * n))

/-- Under any rank summing to at most `T` that bounds a value's center pairs out over window `1`
and in over window `2`, the cycles whose top among a plan's four free cuts is cut `0` and whose
arc sets `φ` keeps have a value of size at most `chargedBound k w e L T |A|`. -/
theorem exists_planTopF_rank (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (ε : ZMod k → Bool × Bool) (Q : CutPlan k 4) (q : ZMod k)
    (hfree : ∀ t, ∃ o : ℕ, Q.c t = q + (o : ZMod k) ∧ FreeOn ε q o (o + Q.len t))
    {L : ℕ} (hlen : ∀ t, Q.len t ≤ L) {e : ℕ}
    (he0 : Q.len 0 + Q.len 1 ≤ e + 1) (he3 : Q.len 3 + Q.len 2 ≤ e + 1)
    (φ : ZMod 4 → Finset (V × V) → Prop) [∀ t, DecidablePred (φ t)]
    (τ : V → ℕ) {T : ℕ} (hT : ∀ X : Finset V, ∑ v ∈ X, τ v ≤ T)
    (hout_div : ∀ v, (outOf (winPairs dom Q (aloneSet G dom ε) 1) v).card /
      w ^ (Q.len 1 - 1) ≤ τ v)
    (hin_div : ∀ v, (inTo (winPairs dom Q (aloneSet G dom ε) 2) v).card /
      w ^ (Q.len 2 - 1) ≤ τ v)
    (F : V × V → Prop) [DecidablePred F] :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        (Below τ (x (Q.c 1)) (x (Q.c 0)) ∧ Below τ (x (Q.c 3)) (x (Q.c 0)) ∧
          F (x (Q.c 0), x (Q.c 2))) ∧ ∀ t, φ t (arcOf dom Q x t))).image tupleSet ∧
      t.size ≤ chargedBound k w e L T (aloneSet G dom ε).card := by
  classical
  have hAE : aloneSet G dom ε ⊆ G.E := aloneSet_subset ε
  have hA : ∀ e ∈ aloneSet G dom ε, dom e.2 = dom e.1 + 1 := fun e he => hdom e (hAE he)
  have harcsj : ∀ t, (arcsOver dom Q (aloneSet G dom ε) t).card ≤
      (4 * w) ^ (Q.len t - 1) * (aloneSet G dom ε).card := by
    intro t
    obtain ⟨o, hcs, hf⟩ := hfree t
    exact card_arcsOver_le_of_freeOn_exp G dom ε Q t q o hcs hf
  have hWj := card_winPairs_le Q hA
  set A := aloneSet G dom ε with hAdef
  -- the split of each of the plan's windows
  have hsplit : ∀ t, ∃ s, s < Q.len t ∧
      (∀ e ∈ A, ∀ r : ℕ, r < s → dom e.1 = Q.c t + (r : ZMod k) →
        ¬ (G.FatIn e ∧ ¬ G.FatOut e)) ∧
      (∀ e ∈ A, ∀ r : ℕ, s < r → r < Q.len t → dom e.1 = Q.c t + (r : ZMod k) →
        ¬ (G.FatOut e ∧ ¬ G.FatIn e)) := by
    intro t
    obtain ⟨o, hcs, hf⟩ := hfree t
    have hpos := Q.len_pos t
    obtain ⟨s, hs0, hs1, hin, hout⟩ := exists_mark_split (by omega) hf
    refine ⟨s - o, by omega, fun e he r hr hpos' hfi => ?_, fun e he r hr1 hr2 hpos' hfo => ?_⟩
    · have hd : dom e.1 = q + (o : ZMod k) + (r : ZMod k) := by rw [hpos', hcs]
      exact hin (o + r) (by omega) (by omega) ((mark_in_iff hd).mp ((mem_aloneSet he).1.mp hfi))
    · have hd : dom e.1 = q + (o : ZMod k) + (r : ZMod k) := by rw [hpos', hcs]
      exact hout (o + r) (by omega) (by omega)
        ((mark_out_iff hd).mp ((mem_aloneSet he).2.mp hfo))
  have hU : ∑ s, (arcsOver dom Q A s).card ≤ 4 * ((4 * w) ^ (L - 1) * A.card) := by
    calc ∑ s, (arcsOver dom Q A s).card ≤ ∑ _s : ZMod 4, (4 * w) ^ (L - 1) * A.card :=
          Finset.sum_le_sum fun s _ => by
            refine (harcsj s).trans ?_
            rcases Nat.eq_zero_or_pos A.card with h0 | hApos
            · simp [h0]
            · obtain ⟨e0, -⟩ := Finset.card_pos.mp hApos
              have hw : 1 ≤ 4 * w := by
                have := (G.chainOf e0).pos
                omega
              have hl := hlen s
              exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hw (by omega))
      _ = 4 * ((4 * w) ^ (L - 1) * A.card) := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  have hκ : ∀ b ∈ centerE dom Q A, cdom dom Q b.2 = cdom dom Q b.1 + 1 :=
    fun b hb => cdom_centerE hA hb
  set E' := topE (centerF dom Q A φ) (cdom dom Q) τ with hE'
  have hE'C : E' ⊆ centerE dom Q A := topE_subset.trans centerF_subset
  -- the half from the top, charged over the window at the top
  obtain ⟨s0, hs0, hin0, hout0⟩ := hsplit 0
  have hp0 : (pathsFrom E' (cdom dom Q) 0).card ≤
      16 ^ L * 4 ^ (L - 1) * (w ^ e * (T + A.card + A.card)) := by
    have hbelow : ∀ x ∈ E', cdom dom Q x.1 = 0 →
        (outOf (winPairs dom Q A 1) x.2).card ≤ w ^ (Q.len 1 - 1) * (τ x.1 + 1) := by
      intro x hx hx0
      have hw : 0 < w := (G.chainOf x).pos
      have hle : τ x.2 ≤ τ x.1 := by
        rcases (Finset.mem_filter.mp hx).2.1 hx0 with h | ⟨h, -⟩ <;> omega
      have hD : 0 < w ^ (Q.len 1 - 1) := pow_pos hw _
      have hlt := Nat.lt_mul_div_succ (outOf (winPairs dom Q A 1) x.2).card hD
      have hdiv := hout_div x.2
      calc (outOf (winPairs dom Q A 1) x.2).card
          ≤ w ^ (Q.len 1 - 1) *
              ((outOf (winPairs dom Q A 1) x.2).card / w ^ (Q.len 1 - 1) + 1) := hlt.le
        _ ≤ w ^ (Q.len 1 - 1) * (τ x.1 + 1) := Nat.mul_le_mul_left _ (by omega)
    have hdeg : ∀ x ∈ E', cdom dom Q x.1 = 0 →
        (outOf E' x.2).card ≤ (outOf (winPairs dom Q A 1) x.2).card := by
      intro x hx hx0
      apply Finset.card_le_card
      intro r hr
      obtain ⟨hrE', hr1⟩ := mem_outOf.mp hr
      refine mem_outOf.mpr ⟨Finset.mem_filter.mpr ⟨hE'C hrE', ?_⟩, hr1⟩
      rw [hr1, hκ x (hE'C hx), hx0, zero_add]
    have h := card_pathsFrom_le_of_peak_wt Q hA hrel hAE E' hE'C hs0 hin0 hout0
      (fun v => w ^ (Q.len 1 - 1) * (τ v + 1)) (fun v => (outOf (winPairs dom Q A 1) v).card)
      hbelow hdeg
    have hX : ((E'.filter (fun x => cdom dom Q x.1 = 0)).image Prod.fst).card ≤ A.card := by
      refine (Finset.card_le_card fun v hv => ?_).trans
        (Finset.card_image_le (s := A) (f := Prod.fst))
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      exact fst_mem_of_centerE (hE'C (Finset.mem_filter.mp hx).1)
    have hs1 : ∑ v ∈ (E'.filter (fun x => cdom dom Q x.1 = 0)).image Prod.fst,
        w ^ (Q.len 1 - 1) * (τ v + 1) ≤ w ^ (Q.len 1 - 1) * (T + A.card) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add (hT _) hX)
    have hs2 : ∑ v ∈ (E'.filter (fun x => cdom dom Q x.1 = 0)).image Prod.snd,
        (outOf (winPairs dom Q A 1) v).card ≤ (4 * w) ^ (Q.len 1 - 1) * A.card := by
      rw [sum_card_outOf_eq]
      exact (Finset.card_filter_le _ _).trans ((hWj 1).trans (harcsj 1))
    have h0 := Q.len_pos 0
    have h1 := Q.len_pos 1
    have hl0 := hlen 0
    have hl1 := hlen 1
    calc (pathsFrom E' (cdom dom Q) 0).card
        ≤ (16 * w) ^ Q.len 0 * (w ^ (Q.len 1 - 1) * (T + A.card) +
            (4 * w) ^ (Q.len 1 - 1) * A.card) :=
          h.trans (Nat.mul_le_mul_left _ (Nat.add_le_add hs1 hs2))
      _ ≤ 16 ^ L * 4 ^ (L - 1) * (w ^ e * (T + A.card + A.card)) :=
          pow_charge_le_L (by omega) (by omega) (by omega) (by omega)
  -- the half into the top, charged over the window at cut `3`
  obtain ⟨s3, hs3, hin3, hout3⟩ := hsplit 3
  have hp2 : (pathsFrom E' (cdom dom Q) 2).card ≤
      16 ^ L * 4 ^ (L - 1) * (w ^ e * (T + A.card + A.card)) := by
    have habove : ∀ x ∈ E', cdom dom Q x.1 = 3 →
        (inTo (winPairs dom Q A 2) x.1).card ≤ w ^ (Q.len 2 - 1) * (τ x.2 + 1) := by
      intro x hx hx3
      have hw : 0 < w := (G.chainOf x).pos
      have hle : τ x.1 ≤ τ x.2 := by
        rcases (Finset.mem_filter.mp hx).2.2 hx3 with h | ⟨h, -⟩ <;> omega
      have hD : 0 < w ^ (Q.len 2 - 1) := pow_pos hw _
      have hlt := Nat.lt_mul_div_succ (inTo (winPairs dom Q A 2) x.1).card hD
      have hdiv := hin_div x.1
      calc (inTo (winPairs dom Q A 2) x.1).card
          ≤ w ^ (Q.len 2 - 1) *
              ((inTo (winPairs dom Q A 2) x.1).card / w ^ (Q.len 2 - 1) + 1) := hlt.le
        _ ≤ w ^ (Q.len 2 - 1) * (τ x.2 + 1) := Nat.mul_le_mul_left _ (by omega)
    have hdeg : ∀ x ∈ E', cdom dom Q x.1 = 3 →
        (inTo E' x.1).card ≤ (inTo (winPairs dom Q A 2) x.1).card := by
      intro x hx hx3
      apply Finset.card_le_card
      intro r hr
      obtain ⟨hrE', hr2⟩ := mem_inTo.mp hr
      refine mem_inTo.mpr ⟨Finset.mem_filter.mpr ⟨hE'C hrE', ?_⟩, hr2⟩
      have h' := hκ r (hE'C hrE')
      rw [hr2, hx3] at h'
      rw [eq_sub_of_add_eq h'.symm]
      decide
    have h := card_pathsFrom_le_of_peak_wt_three Q hA hrel hAE E' hE'C hs3 hin3 hout3
      (fun v => (inTo (winPairs dom Q A 2) v).card) (fun v => w ^ (Q.len 2 - 1) * (τ v + 1))
      habove hdeg
    have hX : ((E'.filter (fun x => cdom dom Q x.1 = 3)).image Prod.snd).card ≤ A.card := by
      refine (Finset.card_le_card fun v hv => ?_).trans
        (Finset.card_image_le (s := A) (f := Prod.snd))
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
      exact snd_mem_of_centerE (hE'C (Finset.mem_filter.mp hx).1)
    have hs1 : ∑ v ∈ (E'.filter (fun x => cdom dom Q x.1 = 3)).image Prod.fst,
        (inTo (winPairs dom Q A 2) v).card ≤ (4 * w) ^ (Q.len 2 - 1) * A.card := by
      rw [sum_card_inTo_eq]
      exact (Finset.card_filter_le _ _).trans ((hWj 2).trans (harcsj 2))
    have hs2 : ∑ v ∈ (E'.filter (fun x => cdom dom Q x.1 = 3)).image Prod.snd,
        w ^ (Q.len 2 - 1) * (τ v + 1) ≤ w ^ (Q.len 2 - 1) * (T + A.card) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add (hT _) hX)
    have h0 := Q.len_pos 3
    have h1 := Q.len_pos 2
    have hl0 := hlen 3
    have hl1 := hlen 2
    calc (pathsFrom E' (cdom dom Q) 2).card
        ≤ (16 * w) ^ Q.len 3 * (w ^ (Q.len 2 - 1) * (T + A.card) +
            (4 * w) ^ (Q.len 2 - 1) * A.card) :=
          h.trans (Nat.mul_le_mul_left _ ((Nat.add_le_add hs1 hs2).trans_eq (add_comm _ _)))
      _ ≤ 16 ^ L * 4 ^ (L - 1) * (w ^ e * (T + A.card + A.card)) :=
          pow_charge_le_L (by omega) (by omega) (by omega) (by omega)
  obtain ⟨t, hv, hex, hsz⟩ := exists_rankTopF_valueF Q φ hA τ F hU hp0 hp2
  exact ⟨t, hv, hex, hsz⟩

end CutValue

end BaseMonoidLattice
