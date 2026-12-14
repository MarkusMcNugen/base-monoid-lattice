/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.Shape224Value

/-!
# The `Shape233` classes valued by a mixed rank

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`. A four-cut plan ranked by any `τ` values the cycles whose values at cuts `1`
and `3` rank below their value at cut `0`, given bounds on the arc sets and on the kept two-step
paths (`exists_rankTop_value`). A window over a free stretch of at most three offsets carries at
most `(4 w)^2 |A|` arc sets of an alone class (`card_arcsOver_le_of_freeOn`).

Read a `Shape233` class from its valley `p`, windows two, three and three long. Its two-tuple paths
from offset `2` start through tuples fat at their first value alone and those from offset `6` end
through tuples not fat at their first value alone, so each number at most `4 w |A|`
(`card_twoFrom_two_le`, `card_twoFrom_six_le`, through `twoFrom`). The rank `rank233` is a value's
degree plus its two-tuple paths out from offset `2` and in from offset `6`, divided by `w`; it sums
to at most `2 |E| + 8 |A|` over any values (`sum_rank233_le`). Ranked so, the top among the valleys
at `p`, `p + 2` and `p + 5` has a diagonal plan whose two halves are both charged at the top's end
(`card_pathsFrom_le_of_below_wt`, `card_pathsFrom_le_of_above_wt`). Over a three-long window, its
center pairs covered by `(w * w) * (w * 16)` chains (`exists_centerE_cover_of_len_three`), the
middle value pays its tuples into the other window, at most its degree and so its rank. Over the
two-long window at `p`, covered by `w * w` chains, it pays its two-tuple paths, fewer than `w` times
one plus its rank and so at most `w` times one plus the top's (`exists_top233_zero_value`,
`exists_top233_two_value`, `exists_top233_five_value`). The three tops sum to a value of the class
of size `O(w^3 N)` with no residue (`exists_shape233_skel_value`), and with the `Shape224` classes
valued through the skeleton the 8-cycles of every width-`w` chain graph have a value of size
`O(w^3 N)` (`exists_eight_cycles_value`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

variable {V : Type*} [LinearOrder V] [Fintype V] {k w : ℕ} [NeZero k]

/-- Over a four-cut plan ranked by `τ`, the cycles whose values at cuts `1` and `3` rank below their
value at cut `0` have a value of size at most `2 (U + 1 + 6 B0 + 2 B2) + (2 k + 2) U` when the arc
sets over the windows number at most `U` and the two-step paths of the kept center pairs from
positions `0` and `2` at most `B0` and `B2`. -/
theorem exists_rankTop_value {dom : V → ZMod k} (P : CutPlan k 4) {A : Finset (V × V)}
    (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) (τ : V → ℕ) {U B0 B2 : ℕ}
    (hU : ∑ s, (arcsOver dom P A s).card ≤ U)
    (hp0 : (pathsFrom (topE (centerE dom P A) (cdom dom P) τ) (cdom dom P) 0).card ≤ B0)
    (hp2 : (pathsFrom (topE (centerE dom P A) (cdom dom P) τ) (cdom dom P) 2).card ≤ B2) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom A).filter (fun x => Below τ (x (P.c 1)) (x (P.c 0)) ∧
        Below τ (x (P.c 3)) (x (P.c 0)))).image tupleSet ∧
      t.size ≤ 2 * (U + 1 + 6 * B0 + 2 * B2) + (2 * k + 2) * U := by
  classical
  obtain ⟨t, hv, hex, hsz⟩ := exists_diagCut_bound_value P hA
    (topE (centerE dom P A) (cdom dom P) τ) topE_subset (topQ τ)
    (cycles_topE (fun b hb => cdom_centerE hA hb)) (fun _ => True) hU hp0 hp2
  refine ⟨t, hv, ?_, hsz⟩
  rw [hex]
  congr 1
  apply Finset.filter_congr
  intro x _
  simp only [topQ, and_true]

omit [Fintype V] in
/-- A window over a free stretch of offsets read from `p`, at most three long, carries at most
`(4 w)^2 |A|` arc sets of an alone class. -/
lemma card_arcsOver_le_of_freeOn (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (ε : ZMod k → Bool × Bool) {m : ℕ} (P : CutPlan k m) (s : ZMod m) (p : ZMod k) (o : ℕ)
    (hcs : P.c s = p + (o : ZMod k)) (hl : P.len s ≤ 3) (hf : FreeOn ε p o (o + P.len s)) :
    (arcsOver dom P (aloneSet G dom ε) s).card ≤ (4 * w) ^ 2 * (aloneSet G dom ε).card := by
  classical
  have hAE : aloneSet G dom ε ⊆ G.E := aloneSet_subset ε
  have hpos := P.len_pos s
  obtain ⟨j, hj0, hj1, hin, hout⟩ := exists_mark_split (by omega) hf
  have h := card_arcsOver_le_peak (dom := dom) P hAE s (j := j - o) (by omega)
    (fun e he r hr hpos hE => by
      have hd : dom e.1 = p + (o : ZMod k) + (r : ZMod k) := by rw [hpos, hcs]
      exact hin (o + r) (by omega) (by omega)
        ((mark_in_iff hd).mp ((mem_aloneSet he).1.mp (fatInAlone_of_entry hE))))
    (fun e he r hr1 hr2 hpos hX => by
      have hd : dom e.1 = p + (o : ZMod k) + (r : ZMod k) := by rw [hpos, hcs]
      exact hout (o + r) (by omega) (by omega)
        ((mark_out_iff hd).mp ((mem_aloneSet he).2.mp (fatOutAlone_of_exit hX))))
  refine h.trans ?_
  rcases Nat.eq_zero_or_pos (aloneSet G dom ε).card with h0 | hApos
  · simp [h0]
  · obtain ⟨e0, -⟩ := Finset.card_pos.mp hApos
    have hw : 1 ≤ 4 * w := by
      have := (G.chainOf e0).pos
      omega
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hw (by omega))

omit [Fintype V] [NeZero k] in
/-- The two-tuple paths of `A` from the values at position `i`. -/
def twoFrom (dom : V → ZMod k) (A : Finset (V × V)) (i : ZMod k) : Finset (V × V) :=
  compose (A.filter (fun e => dom e.1 = i)) (A.filter (fun e => dom e.1 = i + 1))

omit [Fintype V] [NeZero k] in
/-- The rank of a `Shape233` class read from `p`: a value's degree plus its two-tuple paths out of
it from offset `2` and into it from offset `6`, divided by `w`. -/
def rank233 (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k) (A : Finset (V × V)) (p : ZMod k)
    (v : V) : ℕ :=
  G.deg v + ((outOf (twoFrom dom A (p + ((2 : ℕ) : ZMod k))) v).card +
    (inTo (twoFrom dom A (p + ((6 : ℕ) : ZMod k))) v).card) / w

omit [Fintype V] [NeZero k] in
/-- The two-tuple paths of an alone class from offset `2`, where its tuples are fat at their first
value alone, number at most `4 w |A|`: at most `4 w` such tuples enter each value. -/
lemma card_twoFrom_two_le (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (ε : ZMod k → Bool × Bool) (p : ZMod k) (o2 : outAt ε p 2) :
    (twoFrom dom (aloneSet G dom ε) (p + ((2 : ℕ) : ZMod k))).card ≤
      4 * w * (aloneSet G dom ε).card := by
  classical
  have hAE : aloneSet G dom ε ⊆ G.E := aloneSet_subset ε
  refine (card_compose_le_in _ _ fun y => ?_).trans
    (Nat.mul_le_mul_left _ (Finset.card_filter_le _ _))
  apply G.card_into_cheap_le _ ((Finset.filter_subset _ _).trans hAE)
  intro e he hE
  obtain ⟨heA, hed⟩ := Finset.mem_filter.mp he
  have ho : (ε (dom e.1)).2 = true := by
    rw [hed]
    exact o2
  exact hE.2.1 ((mem_aloneSet heA).2.mpr ho).1

omit [Fintype V] [NeZero k] in
/-- The two-tuple paths of an alone class from offset `6`, ending through tuples not fat at their
first value alone, number at most `4 w |A|`: at most `4 w` such tuples leave each value. -/
lemma card_twoFrom_six_le (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (ε : ZMod k → Bool × Bool) (p : ZMod k) (n7 : ¬ outAt ε p 7) :
    (twoFrom dom (aloneSet G dom ε) (p + ((6 : ℕ) : ZMod k))).card ≤
      4 * w * (aloneSet G dom ε).card := by
  classical
  have hAE : aloneSet G dom ε ⊆ G.E := aloneSet_subset ε
  refine (card_compose_le_out _ _ fun y => ?_).trans
    (Nat.mul_le_mul_left _ (Finset.card_filter_le _ _))
  apply G.card_out_cheap4_le _ ((Finset.filter_subset _ _).trans hAE)
  intro e he hX
  obtain ⟨heA, hed⟩ := Finset.mem_filter.mp he
  apply n7
  have h7 : dom e.1 = p + ((7 : ℕ) : ZMod k) := by
    rw [hed]
    push_cast
    ring
  have h := (mem_aloneSet heA).2.mp ⟨hX.2.1, hX.2.2⟩
  rw [h7] at h
  exact h

omit [Fintype V] [NeZero k] in
/-- The rank of a `Shape233` class sums over any values to at most `2 |E| + 8 |A|`. -/
lemma sum_rank233_le (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k) (ε : ZMod k → Bool × Bool)
    (p : ZMod k) (o2 : outAt ε p 2) (n7 : ¬ outAt ε p 7) (X : Finset V) :
    ∑ v ∈ X, rank233 G dom (aloneSet G dom ε) p v ≤
      2 * G.E.card + 8 * (aloneSet G dom ε).card := by
  classical
  have hc2 := card_twoFrom_two_le G dom ε p o2
  have hc6 := card_twoFrom_six_le G dom ε p n7
  set A := aloneSet G dom ε with hAdef
  set T2 := twoFrom dom A (p + ((2 : ℕ) : ZMod k)) with hT2
  set T6 := twoFrom dom A (p + ((6 : ℕ) : ZMod k)) with hT6
  have hdiv : ∑ v ∈ X, ((outOf T2 v).card + (inTo T6 v).card) / w ≤
      (∑ v ∈ X, ((outOf T2 v).card + (inTo T6 v).card)) / w := by
    rcases Nat.eq_zero_or_pos w with hw | hw
    · simp [hw]
    · rw [Nat.le_div_iff_mul_le hw, Finset.sum_mul]
      exact Finset.sum_le_sum fun v _ => Nat.div_mul_le_self _ _
  have hsum : ∑ v ∈ X, ((outOf T2 v).card + (inTo T6 v).card) ≤ T2.card + T6.card := by
    rw [Finset.sum_add_distrib, sum_card_outOf_eq, sum_card_inTo_eq]
    exact Nat.add_le_add (Finset.card_filter_le _ _) (Finset.card_filter_le _ _)
  have hdeg : ∑ v ∈ X, G.deg v ≤ 2 * G.E.card := sum_card_outOf_add_inTo_le G.E X
  have h8 : (T2.card + T6.card) / w ≤ 8 * A.card := by
    rcases Nat.eq_zero_or_pos w with hw | hw
    · simp [hw]
    · apply Nat.div_le_of_le_mul
      calc T2.card + T6.card ≤ 4 * w * A.card + 4 * w * A.card := Nat.add_le_add hc2 hc6
        _ = w * (8 * A.card) := by ring
  calc ∑ v ∈ X, rank233 G dom A p v
      = ∑ v ∈ X, G.deg v + ∑ v ∈ X, ((outOf T2 v).card + (inTo T6 v).card) / w := by
        rw [← Finset.sum_add_distrib]
        rfl
    _ ≤ 2 * G.E.card + (T2.card + T6.card) / w :=
        Nat.add_le_add hdeg (hdiv.trans (Nat.div_le_div_right hsum))
    _ ≤ 2 * G.E.card + 8 * A.card := Nat.add_le_add_left h8 _

/-- The size bound of one top of a `Shape233` class over eight positions ranked by `rank233`. -/
def top233Bound (k w A E : ℕ) : ℕ :=
  2 * (4 * ((4 * w) ^ 2 * A) + 1 + 8 * ((w * w) * (w * 16) * (2 * (2 * E + 8 * A)))) +
    (2 * k + 2) * (4 * ((4 * w) ^ 2 * A))

/-- A two-long window's charge, `w * w` chains paying `w` times one plus the rank and the two-tuple
paths, is within a three-long window's, `(w * w) * (w * 16)` chains paying twice the rank's sum. -/
lemma two_charge_le (w T A : ℕ) (hAT : A ≤ T) :
    (w * w) * (w * T + w * A + 4 * w * A) ≤ (w * w) * (w * 16) * (2 * T) := by
  have h : w * T + w * A + 4 * w * A ≤ w * 16 * (2 * T) := by
    have h1 : w * T + w * A + 4 * w * A = w * (T + 5 * A) := by ring
    have h2 : w * 16 * (2 * T) = w * (32 * T) := by ring
    rw [h1, h2]
    exact Nat.mul_le_mul_left _ (by omega)
  calc (w * w) * (w * T + w * A + 4 * w * A) ≤ (w * w) * (w * 16 * (2 * T)) :=
        Nat.mul_le_mul_left _ h
    _ = (w * w) * (w * 16) * (2 * T) := by ring

/-- One top's diagonal value is within `top233Bound` when both halves' paths are within the
three-long window's charge. -/
lemma top233_size_le (k w A E B0 B2 : ℕ)
    (h0 : B0 ≤ (w * w) * (w * 16) * (2 * (2 * E + 8 * A)))
    (h2 : B2 ≤ (w * w) * (w * 16) * (2 * (2 * E + 8 * A))) :
    2 * (4 * ((4 * w) ^ 2 * A) + 1 + 6 * B0 + 2 * B2) + (2 * k + 2) * (4 * ((4 * w) ^ 2 * A)) ≤
      top233Bound k w A E := by
  unfold top233Bound
  omega

/-- A `Shape233` class read from its valley `p`, ranked by `rank233` and cut at `p`, `p + 2`,
`p + 4` and `p + 5`: the cycles whose values at `p + 2` and `p + 5` rank below their value at `p`
have a value of size at most `top233Bound`. The half through `p + 2` is charged over the window at
`p`, its middle paying its two-tuple paths; the half through `p + 5` over the window at `p + 5`,
its middle paying its tuples in. -/
theorem exists_top233_zero_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk8 : k = 8) (ε : ZMod k → Bool × Bool) (p : ZMod k) (hs : Shape233 ε p) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        Below (rank233 G dom (aloneSet G dom ε) p) (x (p + ((2 : ℕ) : ZMod k))) (x p) ∧
        Below (rank233 G dom (aloneSet G dom ε) p) (x (p + ((5 : ℕ) : ZMod k))) (x p))).image
          tupleSet ∧
      t.size ≤ top233Bound k w (aloneSet G dom ε).card G.E.card := by
  classical
  obtain ⟨hf0, hf1, hf2, o0, o2, o5, -, -, n7⟩ := hs
  have hAE : aloneSet G dom ε ⊆ G.E := aloneSet_subset ε
  have hA : ∀ e ∈ aloneSet G dom ε, dom e.2 = dom e.1 + 1 := fun e he => hdom e (hAE he)
  have hT := sum_rank233_le G dom ε p o2 n7
  have hc2 := card_twoFrom_two_le G dom ε p o2
  have hcard : Fintype.card (Bool × Bool × Bool × Bool) = 16 := by
    simp [Fintype.card_prod, Fintype.card_bool]
  set A := aloneSet G dom ε with hAdef
  set τ := rank233 G dom A p with hτ
  set T := 2 * G.E.card + 8 * A.card with hTdef
  have hm : 2 + 2 + 1 < k := by omega
  set P := mirPlan p (a := 2) (b := 2) (c := 1) two_pos two_pos one_pos hm with hP
  have hc0 : P.c 0 = p := mirPlan_c0
  have hc1 : P.c 1 = p + ((2 : ℕ) : ZMod k) := mirPlan_c1
  have hc2' : P.c 2 = p + ((2 + 2 : ℕ) : ZMod k) := mirPlan_c2
  have hc3 : P.c 3 = p + ((2 + 2 + 1 : ℕ) : ZMod k) := mirPlan_c3
  have hn0 : P.len 0 = 2 := mirPlan_len0
  have hn1 : P.len 1 = 2 := mirPlan_len1
  have hn2 : P.len 2 = 1 := mirPlan_len2
  have hn3 : P.len 3 = 3 := by
    rw [mirPlan_len3]
    omega
  have hU : ∑ s, (arcsOver dom P A s).card ≤ 4 * ((4 * w) ^ 2 * A.card) := by
    have ha0 : (arcsOver dom P A 0).card ≤ (4 * w) ^ 2 * A.card :=
      card_arcsOver_le_of_freeOn G dom ε P 0 p 0 (by rw [hc0, Nat.cast_zero, add_zero])
        (by omega) (by rw [hn0]; exact hf0)
    have ha1 : (arcsOver dom P A 1).card ≤ (4 * w) ^ 2 * A.card :=
      card_arcsOver_le_of_freeOn G dom ε P 1 p 2 hc1 (by omega)
        (by rw [hn1]; exact hf1.mono le_rfl (by norm_num))
    have ha2 : (arcsOver dom P A 2).card ≤ (4 * w) ^ 2 * A.card :=
      card_arcsOver_le_of_freeOn G dom ε P 2 p 4 hc2' (by omega)
        (by rw [hn2]; exact hf1.mono (by norm_num) (by norm_num))
    have ha3 : (arcsOver dom P A 3).card ≤ (4 * w) ^ 2 * A.card :=
      card_arcsOver_le_of_freeOn G dom ε P 3 p 5 hc3 (by omega) (by rw [hn3]; exact hf2)
    have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    omega
  have hκ : ∀ b ∈ centerE dom P A, cdom dom P b.2 = cdom dom P b.1 + 1 :=
    fun b hb => cdom_centerE hA hb
  set E' := topE (centerE dom P A) (cdom dom P) τ with hE'
  have hE'C : E' ⊆ centerE dom P A := topE_subset
  -- the half through `p + 2`, charged over the window at `p`
  have hp0 : (pathsFrom E' (cdom dom P) 0).card ≤
      (w * w) * (w * T + w * A.card + 4 * w * A.card) := by
    obtain ⟨ch, hcov, hch⟩ := exists_centerE_cover_of_thin (G := G) hA hAE hrel (t := 0) hn0
      (fun e he hd hfi =>
        ((mem_aloneSet he).2.mpr (by rw [hd, hc0]; simpa [outAt] using o0)).2 hfi)
    have hbelow : ∀ q ∈ E', cdom dom P q.1 = 0 →
        (outOf (twoFrom dom A (p + ((2 : ℕ) : ZMod k))) q.2).card ≤ w * τ q.1 + w := by
      intro q hq hq0
      obtain ⟨y, hy1, -, -⟩ := mem_of_centerE_len_two hA hn0 (hE'C hq) hq0
      have hw : 0 < w := (G.chainOf (q.1, y)).pos
      have hle : τ q.2 ≤ τ q.1 := by
        rcases (Finset.mem_filter.mp hq).2.1 hq0 with h | ⟨h, -⟩ <;> omega
      set a := (outOf (twoFrom dom A (p + ((2 : ℕ) : ZMod k))) q.2).card with ha
      have hdiv : a / w ≤ τ q.2 :=
        (Nat.div_le_div_right (Nat.le_add_right _ _)).trans (Nat.le_add_left _ _)
      have hmod := Nat.div_add_mod a w
      have hlt := Nat.mod_lt a hw
      have hmul : w * (a / w) ≤ w * τ q.1 := Nat.mul_le_mul_left _ (hdiv.trans hle)
      omega
    have hdeg : ∀ q ∈ E', cdom dom P q.1 = 0 →
        (outOf E' q.2).card ≤ (outOf (twoFrom dom A (p + ((2 : ℕ) : ZMod k))) q.2).card := by
      intro q hq hq0
      apply Finset.card_le_card
      intro r hr
      obtain ⟨hrE', hr1⟩ := mem_outOf.mp hr
      have hcr : cdom dom P r.1 = 1 := by
        rw [hr1, hκ q (hE'C hq), hq0, zero_add]
      obtain ⟨y, h1, h2, hd⟩ := mem_of_centerE_len_two hA hn1 (hE'C hrE') hcr
      have e1 : dom y = dom r.1 + 1 := hA _ h1
      exact mem_outOf.mpr ⟨mem_compose.mpr ⟨y, Finset.mem_filter.mpr ⟨h1, hd.trans hc1⟩,
        Finset.mem_filter.mpr ⟨h2, by rw [e1, hd, hc1]⟩⟩, hr1⟩
    have h := card_pathsFrom_le_of_below_wt E' (cdom dom P) 0 ch
      ((Finset.filter_subset_filter _ hE'C).trans hcov) hch (fun v => w * τ v + w)
      (fun v => (outOf (twoFrom dom A (p + ((2 : ℕ) : ZMod k))) v).card) hbelow hdeg
    have hX : ((E'.filter (fun q => cdom dom P q.1 = 0)).image Prod.fst).card ≤ A.card := by
      refine (Finset.card_le_card fun x hx => ?_).trans
        (Finset.card_image_le (s := A) (f := Prod.fst))
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hqE', hq0⟩ := Finset.mem_filter.mp hq
      obtain ⟨y, hy1, -, -⟩ := mem_of_centerE_len_two hA hn0 (hE'C hqE') hq0
      exact Finset.mem_image.mpr ⟨(q.1, y), hy1, rfl⟩
    have hs1 : ∑ x ∈ (E'.filter (fun q => cdom dom P q.1 = 0)).image Prod.fst, (w * τ x + w) ≤
        w * T + w * A.card := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul]
      calc w * ∑ x ∈ (E'.filter (fun q => cdom dom P q.1 = 0)).image Prod.fst, τ x +
            ((E'.filter (fun q => cdom dom P q.1 = 0)).image Prod.fst).card * w
          ≤ w * T + A.card * w := Nat.add_le_add (Nat.mul_le_mul_left _ (hT _))
            (Nat.mul_le_mul_right _ hX)
        _ = w * T + w * A.card := by ring
    have hs2 : ∑ y ∈ (E'.filter (fun q => cdom dom P q.1 = 0)).image Prod.snd,
        (outOf (twoFrom dom A (p + ((2 : ℕ) : ZMod k))) y).card ≤ 4 * w * A.card := by
      rw [sum_card_outOf_eq]
      exact (Finset.card_filter_le _ _).trans hc2
    exact h.trans (Nat.mul_le_mul_left _ (Nat.add_le_add hs1 hs2))
  -- the half through `p + 5`, charged over the window at `p + 5`
  have h3 : (2 : ZMod 4) + 1 = 3 := by decide
  have hp2 : (pathsFrom E' (cdom dom P) 2).card ≤
      ((w * w) * (w * Fintype.card (Bool × Bool × Bool × Bool))) * (T + T) := by
    obtain ⟨ch, hcov, hch⟩ := exists_centerE_cover_of_len_three (G := G) hA hAE hrel (t := 3)
      hn3 (fun e he hd hfi => ((mem_aloneSet he).2.mpr (by rw [hd, hc3]; exact o5)).2 hfi)
      (fun e he hd hfo => n7 (by
        have h7 : dom e.1 = p + ((7 : ℕ) : ZMod k) := by
          rw [hd, hc3]
          push_cast
          ring
        have h := (mem_aloneSet he).2.mp hfo
        rw [h7] at h
        exact h))
    have h := card_pathsFrom_le_of_above_wt E' (cdom dom P) 2 (fun b hb => hκ b (hE'C hb)) ch
      (by rw [h3]; exact (Finset.filter_subset_filter _ hE'C).trans hcov) hch τ τ
      (fun q hq hq3 => by
        rw [h3] at hq3
        rcases (Finset.mem_filter.mp hq).2.2 hq3 with h | ⟨h, -⟩ <;> omega)
      (fun q hq hq3 => by
        rw [h3] at hq3
        refine (card_inTo_le_deg G (fun r hr => ?_)).trans (Nat.le_add_right _ _)
        obtain ⟨hrE', hr2⟩ := mem_inTo.mp hr
        have hcr : cdom dom P r.1 = 2 := by
          have h' := hκ r (hE'C hrE')
          rw [hr2, hq3] at h'
          rw [eq_sub_of_add_eq h'.symm]
          decide
        exact hAE (mem_of_centerE_len_one hA hn2 (hE'C hrE') hcr).1)
    exact h.trans (Nat.mul_le_mul_left _ (Nat.add_le_add (hT _) (hT _)))
  obtain ⟨t, hv, hex, hsz⟩ := exists_rankTop_value P hA τ hU hp0 hp2
  refine ⟨t, hv, ?_, hsz.trans (top233_size_le k w A.card G.E.card _ _ ?_ ?_)⟩
  · rw [hex, hc0, hc1, hc3]
  · rw [← hTdef]
    exact two_charge_le w T A.card (by omega)
  · rw [hcard, ← hTdef]
    exact le_of_eq (by ring)

/-- A `Shape233` class read from its valley `p`, ranked by `rank233` and cut at `p + 2`, `p + 5`,
`p + 6` and `p`: the cycles whose values at `p + 5` and `p` rank below their value at `p + 2` have a
value of size at most `top233Bound`. The half through `p + 5` is charged over the window at
`p + 2`, its middle paying its tuples out; the half through `p` over the window at `p`, its middle
paying its two-tuple paths in. -/
theorem exists_top233_two_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk8 : k = 8) (ε : ZMod k → Bool × Bool) (p : ZMod k) (hs : Shape233 ε p) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        Below (rank233 G dom (aloneSet G dom ε) p) (x (p + ((5 : ℕ) : ZMod k)))
          (x (p + ((2 : ℕ) : ZMod k))) ∧
        Below (rank233 G dom (aloneSet G dom ε) p) (x p) (x (p + ((2 : ℕ) : ZMod k))))).image
          tupleSet ∧
      t.size ≤ top233Bound k w (aloneSet G dom ε).card G.E.card := by
  classical
  obtain ⟨hf0, hf1, hf2, o0, o2, -, -, n4, n7⟩ := hs
  have hAE : aloneSet G dom ε ⊆ G.E := aloneSet_subset ε
  have hA : ∀ e ∈ aloneSet G dom ε, dom e.2 = dom e.1 + 1 := fun e he => hdom e (hAE he)
  have hT := sum_rank233_le G dom ε p o2 n7
  have hc6 := card_twoFrom_six_le G dom ε p n7
  have hcard : Fintype.card (Bool × Bool × Bool × Bool) = 16 := by
    simp [Fintype.card_prod, Fintype.card_bool]
  set A := aloneSet G dom ε with hAdef
  set τ := rank233 G dom A p with hτ
  set T := 2 * G.E.card + 8 * A.card with hTdef
  have hm : 3 + 1 + 2 < k := by omega
  set P := mirPlan (p + ((2 : ℕ) : ZMod k)) (a := 3) (b := 1) (c := 2) (by norm_num)
    (by norm_num) (by norm_num) hm with hP
  have hc0 : P.c 0 = p + ((2 : ℕ) : ZMod k) := mirPlan_c0
  have hc1 : P.c 1 = p + ((5 : ℕ) : ZMod k) := by
    rw [mirPlan_c1, natCast_add_pos (s := 2) (t := 3) (u := 5) (by omega)]
  have hc2 : P.c 2 = p + ((6 : ℕ) : ZMod k) := by
    rw [mirPlan_c2, natCast_add_pos (s := 2) (t := 3 + 1) (u := 6) (by omega)]
  have hc3 : P.c 3 = p := by
    rw [mirPlan_c3, natCast_add_pos (s := 2) (t := 3 + 1 + 2) (u := 0) (by omega),
      Nat.cast_zero, add_zero]
  have hn0 : P.len 0 = 3 := mirPlan_len0
  have hn1 : P.len 1 = 1 := mirPlan_len1
  have hn2 : P.len 2 = 2 := mirPlan_len2
  have hn3 : P.len 3 = 2 := by
    rw [mirPlan_len3]
    omega
  have hU : ∑ s, (arcsOver dom P A s).card ≤ 4 * ((4 * w) ^ 2 * A.card) := by
    have ha0 : (arcsOver dom P A 0).card ≤ (4 * w) ^ 2 * A.card :=
      card_arcsOver_le_of_freeOn G dom ε P 0 p 2 hc0 (by omega) (by rw [hn0]; exact hf1)
    have ha1 : (arcsOver dom P A 1).card ≤ (4 * w) ^ 2 * A.card :=
      card_arcsOver_le_of_freeOn G dom ε P 1 p 5 hc1 (by omega)
        (by rw [hn1]; exact hf2.mono le_rfl (by norm_num))
    have ha2 : (arcsOver dom P A 2).card ≤ (4 * w) ^ 2 * A.card :=
      card_arcsOver_le_of_freeOn G dom ε P 2 p 6 hc2 (by omega)
        (by rw [hn2]; exact hf2.mono (by norm_num) (by norm_num))
    have ha3 : (arcsOver dom P A 3).card ≤ (4 * w) ^ 2 * A.card :=
      card_arcsOver_le_of_freeOn G dom ε P 3 p 0 (by rw [hc3, Nat.cast_zero, add_zero])
        (by omega) (by rw [hn3]; exact hf0)
    have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    omega
  have hκ : ∀ b ∈ centerE dom P A, cdom dom P b.2 = cdom dom P b.1 + 1 :=
    fun b hb => cdom_centerE hA hb
  set E' := topE (centerE dom P A) (cdom dom P) τ with hE'
  have hE'C : E' ⊆ centerE dom P A := topE_subset
  -- the half through `p + 5`, charged over the window at `p + 2`
  have hp0 : (pathsFrom E' (cdom dom P) 0).card ≤
      ((w * w) * (w * Fintype.card (Bool × Bool × Bool × Bool))) * (T + T) := by
    obtain ⟨ch, hcov, hch⟩ := exists_centerE_cover_of_len_three (G := G) hA hAE hrel (t := 0)
      hn0 (fun e he hd hfi => ((mem_aloneSet he).2.mpr (by rw [hd, hc0]; exact o2)).2 hfi)
      (fun e he hd hfo => n4 (by
        have h4 : dom e.1 = p + ((4 : ℕ) : ZMod k) := by
          rw [hd, hc0]
          push_cast
          ring
        have h := (mem_aloneSet he).2.mp hfo
        rw [h4] at h
        exact h))
    have h := card_pathsFrom_le_of_below_wt E' (cdom dom P) 0 ch
      ((Finset.filter_subset_filter _ hE'C).trans hcov) hch τ τ
      (fun q hq hq0 => by
        rcases (Finset.mem_filter.mp hq).2.1 hq0 with h | ⟨h, -⟩ <;> omega)
      (fun q hq hq0 => by
        refine (card_outOf_le_deg G (fun r hr => ?_)).trans (Nat.le_add_right _ _)
        obtain ⟨hrE', hr1⟩ := mem_outOf.mp hr
        have hcr : cdom dom P r.1 = 1 := by
          rw [hr1, hκ q (hE'C hq), hq0, zero_add]
        exact hAE (mem_of_centerE_len_one hA hn1 (hE'C hrE') hcr).1)
    exact h.trans (Nat.mul_le_mul_left _ (Nat.add_le_add (hT _) (hT _)))
  -- the half through `p`, charged over the window at `p`
  have h3 : (2 : ZMod 4) + 1 = 3 := by decide
  have hp2 : (pathsFrom E' (cdom dom P) 2).card ≤
      (w * w) * (w * T + w * A.card + 4 * w * A.card) := by
    obtain ⟨ch, hcov, hch⟩ := exists_centerE_cover_of_thin (G := G) hA hAE hrel (t := 3) hn3
      (fun e he hd hfi =>
        ((mem_aloneSet he).2.mpr (by rw [hd, hc3]; simpa [outAt] using o0)).2 hfi)
    have habove : ∀ q ∈ E', cdom dom P q.1 = 2 + 1 →
        (inTo (twoFrom dom A (p + ((6 : ℕ) : ZMod k))) q.1).card ≤ w * τ q.2 + w := by
      intro q hq hq3
      rw [h3] at hq3
      obtain ⟨y, hy1, -, -⟩ := mem_of_centerE_len_two hA hn3 (hE'C hq) hq3
      have hw : 0 < w := (G.chainOf (q.1, y)).pos
      have hle : τ q.1 ≤ τ q.2 := by
        rcases (Finset.mem_filter.mp hq).2.2 hq3 with h | ⟨h, -⟩ <;> omega
      set a := (inTo (twoFrom dom A (p + ((6 : ℕ) : ZMod k))) q.1).card with ha
      have hdiv : a / w ≤ τ q.1 :=
        (Nat.div_le_div_right (Nat.le_add_left _ _)).trans (Nat.le_add_left _ _)
      have hmod := Nat.div_add_mod a w
      have hlt := Nat.mod_lt a hw
      have hmul : w * (a / w) ≤ w * τ q.2 := Nat.mul_le_mul_left _ (hdiv.trans hle)
      omega
    have hdeg : ∀ q ∈ E', cdom dom P q.1 = 2 + 1 →
        (inTo E' q.1).card ≤ (inTo (twoFrom dom A (p + ((6 : ℕ) : ZMod k))) q.1).card := by
      intro q hq hq3
      rw [h3] at hq3
      apply Finset.card_le_card
      intro r hr
      obtain ⟨hrE', hr2⟩ := mem_inTo.mp hr
      have hcr : cdom dom P r.1 = 2 := by
        have h' := hκ r (hE'C hrE')
        rw [hr2, hq3] at h'
        rw [eq_sub_of_add_eq h'.symm]
        decide
      obtain ⟨y, h1, h2, hd⟩ := mem_of_centerE_len_two hA hn2 (hE'C hrE') hcr
      have e1 : dom y = dom r.1 + 1 := hA _ h1
      exact mem_inTo.mpr ⟨mem_compose.mpr ⟨y, Finset.mem_filter.mpr ⟨h1, hd.trans hc2⟩,
        Finset.mem_filter.mpr ⟨h2, by rw [e1, hd, hc2]⟩⟩, hr2⟩
    have h := card_pathsFrom_le_of_above_wt E' (cdom dom P) 2 (fun b hb => hκ b (hE'C hb)) ch
      (by rw [h3]; exact (Finset.filter_subset_filter _ hE'C).trans hcov) hch
      (fun v => (inTo (twoFrom dom A (p + ((6 : ℕ) : ZMod k))) v).card) (fun v => w * τ v + w)
      habove hdeg
    have hX : ((E'.filter (fun q => cdom dom P q.1 = 2 + 1)).image Prod.snd).card ≤ A.card := by
      refine (Finset.card_le_card fun x hx => ?_).trans
        (Finset.card_image_le (s := A) (f := Prod.snd))
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hqE', hq3⟩ := Finset.mem_filter.mp hq
      rw [h3] at hq3
      obtain ⟨y, -, hy2, -⟩ := mem_of_centerE_len_two hA hn3 (hE'C hqE') hq3
      exact Finset.mem_image.mpr ⟨(y, q.2), hy2, rfl⟩
    have hs1 : ∑ x ∈ (E'.filter (fun q => cdom dom P q.1 = 2 + 1)).image Prod.fst,
        (inTo (twoFrom dom A (p + ((6 : ℕ) : ZMod k))) x).card ≤ 4 * w * A.card := by
      rw [sum_card_inTo_eq]
      exact (Finset.card_filter_le _ _).trans hc6
    have hs2 : ∑ y ∈ (E'.filter (fun q => cdom dom P q.1 = 2 + 1)).image Prod.snd,
        (w * τ y + w) ≤ w * T + w * A.card := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul]
      calc w * ∑ y ∈ (E'.filter (fun q => cdom dom P q.1 = 2 + 1)).image Prod.snd, τ y +
            ((E'.filter (fun q => cdom dom P q.1 = 2 + 1)).image Prod.snd).card * w
          ≤ w * T + A.card * w := Nat.add_le_add (Nat.mul_le_mul_left _ (hT _))
            (Nat.mul_le_mul_right _ hX)
        _ = w * T + w * A.card := by ring
    refine h.trans (Nat.mul_le_mul_left _ ?_)
    have := Nat.add_le_add hs1 hs2
    omega
  obtain ⟨t, hv, hex, hsz⟩ := exists_rankTop_value P hA τ hU hp0 hp2
  refine ⟨t, hv, ?_, hsz.trans (top233_size_le k w A.card G.E.card _ _ ?_ ?_)⟩
  · rw [hex, hc0, hc1, hc3]
  · rw [hcard, ← hTdef]
    exact le_of_eq (by ring)
  · rw [← hTdef]
    exact two_charge_le w T A.card (by omega)

/-- A `Shape233` class read from its valley `p`, ranked by `rank233` and cut at `p + 5`, `p`,
`p + 1` and `p + 2`: the cycles whose values at `p` and `p + 2` rank below their value at `p + 5`
have a value of size at most `top233Bound`. Both halves are charged over their three-long windows,
the middles paying their tuples out of `p` and into `p + 2`. -/
theorem exists_top233_five_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk8 : k = 8) (ε : ZMod k → Bool × Bool) (p : ZMod k) (hs : Shape233 ε p) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        Below (rank233 G dom (aloneSet G dom ε) p) (x p) (x (p + ((5 : ℕ) : ZMod k))) ∧
        Below (rank233 G dom (aloneSet G dom ε) p) (x (p + ((2 : ℕ) : ZMod k)))
          (x (p + ((5 : ℕ) : ZMod k))))).image tupleSet ∧
      t.size ≤ top233Bound k w (aloneSet G dom ε).card G.E.card := by
  classical
  obtain ⟨hf0, hf1, hf2, -, o2, o5, -, n4, n7⟩ := hs
  have hAE : aloneSet G dom ε ⊆ G.E := aloneSet_subset ε
  have hA : ∀ e ∈ aloneSet G dom ε, dom e.2 = dom e.1 + 1 := fun e he => hdom e (hAE he)
  have hT := sum_rank233_le G dom ε p o2 n7
  have hcard : Fintype.card (Bool × Bool × Bool × Bool) = 16 := by
    simp [Fintype.card_prod, Fintype.card_bool]
  set A := aloneSet G dom ε with hAdef
  set τ := rank233 G dom A p with hτ
  set T := 2 * G.E.card + 8 * A.card with hTdef
  have hm : 3 + 1 + 1 < k := by omega
  set P := mirPlan (p + ((5 : ℕ) : ZMod k)) (a := 3) (b := 1) (c := 1) (by norm_num)
    (by norm_num) (by norm_num) hm with hP
  have hc0 : P.c 0 = p + ((5 : ℕ) : ZMod k) := mirPlan_c0
  have hc1 : P.c 1 = p := by
    rw [mirPlan_c1, natCast_add_pos (s := 5) (t := 3) (u := 0) (by omega), Nat.cast_zero,
      add_zero]
  have hc2 : P.c 2 = p + ((1 : ℕ) : ZMod k) := by
    rw [mirPlan_c2, natCast_add_pos (s := 5) (t := 3 + 1) (u := 1) (by omega)]
  have hc3 : P.c 3 = p + ((2 : ℕ) : ZMod k) := by
    rw [mirPlan_c3, natCast_add_pos (s := 5) (t := 3 + 1 + 1) (u := 2) (by omega)]
  have hn0 : P.len 0 = 3 := mirPlan_len0
  have hn1 : P.len 1 = 1 := mirPlan_len1
  have hn2 : P.len 2 = 1 := mirPlan_len2
  have hn3 : P.len 3 = 3 := by
    rw [mirPlan_len3]
    omega
  have hU : ∑ s, (arcsOver dom P A s).card ≤ 4 * ((4 * w) ^ 2 * A.card) := by
    have ha0 : (arcsOver dom P A 0).card ≤ (4 * w) ^ 2 * A.card :=
      card_arcsOver_le_of_freeOn G dom ε P 0 p 5 hc0 (by omega) (by rw [hn0]; exact hf2)
    have ha1 : (arcsOver dom P A 1).card ≤ (4 * w) ^ 2 * A.card :=
      card_arcsOver_le_of_freeOn G dom ε P 1 p 0 (by rw [hc1, Nat.cast_zero, add_zero])
        (by omega) (by rw [hn1]; exact hf0.mono le_rfl (by norm_num))
    have ha2 : (arcsOver dom P A 2).card ≤ (4 * w) ^ 2 * A.card :=
      card_arcsOver_le_of_freeOn G dom ε P 2 p 1 hc2 (by omega)
        (by rw [hn2]; exact hf0.mono (by norm_num) (by norm_num))
    have ha3 : (arcsOver dom P A 3).card ≤ (4 * w) ^ 2 * A.card :=
      card_arcsOver_le_of_freeOn G dom ε P 3 p 2 hc3 (by omega) (by rw [hn3]; exact hf1)
    have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    omega
  have hκ : ∀ b ∈ centerE dom P A, cdom dom P b.2 = cdom dom P b.1 + 1 :=
    fun b hb => cdom_centerE hA hb
  set E' := topE (centerE dom P A) (cdom dom P) τ with hE'
  have hE'C : E' ⊆ centerE dom P A := topE_subset
  -- the half through `p`, charged over the window at `p + 5`
  have hp0 : (pathsFrom E' (cdom dom P) 0).card ≤
      ((w * w) * (w * Fintype.card (Bool × Bool × Bool × Bool))) * (T + T) := by
    obtain ⟨ch, hcov, hch⟩ := exists_centerE_cover_of_len_three (G := G) hA hAE hrel (t := 0)
      hn0 (fun e he hd hfi => ((mem_aloneSet he).2.mpr (by rw [hd, hc0]; exact o5)).2 hfi)
      (fun e he hd hfo => n7 (by
        have h7 : dom e.1 = p + ((7 : ℕ) : ZMod k) := by
          rw [hd, hc0]
          push_cast
          ring
        have h := (mem_aloneSet he).2.mp hfo
        rw [h7] at h
        exact h))
    have h := card_pathsFrom_le_of_below_wt E' (cdom dom P) 0 ch
      ((Finset.filter_subset_filter _ hE'C).trans hcov) hch τ τ
      (fun q hq hq0 => by
        rcases (Finset.mem_filter.mp hq).2.1 hq0 with h | ⟨h, -⟩ <;> omega)
      (fun q hq hq0 => by
        refine (card_outOf_le_deg G (fun r hr => ?_)).trans (Nat.le_add_right _ _)
        obtain ⟨hrE', hr1⟩ := mem_outOf.mp hr
        have hcr : cdom dom P r.1 = 1 := by
          rw [hr1, hκ q (hE'C hq), hq0, zero_add]
        exact hAE (mem_of_centerE_len_one hA hn1 (hE'C hrE') hcr).1)
    exact h.trans (Nat.mul_le_mul_left _ (Nat.add_le_add (hT _) (hT _)))
  -- the half through `p + 2`, charged over the window at `p + 2`
  have h3 : (2 : ZMod 4) + 1 = 3 := by decide
  have hp2 : (pathsFrom E' (cdom dom P) 2).card ≤
      ((w * w) * (w * Fintype.card (Bool × Bool × Bool × Bool))) * (T + T) := by
    obtain ⟨ch, hcov, hch⟩ := exists_centerE_cover_of_len_three (G := G) hA hAE hrel (t := 3)
      hn3 (fun e he hd hfi => ((mem_aloneSet he).2.mpr (by rw [hd, hc3]; exact o2)).2 hfi)
      (fun e he hd hfo => n4 (by
        have h4 : dom e.1 = p + ((4 : ℕ) : ZMod k) := by
          rw [hd, hc3]
          push_cast
          ring
        have h := (mem_aloneSet he).2.mp hfo
        rw [h4] at h
        exact h))
    have h := card_pathsFrom_le_of_above_wt E' (cdom dom P) 2 (fun b hb => hκ b (hE'C hb)) ch
      (by rw [h3]; exact (Finset.filter_subset_filter _ hE'C).trans hcov) hch τ τ
      (fun q hq hq3 => by
        rw [h3] at hq3
        rcases (Finset.mem_filter.mp hq).2.2 hq3 with h | ⟨h, -⟩ <;> omega)
      (fun q hq hq3 => by
        rw [h3] at hq3
        refine (card_inTo_le_deg G (fun r hr => ?_)).trans (Nat.le_add_right _ _)
        obtain ⟨hrE', hr2⟩ := mem_inTo.mp hr
        have hcr : cdom dom P r.1 = 2 := by
          have h' := hκ r (hE'C hrE')
          rw [hr2, hq3] at h'
          rw [eq_sub_of_add_eq h'.symm]
          decide
        exact hAE (mem_of_centerE_len_one hA hn2 (hE'C hrE') hcr).1)
    exact h.trans (Nat.mul_le_mul_left _ (Nat.add_le_add (hT _) (hT _)))
  obtain ⟨t, hv, hex, hsz⟩ := exists_rankTop_value P hA τ hU hp0 hp2
  refine ⟨t, hv, ?_, hsz.trans (top233_size_le k w A.card G.E.card _ _ ?_ ?_)⟩
  · rw [hex, hc0, hc1, hc3]
  · rw [hcard, ← hTdef]
    exact le_of_eq (by ring)
  · rw [hcard, ← hTdef]
    exact le_of_eq (by ring)

/-- Over eight positions, a `Shape233` class read from its valley `p` has a value of its cycles of
size at most three `top233Bound` plus two: ranked by `rank233`, each of its three valleys as top has
a diagonal plan charged at the top on both halves, and the three tops' values sum. -/
theorem exists_shape233_skel_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk8 : k = 8) (ε : ZMod k → Bool × Bool) (p : ZMod k) (hs : Shape233 ε p) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ 3 * top233Bound k w (aloneSet G dom ε).card G.E.card + 2 := by
  classical
  have hA : ∀ e ∈ aloneSet G dom ε, dom e.2 = dom e.1 + 1 :=
    fun e he => hdom e (aloneSet_subset ε he)
  obtain ⟨t0, hv0, he0, hs0⟩ := exists_top233_zero_value G dom hdom hrel hk8 ε p hs
  obtain ⟨t1, hv1, he1, hs1⟩ := exists_top233_two_value G dom hdom hrel hk8 ε p hs
  obtain ⟨t2, hv2, he2, hs2⟩ := exists_top233_five_value G dom hdom hrel hk8 ε p hs
  have hne01 : p ≠ p + ((2 : ℕ) : ZMod k) := by
    have := natCast_ne_of_lt (k := k) (a := 0) (b := 2) (by omega) (by omega) (by omega) p
    simpa using this
  have hne12 : p + ((2 : ℕ) : ZMod k) ≠ p + ((5 : ℕ) : ZMod k) :=
    natCast_ne_of_lt (by omega) (by omega) (by omega) p
  have hne20 : p + ((5 : ℕ) : ZMod k) ≠ p := by
    have := natCast_ne_of_lt (k := k) (a := 5) (b := 0) (by omega) (by omega) (by omega) p
    simpa using this
  obtain ⟨t, hv, hex, hsz⟩ := exists_sum_tops hA (rank233 G dom (aloneSet G dom ε) p) hne01
    hne12 hne20 hv0 hv1 hv2 he0 he1 he2
  exact ⟨t, hv, hex, by omega⟩

/-- The 8-cycles of every width-`w` chain graph have a value of size at most `4^8 + 1` plus `4^8`
per-class bounds, each `O(w^3 N)`: the three-valley classes in the corners are the `Shape233`
classes, valued by the mixed rank, and the `Shape224` classes, valued through the skeleton, with no
residue. -/
theorem exists_eight_cycles_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk8 : k = 8) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom G.E).image tupleSet ∧
      t.size ≤ 4 ^ k + 1 + 4 ^ k * (classBound8 k w G.E.card +
        (3 * top233Bound k w G.E.card G.E.card + 2 + (4 * skelTopBound8 k w G.E.card + 3))) := by
  refine exists_eight_cycles_value_of_corners G dom hdom hrel hk8
    (fun ε hc q b1 b2 hw hb1 hb12 hb2 hv1 hv2 hno _ => ?_)
  have hcard : (aloneSet G dom ε).card ≤ G.E.card := Finset.card_le_card (aloneSet_subset ε)
  refine exists_threeValley8_value_of_shapes G dom hk8 ε hc hw hb1 hb12 hb2 hv1 hv2 hno
    (fun p hs => ?_) (fun p hs => ?_)
  · obtain ⟨t, hv, he, hsz⟩ := exists_shape233_skel_value G dom hdom hrel hk8 ε p hs
    refine ⟨t, hv, he, hsz.trans ?_⟩
    have htop : top233Bound k w (aloneSet G dom ε).card G.E.card ≤
        top233Bound k w G.E.card G.E.card := by
      unfold top233Bound
      gcongr
    omega
  · obtain ⟨t, hv, he, hsz⟩ := exists_shape224_skel_value G dom hdom hrel hk8 ε hc p hs
    refine ⟨t, hv, he, hsz.trans ?_⟩
    have hsk : skelTopBound8 k w (aloneSet G dom ε).card ≤ skelTopBound8 k w G.E.card := by
      unfold skelTopBound8
      gcongr
    omega

end CutValue

end BaseMonoidLattice
