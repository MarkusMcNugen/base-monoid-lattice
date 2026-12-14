/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.Shape233Value

/-!
# Tops ranked over a family of plans

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`. A window's center pairs number at most its arc sets (`card_winPairs_le`), and
a window over a free stretch carries at most `(4 w)^(len - 1) |A|` of them
(`card_arcsOver_le_of_freeOn_exp`). A center pair's ends start and end tuples of `A`
(`fst_mem_of_centerE`, `snd_mem_of_centerE`). Over a window with a split, the two-step paths of the
kept center pairs from the top's cut are charged with run labels at `(16 w)^len` times two weights
summed, the middle value paying its pairs out and the top carrying a weight at least that
(`card_pathsFrom_le_of_peak_wt`); mirrored at the window before the top
(`card_pathsFrom_le_of_peak_wt_three`).

Over a family of four-cut plans, rank a value by its degree plus, over every window of every plan,
its center pairs out and in divided by `w` to the window's length less one (`planRank`,
`deg_le_planRank`, `out_div_le_planRank`, `in_div_le_planRank`). With every window holding at most
`w^(len - 1) c |A|` pairs the rank sums to at most `2 |E| + 8 c n |A|` (`sum_planRank_le`,
`sum_planRank_le_c`). Ranked so, the cycles whose top among a plan's cuts is its cut `0` have a
value of size `O(w^e N)` whenever every window is free and at most `L` long and each half's two
windows run at most `e + 1` positions (`pow_charge_le_L`, `exists_planTop_valueL`; at `L = 3`,
`exists_planTop_value`): the middle value's pairs into the next window are fewer than `w` to that
window's length less one times one plus its rank, so at most as many times one plus the top's.

Four free windows whose consecutive pairs run at most `e + 1` positions give a value of a class's
cycles over the four plans cut there (`exists_rot4_value`). So do three free windows when each
window's start has an offset `d` on strictly inside the next window with `d` and `k - d` at most
`e + 1`: ranked over the three plans cut at the window starts and those offsets, every start as top
has both halves balanced (`exists_tops3_value`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

variable {V : Type*} [LinearOrder V] [Fintype V] {k w : ℕ} [NeZero k]

/-- The center pairs of a plan from the cut of window `t`. -/
noncomputable def winPairs (dom : V → ZMod k) (P : CutPlan k 4) (A : Finset (V × V))
    (t : ZMod 4) : Finset (V × V) :=
  (centerE dom P A).filter (fun b => cdom dom P b.1 = t)

omit [NeZero k] in
/-- A window's center pairs number at most its arc sets: each has one, and an arc set names its
pair. -/
lemma card_winPairs_le {dom : V → ZMod k} (P : CutPlan k 4) {A : Finset (V × V)}
    (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) (t : ZMod 4) :
    (winPairs dom P A t).card ≤ (arcsOver dom P A t).card := by
  classical
  set W := winPairs dom P A t with hW
  have hne : ∀ b ∈ W, 1 ≤ (arcSets dom P A t b.1 b.2).card := by
    intro b hb
    obtain ⟨hbC, hbt⟩ := Finset.mem_filter.mp hb
    obtain ⟨t', X, hX⟩ := mem_centerE.mp hbC
    have ht' : cdom dom P b.1 = t' := cdom_eq (dom_of_isArcFrom hA (mem_arcSets.mp hX)).1.symm
    exact Finset.card_pos.mpr ⟨X, (ht'.symm.trans hbt) ▸ hX⟩
  have hdisj : Set.PairwiseDisjoint (W : Set (V × V)) (fun b => arcSets dom P A t b.1 b.2) := by
    intro b _ b' _ hbb
    rw [Function.onFun, Finset.disjoint_left]
    intro X hX hX'
    obtain ⟨h1, h2⟩ := eq_of_isArcFrom (mem_arcSets.mp hX) (mem_arcSets.mp hX')
    exact hbb (Prod.ext h1 h2)
  calc W.card = ∑ _b ∈ W, 1 := by rw [Finset.card_eq_sum_ones]
    _ ≤ ∑ b ∈ W, (arcSets dom P A t b.1 b.2).card := Finset.sum_le_sum hne
    _ = (W.biUnion (fun b => arcSets dom P A t b.1 b.2)).card :=
        (Finset.card_biUnion hdisj).symm
    _ ≤ (arcsOver dom P A t).card := by
        apply Finset.card_le_card
        intro X hX
        obtain ⟨b, _, hb⟩ := Finset.mem_biUnion.mp hX
        have hXa := mem_arcSets.mp hb
        unfold arcsOver
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨hXa.1.1, hXa.1⟩

omit [NeZero k] in
/-- A center pair's first value starts a tuple of `A`. -/
lemma fst_mem_of_centerE {dom : V → ZMod k} {m : ℕ} {P : CutPlan k m} {A : Finset (V × V)}
    {q : V × V} (hq : q ∈ centerE dom P A) : q.1 ∈ A.image Prod.fst := by
  obtain ⟨t, X, hX⟩ := mem_centerE.mp hq
  obtain ⟨e, he, -, he1⟩ := (mem_arcSets.mp hX).2.1
  exact Finset.mem_image.mpr ⟨e, (mem_arcSets.mp hX).1.1 he, he1⟩

omit [NeZero k] in
/-- A center pair's second value ends a tuple of `A`. -/
lemma snd_mem_of_centerE {dom : V → ZMod k} {m : ℕ} {P : CutPlan k m} {A : Finset (V × V)}
    {q : V × V} (hq : q ∈ centerE dom P A) : q.2 ∈ A.image Prod.snd := by
  obtain ⟨t, X, hX⟩ := mem_centerE.mp hq
  obtain ⟨e, he, -, he2⟩ := (mem_arcSets.mp hX).2.2
  exact Finset.mem_image.mpr ⟨e, (mem_arcSets.mp hX).1.1 he, he2⟩

omit [Fintype V] in
/-- A window over a free stretch of offsets read from `p` carries at most `(4 w)^(len - 1) |A|` arc
sets of an alone class. -/
lemma card_arcsOver_le_of_freeOn_exp (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (ε : ZMod k → Bool × Bool) {m : ℕ} (P : CutPlan k m) (s : ZMod m) (p : ZMod k) (o : ℕ)
    (hcs : P.c s = p + (o : ZMod k)) (hf : FreeOn ε p o (o + P.len s)) :
    (arcsOver dom P (aloneSet G dom ε) s).card ≤
      (4 * w) ^ (P.len s - 1) * (aloneSet G dom ε).card := by
  classical
  have hAE : aloneSet G dom ε ⊆ G.E := aloneSet_subset ε
  have hpos := P.len_pos s
  obtain ⟨j, hj0, hj1, hin, hout⟩ := exists_mark_split (by omega) hf
  exact card_arcsOver_le_peak (dom := dom) P hAE s (j := j - o) (by omega)
    (fun e he r hr hpos hE => by
      have hd : dom e.1 = p + (o : ZMod k) + (r : ZMod k) := by rw [hpos, hcs]
      exact hin (o + r) (by omega) (by omega)
        ((mark_in_iff hd).mp ((mem_aloneSet he).1.mp (fatInAlone_of_entry hE))))
    (fun e he r hr1 hr2 hpos hX => by
      have hd : dom e.1 = p + (o : ZMod k) + (r : ZMod k) := by rw [hpos, hcs]
      exact hout (o + r) (by omega) (by omega)
        ((mark_out_iff hd).mp ((mem_aloneSet he).2.mp (fatOutAlone_of_exit hX))))

omit [NeZero k] in
/-- The two-step paths from position `0` of kept center pairs charged over the window at the top
with run labels: when every kept pair from `0` has its second value's weight `tb` at most its first
value's weight `ta`, that second value has at most `tb` kept pairs out, and the window at the top
holds no tuple fat at its second value alone before a split and none fat at its first value alone
after it, the paths number at most `(16 w)^len` times the weights summed over the pairs' values. -/
theorem card_pathsFrom_le_of_peak_wt {G : ChainGraph V (ZMod k) w} {dom : V → ZMod k}
    (P : CutPlan k 4) {A : Finset (V × V)} (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1)
    (hrel : ∀ e ∈ G.E, G.rel e = dom e.1) (hAE : A ⊆ G.E) (E' : Finset (V × V))
    (hE' : E' ⊆ centerE dom P A) {s : ℕ} (hs : s < P.len 0)
    (hin : ∀ e ∈ A, ∀ r : ℕ, r < s → dom e.1 = P.c 0 + (r : ZMod k) →
      ¬ (G.FatIn e ∧ ¬ G.FatOut e))
    (hout : ∀ e ∈ A, ∀ r : ℕ, s < r → r < P.len 0 → dom e.1 = P.c 0 + (r : ZMod k) →
      ¬ (G.FatOut e ∧ ¬ G.FatIn e))
    (ta tb : V → ℕ) (hbelow : ∀ q ∈ E', cdom dom P q.1 = 0 → tb q.2 ≤ ta q.1)
    (hdeg : ∀ q ∈ E', cdom dom P q.1 = 0 → (outOf E' q.2).card ≤ tb q.2) :
    (pathsFrom E' (cdom dom P) 0).card ≤
      (16 * w) ^ P.len 0 * (∑ x ∈ (E'.filter (fun q => cdom dom P q.1 = 0)).image Prod.fst, ta x +
        ∑ y ∈ (E'.filter (fun q => cdom dom P q.1 = 0)).image Prod.snd, tb y) := by
  classical
  set R := E'.filter (fun q => cdom dom P q.1 = 0) with hR
  have hC : ∀ b ∈ R, (arcSets dom P A 0 b.1 b.2).Nonempty := by
    intro b hb
    obtain ⟨hbE, hb0⟩ := Finset.mem_filter.mp hb
    obtain ⟨t', X, hX⟩ := mem_centerE.mp (hE' hbE)
    have ht' : cdom dom P b.1 = t' := cdom_eq (dom_of_isArcFrom hA (mem_arcSets.mp hX)).1.symm
    exact ⟨X, (ht'.symm.trans hb0) ▸ hX⟩
  calc (pathsFrom E' (cdom dom P) 0).card
      ≤ ∑ q ∈ R, (outOf E' q.2).card := card_pathsFrom_le_sum E' (cdom dom P) 0
    _ ≤ ∑ q ∈ R, min (ta q.1) (tb q.2) := Finset.sum_le_sum fun q hq => by
        obtain ⟨hqE, hq0⟩ := Finset.mem_filter.mp hq
        exact le_min ((hdeg q hqE hq0).trans (hbelow q hqE hq0)) (hdeg q hqE hq0)
    _ ≤ _ := sum_min_le_of_peak hrel hAE hs hin hout R hC ta tb

omit [NeZero k] in
/-- Mirrored: the two-step paths from position `2` of kept center pairs charged over the window at
cut `3` with run labels, when every kept pair from `3` has its first value's weight `ta` at most
its second value's weight `tb`, that first value has at most `ta` kept pairs in, and that window
has a split. -/
theorem card_pathsFrom_le_of_peak_wt_three {G : ChainGraph V (ZMod k) w} {dom : V → ZMod k}
    (P : CutPlan k 4) {A : Finset (V × V)} (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1)
    (hrel : ∀ e ∈ G.E, G.rel e = dom e.1) (hAE : A ⊆ G.E) (E' : Finset (V × V))
    (hE' : E' ⊆ centerE dom P A) {s : ℕ} (hs : s < P.len 3)
    (hin : ∀ e ∈ A, ∀ r : ℕ, r < s → dom e.1 = P.c 3 + (r : ZMod k) →
      ¬ (G.FatIn e ∧ ¬ G.FatOut e))
    (hout : ∀ e ∈ A, ∀ r : ℕ, s < r → r < P.len 3 → dom e.1 = P.c 3 + (r : ZMod k) →
      ¬ (G.FatOut e ∧ ¬ G.FatIn e))
    (ta tb : V → ℕ) (habove : ∀ q ∈ E', cdom dom P q.1 = 3 → ta q.1 ≤ tb q.2)
    (hdeg : ∀ q ∈ E', cdom dom P q.1 = 3 → (inTo E' q.1).card ≤ ta q.1) :
    (pathsFrom E' (cdom dom P) 2).card ≤
      (16 * w) ^ P.len 3 * (∑ x ∈ (E'.filter (fun q => cdom dom P q.1 = 3)).image Prod.fst, ta x +
        ∑ y ∈ (E'.filter (fun q => cdom dom P q.1 = 3)).image Prod.snd, tb y) := by
  classical
  have h3 : (2 : ZMod 4) + 1 = 3 := by decide
  set R := E'.filter (fun q => cdom dom P q.1 = 3) with hR
  have hC : ∀ b ∈ R, (arcSets dom P A 3 b.1 b.2).Nonempty := by
    intro b hb
    obtain ⟨hbE, hb3⟩ := Finset.mem_filter.mp hb
    obtain ⟨t', X, hX⟩ := mem_centerE.mp (hE' hbE)
    have ht' : cdom dom P b.1 = t' := cdom_eq (dom_of_isArcFrom hA (mem_arcSets.mp hX)).1.symm
    exact ⟨X, (ht'.symm.trans hb3) ▸ hX⟩
  have hsum := card_pathsFrom_le_sum_prev E' (cdom dom P) 2
    (fun b hb => cdom_centerE hA (hE' hb))
  rw [h3] at hsum
  calc (pathsFrom E' (cdom dom P) 2).card
      ≤ ∑ q ∈ R, (inTo E' q.1).card := hsum
    _ ≤ ∑ q ∈ R, min (ta q.1) (tb q.2) := Finset.sum_le_sum fun q hq => by
        obtain ⟨hqE, hq3⟩ := Finset.mem_filter.mp hq
        exact le_min (hdeg q hqE hq3) ((hdeg q hqE hq3).trans (habove q hqE hq3))
    _ ≤ _ := sum_min_le_of_peak hrel hAE hs hin hout R hC ta tb

/-- The rank over a family of plans: a value's degree plus, over every window of every plan, its
center pairs out and in divided by `w` to the window's length less one. -/
noncomputable def planRank (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (A : Finset (V × V)) {n : ℕ} (P : Fin n → CutPlan k 4) (v : V) : ℕ :=
  G.deg v + ∑ i, ∑ t : ZMod 4, ((outOf (winPairs dom (P i) A t) v).card +
    (inTo (winPairs dom (P i) A t) v).card) / w ^ ((P i).len t - 1)

omit [NeZero k] in
lemma deg_le_planRank (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k) (A : Finset (V × V))
    {n : ℕ} (P : Fin n → CutPlan k 4) (v : V) : G.deg v ≤ planRank G dom A P v :=
  Nat.le_add_right _ _

omit [NeZero k] in
/-- A value's center pairs out over a window of a plan, divided by `w` to the window's length less
one, are at most its rank. -/
lemma out_div_le_planRank (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k) (A : Finset (V × V))
    {n : ℕ} (P : Fin n → CutPlan k 4) (i : Fin n) (t : ZMod 4) (v : V) :
    (outOf (winPairs dom (P i) A t) v).card / w ^ ((P i).len t - 1) ≤ planRank G dom A P v := by
  unfold planRank
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t))
  exact Nat.div_le_div_right (Nat.le_add_right _ _)

omit [NeZero k] in
/-- A value's center pairs in over a window of a plan, divided by `w` to the window's length less
one, are at most its rank. -/
lemma in_div_le_planRank (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k) (A : Finset (V × V))
    {n : ℕ} (P : Fin n → CutPlan k 4) (i : Fin n) (t : ZMod 4) (v : V) :
    (inTo (winPairs dom (P i) A t) v).card / w ^ ((P i).len t - 1) ≤ planRank G dom A P v := by
  unfold planRank
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ t))
  exact Nat.div_le_div_right (Nat.le_add_left _ _)

omit [NeZero k] in
/-- With every window of every plan holding at most `w` to its length less one times `16 |A|`
center pairs, the rank sums over any values to at most `2 |E| + 128 n |A|`. -/
lemma sum_planRank_le (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k) (A : Finset (V × V))
    {n : ℕ} (P : Fin n → CutPlan k 4)
    (hW : ∀ i t, (winPairs dom (P i) A t).card ≤ w ^ ((P i).len t - 1) * (16 * A.card))
    (X : Finset V) :
    ∑ v ∈ X, planRank G dom A P v ≤ 2 * G.E.card + 128 * n * A.card := by
  classical
  unfold planRank
  rw [Finset.sum_add_distrib]
  have hdeg : ∑ v ∈ X, G.deg v ≤ 2 * G.E.card := sum_card_outOf_add_inTo_le G.E X
  have hwin : ∀ (i : Fin n) (t : ZMod 4), ∑ v ∈ X, ((outOf (winPairs dom (P i) A t) v).card +
      (inTo (winPairs dom (P i) A t) v).card) / w ^ ((P i).len t - 1) ≤ 32 * A.card := by
    intro i t
    set D := w ^ ((P i).len t - 1) with hD
    set W := winPairs dom (P i) A t with hWdef
    have h1 : ∑ v ∈ X, ((outOf W v).card + (inTo W v).card) / D ≤
        (∑ v ∈ X, ((outOf W v).card + (inTo W v).card)) / D := by
      rcases Nat.eq_zero_or_pos D with hD0 | hD0
      · simp [hD0]
      · rw [Nat.le_div_iff_mul_le hD0, Finset.sum_mul]
        exact Finset.sum_le_sum fun v _ => Nat.div_mul_le_self _ _
    have h2 : ∑ v ∈ X, ((outOf W v).card + (inTo W v).card) ≤ 2 * W.card :=
      sum_card_outOf_add_inTo_le W X
    have h3 : 2 * W.card ≤ D * (32 * A.card) := by
      calc 2 * W.card ≤ 2 * (D * (16 * A.card)) := Nat.mul_le_mul_left _ (hW i t)
        _ = D * (32 * A.card) := by ring
    exact h1.trans ((Nat.div_le_div_right h2).trans (Nat.div_le_of_le_mul h3))
  have hrest : ∑ v ∈ X, ∑ i, ∑ t : ZMod 4, ((outOf (winPairs dom (P i) A t) v).card +
      (inTo (winPairs dom (P i) A t) v).card) / w ^ ((P i).len t - 1) ≤ 128 * n * A.card := by
    rw [Finset.sum_comm]
    calc ∑ i, ∑ v ∈ X, ∑ t : ZMod 4, ((outOf (winPairs dom (P i) A t) v).card +
          (inTo (winPairs dom (P i) A t) v).card) / w ^ ((P i).len t - 1)
        ≤ ∑ _i : Fin n, 4 * (32 * A.card) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Finset.sum_comm]
          calc ∑ t : ZMod 4, ∑ v ∈ X, ((outOf (winPairs dom (P i) A t) v).card +
                (inTo (winPairs dom (P i) A t) v).card) / w ^ ((P i).len t - 1)
              ≤ ∑ _t : ZMod 4, 32 * A.card := Finset.sum_le_sum fun t _ => hwin i t
            _ = 4 * (32 * A.card) := by
                rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
      _ = 128 * n * A.card := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring
  omega

/-- `(16 w)^a (w^b X + (4 w)^b A)` with `1 ≤ a ≤ 3`, `b ≤ 2` and `a + b ≤ e` is at most
`65536 w^e (X + A)`. -/
lemma pow_charge_le {a b e X A : ℕ} (ha : 1 ≤ a) (ha3 : a ≤ 3) (hb : b ≤ 2) (hab : a + b ≤ e) :
    (16 * w) ^ a * (w ^ b * X + (4 * w) ^ b * A) ≤ 65536 * (w ^ e * (X + A)) := by
  rcases Nat.eq_zero_or_pos w with hw | hw
  · subst hw
    rw [mul_zero, zero_pow (by omega), zero_mul]
    exact Nat.zero_le _
  · have h1 : 16 ^ a ≤ 4096 := (Nat.pow_le_pow_right (by norm_num) ha3).trans (by norm_num)
    have h2 : 4 ^ b ≤ 16 := (Nat.pow_le_pow_right (by norm_num) hb).trans (by norm_num)
    have h3 : w ^ (a + b) ≤ w ^ e := Nat.pow_le_pow_right hw hab
    have h4 : w ^ b ≤ 4 ^ b * w ^ b := Nat.le_mul_of_pos_left _ (pow_pos (by norm_num) _)
    calc (16 * w) ^ a * (w ^ b * X + (4 * w) ^ b * A)
        = 16 ^ a * w ^ a * (w ^ b * X + 4 ^ b * w ^ b * A) := by rw [mul_pow, mul_pow]
      _ ≤ 16 ^ a * w ^ a * (4 ^ b * w ^ b * X + 4 ^ b * w ^ b * A) := by gcongr
      _ = 16 ^ a * 4 ^ b * w ^ (a + b) * (X + A) := by ring
      _ ≤ 4096 * 16 * w ^ e * (X + A) := by gcongr
      _ = 65536 * (w ^ e * (X + A)) := by ring

/-- Over a four-cut plan ranked by `τ`, the cycles whose values at cuts `1` and `3` rank below their
value at cut `0` and whose values at cuts `0` and `2` a filter keeps have a value of size at most
`2 (U + 1 + 6 B0 + 2 B2) + (2 k + 2) U` when the arc sets over the windows number at most `U` and
the two-step paths of the kept center pairs from positions `0` and `2` at most `B0` and `B2`. -/
theorem exists_rankTopF_value {dom : V → ZMod k} (P : CutPlan k 4) {A : Finset (V × V)}
    (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) (τ : V → ℕ) (F : V × V → Prop) [DecidablePred F]
    {U B0 B2 : ℕ} (hU : ∑ s, (arcsOver dom P A s).card ≤ U)
    (hp0 : (pathsFrom (topE (centerE dom P A) (cdom dom P) τ) (cdom dom P) 0).card ≤ B0)
    (hp2 : (pathsFrom (topE (centerE dom P A) (cdom dom P) τ) (cdom dom P) 2).card ≤ B2) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom A).filter (fun x => Below τ (x (P.c 1)) (x (P.c 0)) ∧
        Below τ (x (P.c 3)) (x (P.c 0)) ∧ F (x (P.c 0), x (P.c 2)))).image tupleSet ∧
      t.size ≤ 2 * (U + 1 + 6 * B0 + 2 * B2) + (2 * k + 2) * U := by
  classical
  obtain ⟨t, hv, hex, hsz⟩ := exists_diagCut_bound_value P hA
    (topE (centerE dom P A) (cdom dom P) τ) topE_subset (topQ τ)
    (cycles_topE (fun b hb => cdom_centerE hA hb)) F hU hp0 hp2
  refine ⟨t, hv, ?_, hsz⟩
  rw [hex]
  congr 1
  apply Finset.filter_congr
  intro x _
  simp only [topQ, and_assoc]

omit [NeZero k] in
/-- With every window of every plan holding at most `w` to its length less one times `c |A|`
center pairs, the rank sums over any values to at most `2 |E| + 8 c n |A|`. -/
lemma sum_planRank_le_c (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k) (A : Finset (V × V))
    {n c : ℕ} (P : Fin n → CutPlan k 4)
    (hW : ∀ i t, (winPairs dom (P i) A t).card ≤ w ^ ((P i).len t - 1) * (c * A.card))
    (X : Finset V) :
    ∑ v ∈ X, planRank G dom A P v ≤ 2 * G.E.card + 8 * c * n * A.card := by
  classical
  unfold planRank
  rw [Finset.sum_add_distrib]
  have hdeg : ∑ v ∈ X, G.deg v ≤ 2 * G.E.card := sum_card_outOf_add_inTo_le G.E X
  have hwin : ∀ (i : Fin n) (t : ZMod 4), ∑ v ∈ X, ((outOf (winPairs dom (P i) A t) v).card +
      (inTo (winPairs dom (P i) A t) v).card) / w ^ ((P i).len t - 1) ≤ 2 * c * A.card := by
    intro i t
    set D := w ^ ((P i).len t - 1) with hD
    set W := winPairs dom (P i) A t with hWdef
    have h1 : ∑ v ∈ X, ((outOf W v).card + (inTo W v).card) / D ≤
        (∑ v ∈ X, ((outOf W v).card + (inTo W v).card)) / D := by
      rcases Nat.eq_zero_or_pos D with hD0 | hD0
      · simp [hD0]
      · rw [Nat.le_div_iff_mul_le hD0, Finset.sum_mul]
        exact Finset.sum_le_sum fun v _ => Nat.div_mul_le_self _ _
    have h2 : ∑ v ∈ X, ((outOf W v).card + (inTo W v).card) ≤ 2 * W.card :=
      sum_card_outOf_add_inTo_le W X
    have h3 : 2 * W.card ≤ D * (2 * c * A.card) := by
      calc 2 * W.card ≤ 2 * (D * (c * A.card)) := Nat.mul_le_mul_left _ (hW i t)
        _ = D * (2 * c * A.card) := by ring
    exact h1.trans ((Nat.div_le_div_right h2).trans (Nat.div_le_of_le_mul h3))
  have hrest : ∑ v ∈ X, ∑ i, ∑ t : ZMod 4, ((outOf (winPairs dom (P i) A t) v).card +
      (inTo (winPairs dom (P i) A t) v).card) / w ^ ((P i).len t - 1) ≤ 8 * c * n * A.card := by
    rw [Finset.sum_comm]
    calc ∑ i, ∑ v ∈ X, ∑ t : ZMod 4, ((outOf (winPairs dom (P i) A t) v).card +
          (inTo (winPairs dom (P i) A t) v).card) / w ^ ((P i).len t - 1)
        ≤ ∑ _i : Fin n, 4 * (2 * c * A.card) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [Finset.sum_comm]
          calc ∑ t : ZMod 4, ∑ v ∈ X, ((outOf (winPairs dom (P i) A t) v).card +
                (inTo (winPairs dom (P i) A t) v).card) / w ^ ((P i).len t - 1)
              ≤ ∑ _t : ZMod 4, 2 * c * A.card := Finset.sum_le_sum fun t _ => hwin i t
            _ = 4 * (2 * c * A.card) := by
                rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
      _ = 8 * c * n * A.card := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring
  omega

/-- `(16 w)^a (w^b X + (4 w)^b A)` with `1 ≤ a ≤ L`, `b + 1 ≤ L` and `a + b ≤ e` is at most
`16^L 4^(L - 1) w^e (X + A)`. -/
lemma pow_charge_le_L {a b e L X A : ℕ} (ha : 1 ≤ a) (haL : a ≤ L) (hbL : b + 1 ≤ L)
    (hab : a + b ≤ e) :
    (16 * w) ^ a * (w ^ b * X + (4 * w) ^ b * A) ≤ 16 ^ L * 4 ^ (L - 1) * (w ^ e * (X + A)) := by
  rcases Nat.eq_zero_or_pos w with hw | hw
  · subst hw
    rw [mul_zero, zero_pow (by omega), zero_mul]
    exact Nat.zero_le _
  · have h1 : 16 ^ a ≤ 16 ^ L := Nat.pow_le_pow_right (by norm_num) haL
    have h2 : 4 ^ b ≤ 4 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : w ^ (a + b) ≤ w ^ e := Nat.pow_le_pow_right hw hab
    have h4 : w ^ b ≤ 4 ^ b * w ^ b := Nat.le_mul_of_pos_left _ (pow_pos (by norm_num) _)
    calc (16 * w) ^ a * (w ^ b * X + (4 * w) ^ b * A)
        = 16 ^ a * w ^ a * (w ^ b * X + 4 ^ b * w ^ b * A) := by rw [mul_pow, mul_pow]
      _ ≤ 16 ^ a * w ^ a * (4 ^ b * w ^ b * X + 4 ^ b * w ^ b * A) := by gcongr
      _ = 16 ^ a * 4 ^ b * w ^ (a + b) * (X + A) := by ring
      _ ≤ 16 ^ L * 4 ^ (L - 1) * w ^ e * (X + A) := by gcongr
      _ = 16 ^ L * 4 ^ (L - 1) * (w ^ e * (X + A)) := by ring

/-- The size bound of one top ranked over `n` plans with windows at most `L` long, for exponent
`e`. -/
def planTopBoundL (k w e n L A E : ℕ) : ℕ :=
  2 * (4 * ((4 * w) ^ (L - 1) * A) + 1 +
    8 * (16 ^ L * 4 ^ (L - 1) * (w ^ e * (2 * E + 8 * 4 ^ (L - 1) * n * A + A + A)))) +
    (2 * k + 2) * (4 * ((4 * w) ^ (L - 1) * A))

/-- The size bound of one top ranked over `n` plans, for exponent `e`. -/
def planTopBound (k w e n A E : ℕ) : ℕ :=
  2 * (4 * ((4 * w) ^ 2 * A) + 1 + 8 * (65536 * (w ^ e * (2 * E + 128 * n * A + A + A)))) +
    (2 * k + 2) * (4 * ((4 * w) ^ 2 * A))

/-- Over a family of four-cut plans with every window free and at most `L` long, ranked by
`planRank`, the cycles whose values at a plan's cuts `1` and `3` rank below their value at its cut
`0`, and whose values at its cuts `0` and `2` a filter keeps, have a value of size at most
`planTopBoundL` when each half's two windows run at most `e + 1` positions: each half is charged
over the window at the top, its middle paying its pairs into the next window. -/
theorem exists_planTop_valueL (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (ε : ZMod k → Bool × Bool) {n : ℕ} (P : Fin n → CutPlan k 4) (q : ZMod k)
    (hfree : ∀ i t, ∃ o : ℕ, (P i).c t = q + (o : ZMod k) ∧ FreeOn ε q o (o + (P i).len t))
    {L : ℕ} (hlen : ∀ i t, (P i).len t ≤ L) (j : Fin n) {e : ℕ}
    (he0 : (P j).len 0 + (P j).len 1 ≤ e + 1) (he3 : (P j).len 3 + (P j).len 2 ≤ e + 1)
    (F : V × V → Prop) [DecidablePred F] :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        Below (planRank G dom (aloneSet G dom ε) P) (x ((P j).c 1)) (x ((P j).c 0)) ∧
        Below (planRank G dom (aloneSet G dom ε) P) (x ((P j).c 3)) (x ((P j).c 0)) ∧
        F (x ((P j).c 0), x ((P j).c 2)))).image tupleSet ∧
      t.size ≤ planTopBoundL k w e n L (aloneSet G dom ε).card G.E.card := by
  classical
  have hAE : aloneSet G dom ε ⊆ G.E := aloneSet_subset ε
  have hA : ∀ e ∈ aloneSet G dom ε, dom e.2 = dom e.1 + 1 := fun e he => hdom e (hAE he)
  have harcs : ∀ i t, (arcsOver dom (P i) (aloneSet G dom ε) t).card ≤
      (4 * w) ^ ((P i).len t - 1) * (aloneSet G dom ε).card := by
    intro i t
    obtain ⟨o, hcs, hf⟩ := hfree i t
    exact card_arcsOver_le_of_freeOn_exp G dom ε (P i) t q o hcs hf
  have hW : ∀ i t, (winPairs dom (P i) (aloneSet G dom ε) t).card ≤
      w ^ ((P i).len t - 1) * (4 ^ (L - 1) * (aloneSet G dom ε).card) := by
    intro i t
    refine (card_winPairs_le (P i) hA t).trans ((harcs i t).trans ?_)
    have hl := hlen i t
    have h4 : 4 ^ ((P i).len t - 1) ≤ 4 ^ (L - 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    calc (4 * w) ^ ((P i).len t - 1) * (aloneSet G dom ε).card
        = 4 ^ ((P i).len t - 1) * w ^ ((P i).len t - 1) * (aloneSet G dom ε).card := by
          rw [mul_pow]
      _ ≤ 4 ^ (L - 1) * w ^ ((P i).len t - 1) * (aloneSet G dom ε).card := by gcongr
      _ = w ^ ((P i).len t - 1) * (4 ^ (L - 1) * (aloneSet G dom ε).card) := by ring
  have hT := sum_planRank_le_c G dom (aloneSet G dom ε) P hW
  have hout_div := out_div_le_planRank G dom (aloneSet G dom ε) P j
  have hin_div := in_div_le_planRank G dom (aloneSet G dom ε) P j
  have harcsj := harcs j
  have hWj := card_winPairs_le (P j) hA
  have hfreej := hfree j
  have hlenj := hlen j
  set A := aloneSet G dom ε with hAdef
  set τ := planRank G dom A P with hτ
  set T := 2 * G.E.card + 8 * 4 ^ (L - 1) * n * A.card with hTdef
  set Q := P j with hQ
  -- the split of each of the plan's windows
  have hsplit : ∀ t, ∃ s, s < Q.len t ∧
      (∀ e ∈ A, ∀ r : ℕ, r < s → dom e.1 = Q.c t + (r : ZMod k) →
        ¬ (G.FatIn e ∧ ¬ G.FatOut e)) ∧
      (∀ e ∈ A, ∀ r : ℕ, s < r → r < Q.len t → dom e.1 = Q.c t + (r : ZMod k) →
        ¬ (G.FatOut e ∧ ¬ G.FatIn e)) := by
    intro t
    obtain ⟨o, hcs, hf⟩ := hfreej t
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
              have hl := hlenj s
              exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hw (by omega))
      _ = 4 * ((4 * w) ^ (L - 1) * A.card) := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  have hκ : ∀ b ∈ centerE dom Q A, cdom dom Q b.2 = cdom dom Q b.1 + 1 :=
    fun b hb => cdom_centerE hA hb
  set E' := topE (centerE dom Q A) (cdom dom Q) τ with hE'
  have hE'C : E' ⊆ centerE dom Q A := topE_subset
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
      have hdiv := hout_div 1 x.2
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
    have hl0 := hlenj 0
    have hl1 := hlenj 1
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
      have hdiv := hin_div 2 x.1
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
    have hl0 := hlenj 3
    have hl1 := hlenj 2
    calc (pathsFrom E' (cdom dom Q) 2).card
        ≤ (16 * w) ^ Q.len 3 * (w ^ (Q.len 2 - 1) * (T + A.card) +
            (4 * w) ^ (Q.len 2 - 1) * A.card) :=
          h.trans (Nat.mul_le_mul_left _ ((Nat.add_le_add hs1 hs2).trans_eq (add_comm _ _)))
      _ ≤ 16 ^ L * 4 ^ (L - 1) * (w ^ e * (T + A.card + A.card)) :=
          pow_charge_le_L (by omega) (by omega) (by omega) (by omega)
  obtain ⟨t, hv, hex, hsz⟩ := exists_rankTopF_value Q hA τ F hU hp0 hp2
  refine ⟨t, hv, hex, hsz.trans ?_⟩
  unfold planTopBoundL
  rw [← hTdef]
  omega

/-- Windows at most three long: the cycles a plan's cut `0` tops have a value of size at most
`planTopBound`, `planTopBoundL` at `L = 3`. -/
theorem exists_planTop_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (ε : ZMod k → Bool × Bool) {n : ℕ} (P : Fin n → CutPlan k 4) (q : ZMod k)
    (hfree : ∀ i t, ∃ o : ℕ, (P i).c t = q + (o : ZMod k) ∧ FreeOn ε q o (o + (P i).len t))
    (hlen : ∀ i t, (P i).len t ≤ 3) (j : Fin n) {e : ℕ}
    (he0 : (P j).len 0 + (P j).len 1 ≤ e + 1) (he3 : (P j).len 3 + (P j).len 2 ≤ e + 1)
    (F : V × V → Prop) [DecidablePred F] :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        Below (planRank G dom (aloneSet G dom ε) P) (x ((P j).c 1)) (x ((P j).c 0)) ∧
        Below (planRank G dom (aloneSet G dom ε) P) (x ((P j).c 3)) (x ((P j).c 0)) ∧
        F (x ((P j).c 0), x ((P j).c 2)))).image tupleSet ∧
      t.size ≤ planTopBound k w e n (aloneSet G dom ε).card G.E.card :=
  exists_planTop_valueL G dom hdom hrel ε P q hfree hlen j he0 he3 F

/-- Over `k` positions, an alone class read from `q` with free windows `[0, a)`, `[a, a + b)`,
`[a + b, a + b + c)` and `[a + b + c, k)`, each at most three long and every two consecutive ones
running at most `e + 1` positions, has a value of its cycles of size at most four `planTopBound`
plus three: ranked over the four plans cut there, one from each cut, every cut as top has both
halves charged at the top, and the four tops' values sum. -/
theorem exists_rot4_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (ε : ZMod k → Bool × Bool) (q : ZMod k) {a b c d e : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hsum : a + b + c + d = k) (ha3 : a ≤ 3) (hb3 : b ≤ 3)
    (hc3 : c ≤ 3) (hd3 : d ≤ 3) (hab : a + b ≤ e + 1) (hbc : b + c ≤ e + 1)
    (hcd : c + d ≤ e + 1) (hda : d + a ≤ e + 1) (hf0 : FreeOn ε q 0 a)
    (hf1 : FreeOn ε q a (a + b)) (hf2 : FreeOn ε q (a + b) (a + b + c))
    (hf3 : FreeOn ε q (a + b + c) k) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ 4 * planTopBound k w e 4 (aloneSet G dom ε).card G.E.card + 3 := by
  classical
  have hA : ∀ x ∈ aloneSet G dom ε, dom x.2 = dom x.1 + 1 :=
    fun x hx => hdom x (aloneSet_subset ε hx)
  have hk : a + b + c + d = k := hsum
  set P0 := mirPlan q ha hb hc (by omega) with hP0
  set P1 := mirPlan (q + (a : ZMod k)) hb hc hd (by omega) with hP1
  set P2 := mirPlan (q + ((a + b : ℕ) : ZMod k)) hc hd ha (by omega) with hP2
  set P3 := mirPlan (q + ((a + b + c : ℕ) : ZMod k)) hd ha hb (by omega) with hP3
  set P : Fin 4 → CutPlan k 4 := ![P0, P1, P2, P3] with hP
  -- the cuts and lengths of the four plans
  have p0c0 : P0.c 0 = q + ((0 : ℕ) : ZMod k) := by rw [mirPlan_c0, Nat.cast_zero, add_zero]
  have p0c1 : P0.c 1 = q + (a : ZMod k) := mirPlan_c1
  have p0c2 : P0.c 2 = q + ((a + b : ℕ) : ZMod k) := mirPlan_c2
  have p0c3 : P0.c 3 = q + ((a + b + c : ℕ) : ZMod k) := mirPlan_c3
  have p0n0 : P0.len 0 = a := mirPlan_len0
  have p0n1 : P0.len 1 = b := mirPlan_len1
  have p0n2 : P0.len 2 = c := mirPlan_len2
  have p0n3 : P0.len 3 = d := by rw [mirPlan_len3]; omega
  have p1c0 : P1.c 0 = q + (a : ZMod k) := mirPlan_c0
  have p1c1 : P1.c 1 = q + ((a + b : ℕ) : ZMod k) := by
    rw [mirPlan_c1, natCast_add_pos (s := a) (t := b) (u := a + b) (Or.inl rfl)]
  have p1c2 : P1.c 2 = q + ((a + b + c : ℕ) : ZMod k) := by
    rw [mirPlan_c2, natCast_add_pos (s := a) (t := b + c) (u := a + b + c) (by omega)]
  have p1c3 : P1.c 3 = q + ((0 : ℕ) : ZMod k) := by
    rw [mirPlan_c3, natCast_add_pos (s := a) (t := b + c + d) (u := 0) (by omega)]
  have p1n0 : P1.len 0 = b := mirPlan_len0
  have p1n1 : P1.len 1 = c := mirPlan_len1
  have p1n2 : P1.len 2 = d := mirPlan_len2
  have p1n3 : P1.len 3 = a := by rw [mirPlan_len3]; omega
  have p2c0 : P2.c 0 = q + ((a + b : ℕ) : ZMod k) := mirPlan_c0
  have p2c1 : P2.c 1 = q + ((a + b + c : ℕ) : ZMod k) := by
    rw [mirPlan_c1, natCast_add_pos (s := a + b) (t := c) (u := a + b + c) (Or.inl rfl)]
  have p2c2 : P2.c 2 = q + ((0 : ℕ) : ZMod k) := by
    rw [mirPlan_c2, natCast_add_pos (s := a + b) (t := c + d) (u := 0) (by omega)]
  have p2c3 : P2.c 3 = q + (a : ZMod k) := by
    rw [mirPlan_c3, natCast_add_pos (s := a + b) (t := c + d + a) (u := a) (by omega)]
  have p2n0 : P2.len 0 = c := mirPlan_len0
  have p2n1 : P2.len 1 = d := mirPlan_len1
  have p2n2 : P2.len 2 = a := mirPlan_len2
  have p2n3 : P2.len 3 = b := by rw [mirPlan_len3]; omega
  have p3c0 : P3.c 0 = q + ((a + b + c : ℕ) : ZMod k) := mirPlan_c0
  have p3c1 : P3.c 1 = q + ((0 : ℕ) : ZMod k) := by
    rw [mirPlan_c1, natCast_add_pos (s := a + b + c) (t := d) (u := 0) (by omega)]
  have p3c2 : P3.c 2 = q + (a : ZMod k) := by
    rw [mirPlan_c2, natCast_add_pos (s := a + b + c) (t := d + a) (u := a) (by omega)]
  have p3c3 : P3.c 3 = q + ((a + b : ℕ) : ZMod k) := by
    rw [mirPlan_c3, natCast_add_pos (s := a + b + c) (t := d + a + b) (u := a + b) (by omega)]
  have p3n0 : P3.len 0 = d := mirPlan_len0
  have p3n1 : P3.len 1 = a := mirPlan_len1
  have p3n2 : P3.len 2 = b := mirPlan_len2
  have p3n3 : P3.len 3 = c := by rw [mirPlan_len3]; omega
  have hP0' : P 0 = P0 := rfl
  have hP1' : P 1 = P1 := rfl
  have hP2' : P 2 = P2 := rfl
  have hP3' : P 3 = P3 := rfl
  have hfs : ∀ s : ZMod 4, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by decide
  have hf3' : FreeOn ε q (a + b + c) (a + b + c + d) := by rw [hk]; exact hf3
  have hf0' : FreeOn ε q 0 (0 + a) := by rw [zero_add]; exact hf0
  have hfree0 : ∀ t, ∃ o : ℕ, P0.c t = q + (o : ZMod k) ∧ FreeOn ε q o (o + P0.len t) := by
    intro t
    rcases hfs t with rfl | rfl | rfl | rfl
    · exact ⟨0, p0c0, by rw [p0n0]; exact hf0'⟩
    · exact ⟨a, p0c1, by rw [p0n1]; exact hf1⟩
    · exact ⟨a + b, p0c2, by rw [p0n2]; exact hf2⟩
    · exact ⟨a + b + c, p0c3, by rw [p0n3]; exact hf3'⟩
  have hfree1 : ∀ t, ∃ o : ℕ, P1.c t = q + (o : ZMod k) ∧ FreeOn ε q o (o + P1.len t) := by
    intro t
    rcases hfs t with rfl | rfl | rfl | rfl
    · exact ⟨a, p1c0, by rw [p1n0]; exact hf1⟩
    · exact ⟨a + b, p1c1, by rw [p1n1]; exact hf2⟩
    · exact ⟨a + b + c, p1c2, by rw [p1n2]; exact hf3'⟩
    · exact ⟨0, p1c3, by rw [p1n3]; exact hf0'⟩
  have hfree2 : ∀ t, ∃ o : ℕ, P2.c t = q + (o : ZMod k) ∧ FreeOn ε q o (o + P2.len t) := by
    intro t
    rcases hfs t with rfl | rfl | rfl | rfl
    · exact ⟨a + b, p2c0, by rw [p2n0]; exact hf2⟩
    · exact ⟨a + b + c, p2c1, by rw [p2n1]; exact hf3'⟩
    · exact ⟨0, p2c2, by rw [p2n2]; exact hf0'⟩
    · exact ⟨a, p2c3, by rw [p2n3]; exact hf1⟩
  have hfree3 : ∀ t, ∃ o : ℕ, P3.c t = q + (o : ZMod k) ∧ FreeOn ε q o (o + P3.len t) := by
    intro t
    rcases hfs t with rfl | rfl | rfl | rfl
    · exact ⟨a + b + c, p3c0, by rw [p3n0]; exact hf3'⟩
    · exact ⟨0, p3c1, by rw [p3n1]; exact hf0'⟩
    · exact ⟨a, p3c2, by rw [p3n2]; exact hf1⟩
    · exact ⟨a + b, p3c3, by rw [p3n3]; exact hf2⟩
  have hfree : ∀ i t, ∃ o : ℕ, (P i).c t = q + (o : ZMod k) ∧ FreeOn ε q o (o + (P i).len t) := by
    intro i t
    fin_cases i
    exacts [hfree0 t, hfree1 t, hfree2 t, hfree3 t]
  have hlen0 : ∀ t, P0.len t ≤ 3 := fun t => by
    rcases hfs t with rfl | rfl | rfl | rfl <;> omega
  have hlen1 : ∀ t, P1.len t ≤ 3 := fun t => by
    rcases hfs t with rfl | rfl | rfl | rfl <;> omega
  have hlen2 : ∀ t, P2.len t ≤ 3 := fun t => by
    rcases hfs t with rfl | rfl | rfl | rfl <;> omega
  have hlen3 : ∀ t, P3.len t ≤ 3 := fun t => by
    rcases hfs t with rfl | rfl | rfl | rfl <;> omega
  have hlen : ∀ i t, (P i).len t ≤ 3 := by
    intro i t
    fin_cases i
    exacts [hlen0 t, hlen1 t, hlen2 t, hlen3 t]
  set τ := planRank G dom (aloneSet G dom ε) P with hτ
  obtain ⟨t0, hv0, he0, hs0⟩ := exists_planTop_value G dom hdom hrel ε P q hfree hlen 0 (e := e)
    (by rw [hP0', p0n0, p0n1]; exact hab) (by rw [hP0', p0n3, p0n2]; omega)
    (fun vu => Below τ vu.2 vu.1)
  obtain ⟨t1, hv1, he1, hs1⟩ := exists_planTop_value G dom hdom hrel ε P q hfree hlen 1 (e := e)
    (by rw [hP1', p1n0, p1n1]; exact hbc) (by rw [hP1', p1n3, p1n2]; omega)
    (fun vu => Below τ vu.2 vu.1)
  obtain ⟨t2, hv2, he2, hs2⟩ := exists_planTop_value G dom hdom hrel ε P q hfree hlen 2 (e := e)
    (by rw [hP2', p2n0, p2n1]; exact hcd) (by rw [hP2', p2n3, p2n2]; omega)
    (fun vu => Below τ vu.2 vu.1)
  obtain ⟨t3, hv3, he3, hs3⟩ := exists_planTop_value G dom hdom hrel ε P q hfree hlen 3 (e := e)
    (by rw [hP3', p3n0, p3n1]; exact hda) (by rw [hP3', p3n3, p3n2]; omega)
    (fun vu => Below τ vu.2 vu.1)
  rw [hP0', p0c0, p0c1, p0c2, p0c3] at he0
  rw [hP1', p1c0, p1c1, p1c2, p1c3] at he1
  rw [hP2', p2c0, p2c1, p2c2, p2c3] at he2
  rw [hP3', p3c0, p3c1, p3c2, p3c3] at he3
  have hne : ∀ x y : ℕ, x < k → y < k → x ≠ y → q + (x : ZMod k) ≠ q + (y : ZMod k) :=
    fun x y hx hy hxy => natCast_ne_of_lt hx hy hxy q
  have hswap : ∀ (X : Finset (ZMod k → V)) (p1 p2 p3 : (ZMod k → V) → Prop) [DecidablePred p1]
      [DecidablePred p2] [DecidablePred p3],
      X.filter (fun x => p1 x ∧ p2 x ∧ p3 x) = X.filter (fun x => p1 x ∧ p3 x ∧ p2 x) := by
    intro X p1 p2 p3 _ _ _
    apply Finset.filter_congr
    intro x _
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h3, h2⟩, fun ⟨h1, h3, h2⟩ => ⟨h1, h2, h3⟩⟩
  obtain ⟨t, hv, hex, hs⟩ := exists_sum_tops4 hA τ
    (hne 0 a (by omega) (by omega) (by omega)) (hne 0 (a + b) (by omega) (by omega) (by omega))
    (hne 0 (a + b + c) (by omega) (by omega) (by omega))
    (hne a (a + b) (by omega) (by omega) (by omega))
    (hne a (a + b + c) (by omega) (by omega) (by omega))
    (hne (a + b) (a + b + c) (by omega) (by omega) (by omega))
    hv0 hv1 hv2 hv3 (he0.trans (by rw [hswap])) (he1.trans (by rw [hswap]))
    (he2.trans (by rw [hswap])) (he3.trans (by rw [hswap]))
  exact ⟨t, hv, hex, by omega⟩

/-- Over `k` positions, an alone class read from `q` with free windows `[0, g0)`, `[g0, g0 + g1)`
and `[g0 + g1, k)`, each at most `L` long, has a value of its cycles of size at most three
`planTopBoundL` plus two when each window's start has a diagonal `d` positions on, inside the next
window, with `d` and `k - d` at most `e + 1`: ranked over the three plans cut at the window starts
and the diagonals, every window start as top has both halves charged at the top, and the three
tops' values sum. -/
theorem exists_tops3_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (ε : ZMod k → Bool × Bool) (q : ZMod k) {g0 g1 g2 d0 d1 d2 e L : ℕ} (hg0 : 0 < g0)
    (hg1 : 0 < g1) (hg2 : 0 < g2) (hsum : g0 + g1 + g2 = k) (hg0L : g0 ≤ L) (hg1L : g1 ≤ L)
    (hg2L : g2 ≤ L) (hd0 : g0 < d0 ∧ d0 < g0 + g1) (hd1 : g1 < d1 ∧ d1 < g1 + g2)
    (hd2 : g2 < d2 ∧ d2 < g2 + g0) (hb0 : d0 ≤ e + 1 ∧ k ≤ d0 + (e + 1))
    (hb1 : d1 ≤ e + 1 ∧ k ≤ d1 + (e + 1)) (hb2 : d2 ≤ e + 1 ∧ k ≤ d2 + (e + 1))
    (hf0 : FreeOn ε q 0 g0) (hf1 : FreeOn ε q g0 (g0 + g1)) (hf2 : FreeOn ε q (g0 + g1) k) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ 3 * planTopBoundL k w e 3 L (aloneSet G dom ε).card G.E.card + 2 := by
  classical
  have hA : ∀ x ∈ aloneSet G dom ε, dom x.2 = dom x.1 + 1 :=
    fun x hx => hdom x (aloneSet_subset ε hx)
  obtain ⟨hd0a, hd0b⟩ := hd0
  obtain ⟨hd1a, hd1b⟩ := hd1
  obtain ⟨hd2a, hd2b⟩ := hd2
  obtain ⟨hb0a, hb0b⟩ := hb0
  obtain ⟨hb1a, hb1b⟩ := hb1
  obtain ⟨hb2a, hb2b⟩ := hb2
  set P0 := mirPlan q (a := g0) (b := d0 - g0) (c := g0 + g1 - d0) hg0 (by omega) (by omega)
    (by omega) with hP0
  set P1 := mirPlan (q + (g0 : ZMod k)) (a := g1) (b := d1 - g1) (c := g1 + g2 - d1) hg1
    (by omega) (by omega) (by omega) with hP1
  set P2 := mirPlan (q + ((g0 + g1 : ℕ) : ZMod k)) (a := g2) (b := d2 - g2) (c := g2 + g0 - d2)
    hg2 (by omega) (by omega) (by omega) with hP2
  set P : Fin 3 → CutPlan k 4 := ![P0, P1, P2] with hP
  -- the cuts and lengths of the three plans
  have p0c0 : P0.c 0 = q + ((0 : ℕ) : ZMod k) := by rw [mirPlan_c0, Nat.cast_zero, add_zero]
  have p0c1 : P0.c 1 = q + (g0 : ZMod k) := mirPlan_c1
  have p0c2 : P0.c 2 = q + (d0 : ZMod k) := by
    rw [mirPlan_c2, show g0 + (d0 - g0) = d0 by omega]
  have p0c3 : P0.c 3 = q + ((g0 + g1 : ℕ) : ZMod k) := by
    rw [mirPlan_c3, show g0 + (d0 - g0) + (g0 + g1 - d0) = g0 + g1 by omega]
  have p0n0 : P0.len 0 = g0 := mirPlan_len0
  have p0n1 : P0.len 1 = d0 - g0 := mirPlan_len1
  have p0n2 : P0.len 2 = g0 + g1 - d0 := mirPlan_len2
  have p0n3 : P0.len 3 = g2 := by rw [mirPlan_len3]; omega
  have p1c0 : P1.c 0 = q + (g0 : ZMod k) := mirPlan_c0
  have p1c1 : P1.c 1 = q + ((g0 + g1 : ℕ) : ZMod k) := by
    rw [mirPlan_c1, natCast_add_pos (s := g0) (t := g1) (u := g0 + g1) (Or.inl rfl)]
  have p1c2 : P1.c 2 = q + ((g0 + d1 : ℕ) : ZMod k) := by
    rw [mirPlan_c2, natCast_add_pos (s := g0) (t := g1 + (d1 - g1)) (u := g0 + d1) (by omega)]
  have p1c3 : P1.c 3 = q + ((0 : ℕ) : ZMod k) := by
    rw [mirPlan_c3, natCast_add_pos (s := g0) (t := g1 + (d1 - g1) + (g1 + g2 - d1)) (u := 0)
      (by omega)]
  have p1n0 : P1.len 0 = g1 := mirPlan_len0
  have p1n1 : P1.len 1 = d1 - g1 := mirPlan_len1
  have p1n2 : P1.len 2 = g1 + g2 - d1 := mirPlan_len2
  have p1n3 : P1.len 3 = g0 := by rw [mirPlan_len3]; omega
  have p2c0 : P2.c 0 = q + ((g0 + g1 : ℕ) : ZMod k) := mirPlan_c0
  have p2c1 : P2.c 1 = q + ((0 : ℕ) : ZMod k) := by
    rw [mirPlan_c1, natCast_add_pos (s := g0 + g1) (t := g2) (u := 0) (by omega)]
  have p2c2 : P2.c 2 = q + ((d2 - g2 : ℕ) : ZMod k) := by
    rw [mirPlan_c2, natCast_add_pos (s := g0 + g1) (t := g2 + (d2 - g2)) (u := d2 - g2)
      (by omega)]
  have p2c3 : P2.c 3 = q + (g0 : ZMod k) := by
    rw [mirPlan_c3, natCast_add_pos (s := g0 + g1) (t := g2 + (d2 - g2) + (g2 + g0 - d2))
      (u := g0) (by omega)]
  have p2n0 : P2.len 0 = g2 := mirPlan_len0
  have p2n1 : P2.len 1 = d2 - g2 := mirPlan_len1
  have p2n2 : P2.len 2 = g2 + g0 - d2 := mirPlan_len2
  have p2n3 : P2.len 3 = g1 := by rw [mirPlan_len3]; omega
  have hP0' : P 0 = P0 := rfl
  have hP1' : P 1 = P1 := rfl
  have hP2' : P 2 = P2 := rfl
  have hfs : ∀ s : ZMod 4, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by decide
  have hf2' : FreeOn ε q (g0 + g1) (g0 + g1 + g2) := by rw [hsum]; exact hf2
  have hfree0 : ∀ t, ∃ o : ℕ, P0.c t = q + (o : ZMod k) ∧ FreeOn ε q o (o + P0.len t) := by
    intro t
    rcases hfs t with rfl | rfl | rfl | rfl
    · exact ⟨0, p0c0, by rw [p0n0, zero_add]; exact hf0⟩
    · exact ⟨g0, p0c1, by rw [p0n1]; exact hf1.mono le_rfl (by omega)⟩
    · exact ⟨d0, p0c2, by rw [p0n2]; exact hf1.mono (by omega) (by omega)⟩
    · exact ⟨g0 + g1, p0c3, by rw [p0n3]; exact hf2'⟩
  have hfree1 : ∀ t, ∃ o : ℕ, P1.c t = q + (o : ZMod k) ∧ FreeOn ε q o (o + P1.len t) := by
    intro t
    rcases hfs t with rfl | rfl | rfl | rfl
    · exact ⟨g0, p1c0, by rw [p1n0]; exact hf1⟩
    · exact ⟨g0 + g1, p1c1, by rw [p1n1]; exact hf2'.mono le_rfl (by omega)⟩
    · exact ⟨g0 + d1, p1c2, by rw [p1n2]; exact hf2'.mono (by omega) (by omega)⟩
    · exact ⟨0, p1c3, by rw [p1n3, zero_add]; exact hf0⟩
  have hfree2 : ∀ t, ∃ o : ℕ, P2.c t = q + (o : ZMod k) ∧ FreeOn ε q o (o + P2.len t) := by
    intro t
    rcases hfs t with rfl | rfl | rfl | rfl
    · exact ⟨g0 + g1, p2c0, by rw [p2n0]; exact hf2'⟩
    · exact ⟨0, p2c1, by rw [p2n1]; exact hf0.mono le_rfl (by omega)⟩
    · exact ⟨d2 - g2, p2c2, by rw [p2n2]; exact hf0.mono (by omega) (by omega)⟩
    · exact ⟨g0, p2c3, by rw [p2n3]; exact hf1⟩
  have hfree : ∀ i t, ∃ o : ℕ, (P i).c t = q + (o : ZMod k) ∧ FreeOn ε q o (o + (P i).len t) := by
    intro i t
    fin_cases i
    exacts [hfree0 t, hfree1 t, hfree2 t]
  have hlen0 : ∀ t, P0.len t ≤ L := fun t => by
    rcases hfs t with rfl | rfl | rfl | rfl <;> omega
  have hlen1 : ∀ t, P1.len t ≤ L := fun t => by
    rcases hfs t with rfl | rfl | rfl | rfl <;> omega
  have hlen2 : ∀ t, P2.len t ≤ L := fun t => by
    rcases hfs t with rfl | rfl | rfl | rfl <;> omega
  have hlen : ∀ i t, (P i).len t ≤ L := by
    intro i t
    fin_cases i
    exacts [hlen0 t, hlen1 t, hlen2 t]
  set τ := planRank G dom (aloneSet G dom ε) P with hτ
  obtain ⟨t0, hv0, he0, hs0⟩ := exists_planTop_valueL G dom hdom hrel ε P q hfree hlen 0
    (e := e) (by rw [hP0', p0n0, p0n1]; omega) (by rw [hP0', p0n3, p0n2]; omega)
    (fun _ => True)
  obtain ⟨t1, hv1, he1, hs1⟩ := exists_planTop_valueL G dom hdom hrel ε P q hfree hlen 1
    (e := e) (by rw [hP1', p1n0, p1n1]; omega) (by rw [hP1', p1n3, p1n2]; omega)
    (fun _ => True)
  obtain ⟨t2, hv2, he2, hs2⟩ := exists_planTop_valueL G dom hdom hrel ε P q hfree hlen 2
    (e := e) (by rw [hP2', p2n0, p2n1]; omega) (by rw [hP2', p2n3, p2n2]; omega)
    (fun _ => True)
  simp only [hP0', p0c0, p0c1, p0c3, and_true] at he0
  simp only [hP1', p1c0, p1c1, p1c3, and_true] at he1
  simp only [hP2', p2c0, p2c1, p2c3, and_true] at he2
  have hne : ∀ x y : ℕ, x < k → y < k → x ≠ y → q + (x : ZMod k) ≠ q + (y : ZMod k) :=
    fun x y hx hy hxy => natCast_ne_of_lt hx hy hxy q
  obtain ⟨t, hv, hex, hs⟩ := exists_sum_tops hA τ (hne 0 g0 (by omega) (by omega) (by omega))
    (hne g0 (g0 + g1) (by omega) (by omega) (by omega))
    (hne (g0 + g1) 0 (by omega) (by omega) (by omega)) hv0 hv1 hv2 he0 he1 he2
  exact ⟨t, hv, hex, by omega⟩

end CutValue

end BaseMonoidLattice
