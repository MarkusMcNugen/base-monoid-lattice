/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.TopPeel
public import BaseMonoidLattice.AloneClasses

/-!
# Three valleys peeled from the top

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`. An alone class with three valleys is cut at `q`, `q + l0` and `q + l0 + l1`.
For the cycles whose first valley is the top, the plan cuts once more after the tuple leaving the
second valley: windows of lengths `l0`, `1`, `l1 - 1` and `k - l0 - l1` (`topPlan`). Every window of
an alone class holding no tuple fat at its second value alone before one fat at its first value
alone splits at its last tuple fat at its first value alone (`exists_alone_split`). When the middle
window holds no tuple fat at its second value alone before its last tuple, the top peel values
those cycles at size `O(k U + U w + (16 w)^l0 |E| + (4 w)^(l1 - 2) (16 w)^(k - l0 - l1) |E|)`,
`U = 4 (4 w)^M |A|` with every window at most `M + 1` long (`exists_topThree_value`).

Ranking by degree then value is a strict total order (`below_asymm`, `below_trans`, `below_total`),
so a cycle's values at three distinct positions have exactly one top, and values of the cycles with
each top sum to a value of all the cycles (`exists_sum_tops`).

Mirrored, the plan cuts at the valley before the top, the top, the next valley and before the tuple
entering the valley after it (`mirPlan`, windows `l2`, `l0`, `l1 - 1`, `1`); when the middle window
holds no tuple fat at its first value alone after its first, the cycles whose top is the second cut
have a value of size `O(k U + U w + (16 w)^l2 |E| + (4 w)^(l1 - 2) (16 w)^l0 |E|)`
(`exists_topThree1_value`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

variable {k : ℕ}

lemma topStarts_lt {l0 l1 : ℕ} (hl1 : 2 ≤ l1) (hk : l0 + l1 < k) (j : Fin 4) :
    fourStarts l0 1 (l1 - 1) j < k := by
  fin_cases j <;> simp [fourStarts] <;> omega

variable [NeZero k]

/-- Four windows from `q`, of lengths `l0`, `1`, `l1 - 1` and `k - l0 - l1`. -/
noncomputable def topPlan (q : ZMod k) {l0 l1 : ℕ} (hl0 : 0 < l0) (hl1 : 2 ≤ l1)
    (hk : l0 + l1 < k) : CutPlan k 4 :=
  (CutPlan.ofSorted (fourStarts l0 1 (l1 - 1)) (fourStarts_strictMono hl0 one_pos (by omega))
    (topStarts_lt hl1 hk)).shift q

variable {q : ZMod k} {l0 l1 : ℕ} {hl0 : 0 < l0} {hl1 : 2 ≤ l1} {hk : l0 + l1 < k}

lemma topPlan_c0 : (topPlan q hl0 hl1 hk).c 0 = q := by
  change q + ((fourStarts l0 1 (l1 - 1) 0 : ℕ) : ZMod k) = q
  simp [fourStarts]

lemma topPlan_c1 : (topPlan q hl0 hl1 hk).c 1 = q + (l0 : ZMod k) := by
  change q + ((fourStarts l0 1 (l1 - 1) 1 : ℕ) : ZMod k) = _
  simp [fourStarts]

lemma topPlan_c2 : (topPlan q hl0 hl1 hk).c 2 = q + ((l0 + 1 : ℕ) : ZMod k) := by
  change q + ((fourStarts l0 1 (l1 - 1) 2 : ℕ) : ZMod k) = _
  simp [fourStarts]

lemma topPlan_c3 : (topPlan q hl0 hl1 hk).c 3 = q + ((l0 + l1 : ℕ) : ZMod k) := by
  change q + ((fourStarts l0 1 (l1 - 1) 3 : ℕ) : ZMod k) = _
  have h : fourStarts l0 1 (l1 - 1) 3 = l0 + l1 := by
    simp [fourStarts]
    omega
  rw [h]

lemma topPlan_len0 : (topPlan q hl0 hl1 hk).len 0 = l0 := by
  change lenOf k (fourStarts l0 1 (l1 - 1)) 0 = l0
  rw [lenOf_lt (by norm_num)]
  simp [fourStarts]

lemma topPlan_len1 : (topPlan q hl0 hl1 hk).len 1 = 1 := by
  change lenOf k (fourStarts l0 1 (l1 - 1)) 1 = 1
  rw [lenOf_lt (by norm_num)]
  simp [fourStarts]

lemma topPlan_len2 : (topPlan q hl0 hl1 hk).len 2 = l1 - 1 := by
  change lenOf k (fourStarts l0 1 (l1 - 1)) 2 = l1 - 1
  rw [lenOf_lt (by norm_num)]
  simp [fourStarts]

lemma topPlan_len3 : (topPlan q hl0 hl1 hk).len 3 = k - (l0 + l1) := by
  change lenOf k (fourStarts l0 1 (l1 - 1)) (4 - 1) = k - (l0 + l1)
  rw [lenOf_last]
  simp [fourStarts]
  omega

variable {V : Type*} [LinearOrder V] [Fintype V] {w : ℕ}

omit [NeZero k] [Fintype V] in
/-- A window of an alone class holding no tuple fat at its second value alone before one fat at
its first value alone splits at its last tuple fat at its first value alone. -/
lemma exists_alone_split (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (ε : ZMod k → Bool × Bool) (c : ZMod k) {L : ℕ} (hL : 0 < L)
    (hwin : ∀ a b : ℕ, a < b → b < L →
      ¬ ((ε (c + (a : ZMod k) + 1)).1 = true ∧ (ε (c + (b : ZMod k))).2 = true)) :
    ∃ s, s < L ∧ (∀ e ∈ aloneSet G dom ε, ∀ r : ℕ, r < s → dom e.1 = c + (r : ZMod k) →
        ¬ (G.FatIn e ∧ ¬ G.FatOut e)) ∧
      ∀ e ∈ aloneSet G dom ε, ∀ r : ℕ, s < r → r < L → dom e.1 = c + (r : ZMod k) →
        ¬ (G.FatOut e ∧ ¬ G.FatIn e) := by
  classical
  set So := (Finset.range L).filter (fun r : ℕ => (ε (c + (r : ZMod k))).2 = true) with hSo
  by_cases hne : So.Nonempty
  · have hm := Finset.mem_filter.mp (So.max'_mem hne)
    have hmL := Finset.mem_range.mp hm.1
    refine ⟨So.max' hne, hmL, ?_, ?_⟩
    · intro e he r hr hpos hin
      apply hwin r (So.max' hne) hr hmL
      refine ⟨?_, hm.2⟩
      have := (mem_aloneSet he).1.mp hin
      rwa [hpos] at this
    · intro e he r hr1 hr2 hpos hout
      have hmem : r ∈ So := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr2, by
        have := (mem_aloneSet he).2.mp hout
        rwa [hpos] at this⟩
      have := So.le_max' r hmem
      omega
  · refine ⟨0, hL, fun e _ r hr => absurd hr (Nat.not_lt_zero _), ?_⟩
    intro e he r _ hr2 hpos hout
    exact hne ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr2, by
      have := (mem_aloneSet he).2.mp hout
      rwa [hpos] at this⟩⟩

omit [Fintype V] in
lemma below_asymm {deg : V → ℕ} {u v : V} (h : Below deg u v) : ¬ Below deg v u := by
  unfold Below at h ⊢
  rcases h with h | ⟨h1, h2⟩
  · rintro (h' | ⟨h1', _⟩) <;> omega
  · rintro (h' | ⟨_, h2'⟩)
    · omega
    · exact absurd (h2.trans h2') (lt_irrefl _)

omit [Fintype V] in
lemma below_trans {deg : V → ℕ} {u v x : V} (h1 : Below deg u v) (h2 : Below deg v x) :
    Below deg u x := by
  unfold Below at h1 h2 ⊢
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (by omega)
  · exact Or.inl (by omega)
  · exact Or.inr ⟨h1.trans h2, h1'.trans h2'⟩

omit [Fintype V] in
lemma below_total (deg : V → ℕ) {u v : V} (h : u ≠ v) : Below deg u v ∨ Below deg v u := by
  unfold Below
  rcases lt_trichotomy (deg u) (deg v) with hd | hd | hd
  · exact Or.inl (Or.inl hd)
  · rcases lt_or_gt_of_ne h with huv | huv
    · exact Or.inl (Or.inr ⟨hd, huv⟩)
    · exact Or.inr (Or.inr ⟨hd.symm, huv⟩)
  · exact Or.inr (Or.inl hd)

/-- A cycle's values at three distinct positions have exactly one top, so values of the cycles
with each top sum to a value of all the cycles. -/
theorem exists_sum_tops {dom : V → ZMod k} {A : Finset (V × V)}
    (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) (deg : V → ℕ) {a b c : ZMod k} (hab : a ≠ b)
    (hbc : b ≠ c) (hca : c ≠ a) {t0 t1 t2 : FVal (V × V)}
    (hv0 : t0.Valid (fun e : V × V => dom e.1)) (hv1 : t1.Valid (fun e : V × V => dom e.1))
    (hv2 : t2.Valid (fun e : V × V => dom e.1))
    (he0 : t0.exp = ((cycles dom A).filter
      (fun x => Below deg (x b) (x a) ∧ Below deg (x c) (x a))).image tupleSet)
    (he1 : t1.exp = ((cycles dom A).filter
      (fun x => Below deg (x c) (x b) ∧ Below deg (x a) (x b))).image tupleSet)
    (he2 : t2.exp = ((cycles dom A).filter
      (fun x => Below deg (x a) (x c) ∧ Below deg (x b) (x c))).image tupleSet) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom A).image tupleSet ∧ t.size ≤ t0.size + t1.size + t2.size + 2 := by
  classical
  have hdist : ∀ x ∈ cycles dom A, ∀ i j : ZMod k, i ≠ j → x i ≠ x j := by
    intro x hx i j hij h
    have hd := dom_of_mem_cycles hA hx
    exact hij ((hd i).symm.trans (by rw [h, hd j]))
  have hdisj : ∀ (P Q : (ZMod k → V) → Prop) [DecidablePred P] [DecidablePred Q],
      (∀ x ∈ cycles dom A, P x → ¬ Q x) →
      Disjoint (((cycles dom A).filter P).image tupleSet)
        (((cycles dom A).filter Q).image tupleSet) := by
    intro P Q _ _ hPQ
    rw [Finset.disjoint_left]
    intro X hX hX'
    obtain ⟨x, hxP, rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨x', hx'Q, hxx⟩ := Finset.mem_image.mp hX'
    obtain ⟨hx, hP⟩ := Finset.mem_filter.mp hxP
    obtain ⟨hx', hQ⟩ := Finset.mem_filter.mp hx'Q
    have heq : x' = x := tupleSet_injOn hA hx' hx hxx
    rw [heq] at hQ
    exact hPQ x hx hP hQ
  have h01 : Disjoint t0.exp t1.exp := by
    rw [he0, he1]
    exact hdisj _ _ (fun x _ h0 h1 => below_asymm h0.1 h1.2)
  have h02 : Disjoint t0.exp t2.exp := by
    rw [he0, he2]
    exact hdisj _ _ (fun x _ h0 h2 => below_asymm h0.2 h2.1)
  have h12 : Disjoint t1.exp t2.exp := by
    rw [he1, he2]
    exact hdisj _ _ (fun x _ h1 h2 => below_asymm h1.1 h2.2)
  refine ⟨FVal.add (FVal.add t0 t1) t2, ?_, ?_, ?_⟩
  · exact FVal.valid_add.mpr ⟨FVal.valid_add.mpr ⟨hv0, hv1, h01⟩, hv2,
      Finset.disjoint_union_left.mpr ⟨h02, h12⟩⟩
  · rw [FVal.exp_add, FVal.exp_add, he0, he1, he2]
    ext X
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ((⟨x, ⟨hx, _⟩, rfl⟩ | ⟨x, ⟨hx, _⟩, rfl⟩) | ⟨x, ⟨hx, _⟩, rfl⟩) <;>
        exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      rcases below_total deg (hdist x hx b a hab.symm) with hba | hab'
      · rcases below_total deg (hdist x hx c a hca) with hca' | hac
        · exact Or.inl (Or.inl ⟨x, ⟨hx, hba, hca'⟩, rfl⟩)
        · exact Or.inr ⟨x, ⟨hx, hac, below_trans hba hac⟩, rfl⟩
      · rcases below_total deg (hdist x hx c b hbc.symm) with hcb | hbc'
        · exact Or.inl (Or.inr ⟨x, ⟨hx, hcb, hab'⟩, rfl⟩)
        · exact Or.inr ⟨x, ⟨hx, below_trans hab' hbc', hbc'⟩, rfl⟩
  · have h1 := FVal.size_add_le (FVal.add t0 t1) t2
    have h2 := FVal.size_add_le t0 t1
    omega

/-- Three valleys of an alone class cut at `q`, `q + l0` and `q + l0 + l1`: the first and last
windows hold no tuple fat at its second value alone before one fat at its first value alone, and
the middle window holds none fat at its second value alone before its last tuple. The cycles whose
top is the first valley have a value of size at most
`2 (4 U + 1 + 3 (16 w)^l0 4 |E| + 2 (16 U w + (4 w)^(l1 - 2) (16 w)^(k - l0 - l1) 4 |E|))` plus
`(2 k + 2) U`, `U = 4 (4 w)^M |A|` with every window at most `M + 1` long. -/
theorem exists_topThree_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (ε : ZMod k → Bool × Bool) (q : ZMod k) {l0 l1 : ℕ} (hl0 : 0 < l0) (hl1 : 2 ≤ l1)
    (hk : l0 + l1 < k) {M : ℕ} (hM0 : l0 ≤ M + 1) (hM1 : l1 ≤ M + 2)
    (hM2 : k - (l0 + l1) ≤ M + 1)
    (hw0 : ∀ a b : ℕ, a < b → b < l0 →
      ¬ ((ε (q + (a : ZMod k) + 1)).1 = true ∧ (ε (q + (b : ZMod k))).2 = true))
    (hw2 : ∀ a b : ℕ, a < b → b < k - (l0 + l1) →
      ¬ ((ε (q + ((l0 + l1 : ℕ) : ZMod k) + (a : ZMod k) + 1)).1 = true ∧
        (ε (q + ((l0 + l1 : ℕ) : ZMod k) + (b : ZMod k))).2 = true))
    (hN1 : (ε (q + (l0 : ZMod k) + 1)).1 = false)
    (hE1 : ∀ r : ℕ, r + 2 < l1 →
      (ε (q + ((l0 + 1 : ℕ) : ZMod k) + (r : ZMod k) + 1)).1 = false) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        topQ G.deg (fun s => x ((topPlan q hl0 hl1 hk).c s)))).image tupleSet ∧
      t.size ≤ 2 * (4 * (4 * ((4 * w) ^ M * (aloneSet G dom ε).card)) + 1 +
        3 * ((16 * w) ^ l0 * (4 * G.E.card)) +
        2 * (4 * ((4 * w) ^ M * (aloneSet G dom ε).card) * (w * 16) +
          (4 * w) ^ (l1 - 2) * ((16 * w) ^ (k - (l0 + l1)) * (4 * G.E.card)))) +
        (2 * k + 2) * (4 * ((4 * w) ^ M * (aloneSet G dom ε).card)) := by
  classical
  have hAE : aloneSet G dom ε ⊆ G.E := aloneSet_subset ε
  have hA : ∀ e ∈ aloneSet G dom ε, dom e.2 = dom e.1 + 1 := fun e he => hdom e (hAE he)
  set A := aloneSet G dom ε with hAdef
  set P := topPlan q hl0 hl1 hk with hP
  have hc0 : P.c 0 = q := topPlan_c0
  have hc1 : P.c 1 = q + (l0 : ZMod k) := topPlan_c1
  have hc2 : P.c 2 = q + ((l0 + 1 : ℕ) : ZMod k) := topPlan_c2
  have hc3 : P.c 3 = q + ((l0 + l1 : ℕ) : ZMod k) := topPlan_c3
  have hn0 : P.len 0 = l0 := topPlan_len0
  have hn1 : P.len 1 = 1 := topPlan_len1
  have hn2 : P.len 2 = l1 - 1 := topPlan_len2
  have hn3 : P.len 3 = k - (l0 + l1) := topPlan_len3
  obtain ⟨s0, hs0, hin0, hout0⟩ := exists_alone_split G dom ε q hl0 hw0
  obtain ⟨s3, hs3, hin3, hout3⟩ := exists_alone_split G dom ε (q + ((l0 + l1 : ℕ) : ZMod k))
    (L := k - (l0 + l1)) (by omega) hw2
  have hnot : ∀ e ∈ A, ∀ r : ℕ, r + 2 < l1 → dom e.1 = P.c 2 + (r : ZMod k) →
      ¬ FatInAlone G e := by
    intro e he r hr hpos hin
    have h := (mem_aloneSet he).1.mp hin
    rw [hpos, hc2, hE1 r hr] at h
    exact Bool.false_ne_true h
  have hpowM : ∀ x : ℕ, x ≤ M → (4 * w) ^ x * A.card ≤ (4 * w) ^ M * A.card := by
    intro x hx
    rcases Nat.eq_zero_or_pos A.card with h0 | hpos
    · simp [h0]
    · obtain ⟨e0, _⟩ := Finset.card_pos.mp hpos
      have hw : 1 ≤ 4 * w := by
        have := (G.chainOf e0).pos
        omega
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hw hx)
  have harc0 : (arcsOver dom P A 0).card ≤ (4 * w) ^ M * A.card := by
    have h := card_arcsOver_le_peak P hAE 0 (j := s0) (by rw [hn0]; exact hs0)
      (fun e he r hr hpos hE => hin0 e he r hr (by rwa [hc0] at hpos) (fatInAlone_of_entry hE))
      (fun e he r hr1 hr2 hpos hX => hout0 e he r hr1 (by rwa [hn0] at hr2)
        (by rwa [hc0] at hpos) (fatOutAlone_of_exit hX))
    rw [hn0] at h
    exact h.trans (hpowM _ (by omega))
  have harc1 : (arcsOver dom P A 1).card ≤ (4 * w) ^ M * A.card := by
    have h := card_arcsOver_le_peak (dom := dom) P hAE 1 (j := 0) (by rw [hn1]; exact Nat.one_pos)
      (fun e _ r hr => absurd hr (Nat.not_lt_zero _))
      (fun e _ r hr1 hr2 => absurd hr2 (by rw [hn1]; omega))
    rw [hn1] at h
    exact h.trans (hpowM _ (by omega))
  have harc2 : (arcsOver dom P A 2).card ≤ (4 * w) ^ M * A.card := by
    have h := card_arcsOver_le_peak P hAE 2 (j := l1 - 2) (by rw [hn2]; omega)
      (fun e he r hr hpos hE => hnot e he r (by omega) hpos (fatInAlone_of_entry hE))
      (fun e _ r hr1 hr2 => absurd hr2 (by rw [hn2]; omega))
    rw [hn2] at h
    exact h.trans (hpowM _ (by omega))
  have harc3 : (arcsOver dom P A 3).card ≤ (4 * w) ^ M * A.card := by
    have h := card_arcsOver_le_peak P hAE 3 (j := s3) (by rw [hn3]; exact hs3)
      (fun e he r hr hpos hE => hin3 e he r hr (by rwa [hc3] at hpos) (fatInAlone_of_entry hE))
      (fun e he r hr1 hr2 hpos hX => hout3 e he r hr1 (by rwa [hn3] at hr2)
        (by rwa [hc3] at hpos) (fatOutAlone_of_exit hX))
    rw [hn3] at h
    exact h.trans (hpowM _ (by omega))
  have hU : ∑ s', (arcsOver dom P A s').card ≤ 4 * ((4 * w) ^ M * A.card) := by
    have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    omega
  have hT : ∀ j : ℕ, j + 1 < P.len 2 → ∀ v,
      (A.filter (fun e => dom e.1 = P.c 2 + (j : ZMod k) ∧ e.2 = v)).card ≤ 4 * w := by
    intro j hj v
    have hff : A.filter (fun e => dom e.1 = P.c 2 + (j : ZMod k) ∧ e.2 = v) =
        (A.filter (fun e => dom e.1 = P.c 2 + (j : ZMod k))).filter (fun e => e.2 = v) := by
      rw [Finset.filter_filter]
    rw [hff]
    apply G.card_into_cheap_le (A.filter (fun e => dom e.1 = P.c 2 + (j : ZMod k)))
      (fun e he => hAE (Finset.mem_filter.mp he).1)
    intro e he hent
    obtain ⟨heA, hpos⟩ := Finset.mem_filter.mp he
    exact hnot e heA j (by rw [hn2] at hj; omega) hpos ⟨hent.2.2, hent.2.1⟩
  have hnot1 : ∀ e ∈ A, dom e.1 = P.c 1 → ¬ (G.FatIn e ∧ ¬ G.FatOut e) := by
    intro e he hpos hin
    have h := (mem_aloneSet he).1.mp hin
    rw [hpos, hc1, hN1] at h
    exact Bool.false_ne_true h
  obtain ⟨t, hv, hex, hsz⟩ := exists_topPeel_value P hA hAE hrel hU
    (s0 := s0) (by rw [hn0]; exact hs0)
    (fun e he r hr hpos => hin0 e he r hr (by rwa [hc0] at hpos))
    (fun e he r hr1 hr2 hpos => hout0 e he r hr1 (by rwa [hn0] at hr2) (by rwa [hc0] at hpos))
    hn1 hnot1 (T := 4 * w) (by rw [hn2]; omega) hT
    (s3 := s3) (by rw [hn3]; exact hs3)
    (fun e he r hr hpos => hin3 e he r hr (by rwa [hc3] at hpos))
    (fun e he r hr1 hr2 hpos => hout3 e he r hr1 (by rwa [hn3] at hr2) (by rwa [hc3] at hpos))
  refine ⟨t, hv, hex, ?_⟩
  rw [hn0, hn2, hn3, show l1 - 1 - 1 = l1 - 2 by omega] at hsz
  exact hsz

omit [NeZero k] in
lemma mirStarts_lt {a b c : ℕ} (hm : a + b + c < k) (j : Fin 4) : fourStarts a b c j < k := by
  fin_cases j <;> simp [fourStarts] <;> omega

/-- Four windows from `q`, of lengths `a`, `b`, `c` and `k - a - b - c`. -/
noncomputable def mirPlan (q : ZMod k) {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hm : a + b + c < k) : CutPlan k 4 :=
  (CutPlan.ofSorted (fourStarts a b c) (fourStarts_strictMono ha hb hc) (mirStarts_lt hm)).shift q

section Mir

variable {q' : ZMod k} {a b c : ℕ} {ha : 0 < a} {hb : 0 < b} {hc : 0 < c} {hm : a + b + c < k}

lemma mirPlan_c0 : (mirPlan q' ha hb hc hm).c 0 = q' := by
  change q' + ((fourStarts a b c 0 : ℕ) : ZMod k) = q'
  simp [fourStarts]

lemma mirPlan_c1 : (mirPlan q' ha hb hc hm).c 1 = q' + (a : ZMod k) := by
  change q' + ((fourStarts a b c 1 : ℕ) : ZMod k) = _
  simp [fourStarts]

lemma mirPlan_c2 : (mirPlan q' ha hb hc hm).c 2 = q' + ((a + b : ℕ) : ZMod k) := by
  change q' + ((fourStarts a b c 2 : ℕ) : ZMod k) = _
  simp [fourStarts]

lemma mirPlan_c3 : (mirPlan q' ha hb hc hm).c 3 = q' + ((a + b + c : ℕ) : ZMod k) := by
  change q' + ((fourStarts a b c 3 : ℕ) : ZMod k) = _
  simp [fourStarts]

lemma mirPlan_len0 : (mirPlan q' ha hb hc hm).len 0 = a := by
  change lenOf k (fourStarts a b c) 0 = a
  rw [lenOf_lt (by norm_num)]
  simp [fourStarts]

lemma mirPlan_len1 : (mirPlan q' ha hb hc hm).len 1 = b := by
  change lenOf k (fourStarts a b c) 1 = b
  rw [lenOf_lt (by norm_num)]
  simp [fourStarts]

lemma mirPlan_len2 : (mirPlan q' ha hb hc hm).len 2 = c := by
  change lenOf k (fourStarts a b c) 2 = c
  rw [lenOf_lt (by norm_num)]
  simp [fourStarts]

lemma mirPlan_len3 : (mirPlan q' ha hb hc hm).len 3 = k - (a + b + c) := by
  change lenOf k (fourStarts a b c) (4 - 1) = k - (a + b + c)
  rw [lenOf_last]
  simp [fourStarts]

end Mir

/-- Three valleys of an alone class cut at `q`, `q + l2` and `q + l2 + l0`, read with the top at
the second: the first two windows hold no tuple fat at its second value alone before one fat at
its first value alone, and the last window holds none fat at its first value alone after its
first tuple. The cycles whose top is the second valley have a value of size at most
`2 (4 U + 1 + 3 (16 w)^l2 4 |E| + 2 ((4 w)^(l1 - 2) (16 w)^l0 4 |E| + 16 U w))` plus
`(2 k + 2) U`, `U = 4 (4 w)^M |A|` with every window at most `M + 1` long. -/
theorem exists_topThree1_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (ε : ZMod k → Bool × Bool) (q : ZMod k) {l2 l0 l1 : ℕ} (hl2 : 0 < l2) (hl0 : 0 < l0)
    (hl1 : 2 ≤ l1) (hl1' : 0 < l1 - 1) (hsum : l2 + l0 + l1 = k) (hm : l2 + l0 + (l1 - 1) < k)
    {M : ℕ} (hM2 : l2 ≤ M + 1) (hM0 : l0 ≤ M + 1) (hM1 : l1 ≤ M + 2)
    (hw2 : ∀ a b : ℕ, a < b → b < l2 →
      ¬ ((ε (q + (a : ZMod k) + 1)).1 = true ∧ (ε (q + (b : ZMod k))).2 = true))
    (hw0 : ∀ a b : ℕ, a < b → b < l0 →
      ¬ ((ε (q + (l2 : ZMod k) + (a : ZMod k) + 1)).1 = true ∧
        (ε (q + (l2 : ZMod k) + (b : ZMod k))).2 = true))
    (hX1 : ∀ r : ℕ, 1 ≤ r → r < l1 →
      (ε (q + ((l2 + l0 : ℕ) : ZMod k) + (r : ZMod k))).2 = false) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        topQ1 G.deg (fun s => x ((mirPlan q hl2 hl0 hl1' hm).c s)))).image tupleSet ∧
      t.size ≤ 2 * (4 * (4 * ((4 * w) ^ M * (aloneSet G dom ε).card)) + 1 +
        3 * ((16 * w) ^ l2 * (4 * G.E.card)) +
        2 * ((4 * w) ^ (l1 - 2) * ((16 * w) ^ l0 * (4 * G.E.card)) +
          4 * ((4 * w) ^ M * (aloneSet G dom ε).card) * (w * 16))) +
        (2 * k + 2) * (4 * ((4 * w) ^ M * (aloneSet G dom ε).card)) := by
  classical
  have hAE : aloneSet G dom ε ⊆ G.E := aloneSet_subset ε
  have hA : ∀ e ∈ aloneSet G dom ε, dom e.2 = dom e.1 + 1 := fun e he => hdom e (hAE he)
  set A := aloneSet G dom ε with hAdef
  set P := mirPlan q hl2 hl0 hl1' hm with hP
  have hc0 : P.c 0 = q := mirPlan_c0
  have hc1 : P.c 1 = q + (l2 : ZMod k) := mirPlan_c1
  have hc2 : P.c 2 = q + ((l2 + l0 : ℕ) : ZMod k) := mirPlan_c2
  have hc3 : P.c 3 = q + ((l2 + l0 + (l1 - 1) : ℕ) : ZMod k) := mirPlan_c3
  have hn0 : P.len 0 = l2 := mirPlan_len0
  have hn1 : P.len 1 = l0 := mirPlan_len1
  have hn2 : P.len 2 = l1 - 1 := mirPlan_len2
  have hn3 : P.len 3 = 1 := by
    have h : P.len 3 = k - (l2 + l0 + (l1 - 1)) := mirPlan_len3
    omega
  obtain ⟨s0, hs0, hin0, hout0⟩ := exists_alone_split G dom ε q hl2 hw2
  obtain ⟨s1, hs1, hin1, hout1⟩ := exists_alone_split G dom ε (q + (l2 : ZMod k)) hl0 hw0
  have hnotX : ∀ e ∈ A, ∀ r : ℕ, 1 ≤ r → r < l1 →
      dom e.1 = q + ((l2 + l0 : ℕ) : ZMod k) + (r : ZMod k) → ¬ FatOutAlone G e := by
    intro e he r hr1 hr2 hpos hout
    have h := (mem_aloneSet he).2.mp hout
    rw [hpos, hX1 r hr1 hr2] at h
    exact Bool.false_ne_true h
  have hpowM : ∀ x : ℕ, x ≤ M → (4 * w) ^ x * A.card ≤ (4 * w) ^ M * A.card := by
    intro x hx
    rcases Nat.eq_zero_or_pos A.card with h0 | hpos
    · simp [h0]
    · obtain ⟨e0, _⟩ := Finset.card_pos.mp hpos
      have hw : 1 ≤ 4 * w := by
        have := (G.chainOf e0).pos
        omega
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hw hx)
  have harc0 : (arcsOver dom P A 0).card ≤ (4 * w) ^ M * A.card := by
    have h := card_arcsOver_le_peak P hAE 0 (j := s0) (by rw [hn0]; exact hs0)
      (fun e he r hr hpos hE => hin0 e he r hr (by rwa [hc0] at hpos) (fatInAlone_of_entry hE))
      (fun e he r hr1 hr2 hpos hX => hout0 e he r hr1 (by rwa [hn0] at hr2)
        (by rwa [hc0] at hpos) (fatOutAlone_of_exit hX))
    rw [hn0] at h
    exact h.trans (hpowM _ (by omega))
  have harc1 : (arcsOver dom P A 1).card ≤ (4 * w) ^ M * A.card := by
    have h := card_arcsOver_le_peak P hAE 1 (j := s1) (by rw [hn1]; exact hs1)
      (fun e he r hr hpos hE => hin1 e he r hr (by rwa [hc1] at hpos) (fatInAlone_of_entry hE))
      (fun e he r hr1 hr2 hpos hX => hout1 e he r hr1 (by rwa [hn1] at hr2)
        (by rwa [hc1] at hpos) (fatOutAlone_of_exit hX))
    rw [hn1] at h
    exact h.trans (hpowM _ (by omega))
  have harc2 : (arcsOver dom P A 2).card ≤ (4 * w) ^ M * A.card := by
    have h := card_arcsOver_le_peak (dom := dom) P hAE 2 (j := 0) (by rw [hn2]; omega)
      (fun e _ r hr => absurd hr (Nat.not_lt_zero _))
      (fun e he r hr1 hr2 hpos hX => hnotX e he r hr1 (by rw [hn2] at hr2; omega)
        (by rwa [hc2] at hpos) (fatOutAlone_of_exit hX))
    rw [hn2] at h
    exact h.trans (hpowM _ (by omega))
  have harc3 : (arcsOver dom P A 3).card ≤ (4 * w) ^ M * A.card := by
    have h := card_arcsOver_le_peak (dom := dom) P hAE 3 (j := 0) (by rw [hn3]; exact Nat.one_pos)
      (fun e _ r hr => absurd hr (Nat.not_lt_zero _))
      (fun e _ r hr1 hr2 => absurd hr2 (by rw [hn3]; omega))
    rw [hn3] at h
    exact h.trans (hpowM _ (by omega))
  have hU : ∑ s', (arcsOver dom P A s').card ≤ 4 * ((4 * w) ^ M * A.card) := by
    have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    omega
  have hT : ∀ j : ℕ, 1 ≤ j → j < P.len 2 → ∀ v,
      (A.filter (fun e => dom e.1 = P.c 2 + (j : ZMod k) ∧ e.1 = v)).card ≤ 4 * w := by
    intro j hj1 hj v
    have hff : A.filter (fun e => dom e.1 = P.c 2 + (j : ZMod k) ∧ e.1 = v) =
        (A.filter (fun e => dom e.1 = P.c 2 + (j : ZMod k))).filter (fun e => e.1 = v) := by
      rw [Finset.filter_filter]
    rw [hff]
    apply G.card_out_cheap4_le (A.filter (fun e => dom e.1 = P.c 2 + (j : ZMod k)))
      (fun e he => hAE (Finset.mem_filter.mp he).1)
    intro e he hex
    obtain ⟨heA, hpos⟩ := Finset.mem_filter.mp he
    exact hnotX e heA j hj1 (by rw [hn2] at hj; omega) (by rwa [hc2] at hpos)
      ⟨hex.2.1, hex.2.2⟩
  have hnot3 : ∀ e ∈ A, dom e.1 = P.c 3 → ¬ (G.FatOut e ∧ ¬ G.FatIn e) := by
    intro e he hpos
    refine hnotX e he (l1 - 1) (by omega) (by omega) ?_
    rw [hpos, hc3]
    push_cast
    ring
  obtain ⟨t, hv, hex, hsz⟩ := exists_topPeel1_value P hA hAE hrel hU
    (s0 := s0) (by rw [hn0]; exact hs0)
    (fun e he r hr hpos => hin0 e he r hr (by rwa [hc0] at hpos))
    (fun e he r hr1 hr2 hpos => hout0 e he r hr1 (by rwa [hn0] at hr2) (by rwa [hc0] at hpos))
    (s1 := s1) (by rw [hn1]; exact hs1)
    (fun e he r hr hpos => hin1 e he r hr (by rwa [hc1] at hpos))
    (fun e he r hr1 hr2 hpos => hout1 e he r hr1 (by rwa [hn1] at hr2) (by rwa [hc1] at hpos))
    (T := 4 * w) (by rw [hn2]; omega) hT hn3 hnot3
  refine ⟨t, hv, hex, ?_⟩
  rw [hn0, hn1, hn2, show l1 - 1 - 1 = l1 - 2 by omega] at hsz
  exact hsz

end CutValue

end BaseMonoidLattice
