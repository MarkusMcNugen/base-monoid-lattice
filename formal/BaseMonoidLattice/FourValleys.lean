/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.DiagValue
public import BaseMonoidLattice.SevenCycles

/-!
# Four valleys valued from the diagonal

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`. A cycle's values at four distinct positions have exactly one top, so values of
the cycles with each top sum to a value of all the cycles (`exists_sum_tops4`).

Over eight positions, read an alone class from `q` with its tuples fat at their first value alone
at offsets `0`, `2`, `4` and `6` and fat at their second value alone at `1`, `3`, `5` and `7`. Cut
at the four even offsets, every window is two long and splits at its first tuple; the tuples at odd
offsets are not fat at their first value alone, so the arc sets over each window number at most
`4 w |A|` and the tuples out of each value at offset `3` at most `4 w`, and those at offset `4` are
not fat at their second value alone, so the tuples into each value there number at most `4 w`. The
diagonal value then values the cycles whose top among the four cuts is the cut at `q`, at size
`O(w^3 |E|)` (`exists_fourTop8_value`). Such a class arises from a consistent pattern read from a
wrap valley with three further valley exits: over eight positions they sit at `2`, `4` and `6`, the
witnesses entering their valleys at the odd offsets between (`marks_of_fourValleys8`). Rebasing at
each of the four valleys and summing the four tops' values gives a value of all the class's cycles
of size `O(w^3 |E|)` (`exists_fourValley8_value`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

variable {V : Type*} [LinearOrder V] [Fintype V] {k w : ℕ} [NeZero k]

/-- A cycle's values at four distinct positions have exactly one top, so values of the cycles
with each top sum to a value of all the cycles. -/
theorem exists_sum_tops4 {dom : V → ZMod k} {A : Finset (V × V)}
    (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) (deg : V → ℕ) {a b c d : ZMod k} (hab : a ≠ b)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    {t0 t1 t2 t3 : FVal (V × V)}
    (hv0 : t0.Valid (fun e : V × V => dom e.1)) (hv1 : t1.Valid (fun e : V × V => dom e.1))
    (hv2 : t2.Valid (fun e : V × V => dom e.1)) (hv3 : t3.Valid (fun e : V × V => dom e.1))
    (he0 : t0.exp = ((cycles dom A).filter (fun x => Below deg (x b) (x a) ∧
      Below deg (x c) (x a) ∧ Below deg (x d) (x a))).image tupleSet)
    (he1 : t1.exp = ((cycles dom A).filter (fun x => Below deg (x c) (x b) ∧
      Below deg (x d) (x b) ∧ Below deg (x a) (x b))).image tupleSet)
    (he2 : t2.exp = ((cycles dom A).filter (fun x => Below deg (x d) (x c) ∧
      Below deg (x a) (x c) ∧ Below deg (x b) (x c))).image tupleSet)
    (he3 : t3.exp = ((cycles dom A).filter (fun x => Below deg (x a) (x d) ∧
      Below deg (x b) (x d) ∧ Below deg (x c) (x d))).image tupleSet) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom A).image tupleSet ∧
      t.size ≤ t0.size + t1.size + t2.size + t3.size + 3 := by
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
    exact hdisj _ _ (fun x _ h0 h1 => below_asymm h0.1 h1.2.2)
  have h02 : Disjoint t0.exp t2.exp := by
    rw [he0, he2]
    exact hdisj _ _ (fun x _ h0 h2 => below_asymm h0.2.1 h2.2.1)
  have h03 : Disjoint t0.exp t3.exp := by
    rw [he0, he3]
    exact hdisj _ _ (fun x _ h0 h3 => below_asymm h0.2.2 h3.1)
  have h12 : Disjoint t1.exp t2.exp := by
    rw [he1, he2]
    exact hdisj _ _ (fun x _ h1 h2 => below_asymm h1.1 h2.2.2)
  have h13 : Disjoint t1.exp t3.exp := by
    rw [he1, he3]
    exact hdisj _ _ (fun x _ h1 h3 => below_asymm h1.2.1 h3.2.1)
  have h23 : Disjoint t2.exp t3.exp := by
    rw [he2, he3]
    exact hdisj _ _ (fun x _ h2 h3 => below_asymm h2.1 h3.2.2)
  refine ⟨FVal.add (FVal.add (FVal.add t0 t1) t2) t3, ?_, ?_, ?_⟩
  · exact FVal.valid_add.mpr ⟨FVal.valid_add.mpr ⟨FVal.valid_add.mpr ⟨hv0, hv1, h01⟩, hv2,
      Finset.disjoint_union_left.mpr ⟨h02, h12⟩⟩, hv3,
      Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨h03, h13⟩, h23⟩⟩
  · rw [FVal.exp_add, FVal.exp_add, FVal.exp_add, he0, he1, he2, he3]
    ext X
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro (((⟨x, ⟨hx, _⟩, rfl⟩ | ⟨x, ⟨hx, _⟩, rfl⟩) | ⟨x, ⟨hx, _⟩, rfl⟩) |
          ⟨x, ⟨hx, _⟩, rfl⟩) <;>
        exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      rcases below_total deg (hdist x hx b a hab.symm) with hBA | hAB
      · rcases below_total deg (hdist x hx c a hac.symm) with hCA | hAC
        · rcases below_total deg (hdist x hx d a had.symm) with hDA | hAD
          · exact Or.inl (Or.inl (Or.inl ⟨x, ⟨hx, hBA, hCA, hDA⟩, rfl⟩))
          · exact Or.inr ⟨x, ⟨hx, hAD, below_trans hBA hAD, below_trans hCA hAD⟩, rfl⟩
        · rcases below_total deg (hdist x hx d c hcd.symm) with hDC | hCD
          · exact Or.inl (Or.inr ⟨x, ⟨hx, hDC, hAC, below_trans hBA hAC⟩, rfl⟩)
          · exact Or.inr ⟨x, ⟨hx, below_trans hAC hCD, below_trans (below_trans hBA hAC) hCD,
              hCD⟩, rfl⟩
      · rcases below_total deg (hdist x hx c b hbc.symm) with hCB | hBC
        · rcases below_total deg (hdist x hx d b hbd.symm) with hDB | hBD
          · exact Or.inl (Or.inl (Or.inr ⟨x, ⟨hx, hCB, hDB, hAB⟩, rfl⟩))
          · exact Or.inr ⟨x, ⟨hx, below_trans hAB hBD, hBD, below_trans hCB hBD⟩, rfl⟩
        · rcases below_total deg (hdist x hx d c hcd.symm) with hDC | hCD
          · exact Or.inl (Or.inr ⟨x, ⟨hx, hDC, below_trans hAB hBC, hBC⟩, rfl⟩)
          · exact Or.inr ⟨x, ⟨hx, below_trans (below_trans hAB hBC) hCD, below_trans hBC hCD,
              hCD⟩, rfl⟩
  · have h1 := FVal.size_add_le (FVal.add (FVal.add t0 t1) t2) t3
    have h2 := FVal.size_add_le (FVal.add t0 t1) t2
    have h3 := FVal.size_add_le t0 t1
    omega

omit [LinearOrder V] [Fintype V] [NeZero k] in
/-- A mark at the position `a + r` steps past `q` is read at offset `a + r` from `q`. -/
lemma mark_out_iff {ε : ZMod k → Bool × Bool} {q p : ZMod k} {a r : ℕ}
    (h : p = q + (a : ZMod k) + (r : ZMod k)) : (ε p).2 = true ↔ outAt ε q (a + r) := by
  unfold outAt
  rw [h, Nat.cast_add, add_assoc]

omit [LinearOrder V] [Fintype V] [NeZero k] in
lemma mark_in_iff {ε : ZMod k → Bool × Bool} {q p : ZMod k} {a r : ℕ}
    (h : p = q + (a : ZMod k) + (r : ZMod k)) : (ε (p + 1)).1 = true ↔ inAt ε q (a + r) := by
  unfold inAt
  rw [h, Nat.cast_add, ← add_assoc]

/-- An alone class over eight positions read from `q`, its tuples at offsets `1`, `3`, `5` and `7`
not fat at their first value alone and those at offset `4` not fat at their second value alone:
cut at the four even offsets, the cycles whose top among the four cuts is the cut at `q` have a
value of size at most `2 (16 w |A| + 1 + 8 (4 w) (16 w)^2 4 |E|) + (2 k + 2) 16 w |A|`. -/
theorem exists_fourTop8_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk8 : k = 8) (ε : ZMod k → Bool × Bool) (q : ZMod k)
    (h1 : ¬ outAt ε q 1) (h3 : ¬ outAt ε q 3) (h5 : ¬ outAt ε q 5) (h7 : ¬ outAt ε q 7)
    (h4 : ¬ inAt ε q 4) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom (aloneSet G dom ε)).filter (fun x =>
        Below G.deg (x (q + ((2 : ℕ) : ZMod k))) (x q) ∧
        Below G.deg (x (q + ((2 + 2 : ℕ) : ZMod k))) (x q) ∧
        Below G.deg (x (q + ((2 + 2 + 2 : ℕ) : ZMod k))) (x q))).image tupleSet ∧
      t.size ≤ 2 * (4 * (4 * w * (aloneSet G dom ε).card) + 1 +
        6 * (4 * w * ((16 * w) ^ 2 * (4 * G.E.card))) +
        2 * (4 * w * ((16 * w) ^ 2 * (4 * G.E.card)))) +
        (2 * k + 2) * (4 * (4 * w * (aloneSet G dom ε).card)) := by
  classical
  have hAE : aloneSet G dom ε ⊆ G.E := aloneSet_subset ε
  have hA : ∀ e ∈ aloneSet G dom ε, dom e.2 = dom e.1 + 1 := fun e he => hdom e (hAE he)
  set A := aloneSet G dom ε with hAdef
  have hm : 2 + 2 + 2 < k := by omega
  set P := mirPlan q (a := 2) (b := 2) (c := 2) two_pos two_pos two_pos hm with hP
  have hc0 : P.c 0 = q := mirPlan_c0
  have hc1 : P.c 1 = q + ((2 : ℕ) : ZMod k) := mirPlan_c1
  have hc2 : P.c 2 = q + ((2 + 2 : ℕ) : ZMod k) := mirPlan_c2
  have hc3 : P.c 3 = q + ((2 + 2 + 2 : ℕ) : ZMod k) := mirPlan_c3
  have hn0 : P.len 0 = 2 := mirPlan_len0
  have hn1 : P.len 1 = 2 := mirPlan_len1
  have hn2 : P.len 2 = 2 := mirPlan_len2
  have hn3 : P.len 3 = 2 := by
    rw [mirPlan_len3]
    omega
  have hc0' : P.c 0 = q + ((0 : ℕ) : ZMod k) := by
    rw [hc0, Nat.cast_zero, add_zero]
  -- a tuple at an odd offset is not fat at its first value alone
  have hodd : ∀ e ∈ A, ∀ a r : ℕ, dom e.1 = q + (a : ZMod k) + (r : ZMod k) →
      ¬ outAt ε q (a + r) → ¬ (G.FatOut e ∧ ¬ G.FatIn e) := fun e he _ _ hpos hno hfo =>
    hno ((mark_out_iff hpos).mp ((mem_aloneSet he).2.mp hfo))
  have hexit : ∀ (s : ZMod 4) (a : ℕ), P.c s = q + (a : ZMod k) → ¬ outAt ε q (a + 1) →
      ∀ e ∈ A, ∀ r : ℕ, 0 < r → r < P.len s → dom e.1 = P.c s + (r : ZMod k) →
        ¬ (G.FatOut e ∧ ¬ G.FatIn e) := by
    intro s a hcs hno e he r hr0 hr hpos
    have hr1 : r < 2 → r = 1 := by omega
    have hlen : P.len s ≤ 2 := by
      have hs : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by
        generalize s = s'
        revert s'
        decide
      rcases hs with rfl | rfl | rfl | rfl <;> omega
    obtain rfl := hr1 (by omega)
    rw [hcs] at hpos
    exact hodd e he a 1 hpos hno
  have harc : ∀ (s : ZMod 4) (a : ℕ), P.len s = 2 → P.c s = q + (a : ZMod k) →
      ¬ outAt ε q (a + 1) → (arcsOver dom P A s).card ≤ 4 * w * A.card := by
    intro s a hn hcs hno
    have h := card_arcsOver_le_peak P hAE s (j := 0) (by rw [hn]; omega)
      (fun e _ r hr => absurd hr (Nat.not_lt_zero _))
      (fun e he r hr1 hr2 hpos hX => hexit s a hcs hno e he r hr1 hr2 hpos
        (fatOutAlone_of_exit hX))
    rw [hn] at h
    simpa using h
  have hU : ∑ s', (arcsOver dom P A s').card ≤ 4 * (4 * w * A.card) := by
    have ha0 := harc 0 0 hn0 hc0' (by simpa using h1)
    have ha1 := harc 1 2 hn1 hc1 h3
    have ha2 := harc 2 (2 + 2) hn2 hc2 h5
    have ha3 := harc 3 (2 + 2 + 2) hn3 hc3 h7
    have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    omega
  have hT1 : ∀ j : ℕ, 1 ≤ j → j < P.len 1 → ∀ v,
      (A.filter (fun e => dom e.1 = P.c 1 + (j : ZMod k) ∧ e.1 = v)).card ≤ 4 * w := by
    intro j hj1 hj v
    have hff : A.filter (fun e => dom e.1 = P.c 1 + (j : ZMod k) ∧ e.1 = v) =
        (A.filter (fun e => dom e.1 = P.c 1 + (j : ZMod k))).filter (fun e => e.1 = v) := by
      rw [Finset.filter_filter]
    rw [hff]
    apply G.card_out_cheap4_le (A.filter (fun e => dom e.1 = P.c 1 + (j : ZMod k)))
      (fun e he => hAE (Finset.mem_filter.mp he).1)
    intro e he hX
    obtain ⟨heA, hpos⟩ := Finset.mem_filter.mp he
    exact hexit 1 2 hc1 h3 e heA j (by omega) hj hpos ⟨hX.2.1, hX.2.2⟩
  have hT2 : ∀ j : ℕ, j + 1 < P.len 2 → ∀ v,
      (A.filter (fun e => dom e.1 = P.c 2 + (j : ZMod k) ∧ e.2 = v)).card ≤ 4 * w := by
    intro j hj v
    have hj0 : j = 0 := by omega
    subst hj0
    have hff : A.filter (fun e => dom e.1 = P.c 2 + ((0 : ℕ) : ZMod k) ∧ e.2 = v) =
        (A.filter (fun e => dom e.1 = P.c 2 + ((0 : ℕ) : ZMod k))).filter
          (fun e => e.2 = v) := by
      rw [Finset.filter_filter]
    rw [hff]
    apply G.card_into_cheap_le (A.filter (fun e => dom e.1 = P.c 2 + ((0 : ℕ) : ZMod k)))
      (fun e he => hAE (Finset.mem_filter.mp he).1)
    intro e he hent
    obtain ⟨heA, hpos⟩ := Finset.mem_filter.mp he
    rw [hc2] at hpos
    have hin := (mark_in_iff hpos).mp ((mem_aloneSet heA).1.mp ⟨hent.2.2, hent.2.1⟩)
    exact h4 (by simpa using hin)
  obtain ⟨t, hv, hex, hsz⟩ := exists_diagTop_value P hA hAE hrel hU
    (s0 := 0) (by rw [hn0]; omega) (fun e _ r hr => absurd hr (Nat.not_lt_zero _))
    (fun e he r hr1 hr2 hpos => hexit 0 0 hc0' (by simpa using h1) e he r hr1 hr2 hpos)
    (T1 := 4 * w) (by rw [hn1]; omega) hT1 (T2 := 4 * w) (by rw [hn2]; omega) hT2
    (s3 := 0) (by rw [hn3]; omega) (fun e _ r hr => absurd hr (Nat.not_lt_zero _))
    (fun e he r hr1 hr2 hpos => hexit 3 (2 + 2 + 2) hc3 h7 e he r hr1 hr2 hpos)
  refine ⟨t, hv, ?_, ?_⟩
  · rw [hex]
    congr 1
    apply Finset.filter_congr
    intro x _
    simp only [topQ4, hc0, hc1, hc2, hc3]
  · rw [hn0, hn1, hn2, hn3] at hsz
    simpa using hsz

omit [LinearOrder V] [Fintype V] [NeZero k] in
/-- Over eight positions, a consistent pattern read from a wrap valley with three further valley
exits has them at `2`, `4` and `6`, the witnesses entering their valleys at the odd offsets between:
no tuple at an odd offset is fat at its first value alone and none at an even offset at its second
value alone. -/
lemma marks_of_fourValleys8 (hk8 : k = 8) {ε : ZMod k → Bool × Bool} (hc : Consistent ε)
    {q : ZMod k} (hw : WrapValley ε q) {b1 b2 b3 : ℕ} (hb1 : 0 < b1) (hb12 : b1 < b2)
    (hb23 : b2 < b3) (hb3 : b3 < k) (hv1 : ValleyAt ε q b1) (hv2 : ValleyAt ε q b2)
    (hv3 : ValleyAt ε q b3) :
    (∀ a : ℕ, a % 2 = 1 → ¬ outAt ε q a) ∧ (∀ a : ℕ, a % 2 = 0 → ¬ inAt ε q a) := by
  obtain ⟨hb1lo, -⟩ := valley_bounds hc hw hb1 (by omega) hv1
  obtain ⟨-, hb3hi⟩ := valley_bounds hc hw (by omega) hb3 hv3
  have hs12 : b1 + 2 ≤ b2 := (valley_sep hc hv1 hv2 (by omega)).resolve_right (by omega)
  have hs23 : b2 + 2 ≤ b3 := (valley_sep hc hv2 hv3 (by omega)).resolve_right (by omega)
  have e1 : b1 = 2 := by omega
  have e2 : b2 = 4 := by omega
  have e3 : b3 = 6 := by omega
  subst e1 e2 e3
  have o0 : outAt ε q 0 := hw.1
  have o2 : outAt ε q 2 := hv1.1
  have o4 : outAt ε q 4 := hv2.1
  have o6 : outAt ε q 6 := hv3.1
  have i1 : inAt ε q 1 := by
    obtain ⟨j, hj0, hj2, hj⟩ := valley_gap hc o0 (by omega) hv1
    obtain rfl : j = 1 := by omega
    exact hj
  have i3 : inAt ε q 3 := by
    obtain ⟨j, hj0, hj2, hj⟩ := valley_gap hc o2 (by omega) hv2
    obtain rfl : j = 3 := by omega
    exact hj
  have i5 : inAt ε q 5 := by
    obtain ⟨j, hj0, hj2, hj⟩ := valley_gap hc o4 (by omega) hv3
    obtain rfl : j = 5 := by omega
    exact hj
  have i7 : inAt ε q 7 := by
    obtain ⟨j, hjk, hinj, hall⟩ := hw.2
    rcases Nat.lt_trichotomy j 6 with hj | rfl | hj
    · exact absurd o6 (hall 6 hj (by omega)).2
    · exact absurd ⟨hinj, o6⟩ (not_in_out_of_consistent hc q 6)
    · obtain rfl : j = 7 := by omega
      exact hinj
  have hmodo : ∀ a : ℕ, outAt ε q a ↔ outAt ε q (a % k) := by
    intro a
    unfold outAt
    rw [ZMod.natCast_mod]
  have hmodi : ∀ a : ℕ, inAt ε q a ↔ inAt ε q (a % k) := by
    intro a
    unfold inAt
    rw [ZMod.natCast_mod]
  refine ⟨fun a ha hout => ?_, fun a ha hin => ?_⟩
  · rw [hmodo] at hout
    have hr : a % k = 1 ∨ a % k = 3 ∨ a % k = 5 ∨ a % k = 7 := by
      rw [hk8]
      omega
    rcases hr with h | h | h | h <;> rw [h] at hout
    · exact not_in_out_of_consistent hc q 1 ⟨i1, hout⟩
    · exact not_in_out_of_consistent hc q 3 ⟨i3, hout⟩
    · exact not_in_out_of_consistent hc q 5 ⟨i5, hout⟩
    · exact not_in_out_of_consistent hc q 7 ⟨i7, hout⟩
  · rw [hmodi] at hin
    have hr : a % k = 0 ∨ a % k = 2 ∨ a % k = 4 ∨ a % k = 6 := by
      rw [hk8]
      omega
    rcases hr with h | h | h | h <;> rw [h] at hin
    · exact not_in_out_of_consistent hc q 0 ⟨hin, o0⟩
    · exact not_in_out_of_consistent hc q 2 ⟨hin, o2⟩
    · exact not_in_out_of_consistent hc q 4 ⟨hin, o4⟩
    · exact not_in_out_of_consistent hc q 6 ⟨hin, o6⟩

/-- Over eight positions, a consistent alone class read from a wrap valley with three further
valley exits has a value of its cycles of size at most four per-top bounds plus three: rebased at
each of its four valleys, the diagonal value values the cycles with that top, and the four tops'
values sum. -/
theorem exists_fourValley8_value (G : ChainGraph V (ZMod k) w) (dom : V → ZMod k)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    (hk8 : k = 8) (ε : ZMod k → Bool × Bool) (hc : Consistent ε) {q : ZMod k}
    (hw : WrapValley ε q) {b1 b2 b3 : ℕ} (hb1 : 0 < b1) (hb12 : b1 < b2) (hb23 : b2 < b3)
    (hb3 : b3 < k) (hv1 : ValleyAt ε q b1) (hv2 : ValleyAt ε q b2) (hv3 : ValleyAt ε q b3) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = (cycles dom (aloneSet G dom ε)).image tupleSet ∧
      t.size ≤ 4 * (2 * (4 * (4 * w * (aloneSet G dom ε).card) + 1 +
        6 * (4 * w * ((16 * w) ^ 2 * (4 * G.E.card))) +
        2 * (4 * w * ((16 * w) ^ 2 * (4 * G.E.card)))) +
        (2 * k + 2) * (4 * (4 * w * (aloneSet G dom ε).card))) + 3 := by
  classical
  obtain ⟨hodd, heven⟩ := marks_of_fourValleys8 hk8 hc hw hb1 hb12 hb23 hb3 hv1 hv2 hv3
  have hA : ∀ e ∈ aloneSet G dom ε, dom e.2 = dom e.1 + 1 :=
    fun e he => hdom e (aloneSet_subset ε he)
  have hso : ∀ s a : ℕ, (s + a) % 2 = 1 → ¬ outAt ε (q + (s : ZMod k)) a := by
    intro s a hpar h
    rw [outAt_shift] at h
    exact hodd (s + a) hpar h
  have hsi : ∀ s a : ℕ, (s + a) % 2 = 0 → ¬ inAt ε (q + (s : ZMod k)) a := by
    intro s a hpar h
    rw [inAt_shift] at h
    exact heven (s + a) hpar h
  have hpos : ∀ s t u : ℕ, s + t = u ∨ s + t = u + k →
      q + (s : ZMod k) + (t : ZMod k) = q + (u : ZMod k) := by
    intro s t u h
    rw [add_assoc, ← Nat.cast_add]
    rcases h with h | h
    · rw [h]
    · rw [h, Nat.cast_add, ZMod.natCast_self, add_zero]
  obtain ⟨t0, hv0, he0, hs0⟩ := exists_fourTop8_value G dom hdom hrel hk8 ε
    (q + ((0 : ℕ) : ZMod k)) (hso 0 1 (by norm_num)) (hso 0 3 (by norm_num))
    (hso 0 5 (by norm_num)) (hso 0 7 (by norm_num)) (hsi 0 4 (by norm_num))
  obtain ⟨t1, hv1', he1, hs1⟩ := exists_fourTop8_value G dom hdom hrel hk8 ε
    (q + ((2 : ℕ) : ZMod k)) (hso 2 1 (by norm_num)) (hso 2 3 (by norm_num))
    (hso 2 5 (by norm_num)) (hso 2 7 (by norm_num)) (hsi 2 4 (by norm_num))
  obtain ⟨t2, hv2', he2, hs2⟩ := exists_fourTop8_value G dom hdom hrel hk8 ε
    (q + ((4 : ℕ) : ZMod k)) (hso 4 1 (by norm_num)) (hso 4 3 (by norm_num))
    (hso 4 5 (by norm_num)) (hso 4 7 (by norm_num)) (hsi 4 4 (by norm_num))
  obtain ⟨t3, hv3', he3, hs3⟩ := exists_fourTop8_value G dom hdom hrel hk8 ε
    (q + ((6 : ℕ) : ZMod k)) (hso 6 1 (by norm_num)) (hso 6 3 (by norm_num))
    (hso 6 5 (by norm_num)) (hso 6 7 (by norm_num)) (hsi 6 4 (by norm_num))
  rw [hpos 0 2 2 (by omega), hpos 0 (2 + 2) 4 (by omega), hpos 0 (2 + 2 + 2) 6 (by omega)] at he0
  rw [hpos 2 2 4 (by omega), hpos 2 (2 + 2) 6 (by omega), hpos 2 (2 + 2 + 2) 0 (by omega)] at he1
  rw [hpos 4 2 6 (by omega), hpos 4 (2 + 2) 0 (by omega), hpos 4 (2 + 2 + 2) 2 (by omega)] at he2
  rw [hpos 6 2 0 (by omega), hpos 6 (2 + 2) 2 (by omega), hpos 6 (2 + 2 + 2) 4 (by omega)] at he3
  have hne : ∀ a b : ℕ, a < k → b < k → a ≠ b → q + (a : ZMod k) ≠ q + (b : ZMod k) :=
    fun a b ha hb hab => natCast_ne_of_lt ha hb hab q
  obtain ⟨t, hv, hex, hs⟩ := exists_sum_tops4 hA G.deg
    (hne 0 2 (by omega) (by omega) (by omega)) (hne 0 4 (by omega) (by omega) (by omega))
    (hne 0 6 (by omega) (by omega) (by omega)) (hne 2 4 (by omega) (by omega) (by omega))
    (hne 2 6 (by omega) (by omega) (by omega)) (hne 4 6 (by omega) (by omega) (by omega))
    hv0 hv1' hv2' hv3' he0 he1 he2 he3
  exact ⟨t, hv, hex, by omega⟩

end CutValue

end BaseMonoidLattice
