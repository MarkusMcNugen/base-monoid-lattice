/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.GreedyCover
public import BaseMonoidLattice.TightSharing

/-!
# The checker's greedy chain cover of the tight family

`docs/MULTI_BASE_LATTICE.md`, "Sharing": each core R3 tuple of the tight family is listed by
`w^3 - 1` values under the checker's greedy chain cover, which keeps runs and private tuples
together but puts the last alpha's private tuples in the chain of `x5 = 0`.

The checker reads relation `i` under `chain_partition` of its tuples in lexicographic order
(`tlist`; `gcov`, the chain number capped at the family's size so that it fits one `Fin`), a chain
cover (`gcov_chain`, `graphG`). In relation `0` an alpha's two run tuples `(a, xid c a 0)` and
`(a, xid c a 1)` are neighbours in that order, and no other tuple of the relation has either
second value (`rel0_snd`), so they go in one chain (`gcov_runs`). Relation `5` in that order is the
tuples from `x5 = 0` and then each alpha's private tuples (`list5`, `sorted_list5`, `mem_list5`,
`list5_eq`). The first form one chain ending at the last alpha; every other alpha's private tuples
open and extend a second chain; the last alpha's fit best on the first (`grun_zeros`,
`gstep_priv`, `grun_privFrom`, `grun_privsFrom`, `grun_list5`, `gcov5_zero`, `gcov5_priv`). So each
alpha's private tuples share one chain (`gcov_privs`), the tuple from `x5 = 0` into an alpha shares
it exactly for the last alpha (`gcov_x5_iff`), and the cover's partition of relation `5` is that of
`chK` (`gcov5_iff_chK`). By `TightSharing.lean` each core R3 tuple is listed by exactly the alphas
other than the last, `w^3 - 1` values (`listers_core_G`, `ncard_listers_core_G`), and a private R3
tuple by none (`listers_priv_G`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace Tight

open Greedy

variable {w : ℕ}

/-- Relation `i` of the tight family in lexicographic order, as the checker sorts it. -/
abbrev tlist (w i : ℕ) : List (ℕ × ℕ) := sortedList (rel w i)

/-- The family's size, which bounds every relation's chain numbers. -/
def NE (w : ℕ) : ℕ := (SixDomains.E (rel w)).card

/-- The checker's greedy chain cover of the tight family: relation `i`'s `chain_partition`. -/
def gcov (w i : ℕ) (t : ℕ × ℕ) : Fin (NE w + 1) :=
  ⟨min (chainIn (tlist w i) t) (NE w), Nat.lt_succ_of_le (min_le_right _ _)⟩

lemma card_rel_le {i : ℕ} (hi : i < 6) : (rel w i).card ≤ NE w := by
  unfold NE
  rw [SixDomains.card_E]
  exact Finset.single_le_sum (f := fun i => (rel w i).card) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr hi)

lemma gcov_val {i : ℕ} (hi : i < 6) {t : ℕ × ℕ} (ht : t ∈ rel w i) :
    (gcov w i t).val = chainIn (tlist w i) t := by
  have h1 : chainIn (tlist w i) t < (tlist w i).length :=
    chainIn_lt (sortedList_lexLt (rel w i)) (mem_sortedList.mpr ht)
  have h2 : (tlist w i).length = (rel w i).card := Finset.length_sort LexLe
  have h3 := card_rel_le (w := w) hi
  change min (chainIn (tlist w i) t) (NE w) = chainIn (tlist w i) t
  omega

/-- The checker's cover is a chain cover of the tight family. -/
lemma gcov_chain : ∀ i < 6, ∀ t ∈ rel w i, ∀ t' ∈ rel w i,
    gcov w i t = gcov w i t' → Comparable t t' := by
  intro i hi t ht t' ht' h
  have h' := congrArg Fin.val h
  rw [gcov_val hi ht, gcov_val hi ht'] at h'
  exact chainIn_comparable (sortedList_lexLt (rel w i)) (mem_sortedList.mpr ht)
    (mem_sortedList.mpr ht') h'

/-- The tight family under the checker's greedy cover. -/
abbrev graphG (w : ℕ) : ChainGraph ℕ ℕ (NE w + 1) := cgraph (gcov w) gcov_chain

/-- No two tuples of relation `0` share a second value. -/
lemma rel0_snd {t t' : ℕ × ℕ} (ht : t ∈ rel w 0) (ht' : t' ∈ rel w 0) (h : t.2 = t'.2) :
    t = t' := by
  rcases mem_rel0.mp ht with ⟨c, v, k, ⟨hc, hv, hk⟩, rfl⟩ | ⟨v, s, ⟨hv, hs⟩, rfl⟩ <;>
    rcases mem_rel0.mp ht' with ⟨c', v', k', ⟨hc', hv', hk'⟩, rfl⟩ | ⟨v', s', ⟨hv', hs'⟩, rfl⟩
  · obtain ⟨rfl, rfl, rfl⟩ := xid_inj hv hk hv' hk' h
    rfl
  · have := xid_lt_off hc hv hk
    have := off_le_yid w v' s'
    dsimp only at h
    omega
  · have := xid_lt_off hc' hv' hk'
    have := off_le_yid w v s
    dsimp only at h
    omega
  · obtain ⟨rfl, rfl⟩ := yid_inj hs hs' h
    rfl

/-- The checker's cover keeps each run of relation `0` in one chain. -/
lemma gcov_runs : ∀ a < M w, ∀ c < w, gcov w 0 (a, xid w c a 0) = gcov w 0 (a, xid w c a 1) := by
  intro a ha c hc
  have ht0 : (a, xid w c a 0) ∈ rel w 0 :=
    mem_rel0.mpr (Or.inl ⟨c, a, 0, ⟨hc, ha, by norm_num⟩, rfl⟩)
  have ht1 : (a, xid w c a 1) ∈ rel w 0 :=
    mem_rel0.mpr (Or.inl ⟨c, a, 1, ⟨hc, ha, by norm_num⟩, rfl⟩)
  have hx : xid w c a 1 = xid w c a 0 + 1 := by
    unfold xid
    omega
  have hL := sortedList_lexLt (rel w 0)
  obtain ⟨pre, post, hsplit⟩ := exists_split_adj hL (mem_sortedList.mpr ht0)
    (mem_sortedList.mpr ht1) (Or.inr ⟨rfl, by omega⟩) (fun x _ h => by
      unfold LexLt at h
      dsimp only at h
      omega)
  have hnd := hL.nodup
  rw [hsplit, List.nodup_append] at hnd
  have hfresh : ∀ p ∈ pre, p.2 ≠ (a, xid w c a 0).2 ∧
      ¬ ((a, xid w c a 0).2 < p.2 ∧ p.2 ≤ (a, xid w c a 1).2) := by
    intro p hp
    have hpR : p ∈ rel w 0 :=
      mem_sortedList.mp (by rw [hsplit]; exact List.mem_append_left _ hp)
    refine ⟨fun h => hnd.2.2 p hp _ List.mem_cons_self (rel0_snd hpR ht0 h), fun h => ?_⟩
    obtain ⟨h1, h2⟩ := h
    dsimp only at h1 h2
    exact hnd.2.2 p hp _ (List.mem_cons_of_mem _ List.mem_cons_self)
      (rel0_snd hpR ht1 (by dsimp only; omega))
  apply Fin.ext
  rw [gcov_val (by norm_num) ht0, gcov_val (by norm_num) ht1]
  exact (chainIn_next hL hsplit (by dsimp only; omega) hfresh).symm

/-- The tuples from `x5 = 0` into alphas `v` to `M - 1`. -/
def zerosFrom (w v : ℕ) : List (ℕ × ℕ) := (List.range' v (M w - v)).map (fun v' => (0, v'))

/-- Alpha `v`'s private tuples of relation `5` from the `s`-th on. -/
def privFrom (w v s : ℕ) : List (ℕ × ℕ) :=
  (List.range' s (P w - s)).map (fun s' => (yid w v s', v))

/-- The private tuples of relation `5` of alphas `v` to `M - 1`. -/
def privsFrom (w v : ℕ) : List (ℕ × ℕ) :=
  (List.range' v (M w - v)).flatMap (fun v' => privFrom w v' 0)

/-- Relation `5` in lexicographic order. -/
def list5 (w : ℕ) : List (ℕ × ℕ) := zerosFrom w 0 ++ privsFrom w 0

lemma mem_list5 {t : ℕ × ℕ} : t ∈ list5 w ↔ t ∈ rel w 5 := by
  unfold list5 zerosFrom privsFrom privFrom
  rw [List.mem_append, List.mem_map, List.mem_flatMap, mem_rel5]
  constructor
  · rintro (⟨v, hv, he⟩ | ⟨v, hv, hp⟩)
    · rw [List.mem_range'_1] at hv
      exact Or.inl ⟨v, by omega, he⟩
    · obtain ⟨s, hs, he⟩ := List.mem_map.mp hp
      rw [List.mem_range'_1] at hv hs
      exact Or.inr ⟨v, s, ⟨by omega, by omega⟩, he⟩
  · rintro (⟨v, hv, he⟩ | ⟨v, s, ⟨hv, hs⟩, he⟩)
    · exact Or.inl ⟨v, List.mem_range'_1.mpr ⟨by omega, by omega⟩, he⟩
    · exact Or.inr ⟨v, List.mem_range'_1.mpr ⟨by omega, by omega⟩,
        List.mem_map.mpr ⟨s, List.mem_range'_1.mpr ⟨by omega, by omega⟩, he⟩⟩

lemma sorted_list5 (hw : 1 ≤ w) : (list5 w).Pairwise LexLt := by
  unfold list5 zerosFrom privsFrom privFrom
  refine List.pairwise_append.mpr ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_map]
    exact (List.pairwise_lt_range').imp (fun h => Or.inr ⟨rfl, h⟩)
  · rw [List.pairwise_flatMap]
    refine ⟨fun v _ => ?_, ?_⟩
    · rw [List.pairwise_map]
      exact (List.pairwise_lt_range').imp (fun {a b} h => Or.inl (by
        unfold yid
        dsimp only
        omega))
    · refine (List.pairwise_lt_range').imp (fun {a b} hab x hx y hy => ?_)
      obtain ⟨s1, hs1, rfl⟩ := List.mem_map.mp hx
      obtain ⟨s2, -, rfl⟩ := List.mem_map.mp hy
      rw [List.mem_range'_1] at hs1
      exact Or.inl (yid_lt_v (by omega) hab)
  · intro x hx y hy
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v', -, hp⟩ := List.mem_flatMap.mp hy
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp hp
    have h1 := one_le_off hw
    have h2 := off_le_yid w v' s
    exact Or.inl (by dsimp only; omega)

lemma list5_eq (hw : 1 ≤ w) : list5 w = tlist w 5 :=
  eq_of_lexLt (sorted_list5 hw) (sortedList_lexLt _) (fun p => by rw [mem_list5, mem_sortedList])

/-- The checker's state before the tuple from `x5 = 0` into alpha `v`. -/
def st0 (v : ℕ) : List (ℕ × ℕ) × ℕ := if v = 0 then ([], 0) else ([(v - 1, 0)], 1)

lemma grun_zeros : ∀ k v, v + k = M w →
    grun (zerosFrom w v) (st0 v) = ((zerosFrom w v).map (fun _ => 0), st0 (M w)) := by
  intro k
  induction k with
  | zero =>
    intro v hk
    have he : zerosFrom w v = [] := by
      unfold zerosFrom
      rw [show M w - v = 0 by omega]
      rfl
    rw [he, show v = M w by omega]
    rfl
  | succ k ih =>
    intro v hk
    have he : zerosFrom w v = (0, v) :: zerosFrom w (v + 1) := by
      unfold zerosFrom
      rw [show M w - v = (M w - (v + 1)) + 1 by omega, List.range'_succ, List.map_cons]
    have hstep : gstep (st0 v) v = (0, st0 (v + 1)) := by
      rcases Nat.eq_zero_or_pos v with rfl | hv
      · rw [show st0 0 = (([] : List (ℕ × ℕ)), 0) from rfl, gstep_none (by simp)]
        rfl
      · have hv0 : v ≠ 0 := by omega
        have h1 : st0 v = ([(v - 1, 0)], 1) := by simp only [st0, hv0, ↓reduceIte]
        have h2 : st0 (v + 1) = ([(v, 0)], 1) := by simp [st0]
        rw [h1, h2]
        have h := gstep_mid (A := []) (B := []) (t := v - 1) (c := 0) (n := 1) (y := v)
          (by simp) (by omega) (by simp)
        simpa using h
    rw [he]
    simp only [grun, List.map_cons, hstep, ih (v + 1) (by omega)]

/-- The checker's state before alpha `v`'s `s`-th private tuple of relation `5`. -/
def stP (w v s : ℕ) : List (ℕ × ℕ) × ℕ :=
  if v = 0 ∧ s = 0 then ([(M w - 1, 0)], 1)
  else if M w = 1 then ([(0, 0)], 1)
  else ([(if s = 0 ∨ v + 1 = M w then v - 1 else v, 1), (M w - 1, 0)], 2)

/-- The chain of alpha `v`'s private tuples: `0` for the last alpha, `1` for the others. -/
def cP (w v : ℕ) : ℕ := if v + 1 = M w then 0 else 1

lemma stP_two {v s : ℕ} (hM : 2 ≤ M w) (h : ¬ (v = 0 ∧ s = 0)) :
    stP w v s = ([(if s = 0 ∨ v + 1 = M w then v - 1 else v, 1), (M w - 1, 0)], 2) := by
  have hM1 : ¬ M w = 1 := by omega
  simp only [stP, h, hM1, ↓reduceIte]

/-- Alpha `v`'s `s`-th private tuple goes in chain `cP w v`, and the step leads to the state
before the next private tuple, of this alpha or the next. -/
lemma gstep_priv {v s : ℕ} (hv : v < M w) (hs : s < P w) :
    (gstep (stP w v s) v).1 = cP w v ∧
      (s + 1 < P w → (gstep (stP w v s) v).2 = stP w v (s + 1)) ∧
      (s + 1 = P w → v + 1 < M w → (gstep (stP w v s) v).2 = stP w (v + 1) 0) := by
  have hP := (P_bounds w).2.2
  have hMw := M_ge w
  rcases Nat.lt_or_ge (M w) 2 with hM | hM
  · have hM1 : M w = 1 := by omega
    have hv0 : v = 0 := by omega
    subst hv0
    have hst : ∀ s', stP w 0 s' = ([(0, 0)], 1) := fun s' => by
      by_cases hs' : s' = 0
      · simp only [stP, hs', and_self, ↓reduceIte, hM1]
      · simp only [stP, hs', and_false, ↓reduceIte, hM1]
    have hstep : gstep (stP w 0 s) 0 = (0, ([(0, 0)], 1)) := by
      rw [hst]
      have h := gstep_mid (A := []) (B := []) (t := 0) (c := 0) (n := 1) (y := 0)
        (by simp) le_rfl (by simp)
      simpa using h
    refine ⟨?_, fun _ => by rw [hstep, hst], fun _ h => by omega⟩
    rw [hstep]
    simp [cP, hM1]
  · by_cases h00 : v = 0 ∧ s = 0
    · obtain ⟨rfl, rfl⟩ := h00
      have hst : stP w 0 0 = ([(M w - 1, 0)], 1) := by simp [stP]
      have hstep : gstep (stP w 0 0) 0 = (1, ([(0, 1), (M w - 1, 0)], 2)) := by
        rw [hst, gstep_none (by simp; omega)]
      have hnext : stP w 0 1 = ([(0, 1), (M w - 1, 0)], 2) := by
        rw [stP_two hM (by omega)]
        have hc : ¬ (1 = 0 ∨ 0 + 1 = M w) := by omega
        simp only [hc, ↓reduceIte]
      refine ⟨?_, fun _ => by rw [hstep, hnext], fun h => by omega⟩
      rw [hstep]
      have hc : ¬ 0 + 1 = M w := by omega
      simp only [cP, hc, ↓reduceIte]
    · rw [stP_two hM h00]
      rcases Nat.lt_or_ge (v + 1) (M w) with hl | hl
      · have hT : (if s = 0 ∨ v + 1 = M w then v - 1 else v) ≤ v := by split_ifs <;> omega
        have hstep : gstep ([(if s = 0 ∨ v + 1 = M w then v - 1 else v, 1), (M w - 1, 0)], 2) v =
            (1, ([(v, 1), (M w - 1, 0)], 2)) := by
          have h := gstep_mid (A := []) (B := [(M w - 1, 0)])
            (t := if s = 0 ∨ v + 1 = M w then v - 1 else v) (c := 1) (n := 2) (y := v)
            (by simp) hT (by simp; omega)
          simpa using h
        rw [hstep]
        refine ⟨?_, fun _ => ?_, fun _ _ => ?_⟩
        · have hc : ¬ v + 1 = M w := by omega
          simp only [cP, hc, ↓reduceIte]
        · rw [stP_two hM (by omega)]
          have hc : ¬ (s + 1 = 0 ∨ v + 1 = M w) := by omega
          simp only [hc, ↓reduceIte]
        · rw [stP_two hM (by omega)]
          simp
      · have hlast : v + 1 = M w := by omega
        have hv1 : 1 ≤ v := by omega
        have hT : (if s = 0 ∨ v + 1 = M w then v - 1 else v) = v - 1 := by
          simp only [hlast, or_true, ↓reduceIte]
        have hstep : gstep ([(if s = 0 ∨ v + 1 = M w then v - 1 else v, 1), (M w - 1, 0)], 2) v =
            (0, ([(v - 1, 1), (v, 0)], 2)) := by
          rw [hT]
          have h := gstep_mid (A := [(v - 1, 1)]) (B := []) (t := M w - 1) (c := 0) (n := 2)
            (y := v) (by simp; omega) (by omega) (by simp)
          simpa using h
        rw [hstep]
        refine ⟨?_, fun _ => ?_, fun _ h => by omega⟩
        · simp only [cP, hlast, ↓reduceIte]
        · rw [stP_two hM (by omega)]
          have hc : (s + 1 = 0 ∨ v + 1 = M w) := Or.inr hlast
          simp only [hc, ↓reduceIte]
          rw [show M w - 1 = v by omega]

lemma grun_privFrom {v : ℕ} (hv : v < M w) : ∀ k s, s + k + 1 = P w →
    (grun (privFrom w v s) (stP w v s)).1 = (privFrom w v s).map (fun _ => cP w v) ∧
      (v + 1 < M w → (grun (privFrom w v s) (stP w v s)).2 = stP w (v + 1) 0) := by
  intro k
  induction k with
  | zero =>
    intro s hk
    have he : privFrom w v s = [(yid w v s, v)] := by
      unfold privFrom
      rw [show P w - s = 1 by omega]
      rfl
    have hst := gstep_priv hv (s := s) (by omega)
    rw [he]
    refine ⟨?_, fun h => ?_⟩
    · simp only [grun, List.map_cons, List.map_nil, hst.1]
    · simp only [grun]
      exact hst.2.2 (by omega) h
  | succ k ih =>
    intro s hk
    have he : privFrom w v s = (yid w v s, v) :: privFrom w v (s + 1) := by
      unfold privFrom
      rw [show P w - s = (P w - (s + 1)) + 1 by omega, List.range'_succ, List.map_cons]
    have hst := gstep_priv hv (s := s) (by omega)
    obtain ⟨ih1, ih2⟩ := ih (s + 1) (by omega)
    rw [he]
    refine ⟨?_, fun h => ?_⟩
    · simp only [grun, List.map_cons, hst.1, hst.2.1 (by omega), ih1]
    · simp only [grun, hst.2.1 (by omega)]
      exact ih2 h

lemma grun_privsFrom : ∀ k v, v + k = M w →
    (grun (privsFrom w v) (stP w v 0)).1 = (privsFrom w v).map (fun t => cP w t.2) := by
  intro k
  induction k with
  | zero =>
    intro v hk
    have he : privsFrom w v = [] := by
      unfold privsFrom
      rw [show M w - v = 0 by omega]
      rfl
    rw [he]
    rfl
  | succ k ih =>
    intro v hk
    have hsplit : privsFrom w v = privFrom w v 0 ++ privsFrom w (v + 1) := by
      unfold privsFrom
      rw [show M w - v = (M w - (v + 1)) + 1 by omega, List.range'_succ, List.flatMap_cons]
    have hP := (P_bounds w).2.2
    obtain ⟨h1, h2⟩ := grun_privFrom (w := w) (v := v) (by omega) (P w - 1) 0 (by omega)
    rw [hsplit, grun_append, List.map_append]
    dsimp only
    rw [h1]
    congr 1
    · refine List.map_congr_left (fun t ht => ?_)
      unfold privFrom at ht
      obtain ⟨s', -, rfl⟩ := List.mem_map.mp ht
      rfl
    · rcases Nat.lt_or_ge (v + 1) (M w) with h | h
      · rw [h2 h]
        exact ih (v + 1) (by omega)
      · have he : privsFrom w (v + 1) = [] := by
          unfold privsFrom
          rw [show M w - (v + 1) = 0 by omega]
          rfl
        rw [he]
        rfl

/-- The chain of a tuple of relation `5` under the checker's cover. -/
def g5 (w : ℕ) (t : ℕ × ℕ) : ℕ := if t.1 = 0 then 0 else cP w t.2

lemma grun_list5 (hw : 1 ≤ w) : (grun (list5 w) ([], 0)).1 = (list5 w).map (g5 w) := by
  have hMw := M_ge w
  have hz := grun_zeros (w := w) (M w) 0 (by omega)
  have h0 : st0 0 = (([] : List (ℕ × ℕ)), 0) := rfl
  have hM0 : M w ≠ 0 := by omega
  have hM : st0 (M w) = stP w 0 0 := by simp only [st0, stP, hM0, and_self, ↓reduceIte]
  unfold list5
  rw [← h0, grun_append, hz]
  dsimp only
  rw [hM, grun_privsFrom (w := w) (M w) 0 (by omega), List.map_append]
  congr 1
  · refine List.map_congr_left (fun t ht => ?_)
    unfold zerosFrom at ht
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp ht
    simp [g5]
  · refine List.map_congr_left (fun t ht => ?_)
    unfold privsFrom privFrom at ht
    obtain ⟨v, -, hp⟩ := List.mem_flatMap.mp ht
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp hp
    have h1 := one_le_off hw
    have h2 := off_le_yid w v s
    have hne : yid w v s ≠ 0 := by omega
    simp [g5, hne]

lemma gcov5_val (hw : 1 ≤ w) {t : ℕ × ℕ} (ht : t ∈ rel w 5) : (gcov w 5 t).val = g5 w t := by
  rw [gcov_val (by norm_num) ht, ← list5_eq hw]
  exact chainIn_of_map (grun_list5 hw) (mem_list5.mpr ht)

/-- Under the checker's cover the tuples from `x5 = 0` lie in chain `0`. -/
lemma gcov5_zero (hw : 1 ≤ w) {a : ℕ} (ha : a < M w) : (gcov w 5 (0, a)).val = 0 := by
  rw [gcov5_val hw (mem_rel5.mpr (Or.inl ⟨a, ha, rfl⟩))]
  simp [g5]

/-- Under the checker's cover alpha `a`'s private tuples lie in chain `cP w a`. -/
lemma gcov5_priv (hw : 1 ≤ w) {a s : ℕ} (ha : a < M w) (hs : s < P w) :
    (gcov w 5 (yid w a s, a)).val = cP w a := by
  rw [gcov5_val hw (mem_rel5.mpr (Or.inr ⟨a, s, ⟨ha, hs⟩, rfl⟩))]
  have h1 := one_le_off hw
  have h2 := off_le_yid w a s
  have hne : yid w a s ≠ 0 := by omega
  simp [g5, hne]

/-- The checker's cover keeps each alpha's private tuples in one chain. -/
lemma gcov_privs (hw : 1 ≤ w) :
    ∀ a < M w, ∀ s < P w, ∀ s' < P w, gcov w 5 (yid w a s', a) = gcov w 5 (yid w a s, a) :=
  fun _ ha _ hs _ hs' => Fin.ext ((gcov5_priv hw ha hs').trans (gcov5_priv hw ha hs).symm)

/-- Under the checker's cover an alpha's tuple from `x5 = 0` shares its chain with none of its
private tuples exactly when the alpha is not the last. -/
lemma gcov_x5_iff (hw : 1 ≤ w) {a : ℕ} (ha : a < M w) :
    (∀ s < P w, gcov w 5 (yid w a s, a) ≠ gcov w 5 (0, a)) ↔ a + 1 < M w := by
  have hP := (P_bounds w).2.2
  constructor
  · intro h
    by_contra hl
    apply h 0 (by omega)
    apply Fin.ext
    rw [gcov5_priv hw ha (by omega), gcov5_zero hw ha]
    unfold cP
    split_ifs <;> omega
  · intro hl s hs h'
    have hval := congrArg Fin.val h'
    rw [gcov5_priv hw ha hs, gcov5_zero hw ha] at hval
    unfold cP at hval
    split_ifs at hval
    omega

/-- The checker's cover partitions relation `5` as `chK` does. -/
lemma gcov5_iff_chK (hw : 1 ≤ w) {t t' : ℕ × ℕ} (ht : t ∈ rel w 5) (ht' : t' ∈ rel w 5) :
    gcov w 5 t = gcov w 5 t' ↔ chK w 5 t = chK w 5 t' := by
  rw [Fin.ext_iff, Fin.ext_iff]
  rcases mem_rel5.mp ht with ⟨v, hv, rfl⟩ | ⟨v, s, ⟨hv, hs⟩, rfl⟩ <;>
    rcases mem_rel5.mp ht' with ⟨v', hv', rfl⟩ | ⟨v', s', ⟨hv', hs'⟩, rfl⟩
  · rw [gcov5_zero hw hv, gcov5_zero hw hv', chK_core hw, chK_core hw]
  · rw [gcov5_zero hw hv, gcov5_priv hw hv' hs', chK_core hw, chK_priv hw]
    unfold cP
    split_ifs <;> simp
    omega
  · rw [gcov5_priv hw hv hs, gcov5_zero hw hv', chK_priv hw, chK_core hw]
    unfold cP
    split_ifs <;> simp
    omega
  · rw [gcov5_priv hw hv hs, gcov5_priv hw hv' hs', chK_priv hw, chK_priv hw]
    unfold cP
    split_ifs <;> simp <;> omega

/-- Under the checker's cover the values listing a core R3 tuple are exactly the alphas other
than the last. -/
theorem listers_core_G (hw : 1 ≤ w) {pos : ℕ → ℕ} (ho : IsOrder w hw pos) {g s c3 : ℕ}
    (hg : g < H w) (hs : s < L w) (hc3 : c3 < w) :
    {v | (graphG w).Lists pos v (6 * zid w g s + 3, 6 * bid w g c3 + 4)} =
      ↑((range (M w - 1)).image (fun a => 6 * a)) := by
  have hf : (range (M w)).filter
      (fun a => ∀ s < P w, gcov w 5 (yid w a s, a) ≠ gcov w 5 (0, a)) = range (M w - 1) := by
    ext a
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
    constructor
    · rintro ⟨ha, h⟩
      have := (gcov_x5_iff hw ha).mp h
      omega
    · intro ha
      exact ⟨by omega, (gcov_x5_iff hw (by omega)).mpr (by omega)⟩
  rw [← hf]
  exact listers_core_cover gcov_chain hw ho gcov_runs hg hs hc3

/-- Under the checker's cover each core R3 tuple is listed by exactly `w^3 - 1` values. -/
theorem ncard_listers_core_G (hw : 1 ≤ w) {pos : ℕ → ℕ} (ho : IsOrder w hw pos)
    {g s c3 : ℕ} (hg : g < H w) (hs : s < L w) (hc3 : c3 < w) :
    {v | (graphG w).Lists pos v (6 * zid w g s + 3, 6 * bid w g c3 + 4)}.ncard =
      w ^ 3 - 1 := by
  rw [listers_core_G hw ho hg hs hc3, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left (by norm_num) h),
    Finset.card_range]
  unfold M
  rw [show w * w * w = w ^ 3 by ring]

/-- Under the checker's cover a private R3 tuple is listed by no value. -/
theorem listers_priv_G (hw : 1 ≤ w) {pos : ℕ → ℕ} {a s : ℕ} (ha : a < M w) (hs : s < P w) :
    {v | (graphG w).Lists pos v (6 * yid w a s + 3, 6 * yid w a s + 4)} = ∅ :=
  listers_priv_cover gcov_chain hw (gcov_privs hw) ha hs

end Tight

end BaseMonoidLattice
