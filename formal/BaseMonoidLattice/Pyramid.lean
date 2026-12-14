/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import Mathlib

/-!
# The Pyramid reads a span in at most `2 log2 n` pieces

`docs/MULTI_BASE_LATTICE.md`, the square kept along one variable: a Pyramid
of unions over the `n` leaves of one variable reads any span in at most
`2 log2 n` pieces. A Pyramid node of level `k` and index `m` holds the leaves
`m 2^k` to `(m + 1) 2^k - 1`. Over `2^K` leaves every span `[l, r)` is a
disjoint union of at most `2 K` nodes: a strict prefix or suffix of one node
of level `K` takes at most `K` nodes, one per level, and a span splits at the
middle of the lowest node holding it into a suffix of its left half and a
prefix of its right half.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace Pyramid

/-- The leaves of node `(k, m)`: `m 2^k` to `(m + 1) 2^k - 1`. -/
def block (b : ℕ × ℕ) : Finset ℕ := Finset.Ico (b.2 * 2 ^ b.1) ((b.2 + 1) * 2 ^ b.1)

/-- The nodes `S` read the span `[l, r)`: they are disjoint and their leaves
are exactly the span. -/
def Reads (S : Finset (ℕ × ℕ)) (l r : ℕ) : Prop :=
  (S : Set (ℕ × ℕ)).PairwiseDisjoint block ∧ S.biUnion block = Finset.Ico l r

lemma reads_empty (l : ℕ) : Reads ∅ l l := by
  refine ⟨by simp, ?_⟩
  simp

lemma reads_single (k m : ℕ) : Reads {(k, m)} (m * 2 ^ k) ((m + 1) * 2 ^ k) := by
  refine ⟨by simp, ?_⟩
  simp [block]

lemma subset_of_reads {S : Finset (ℕ × ℕ)} {l r : ℕ} (h : Reads S l r) {b : ℕ × ℕ} (hb : b ∈ S) :
    block b ⊆ Finset.Ico l r := by
  rw [← h.2]
  exact Finset.subset_biUnion_of_mem block hb

/-- Reading two adjacent spans reads their union. -/
lemma reads_union {S T : Finset (ℕ × ℕ)} {l m r : ℕ} (hS : Reads S l m) (hT : Reads T m r)
    (hlm : l ≤ m) (hmr : m ≤ r) : Reads (S ∪ T) l r := by
  refine ⟨?_, ?_⟩
  · intro b hb b' hb' hne
    rw [Finset.coe_union, Set.mem_union] at hb hb'
    rcases hb with hb | hb <;> rcases hb' with hb' | hb'
    · exact hS.1 hb hb' hne
    · have h1 := subset_of_reads hS (Finset.mem_coe.mp hb)
      have h2 := subset_of_reads hT (Finset.mem_coe.mp hb')
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx hx'
      have := Finset.mem_Ico.mp (h1 hx)
      have := Finset.mem_Ico.mp (h2 hx')
      omega
    · have h1 := subset_of_reads hT (Finset.mem_coe.mp hb)
      have h2 := subset_of_reads hS (Finset.mem_coe.mp hb')
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx hx'
      have := Finset.mem_Ico.mp (h1 hx)
      have := Finset.mem_Ico.mp (h2 hx')
      omega
    · exact hT.1 hb hb' hne
  · rw [Finset.union_biUnion, hS.2, hT.2, Finset.Ico_union_Ico_eq_Ico hlm hmr]

lemma card_union_le' (S T : Finset (ℕ × ℕ)) : (S ∪ T).card ≤ S.card + T.card :=
  Finset.card_union_le S T

lemma two_pow_succ (K a : ℕ) : a * 2 ^ (K + 1) = 2 * a * 2 ^ K := by ring

/-- A strict prefix of a node of level `K` is read by at most `K` nodes. -/
theorem prefix_strict : ∀ (K a r : ℕ), a * 2 ^ K ≤ r → r < (a + 1) * 2 ^ K →
    ∃ S : Finset (ℕ × ℕ), Reads S (a * 2 ^ K) r ∧ S.card ≤ K := by
  intro K
  induction K with
  | zero =>
    intro a r h1 h2
    have hr : r = a * 2 ^ 0 := by simp at h1 h2 ⊢; omega
    subst hr
    exact ⟨∅, reads_empty _, by simp⟩
  | succ K ih =>
    intro a r h1 h2
    have e1 : a * 2 ^ (K + 1) = 2 * a * 2 ^ K := two_pow_succ K a
    have e2 : (a + 1) * 2 ^ (K + 1) = (2 * a + 1 + 1) * 2 ^ K := by ring
    have emid : (2 * a + 1) * 2 ^ K = 2 * a * 2 ^ K + 2 ^ K := by ring
    rw [e1] at h1 ⊢
    rw [e2] at h2
    rcases lt_trichotomy r ((2 * a + 1) * 2 ^ K) with h | h | h
    · obtain ⟨S, hS, hc⟩ := ih (2 * a) r h1 h
      exact ⟨S, hS, by omega⟩
    · subst h
      exact ⟨{(K, 2 * a)}, reads_single K (2 * a), by simp⟩
    · obtain ⟨S, hS, hc⟩ := ih (2 * a + 1) r h.le h2
      refine ⟨{(K, 2 * a)} ∪ S, reads_union (reads_single K (2 * a)) hS (by nlinarith) h.le, ?_⟩
      have := card_union_le' {(K, 2 * a)} S
      simp only [Finset.card_singleton] at this
      omega

/-- A strict suffix of a node of level `K` is read by at most `K` nodes. -/
theorem suffix_strict : ∀ (K a l : ℕ), a * 2 ^ K < l → l ≤ (a + 1) * 2 ^ K →
    ∃ S : Finset (ℕ × ℕ), Reads S l ((a + 1) * 2 ^ K) ∧ S.card ≤ K := by
  intro K
  induction K with
  | zero =>
    intro a l h1 h2
    have hl : l = (a + 1) * 2 ^ 0 := by simp at h1 h2 ⊢; omega
    subst hl
    exact ⟨∅, reads_empty _, by simp⟩
  | succ K ih =>
    intro a l h1 h2
    have e1 : a * 2 ^ (K + 1) = 2 * a * 2 ^ K := two_pow_succ K a
    have e2 : (a + 1) * 2 ^ (K + 1) = (2 * a + 1 + 1) * 2 ^ K := by ring
    rw [e1] at h1
    rw [e2] at h2 ⊢
    rcases lt_trichotomy l ((2 * a + 1) * 2 ^ K) with h | h | h
    · obtain ⟨S, hS, hc⟩ := ih (2 * a) l h1 h.le
      refine ⟨S ∪ {(K, 2 * a + 1)}, reads_union hS (reads_single K (2 * a + 1)) h.le
        (by nlinarith), ?_⟩
      have := card_union_le' S {(K, 2 * a + 1)}
      simp only [Finset.card_singleton] at this
      omega
    · subst h
      exact ⟨{(K, 2 * a + 1)}, reads_single K (2 * a + 1), by simp⟩
    · obtain ⟨S, hS, hc⟩ := ih (2 * a + 1) l h h2
      exact ⟨S, hS, by omega⟩

/-- Every span inside a node of level `K` is read by at most `max (2 K) 1`
nodes. -/
theorem span_reads : ∀ (K a l r : ℕ), a * 2 ^ K ≤ l → l ≤ r → r ≤ (a + 1) * 2 ^ K →
    ∃ S : Finset (ℕ × ℕ), Reads S l r ∧ S.card ≤ max (2 * K) 1 := by
  intro K
  induction K with
  | zero =>
    intro a l r h1 h2 h3
    simp only [pow_zero, mul_one] at h1 h3
    rcases Nat.eq_or_lt_of_le h2 with h | h
    · subst h
      exact ⟨∅, reads_empty _, by simp⟩
    · have hl : l = a := by omega
      have hr : r = a + 1 := by omega
      subst hl hr
      have := reads_single 0 l
      simp only [pow_zero, mul_one] at this
      exact ⟨{(0, l)}, this, by simp⟩
  | succ K ih =>
    intro a l r h1 h2 h3
    have e1 : a * 2 ^ (K + 1) = 2 * a * 2 ^ K := two_pow_succ K a
    have e2 : (a + 1) * 2 ^ (K + 1) = (2 * a + 1 + 1) * 2 ^ K := by ring
    rw [e1] at h1
    rw [e2] at h3
    have hK : 1 ≤ 2 ^ K := Nat.one_le_two_pow
    have emid : (2 * a + 1) * 2 ^ K = 2 * a * 2 ^ K + 2 ^ K := by ring
    by_cases hr : r ≤ (2 * a + 1) * 2 ^ K
    · obtain ⟨S, hS, hc⟩ := ih (2 * a) l r h1 h2 hr
      exact ⟨S, hS, le_trans hc (by omega)⟩
    by_cases hl : (2 * a + 1) * 2 ^ K ≤ l
    · obtain ⟨S, hS, hc⟩ := ih (2 * a + 1) l r hl h2 h3
      exact ⟨S, hS, le_trans hc (by omega)⟩
    push Not at hr hl
    obtain ⟨S, hS, hcS⟩ : ∃ S : Finset (ℕ × ℕ), Reads S l ((2 * a + 1) * 2 ^ K) ∧
        S.card ≤ max K 1 := by
      rcases Nat.eq_or_lt_of_le h1 with h | h
      · subst h
        exact ⟨{(K, 2 * a)}, reads_single K (2 * a), by simp⟩
      · obtain ⟨S, hS, hc⟩ := suffix_strict K (2 * a) l h hl.le
        exact ⟨S, hS, le_trans hc (le_max_left _ _)⟩
    obtain ⟨T, hT, hcT⟩ : ∃ T : Finset (ℕ × ℕ), Reads T ((2 * a + 1) * 2 ^ K) r ∧
        T.card ≤ max K 1 := by
      rcases Nat.eq_or_lt_of_le h3 with h | h
      · subst h
        exact ⟨{(K, 2 * a + 1)}, reads_single K (2 * a + 1), by simp⟩
      · obtain ⟨T, hT, hc⟩ := prefix_strict K (2 * a + 1) r hr.le h
        exact ⟨T, hT, le_trans hc (le_max_left _ _)⟩
    refine ⟨S ∪ T, reads_union hS hT hl.le hr.le, ?_⟩
    have := card_union_le' S T
    have : max K 1 ≤ K + 1 := by omega
    omega

/-- Over `2^K` leaves, `K ≥ 1`, every span is read by at most `2 K` Pyramid
nodes. -/
theorem pyramid_span {K l r : ℕ} (hK : 1 ≤ K) (hlr : l ≤ r) (hr : r ≤ 2 ^ K) :
    ∃ S : Finset (ℕ × ℕ), Reads S l r ∧ S.card ≤ 2 * K := by
  obtain ⟨S, hS, hc⟩ := span_reads K 0 l r (by simp) hlr (by simpa using hr)
  exact ⟨S, hS, le_trans hc (by omega)⟩

/-- Over `n ≥ 2` leaves every span is read by at most `2 ⌈log2 n⌉` Pyramid
nodes, each inside the span. -/
theorem pyramid_span_log {n l r : ℕ} (hn : 2 ≤ n) (hlr : l ≤ r) (hr : r ≤ n) :
    ∃ S : Finset (ℕ × ℕ), Reads S l r ∧ S.card ≤ 2 * Nat.clog 2 n := by
  have hK : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by norm_num) hn
  exact pyramid_span hK hlr (le_trans hr (Nat.le_pow_clog (by norm_num) n))

/-- At a consistent cut of the square no tuple crosses, so a cycle whose
alpha lies below the cut lies below it entirely: the cycles below a
consistent cut are those of its alpha prefix. -/
theorem consistent_cut {A B C D : Type*} (R0 : Finset (A × B)) (R1 : Finset (B × C))
    (R2 : Finset (C × D)) (cA : A → Prop) (cB : B → Prop) (cC : C → Prop)
    (cD : D → Prop) (h0 : ∀ e ∈ R0, (cA e.1 ↔ cB e.2)) (h1 : ∀ e ∈ R1, (cB e.1 ↔ cC e.2))
    (h2 : ∀ e ∈ R2, (cC e.1 ↔ cD e.2)) {a : A} {b : B} {c : C} {d : D} (ha : (a, b) ∈ R0)
    (hb : (b, c) ∈ R1) (hc : (c, d) ∈ R2) (hcut : cA a) : cB b ∧ cC c ∧ cD d := by
  have hB := (h0 _ ha).mp hcut
  have hC := (h1 _ hb).mp hB
  exact ⟨hB, hC, (h2 _ hc).mp hC⟩

section Size

variable {A : Type*} [DecidableEq A]

/-- The value kept along alpha, as `alpha_pyramid` of
`tools/multi_base/multi_base_cut_readable.py` counts it: each
(alpha, gamma) group two plus its betas and deltas, each (beta, delta) group
two plus its gammas plus a reference under each of its alphas counted twice,
each alpha leaf one plus its children, and three per internal Pyramid
node. -/
def keptSize (alphas : Finset A) (ag : List (A × ℕ × ℕ)) (bd : List (Finset A × ℕ)) : ℕ :=
  (ag.map (fun x => 2 + x.2.1 + x.2.2)).sum + (bd.map (fun x => 2 + x.2 + 2 * x.1.card)).sum +
    ∑ a ∈ alphas, (1 + ((ag.filter (fun x => x.1 = a)).length +
      (bd.filter (fun x => a ∈ x.1)).length)) + 3 * (alphas.card - 1)

/-- The static value's size: each group two plus its two lists. -/
def staticSize (ag : List (A × ℕ × ℕ)) (bd : List (Finset A × ℕ)) : ℕ :=
  (ag.map (fun x => 2 + x.2.1 + x.2.2)).sum + (bd.map (fun x => 2 + x.1.card + x.2)).sum

lemma sum_count_fst (alphas : Finset A) :
    ∀ ag : List (A × ℕ × ℕ), (∀ x ∈ ag, x.1 ∈ alphas) →
      ∑ a ∈ alphas, (ag.filter (fun x => x.1 = a)).length = ag.length := by
  intro ag
  induction ag with
  | nil => simp
  | cons x ag ih =>
    intro h
    have hx := h x (by simp)
    have ih' := ih (fun y hy => h y (by simp [hy]))
    simp only [List.filter_cons, List.length_cons]
    have : ∀ a ∈ alphas, (if decide (x.1 = a) = true then
        x :: ag.filter (fun x => x.1 = a) else ag.filter (fun x => x.1 = a)).length =
        (ag.filter (fun x => x.1 = a)).length + (if x.1 = a then 1 else 0) := by
      intro a _
      by_cases hxa : x.1 = a <;> simp [hxa]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ih', Finset.sum_ite_eq]
    simp only [hx, ↓reduceIte]

lemma sum_count_mem (alphas : Finset A) :
    ∀ bd : List (Finset A × ℕ), (∀ x ∈ bd, x.1 ⊆ alphas) →
      ∑ a ∈ alphas, (bd.filter (fun x => a ∈ x.1)).length = (bd.map (fun x => x.1.card)).sum := by
  intro bd
  induction bd with
  | nil => simp
  | cons x bd ih =>
    intro h
    have hx := h x (by simp)
    have ih' := ih (fun y hy => h y (by simp [hy]))
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    have : ∀ a ∈ alphas, (if decide (a ∈ x.1) = true then
        x :: bd.filter (fun x => a ∈ x.1) else bd.filter (fun x => a ∈ x.1)).length =
        (bd.filter (fun x => a ∈ x.1)).length + (if a ∈ x.1 then 1 else 0) := by
      intro a _
      by_cases hxa : a ∈ x.1 <;> simp [hxa]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ih', Finset.sum_boole]
    have : (alphas.filter (fun a => a ∈ x.1)).card = x.1.card := by
      congr 1
      ext a
      simp only [Finset.mem_filter]
      exact ⟨fun h' => h'.2, fun h' => ⟨hx h', h'⟩⟩
    simp only [Nat.cast_id] at *
    rw [this]
    ring

omit [DecidableEq A] in
lemma two_length_le (ag : List (A × ℕ × ℕ)) :
    2 * ag.length ≤ (ag.map (fun x => 2 + x.2.1 + x.2.2)).sum := by
  induction ag with
  | nil => simp
  | cons x ag ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

omit [DecidableEq A] in
lemma sum_map_split (bd : List (Finset A × ℕ)) :
    (bd.map (fun x => 2 + x.2 + 2 * x.1.card)).sum =
      (bd.map (fun x => 2 + x.1.card + x.2)).sum + (bd.map (fun x => x.1.card)).sum := by
  induction bd with
  | nil => simp
  | cons x bd ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

omit [DecidableEq A] in
lemma sum_card_le (bd : List (Finset A × ℕ)) :
    (bd.map (fun x => x.1.card)).sum ≤ (bd.map (fun x => 2 + x.1.card + x.2)).sum := by
  induction bd with
  | nil => simp
  | cons x bd ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

/-- The value kept along alpha is at most four times the static value plus
four per alpha. -/
theorem kept_le (alphas : Finset A) (ag : List (A × ℕ × ℕ)) (bd : List (Finset A × ℕ))
    (hag : ∀ x ∈ ag, x.1 ∈ alphas) (hbd : ∀ x ∈ bd, x.1 ⊆ alphas) :
    keptSize alphas ag bd ≤ 4 * staticSize ag bd + 4 * alphas.card := by
  unfold keptSize staticSize
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_count_fst alphas ag hag,
    sum_count_mem alphas bd hbd, sum_map_split, Finset.sum_const, smul_eq_mul, mul_one]
  have h1 := two_length_le ag
  have h2 := sum_card_le bd
  omega

end Size

end Pyramid

end BaseMonoidLattice
