/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.ThinCycles
public import BaseMonoidLattice.LemmaB
public import BaseMonoidLattice.Reverse

/-!
# Cycles cheap to extend forward

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^⌈(k-2)/2⌉`. A tuple is cheap to extend forward when it is thin at its first value or fat at
both ends (`cheapT`). Each value has at most two such tuples out of it per chain
(`card_out_cheap_chain_le`): one if it holds a single tuple of the chain; otherwise only the two
ends of its run can be fat at their second value, since a value strictly inside the run has it
as its only in-neighbour there (`out_run_inside_single`, Lemma B on out-runs). So each value has
at most `2 w` of them (`card_out_cheap_le`), and the cycles all of whose tuples are cheap to
extend forward have a value of size at most `3 N (2 w)^⌈(k-2)/2⌉` (`cheap_valueSize_le`): the
all-thin cycles' bound of `ThinCycles.lean` with `2 w` for `w`. Read on the reversed relations,
the same holds for the cycles all of whose tuples are cheap to extend backward, thin at their
second value or fat at both ends (`mem_reverse_cheapT`, `cheapBack_valueSize_le`). From any one
value, at most `w^L` paths of `L` tuples leave through a tuple set with at most `w` tuples out of
each value (`ThinCycles.pathsOut`, `card_pathsOut_le`), so at most `(2 w)^L` paths cheap to extend
forward (`card_cheap_pathsOut_le`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

section Runs

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- Lemma B on out-runs: a value strictly inside `p.1`'s out-run has `p.1` as its only
in-neighbour. -/
theorem out_run_inside_single {c : Finset (α × β)} (hc : IsChain' c) {p q r : α × β}
    (hp : p ∈ c) (hq : q ∈ c) (hr : r ∈ c) (hpq : p.1 = q.1) (hlo : p.2 < r.2)
    (hhi : r.2 < q.2) : r.1 = p.1 :=
  le_antisymm ((in_run_le hc hr hq hhi).trans hpq.symm.le) (in_run_le hc hp hr hlo)

end Runs

namespace ThinCycles

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The paths of `L` tuples of `T` out of `u`. -/
def pathsOut (T : Finset (V × V)) (L : ℕ) (u : V) : Finset (Fin (L + 1) → V) :=
  (paths T L).filter (fun p => p 0 = u)

/-- A path of `L + 1` tuples out of `u` is a path of `L` tuples out of `u` and one more tuple. -/
lemma card_pathsOut_succ_le (T : Finset (V × V)) {w : ℕ}
    (hdeg : ∀ x, (T.filter (fun e => e.1 = x)).card ≤ w) (L : ℕ) (u : V) :
    (pathsOut T (L + 1) u).card ≤ w * (pathsOut T L u).card := by
  have himg : (pathsOut T (L + 1) u).image dropLast ⊆ pathsOut T L u := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    have hq' := Finset.mem_filter.mp hq
    refine Finset.mem_filter.mpr ⟨?_, hq'.2⟩
    rw [mem_paths] at hq' ⊢
    intro i
    have h := hq'.1 i.castSucc
    have e : (i.castSucc.succ : Fin (L + 2)) = i.succ.castSucc := Fin.ext (by simp)
    rw [e] at h
    exact h
  calc (pathsOut T (L + 1) u).card
      ≤ w * ((pathsOut T (L + 1) u).image dropLast).card := by
        apply Finset.card_le_mul_card_image
        intro p _
        calc ((pathsOut T (L + 1) u).filter (fun q => dropLast q = p)).card
            ≤ (T.filter (fun e => e.1 = p (Fin.last L))).card := by
              apply Finset.card_le_card_of_injOn
                (fun q => (p (Fin.last L), q (Fin.last (L + 1))))
              · intro q hq
                have hq' := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
                apply Finset.mem_coe.mpr
                rw [Finset.mem_filter]
                refine ⟨?_, rfl⟩
                have h := (mem_paths.mp (Finset.mem_filter.mp hq'.1).1) (Fin.last L)
                rw [← hq'.2]
                rw [Fin.succ_last] at h
                exact h
              · intro q1 hq1 q2 hq2 h12
                have e1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hq1)).2
                have e2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hq2)).2
                have hl : q1 (Fin.last (L + 1)) = q2 (Fin.last (L + 1)) := (Prod.mk.inj h12).2
                funext i
                rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
                · have h1 := congrFun e1 j
                  have h2 := congrFun e2 j
                  unfold dropLast at h1 h2
                  rw [h1, h2]
                · exact hl
          _ ≤ w := hdeg _
    _ ≤ w * (pathsOut T L u).card := Nat.mul_le_mul_left _ (Finset.card_le_card himg)

/-- With at most `w` tuples of `T` out of each value, at most `w^L` paths of `L` tuples leave any
one value. -/
theorem card_pathsOut_le (T : Finset (V × V)) {w : ℕ}
    (hdeg : ∀ x, (T.filter (fun e => e.1 = x)).card ≤ w) (u : V) :
    ∀ L : ℕ, (pathsOut T L u).card ≤ w ^ L
  | 0 => by
    rw [pow_zero]
    apply Finset.card_le_one.mpr
    intro p hp q hq
    have hp0 := (Finset.mem_filter.mp hp).2
    have hq0 := (Finset.mem_filter.mp hq).2
    funext i
    rw [Fin.fin_one_eq_zero i, hp0, hq0]
  | L + 1 => by
    calc (pathsOut T (L + 1) u).card ≤ w * (pathsOut T L u).card :=
          card_pathsOut_succ_le T hdeg L u
      _ ≤ w * w ^ L := Nat.mul_le_mul_left _ (card_pathsOut_le T hdeg u L)
      _ = w ^ (L + 1) := by ring

end ThinCycles

namespace ChainGraph

variable {V : Type*} [LinearOrder V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

open Classical in
/-- The tuples cheap to extend forward: thin at their first value, or fat at both ends. -/
noncomputable def cheapT : Finset (V × V) := G.E.filter (fun e => ¬ G.FatOut e ∨ G.FatIn e)

lemma cheapT_subset : G.cheapT ⊆ G.E := by
  classical
  unfold cheapT
  exact Finset.filter_subset _ _

lemma mem_cheapT {e : V × V} : e ∈ G.cheapT ↔ e ∈ G.E ∧ (¬ G.FatOut e ∨ G.FatIn e) := by
  classical
  unfold cheapT
  rw [Finset.mem_filter]

/-- Each value has at most two tuples cheap to extend forward in each chain. -/
lemma card_out_cheap_chain_le (x : V) (c : Fin w) :
    ((G.cheapT.filter (fun e => e.1 = x)).filter (fun e => G.chainOf e = c)).card ≤ 2 := by
  classical
  set S := (G.cheapT.filter (fun e => e.1 = x)).filter (fun e => G.chainOf e = c) with hS
  have memS : ∀ e ∈ S, e ∈ G.E ∧ (¬ G.FatOut e ∨ G.FatIn e) ∧ e.1 = x ∧ G.chainOf e = c := by
    intro e he
    rw [hS, Finset.mem_filter, Finset.mem_filter, G.mem_cheapT] at he
    exact ⟨he.1.1.1, he.1.1.2, he.1.2, he.2⟩
  rcases S.eq_empty_or_nonempty with h0 | ⟨e0, he0⟩
  · rw [h0, Finset.card_empty]
    omega
  by_cases hthin : ∃ e1 ∈ S, ¬ G.FatOut e1
  · obtain ⟨e1, he1, hnf⟩ := hthin
    have hsub : S ⊆ {e1} := by
      intro e he
      rw [Finset.mem_singleton]
      obtain ⟨heE, _, hx, hc⟩ := memS e he
      obtain ⟨_, _, hx1, hc1⟩ := memS e1 he1
      by_contra hne
      apply hnf
      refine ⟨e, heE, hx.trans hx1.symm, ?_, hc.trans hc1.symm⟩
      intro h2
      exact hne (Prod.ext (hx.trans hx1.symm) h2)
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton]; omega)
  push Not at hthin
  set H := (G.E.filter (fun e => e.1 = x ∧ G.chainOf e = c)).image Prod.snd with hH
  have head_mem : ∀ e ∈ S, e.2 ∈ H := by
    intro e he
    obtain ⟨heE, _, hx, hc⟩ := memS e he
    exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨heE, hx, hc⟩, rfl⟩
  have hne : H.Nonempty := ⟨e0.2, head_mem e0 he0⟩
  have hend : ∀ e ∈ S, e.2 = H.min' hne ∨ e.2 = H.max' hne := by
    intro e he
    obtain ⟨heE, hcheap, hx, hc⟩ := memS e he
    have hfi : G.FatIn e := by
      rcases hcheap with h | h
      · exact absurd (hthin e he) h
      · exact h
    by_contra hmid
    push Not at hmid
    have hlo : H.min' hne < e.2 :=
      lt_of_le_of_ne (H.min'_le _ (head_mem e he)) (Ne.symm hmid.1)
    have hhi : e.2 < H.max' hne :=
      lt_of_le_of_ne (H.le_max' _ (head_mem e he)) hmid.2
    obtain ⟨p, hpE, hpe⟩ := Finset.mem_image.mp (H.min'_mem hne)
    obtain ⟨q, hqE, hqe⟩ := Finset.mem_image.mp (H.max'_mem hne)
    have hp := Finset.mem_filter.mp hpE
    have hq := Finset.mem_filter.mp hqE
    obtain ⟨e', he'E, he'2, he'1, he'c⟩ := hfi
    have hcls : ∀ f ∈ G.E, G.rel f = G.rel e → G.chainOf f = c → f ∈ G.cls (G.rel e) c :=
      fun f hf hr hcf => G.mem_cls.mpr ⟨hf, hr, hcf⟩
    have hpc := hcls p hp.1 (G.rel_out p hp.1 e heE (hp.2.1.trans hx.symm)) hp.2.2
    have hqc := hcls q hq.1 (G.rel_out q hq.1 e heE (hq.2.1.trans hx.symm)) hq.2.2
    have he'c' := hcls e' he'E (G.rel_in e' he'E e heE he'2) (he'c.trans hc)
    have hsame := out_run_inside_single (G.isChain (G.rel e) c) hpc hqc he'c'
      (hp.2.1.trans hq.2.1.symm) (by rw [hpe, he'2]; exact hlo) (by rw [hqe, he'2]; exact hhi)
    exact he'1 (hsame.trans (hp.2.1.trans hx.symm))
  have hsub : S ⊆ {(x, H.min' hne), (x, H.max' hne)} := by
    intro e he
    obtain ⟨_, _, hx, _⟩ := memS e he
    rw [Finset.mem_insert, Finset.mem_singleton]
    rcases hend e he with h | h
    · exact Or.inl (Prod.ext hx h)
    · exact Or.inr (Prod.ext hx h)
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- Each value has at most `2 w` tuples cheap to extend forward. -/
lemma card_out_cheap_le (x : V) : (G.cheapT.filter (fun e => e.1 = x)).card ≤ 2 * w := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := G.chainOf) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  calc ∑ c, ((G.cheapT.filter (fun e => e.1 = x)).filter (fun e => G.chainOf e = c)).card
      ≤ ∑ _c : Fin w, 2 := Finset.sum_le_sum (fun c _ => G.card_out_cheap_chain_le x c)
    _ = 2 * w := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- The cycles of `k ≥ 2` tuples cheap to extend forward, split at the middle and keyed by their
first value and split value: a value of size at most `3 N (2 w)^⌈(k-2)/2⌉`, `N` the tuples. -/
theorem cheap_valueSize_le [Fintype V] (hw : 0 < w) (k : ℕ) (hk : 2 ≤ k) :
    ThinCycles.valueSize G.cheapT (k / 2) (k - k / 2) ≤
      3 * (2 * w) ^ (k - k / 2 - 1) * G.E.card :=
  (ThinCycles.valueSize_half_le G.cheapT (by omega) G.card_out_cheap_le k hk).trans
    (Nat.mul_le_mul_left _ (Finset.card_le_card G.cheapT_subset))

/-- The reversed relations' tuples cheap to extend forward are the reversals of the tuples cheap
to extend backward: thin at their second value, or fat at both ends. -/
lemma mem_reverse_cheapT {e : V × V} :
    e ∈ G.reverse.cheapT ↔ e.swap ∈ G.E ∧ (¬ G.FatIn e.swap ∨ G.FatOut e.swap) := by
  rw [G.reverse.mem_cheapT, G.mem_reverse_E, G.reverse_fatOut, G.reverse_fatIn]

/-- The cycles of `k ≥ 2` tuples cheap to extend backward, read on the reversed relations: a
value of size at most `3 N (2 w)^⌈(k-2)/2⌉`. -/
theorem cheapBack_valueSize_le [Fintype V] (hw : 0 < w) (k : ℕ) (hk : 2 ≤ k) :
    ThinCycles.valueSize G.reverse.cheapT (k / 2) (k - k / 2) ≤
      3 * (2 * w) ^ (k - k / 2 - 1) * G.E.card := by
  have h := G.reverse.cheap_valueSize_le hw k hk
  rwa [G.reverse_E_card] at h

/-- At most `(2 w)^L` paths of `L` tuples cheap to extend forward leave any one value. -/
theorem card_cheap_pathsOut_le [Fintype V] (x : V) (L : ℕ) :
    (ThinCycles.pathsOut G.cheapT L x).card ≤ (2 * w) ^ L :=
  ThinCycles.card_pathsOut_le G.cheapT G.card_out_cheap_le x L

end ChainGraph

end BaseMonoidLattice
