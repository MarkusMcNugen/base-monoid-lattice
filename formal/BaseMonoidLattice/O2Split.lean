/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.O2Position

/-!
# O2: F1, F2 and the Q contents

`docs/MULTI_BASE_LATTICE.md`, O2. Lemma B splits the time part `F` of an R node `R(z, x5)`, its
tuples `(z, x4)` fat at `x4`, in two. In F1, `z` is the first or last value of `x4`'s in-run: at
most `2 w` such `z` per `x4` over `w` chains, and with at most `w` thin successors per `x4`, F1's
entries over all R nodes number at most `2 w^2 |X4|`, its contents and versions at most twice that,
with no sharing at all. In F2, `z` lies strictly inside `x4`'s in-run, so `x4` is `z`'s only value
in that chain: at most `w` such `x4` per `z`, each dying once, when it is processed.

Keyed per predecessor, a node `Q(x4, trace)` holds `x4`'s thin successors that lie in the start set
and are live. By position a trace changes only where a successor's run begins or ends, and the
liveness once, so `x4`'s distinct Q contents cost at most `2 w` plus `4 w` times its successors'
runs: over all `x4`, at most `2 w |X4|` plus `4 w` times the sum over starts `x5` of their runs
times their thin predecessors.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

variable {β γ δ P : Type*} [LinearOrder β] [LinearOrder γ] [LinearOrder δ] [LinearOrder P]

/-- `z` is the first or last value of `x4`'s in-run in the chain `C`. -/
def EndIn (C : Finset (β × γ)) (z : β) (x4 : γ) : Prop :=
  (z, x4) ∈ C ∧ ((∀ p ∈ C, p.2 = x4 → z ≤ p.1) ∨ (∀ p ∈ C, p.2 = x4 → p.1 ≤ z))

instance instDecidableEndIn (C : Finset (β × γ)) (z : β) (x4 : γ) :
    Decidable (EndIn C z x4) := by
  unfold EndIn
  infer_instance

/-- `z` lies strictly inside `x4`'s in-run in the chain `C`. -/
def InsideIn (C : Finset (β × γ)) (z : β) (x4 : γ) : Prop :=
  (z, x4) ∈ C ∧ (∃ p ∈ C, p.2 = x4 ∧ p.1 < z) ∧ ∃ q ∈ C, q.2 = x4 ∧ z < q.1

instance instDecidableInsideIn (C : Finset (β × γ)) (z : β) (x4 : γ) :
    Decidable (InsideIn C z x4) := by
  unfold InsideIn
  infer_instance

/-- `(x4, x5)` is thin at `x4` in the chain `D`: `x5` is `x4`'s only value in `D`. -/
def ThinOut (D : Finset (γ × δ)) (x4 : γ) (x5 : δ) : Prop :=
  (x4, x5) ∈ D ∧ ∀ q ∈ D, q.1 = x4 → q.2 = x5

instance instDecidableThinOut (D : Finset (γ × δ)) (x4 : γ) (x5 : δ) :
    Decidable (ThinOut D x4 x5) := by
  unfold ThinOut
  infer_instance

/-- F1: over `w` chains, at most `2 w` values `z` are the first or last value of `x4`'s
in-run. -/
theorem card_endIn_le {w : ℕ} (C : Fin w → Finset (β × γ)) (Z : Finset β) (x4 : γ) :
    (Z.filter (fun z => ∃ a, EndIn (C a) z x4)).card ≤ 2 * w := by
  classical
  calc (Z.filter (fun z => ∃ a, EndIn (C a) z x4)).card
      ≤ (Finset.univ.biUnion (fun a => Z.filter (fun z => EndIn (C a) z x4))).card := by
        apply Finset.card_le_card
        intro z hz
        obtain ⟨hzZ, a, ha⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hzZ, ha⟩⟩
    _ ≤ ∑ a, (Z.filter (fun z => EndIn (C a) z x4)).card := Finset.card_biUnion_le
    _ ≤ ∑ _a : Fin w, 2 := by
        apply Finset.sum_le_sum
        intro a _
        refine le_trans (Finset.card_le_card ?_) (card_in_run_ends_le (C a) x4 Z)
        intro z hz
        obtain ⟨hzZ, hz1, hz2⟩ := Finset.mem_filter.mp hz
        refine Finset.mem_filter.mpr ⟨hzZ, hz1, ?_⟩
        rcases hz2 with h | h
        · exact Or.inl (fun y' _ hy' => h (y', x4) hy' rfl)
        · exact Or.inr (fun y' _ hy' => h (y', x4) hy' rfl)
    _ = 2 * w := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]

/-- F2: `z` lies strictly inside the in-runs of at most `w` values over `w` chains, one per chain,
since such an `x4` is `z`'s only value in that chain (Lemma B). -/
theorem card_insideIn_le {w : ℕ} (C : Fin w → Finset (β × γ)) (hC : ∀ a, IsChain' (C a))
    (z : β) (X : Finset γ) : (X.filter (fun x4 => ∃ a, InsideIn (C a) z x4)).card ≤ w := by
  classical
  calc (X.filter (fun x4 => ∃ a, InsideIn (C a) z x4)).card
      ≤ (Finset.univ.biUnion (fun a => X.filter (fun x4 => InsideIn (C a) z x4))).card := by
        apply Finset.card_le_card
        intro x4 hx4
        obtain ⟨hxX, a, ha⟩ := Finset.mem_filter.mp hx4
        exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hxX, ha⟩⟩
    _ ≤ ∑ a, (X.filter (fun x4 => InsideIn (C a) z x4)).card := Finset.card_biUnion_le
    _ ≤ ∑ _a : Fin w, 1 := by
        apply Finset.sum_le_sum
        intro a _
        apply Finset.card_le_one.mpr
        intro x4 hx4 x4' hx4'
        obtain ⟨_, -, ⟨p, hp, hp2, hlo⟩, q, hq, hq2, hhi⟩ := Finset.mem_filter.mp hx4
        obtain ⟨_, hz', -⟩ := Finset.mem_filter.mp hx4'
        have h1 : (p.1, x4) ∈ C a := by
          rw [← hp2]
          exact hp
        have h2 : (q.1, x4) ∈ C a := by
          rw [← hq2]
          exact hq
        exact (inside_run_single (hC a) h1 h2 hlo hhi hz').symm
    _ = w := by simp

/-- `x4` has at most `w` thin successors over `w` chains, one per chain. -/
theorem card_thinOut_le {w : ℕ} (D : Fin w → Finset (γ × δ)) (x4 : γ) (Y : Finset δ) :
    (Y.filter (fun x5 => ∃ b, ThinOut (D b) x4 x5)).card ≤ w := by
  classical
  calc (Y.filter (fun x5 => ∃ b, ThinOut (D b) x4 x5)).card
      ≤ (Finset.univ.biUnion (fun b => Y.filter (fun x5 => ThinOut (D b) x4 x5))).card := by
        apply Finset.card_le_card
        intro x5 hx5
        obtain ⟨hyY, b, hb⟩ := Finset.mem_filter.mp hx5
        exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hyY, hb⟩⟩
    _ ≤ ∑ b, (Y.filter (fun x5 => ThinOut (D b) x4 x5)).card := Finset.card_biUnion_le
    _ ≤ ∑ _b : Fin w, 1 := by
        apply Finset.sum_le_sum
        intro b _
        apply Finset.card_le_one.mpr
        intro x5 hx5 x5' hx5'
        obtain ⟨_, -, h⟩ := Finset.mem_filter.mp hx5
        obtain ⟨_, h', -⟩ := Finset.mem_filter.mp hx5'
        exact (h (x4, x5') h' rfl).symm
    _ = w := by simp

/-- F1's entries over all R nodes `R(z, x5)`: the `x4` with `z` an end of `x4`'s in-run and `x4`
joined thin at `x4` to `x5`, at most `2 w^2 |X4|` in all. -/
theorem f1_entries_le {w : ℕ} (C : Fin w → Finset (β × γ)) (D : Fin w → Finset (γ × δ))
    (Z : Finset β) (X : Finset γ) (Y : Finset δ) :
    ∑ z ∈ Z, ∑ x5 ∈ Y, (X.filter (fun x4 => (∃ a, EndIn (C a) z x4) ∧
      ∃ b, ThinOut (D b) x4 x5)).card ≤ 2 * w * w * X.card := by
  classical
  have hrow : ∀ z x5, (X.filter (fun x4 => (∃ a, EndIn (C a) z x4) ∧
      ∃ b, ThinOut (D b) x4 x5)).card = ∑ x4 ∈ X,
        (if ∃ a, EndIn (C a) z x4 then 1 else 0) * (if ∃ b, ThinOut (D b) x4 x5 then 1 else 0) := by
    intro z x5
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro x4 _
    by_cases h1 : ∃ a, EndIn (C a) z x4 <;> by_cases h2 : ∃ b, ThinOut (D b) x4 x5 <;>
      simp [h1, h2]
  calc ∑ z ∈ Z, ∑ x5 ∈ Y, (X.filter (fun x4 => (∃ a, EndIn (C a) z x4) ∧
        ∃ b, ThinOut (D b) x4 x5)).card
      = ∑ z ∈ Z, ∑ x5 ∈ Y, ∑ x4 ∈ X,
          (if ∃ a, EndIn (C a) z x4 then 1 else 0) *
            (if ∃ b, ThinOut (D b) x4 x5 then 1 else 0) := by
        simp only [hrow]
    _ = ∑ x4 ∈ X, ∑ z ∈ Z, ∑ x5 ∈ Y,
          (if ∃ a, EndIn (C a) z x4 then 1 else 0) *
            (if ∃ b, ThinOut (D b) x4 x5 then 1 else 0) := by
        rw [Finset.sum_congr rfl (fun z _ => Finset.sum_comm), Finset.sum_comm]
    _ = ∑ x4 ∈ X, (Z.filter (fun z => ∃ a, EndIn (C a) z x4)).card *
          (Y.filter (fun x5 => ∃ b, ThinOut (D b) x4 x5)).card := by
        apply Finset.sum_congr rfl
        intro x4 _
        rw [Finset.card_filter, Finset.card_filter, Finset.sum_mul_sum]
    _ ≤ ∑ _x4 ∈ X, 2 * w * w :=
        Finset.sum_le_sum (fun x4 _ =>
          Nat.mul_le_mul (card_endIn_le C Z x4) (card_thinOut_le D x4 Y))
    _ = 2 * w * w * X.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]

/-- F1's contents and versions: each nonempty F1 part of an R node is stored once and loses one
entry per version, so the contents and versions together are at most twice the entries,
`4 w^2 |X4|`. -/
theorem f1_versions_le {w : ℕ} (C : Fin w → Finset (β × γ)) (D : Fin w → Finset (γ × δ))
    (Z : Finset β) (X : Finset γ) (Y : Finset δ) :
    ∑ z ∈ Z, ∑ x5 ∈ Y, (if (X.filter (fun x4 => (∃ a, EndIn (C a) z x4) ∧
      ∃ b, ThinOut (D b) x4 x5)).Nonempty then 1 + 2 * (X.filter (fun x4 =>
        (∃ a, EndIn (C a) z x4) ∧ ∃ b, ThinOut (D b) x4 x5)).card else 0) ≤
      3 * (2 * w * w * X.card) := by
  have h := f1_entries_le C D Z X Y
  have hle : ∀ z ∈ Z, ∀ x5 ∈ Y, (if (X.filter (fun x4 => (∃ a, EndIn (C a) z x4) ∧
      ∃ b, ThinOut (D b) x4 x5)).Nonempty then 1 + 2 * (X.filter (fun x4 =>
        (∃ a, EndIn (C a) z x4) ∧ ∃ b, ThinOut (D b) x4 x5)).card else 0) ≤
      3 * (X.filter (fun x4 => (∃ a, EndIn (C a) z x4) ∧ ∃ b, ThinOut (D b) x4 x5)).card := by
    intro z _ x5 _
    split_ifs with hne
    · have := Finset.card_pos.mpr hne
      omega
    · exact Nat.zero_le _
  calc _ ≤ ∑ z ∈ Z, ∑ x5 ∈ Y, 3 * (X.filter (fun x4 => (∃ a, EndIn (C a) z x4) ∧
          ∃ b, ThinOut (D b) x4 x5)).card :=
        Finset.sum_le_sum (fun z hz => Finset.sum_le_sum (fun x5 hx5 => hle z hz x5 hx5))
    _ = 3 * ∑ z ∈ Z, ∑ x5 ∈ Y, (X.filter (fun x4 => (∃ a, EndIn (C a) z x4) ∧
          ∃ b, ThinOut (D b) x4 x5)).card := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro z _
        rw [Finset.mul_sum]
    _ ≤ 3 * (2 * w * w * X.card) := Nat.mul_le_mul_left 3 h

/-- The runs of the thin successors `T4` over the chains `C5` of `R5`. -/
def succRuns {w : ℕ} (C5 : Fin w → Finset (δ × P)) (T4 : Finset δ) : Finset (Fin w × δ) :=
  (Finset.univ ×ˢ T4).filter (fun p => (restRun (C5 p.1) p.2).Nonempty)

/-- The chains in which `x5` is a rest start. -/
def runCount {w : ℕ} (C5 : Fin w → Finset (δ × P)) (x5 : δ) : ℕ :=
  (Finset.univ.filter (fun e : Fin w => (restRun (C5 e) x5).Nonempty)).card

/-- The trace of `T4` at a position: the successors whose run's span holds it. -/
def trace {w : ℕ} (C5 : Fin w → Finset (δ × P)) (T4 : Finset δ) (u : P) : Finset δ :=
  T4.filter (fun x5 => ∃ e, InSpan (C5 e) x5 u)

lemma card_succRuns {w : ℕ} (C5 : Fin w → Finset (δ × P)) (T4 : Finset δ) :
    (succRuns C5 T4).card = ∑ x5 ∈ T4, runCount C5 x5 := by
  unfold succRuns runCount
  rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x5 _
  rw [Finset.card_filter]

/-- A trace is the successors of the runs holding the position. -/
lemma trace_eq {w : ℕ} (C5 : Fin w → Finset (δ × P)) (T4 : Finset δ) (u : P) :
    trace C5 T4 u =
      (patternAt (succRuns C5 T4) (fun p u => InSpan (C5 p.1) p.2 u) u).image Prod.snd := by
  ext x5
  constructor
  · intro hx
    obtain ⟨hxT, e, he⟩ := Finset.mem_filter.mp hx
    have he' := he
    obtain ⟨v1, hv1, _⟩ := he'
    refine Finset.mem_image.mpr ⟨(e, x5), Finset.mem_filter.mpr ⟨?_, he⟩, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, hxT⟩, ⟨v1, hv1⟩⟩
  · intro hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hpA, hpS⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpP, _⟩ := Finset.mem_filter.mp hpA
    exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hpP).2, p.1, hpS⟩

/-- By position the traces of `T4` number at most twice its successors' runs plus one. -/
theorem card_traces_le {w : ℕ} (C5 : Fin w → Finset (δ × P)) (T4 : Finset δ) (U : Finset P) :
    (U.image (trace C5 T4)).card ≤ 2 * (succRuns C5 T4).card + 1 := by
  classical
  have himg : U.image (trace C5 T4) =
      (U.image (patternAt (succRuns C5 T4) (fun p u => InSpan (C5 p.1) p.2 u))).image
        (fun s => s.image Prod.snd) := by
    rw [Finset.image_image]
    exact Finset.image_congr (fun u _ => trace_eq C5 T4 u)
  rw [himg]
  exact le_trans Finset.card_image_le (card_patterns_all_le _ _ U
    (fun _ _ _ _ h1 h2 hlo hhi => inSpan_conv h1 h2 hlo hhi))

/-- The Q contents of one `x4` by position: its traces, each kept whole or cut by `x4`'s liveness
(`L0`, `L1`), cost at most `2 w + 4 w` times its successors' runs. -/
theorem q_cost_le {w : ℕ} (C5 : Fin w → Finset (δ × P)) (T4 : Finset δ) (hT4 : T4.card ≤ w)
    (U : Finset P) (L0 L1 : Finset δ) :
    ∑ c ∈ ((U.image (trace C5 T4)) ×ˢ ({L0, L1} : Finset (Finset δ))).image
        (fun p => p.1 ∩ p.2), c.card ≤ 2 * w + 4 * w * (succRuns C5 T4).card := by
  classical
  have hsub : ∀ c ∈ ((U.image (trace C5 T4)) ×ˢ ({L0, L1} : Finset (Finset δ))).image
      (fun p => p.1 ∩ p.2), c.card ≤ w := by
    intro c hc
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (Finset.mem_product.mp hp).1
    refine le_trans (Finset.card_le_card ?_) hT4
    intro x5 hx5
    have hx := (Finset.mem_inter.mp hx5).1
    rw [← hu] at hx
    exact (Finset.mem_filter.mp hx).1
  have h1 := Finset.sum_le_sum hsub
  rw [Finset.sum_const, smul_eq_mul] at h1
  have h2 := Finset.card_image_le
    (s := (U.image (trace C5 T4)) ×ˢ ({L0, L1} : Finset (Finset δ))) (f := fun p => p.1 ∩ p.2)
  have h3 : ((U.image (trace C5 T4)) ×ˢ ({L0, L1} : Finset (Finset δ))).card ≤
      (U.image (trace C5 T4)).card * 2 := by
    rw [Finset.card_product]
    exact Nat.mul_le_mul_left _ (le_trans (Finset.card_insert_le L0 {L1}) (by simp))
  have h4 := card_traces_le C5 T4 U
  calc _ ≤ _ := h1
    _ ≤ ((2 * (succRuns C5 T4).card + 1) * 2) * w := by
        apply Nat.mul_le_mul_right
        exact le_trans h2 (le_trans h3 (Nat.mul_le_mul_right 2 h4))
    _ = 2 * w + 4 * w * (succRuns C5 T4).card := by ring

/-- The distinct Q contents over all `x4` by position, each `x4` with its thin successors among
`Y` and its two liveness states: at most `2 w |X4|` plus `4 w` times the sum over starts `x5` of
their runs times their thin predecessors. -/
theorem q_total_le {w : ℕ} (C5 : Fin w → Finset (δ × P)) (D : Fin w → Finset (γ × δ))
    (X : Finset γ) (Y : Finset δ) (U : Finset P) (L0 L1 : γ → Finset δ) :
    ∑ x4 ∈ X, ∑ c ∈ ((U.image (trace C5 (Y.filter (fun x5 => ∃ b, ThinOut (D b) x4 x5)))) ×ˢ
        ({L0 x4, L1 x4} : Finset (Finset δ))).image (fun p => p.1 ∩ p.2), c.card ≤
      2 * w * X.card + 4 * w * ∑ x5 ∈ Y,
        runCount C5 x5 * (X.filter (fun x4 => ∃ b, ThinOut (D b) x4 x5)).card := by
  classical
  have hruns : ∑ x4 ∈ X, (succRuns C5 (Y.filter (fun x5 => ∃ b, ThinOut (D b) x4 x5))).card =
      ∑ x5 ∈ Y, runCount C5 x5 * (X.filter (fun x4 => ∃ b, ThinOut (D b) x4 x5)).card := by
    simp only [card_succRuns, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x5 _
    rw [Finset.card_filter, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x4 _
    split_ifs <;> simp
  calc _ ≤ ∑ x4 ∈ X, (2 * w + 4 * w *
          (succRuns C5 (Y.filter (fun x5 => ∃ b, ThinOut (D b) x4 x5))).card) :=
        Finset.sum_le_sum (fun x4 _ => q_cost_le C5 _ (card_thinOut_le D x4 Y) U _ _)
    _ = 2 * w * X.card + 4 * w *
          ∑ x4 ∈ X, (succRuns C5 (Y.filter (fun x5 => ∃ b, ThinOut (D b) x4 x5))).card := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum,
          Nat.mul_comm X.card]
    _ = _ := by rw [hruns]

end BaseMonoidLattice
