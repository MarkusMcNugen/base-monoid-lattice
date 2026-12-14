/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.KeyedHeads
public import BaseMonoidLattice.DegreeOrder

/-!
# O1: the meeting values split by popularity

`docs/MULTI_BASE_LATTICE.md`, O1. Split the meeting values summed over the high wedges by
popularity: a meeting value met by at most `W^2` high wedges adds at most `W^2` to the sum,
`2 W^2 N` over the at most `2 N` values with a tuple. So if every high wedge has at most `C W L`
popular meeting values (met by more than `W^2` high wedges), `L` its local degree, the sum is at
most `2 W^2 N + 2 C w W N`, at most `(2 + 2 C) W^2 N` for `w ≤ W`, since the local degrees sum to
`2 w N`. A wedge's products are at most `w` times its backward third steps, and a hub whose wedges
stay below `4 W` has out-degree below `4 w W`.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

/-- The popularity split: over wedges `Q` with meeting values `M q` in `Z`, those met by at most
`W^2` wedges add at most `W^2` each, and if every wedge has at most `C W L q` met by more, the
meeting values summed are at most `W^2 |Z| + C W ∑ L`. -/
theorem sum_meet_popularity_le {κ ν : Type*} [DecidableEq ν] (Q : Finset κ) (Z : Finset ν)
    (M : κ → Finset ν) (hM : ∀ q ∈ Q, M q ⊆ Z) (L : κ → ℕ) (W C : ℕ)
    (hpop : ∀ q ∈ Q, ((M q).filter
      (fun z => W ^ 2 < (Q.filter (fun q' => z ∈ M q')).card)).card ≤ C * W * L q) :
    ∑ q ∈ Q, (M q).card ≤ W ^ 2 * Z.card + C * W * ∑ q ∈ Q, L q := by
  classical
  have hsplit : ∀ q ∈ Q, (M q).card =
      ((M q).filter (fun z => W ^ 2 < (Q.filter (fun q' => z ∈ M q')).card)).card +
      ((M q).filter (fun z => ¬ W ^ 2 < (Q.filter (fun q' => z ∈ M q')).card)).card :=
    fun q _ => (Finset.card_filter_add_card_filter_not _).symm
  have hunpop : ∑ q ∈ Q, ((M q).filter
      (fun z => ¬ W ^ 2 < (Q.filter (fun q' => z ∈ M q')).card)).card ≤ W ^ 2 * Z.card := by
    calc ∑ q ∈ Q, ((M q).filter
          (fun z => ¬ W ^ 2 < (Q.filter (fun q' => z ∈ M q')).card)).card
        = ∑ q ∈ Q, ∑ z ∈ Z, (if z ∈ M q ∧ ¬ W ^ 2 < (Q.filter (fun q' => z ∈ M q')).card
            then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro q hq
          have hset : (M q).filter
              (fun z => ¬ W ^ 2 < (Q.filter (fun q' => z ∈ M q')).card) =
              Z.filter (fun z => z ∈ M q ∧ ¬ W ^ 2 < (Q.filter (fun q' => z ∈ M q')).card) := by
            ext z
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨h1, h2⟩
              exact ⟨hM q hq h1, h1, h2⟩
            · rintro ⟨_, h1, h2⟩
              exact ⟨h1, h2⟩
          rw [hset, Finset.card_filter]
      _ = ∑ z ∈ Z, ∑ q ∈ Q, (if z ∈ M q ∧ ¬ W ^ 2 < (Q.filter (fun q' => z ∈ M q')).card
            then 1 else 0) := Finset.sum_comm
      _ ≤ ∑ _z ∈ Z, W ^ 2 := by
          apply Finset.sum_le_sum
          intro z _
          by_cases hz : W ^ 2 < (Q.filter (fun q' => z ∈ M q')).card
          · simp [hz]
          · simp only [hz, not_false_eq_true, and_true]
            rw [← Finset.card_filter]
            omega
      _ = W ^ 2 * Z.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hp : ∑ q ∈ Q, ((M q).filter
      (fun z => W ^ 2 < (Q.filter (fun q' => z ∈ M q')).card)).card ≤ C * W * ∑ q ∈ Q, L q := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hpop
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  omega

namespace ChainGraph

variable {V : Type*} [LinearOrder V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

/-- A value whose wedges through one in-chain all have local degree below `T` has out-degree at
most `w (T - 1)`: each out-run lies in such a wedge. With `T = 4 W`, a hub whose wedges stay low
has out-degree below `4 w W` (O4). -/
theorem outdeg_le_of_low (x : V) (T : ℕ) (a : Fin w) (hlow : ∀ b, G.localDeg x a b < T) :
    G.outdeg x ≤ w * (T - 1) := by
  rw [← G.sum_card_outRun x]
  calc ∑ b, (G.outRun x b).card ≤ ∑ _b : Fin w, (T - 1) := Finset.sum_le_sum (fun b _ => by
        have := hlow b
        unfold localDeg at this
        omega)
    _ = w * (T - 1) := by simp

/-- A wedge's products are at most `w` times its backward meeting states, each paired with one of
at most `w` forward chains, so at most `w` times its backward third steps (O1). -/
theorem card_products_le (D : Finset (V × Fin w × Fin w)) (q : V × Fin w × Fin w) :
    (G.products D q).card ≤ w * ∑ s ∈ G.wb3 D q, G.bpreds D (G.wb2 D q) s := by
  classical
  have h1 : (G.products D q).card ≤ (G.wb3 D q ×ˢ (Finset.univ : Finset (Fin w))).card := by
    apply Finset.card_le_card_of_injOn (fun p => ((p.1, p.2.2), p.2.1))
    · intro p hp
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
      obtain ⟨hr1, hr2, _⟩ := Finset.mem_filter.mp hr
      have hb := (Finset.mem_product.mp hr1).2
      refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩)
      change (r.1.1, r.2.2) ∈ G.wb3 D q
      rw [hr2]
      exact hb
    · intro p _ p' _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1.1 (Prod.ext h.2 h.1.2)
  have h2 : (G.wb3 D q).card ≤ ∑ s ∈ G.wb3 D q, G.bpreds D (G.wb2 D q) s := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum (fun s hs => G.bpreds_pos hs)
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.mul_comm] at h1
  exact le_trans h1 (Nat.mul_le_mul_left w h2)

/-- A meeting value has a tuple into it. -/
lemma deg_pos_of_mem_meetVals {D : Finset (V × Fin w × Fin w)} {q : V × Fin w × Fin w} {z : V}
    (hz : z ∈ G.meetVals D q) : 0 < G.deg z := by
  classical
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
  unfold products at hp
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
  have hf := (Finset.mem_product.mp (Finset.mem_filter.mp hr).1).1
  unfold wf3 at hf
  obtain ⟨s, _, hE, _, _⟩ := (mem_fstep (G := G)).mp hf
  have hin : 0 < G.indeg r.1.1 := by
    unfold indeg
    exact Finset.card_pos.mpr ⟨(s.1, r.1.1), Finset.mem_filter.mpr ⟨hE, rfl⟩⟩
  change 0 < G.deg r.1.1
  unfold deg
  omega

/-- O1's popularity split: over the high wedges, each with the high wedges before it done, if
every high wedge has at most `C W L` meeting values met by more than `W^2` high wedges, the meeting
values summed are at most `2 W^2 N + 2 C W (w N)`, so at most `(2 + 2 C) W^2 N` for `w ≤ W`. -/
theorem sum_meetVals_popularity_le [Fintype V] (τ : ℕ) (wpos : V × Fin w × Fin w → ℕ)
    (W C : ℕ) (hwW : w ≤ W)
    (hpop : ∀ q ∈ Finset.univ.filter
      (fun q : V × Fin w × Fin w => τ ≤ G.localDeg q.1 q.2.1 q.2.2),
      ((G.meetVals ((Finset.univ.filter (fun W' : V × Fin w × Fin w =>
        τ ≤ G.localDeg W'.1 W'.2.1 W'.2.2)).filter (fun W' => wpos W' < wpos q)) q).filter
        (fun z => W ^ 2 < ((Finset.univ.filter
          (fun q : V × Fin w × Fin w => τ ≤ G.localDeg q.1 q.2.1 q.2.2)).filter
          (fun q' => z ∈ G.meetVals ((Finset.univ.filter (fun W' : V × Fin w × Fin w =>
            τ ≤ G.localDeg W'.1 W'.2.1 W'.2.2)).filter (fun W' => wpos W' < wpos q')) q')).card)
        ).card ≤ C * W * G.localDeg q.1 q.2.1 q.2.2) :
    ∑ q ∈ Finset.univ.filter (fun q : V × Fin w × Fin w => τ ≤ G.localDeg q.1 q.2.1 q.2.2),
      (G.meetVals ((Finset.univ.filter (fun W' : V × Fin w × Fin w =>
        τ ≤ G.localDeg W'.1 W'.2.1 W'.2.2)).filter (fun W' => wpos W' < wpos q)) q).card ≤
      (2 + 2 * C) * (W ^ 2 * G.E.card) := by
  classical
  have h := sum_meet_popularity_le
    (Finset.univ.filter (fun q : V × Fin w × Fin w => τ ≤ G.localDeg q.1 q.2.1 q.2.2))
    (Finset.univ.filter (fun v : V => 0 < G.deg v))
    (fun q => G.meetVals ((Finset.univ.filter (fun W' : V × Fin w × Fin w =>
      τ ≤ G.localDeg W'.1 W'.2.1 W'.2.2)).filter (fun W' => wpos W' < wpos q)) q)
    (fun q _ z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.deg_pos_of_mem_meetVals hz⟩)
    (fun q => G.localDeg q.1 q.2.1 q.2.2) W C hpop
  have hZ : (Finset.univ.filter (fun v : V => 0 < G.deg v)).card ≤ 2 * G.E.card := by
    have := G.card_high_le 0
    simpa using this
  have hL : ∑ q ∈ Finset.univ.filter
      (fun q : V × Fin w × Fin w => τ ≤ G.localDeg q.1 q.2.1 q.2.2),
      G.localDeg q.1 q.2.1 q.2.2 ≤ 2 * (w * G.E.card) :=
    le_trans (Finset.sum_le_sum_of_subset (Finset.subset_univ _)) (G.sum_localDeg).le
  have h1 := Nat.mul_le_mul_left (W ^ 2) hZ
  have h2 := Nat.mul_le_mul_left (C * W) hL
  have h3 : C * W * (2 * (w * G.E.card)) ≤ 2 * C * (W ^ 2 * G.E.card) := by
    have := Nat.mul_le_mul_left (2 * C * W) (Nat.mul_le_mul_right G.E.card hwW)
    calc C * W * (2 * (w * G.E.card)) = 2 * C * W * (w * G.E.card) := by ring
      _ ≤ 2 * C * W * (W * G.E.card) := this
      _ = 2 * C * (W ^ 2 * G.E.card) := by ring
  calc _ ≤ _ := h
    _ ≤ W ^ 2 * (2 * G.E.card) + 2 * C * (W ^ 2 * G.E.card) := by omega
    _ = (2 + 2 * C) * (W ^ 2 * G.E.card) := by ring

end ChainGraph

end BaseMonoidLattice
