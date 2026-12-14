/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.KeyedPhase

/-!
# O1: the keyed wedge phase's heads

`docs/MULTI_BASE_LATTICE.md`, O1: in the wedge phase keyed at backward two-step states ('two-phase
keyed backward', `KeyedPhase.lean`), a wedge pays its two heads and one reference per backward
two-step state, `O(w^2 N)` over all wedges by Theorem K. A wedge's forward head costs at most
twice the tuples its forward walk pays for in its first two steps, the quantity Theorem K sums
over the high wedges. Its backward head costs at most twice the tuples its backward walk pays for,
and its backward two-step states, one reference each, are at most those tuples; the relations read
backward (`ChainGraph.reverse`) turn the backward walks into forward ones, where Theorem K applies.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

variable {V : Type*} [LinearOrder V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

/-- A wedge's forward head in the keyed phase: its first level twice and each second-level state
with its predecessors. -/
def headF (D : Finset (V × Fin w × Fin w)) (q : V × Fin w × Fin w) : ℕ :=
  2 * (G.wf1 q).card + ∑ t ∈ G.wf2 D q, (1 + G.fpreds D (G.wf1 q) t)

/-- The tuples a wedge's forward walk pays for in its first two steps, as Theorem K counts them. -/
def walkF (D : Finset (V × Fin w × Fin w)) (q : V × Fin w × Fin w) : ℕ :=
  ∑ u ∈ G.outRun q.1 q.2.2,
    (1 + ∑ c, (if (u, q.2.2, c) ∈ D then 0 else (G.outRun u c).card))

/-- A wedge's forward head costs at most twice its walk's first two steps. -/
theorem headF_le (D : Finset (V × Fin w × Fin w)) (q : V × Fin w × Fin w) :
    G.headF D q ≤ 2 * G.walkF D q := by
  classical
  have hinj : Function.Injective (fun y : V => (y, q.2.2)) := fun y y' h => congrArg Prod.fst h
  have h1 : (G.wf1 q).card = (G.outRun q.1 q.2.2).card :=
    Finset.card_image_of_injective _ hinj
  have h2 : ∑ t ∈ G.wf2 D q, (1 + G.fpreds D (G.wf1 q) t) ≤
      2 * ∑ t ∈ G.wf2 D q, G.fpreds D (G.wf1 q) t := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t ht
    have := G.fpreds_pos ht
    omega
  have h3 : ∑ t ∈ G.wf2 D q, G.fpreds D (G.wf1 q) t ≤ ∑ u ∈ G.outRun q.1 q.2.2,
      ∑ c, (if (u, q.2.2, c) ∈ D then 0 else (G.outRun u c).card) := by
    have hswap : ∑ t ∈ G.wf2 D q, G.fpreds D (G.wf1 q) t =
        ∑ s ∈ G.wf1 q, ((G.wf2 D q).filter (fun t => (s.1, t.1) ∈ G.E ∧
          G.chainOf (s.1, t.1) = t.2 ∧ (s.1, s.2, t.2) ∉ D)).card := by
      unfold fpreds
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      exact Finset.sum_comm
    rw [hswap]
    unfold wf1
    rw [Finset.sum_image (fun y _ y' _ h => hinj h)]
    apply Finset.sum_le_sum
    intro u _
    calc ((G.wf2 D q).filter (fun t => (u, t.1) ∈ G.E ∧ G.chainOf (u, t.1) = t.2 ∧
          (u, q.2.2, t.2) ∉ D)).card
        ≤ (Finset.univ.biUnion (fun c => if (u, q.2.2, c) ∈ D then ∅ else
            (G.outRun u c).image (fun y => (y, c)))).card := by
          apply Finset.card_le_card
          intro t ht
          obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.mp ht
          refine Finset.mem_biUnion.mpr ⟨t.2, Finset.mem_univ _, ?_⟩
          simp only [h3, ↓reduceIte]
          exact Finset.mem_image.mpr ⟨t.1, (G.mem_outRun).mpr ⟨h1, h2⟩, rfl⟩
      _ ≤ ∑ c, (if (u, q.2.2, c) ∈ D then ∅ else
            (G.outRun u c).image (fun y => (y, c))).card := Finset.card_biUnion_le
      _ ≤ ∑ c, (if (u, q.2.2, c) ∈ D then 0 else (G.outRun u c).card) := by
          apply Finset.sum_le_sum
          intro c _
          split_ifs
          · simp
          · exact Finset.card_image_le
  have h4 : ∑ u ∈ G.outRun q.1 q.2.2,
      (1 + ∑ c, (if (u, q.2.2, c) ∈ D then 0 else (G.outRun u c).card)) =
      (G.outRun q.1 q.2.2).card + ∑ u ∈ G.outRun q.1 q.2.2,
        ∑ c, (if (u, q.2.2, c) ∈ D then 0 else (G.outRun u c).card) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_one]
  unfold headF walkF
  rw [h4]
  omega

/-- A sum over every wedge and its first-step values is a sum over the tuples and in-chains, the
form in which Theorem K counts. -/
lemma sum_wedges_outRun [Fintype V] (g : V × Fin w × Fin w → V → ℕ) :
    ∑ q : V × Fin w × Fin w, ∑ u ∈ G.outRun q.1 q.2.2, g q u =
      ∑ e ∈ G.E, ∑ a, g (e.1, a, G.chainOf e) e.2 := by
  classical
  have h1 : ∀ q : V × Fin w × Fin w, ∑ u ∈ G.outRun q.1 q.2.2, g q u =
      ∑ e ∈ G.E, if e.1 = q.1 ∧ G.chainOf e = q.2.2 then g q e.2 else 0 := by
    intro q
    unfold outRun
    rw [Finset.sum_image, Finset.sum_filter]
    intro e he e' he' h
    have he1 := (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2.1
    have he1' := (Finset.mem_filter.mp (Finset.mem_coe.mp he')).2.1
    exact Prod.ext (he1.trans he1'.symm) h
  simp only [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Fintype.sum_prod_type, Finset.sum_eq_single e.1]
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    simp only [true_and]
    rw [Finset.sum_ite_eq]
    simp
  · intro x _ hx
    apply Finset.sum_eq_zero
    intro p _
    have hne : ¬ (e.1 = x ∧ G.chainOf e = p.2) := fun h => hx h.1.symm
    simp only [hne, ↓reduceIte]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- O1's forward heads: over the high wedges, each with the high wedges before it done, the
forward heads of the keyed phase cost at most `2 (w N + 4 w^2 N)` (Theorem K). -/
theorem sum_headF_le [Fintype V] (τ : ℕ) (hτ : 2 ≤ τ) (wpos : V × Fin w × Fin w → ℕ)
    (hwinj : Function.Injective wpos)
    (hwL : ∀ W1 W2 : V × Fin w × Fin w, τ ≤ G.localDeg W1.1 W1.2.1 W1.2.2 →
      τ ≤ G.localDeg W2.1 W2.2.1 W2.2.2 → wpos W1 < wpos W2 →
      G.localDeg W2.1 W2.2.1 W2.2.2 ≤ G.localDeg W1.1 W1.2.1 W1.2.2)
    (hloop : ∀ e ∈ G.E, e.1 ≠ e.2) :
    ∑ q ∈ Finset.univ.filter (fun q : V × Fin w × Fin w => τ ≤ G.localDeg q.1 q.2.1 q.2.2),
      G.headF ((Finset.univ.filter (fun W : V × Fin w × Fin w =>
        τ ≤ G.localDeg W.1 W.2.1 W.2.2)).filter (fun W => wpos W < wpos q)) q ≤
      2 * (w * G.E.card + 4 * w ^ 2 * G.E.card) := by
  classical
  have hK := G.theoremK τ hτ wpos hwinj hwL hloop
  have h1 : ∑ q ∈ Finset.univ.filter
      (fun q : V × Fin w × Fin w => τ ≤ G.localDeg q.1 q.2.1 q.2.2),
      G.headF ((Finset.univ.filter (fun W : V × Fin w × Fin w =>
        τ ≤ G.localDeg W.1 W.2.1 W.2.2)).filter (fun W => wpos W < wpos q)) q ≤
      2 * ∑ q : V × Fin w × Fin w, (if τ ≤ G.localDeg q.1 q.2.1 q.2.2 then
        G.walkF ((Finset.univ.filter (fun W : V × Fin w × Fin w =>
          τ ≤ G.localDeg W.1 W.2.1 W.2.2)).filter (fun W => wpos W < wpos q)) q else 0) := by
    rw [← Finset.sum_filter, Finset.mul_sum]
    exact Finset.sum_le_sum (fun q _ => G.headF_le _ q)
  have h2 := G.sum_wedges_outRun (fun q u => if τ ≤ G.localDeg q.1 q.2.1 q.2.2 then
    1 + ∑ c, (if (u, q.2.2, c) ∈ (Finset.univ.filter (fun W : V × Fin w × Fin w =>
        τ ≤ G.localDeg W.1 W.2.1 W.2.2)).filter (fun W => wpos W < wpos q)
      then 0 else (G.outRun u c).card) else 0)
  have h3 : ∑ q : V × Fin w × Fin w, (if τ ≤ G.localDeg q.1 q.2.1 q.2.2 then
      G.walkF ((Finset.univ.filter (fun W : V × Fin w × Fin w =>
        τ ≤ G.localDeg W.1 W.2.1 W.2.2)).filter (fun W => wpos W < wpos q)) q else 0) =
      ∑ q : V × Fin w × Fin w, ∑ u ∈ G.outRun q.1 q.2.2,
        (if τ ≤ G.localDeg q.1 q.2.1 q.2.2 then
          1 + ∑ c, (if (u, q.2.2, c) ∈ (Finset.univ.filter (fun W : V × Fin w × Fin w =>
            τ ≤ G.localDeg W.1 W.2.1 W.2.2)).filter (fun W => wpos W < wpos q)
          then 0 else (G.outRun u c).card) else 0) := by
    apply Finset.sum_congr rfl
    intro q _
    by_cases hq : τ ≤ G.localDeg q.1 q.2.1 q.2.2
    · simp only [hq, ↓reduceIte, walkF]
    · simp only [hq, ↓reduceIte, Finset.sum_const_zero]
  rw [h3, h2] at h1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
  omega

/-- `x`'s out-run in a chain of the relations read backward is its in-run there. -/
lemma reverse_outRun (x : V) (c : Fin w) : G.reverse.outRun x c = G.inRun x c := by
  ext y
  exact ((G.reverse.mem_outRun (x := x) (y := y) (b := c)).trans
    (and_congr_left' G.mem_reverse_E)).trans (G.mem_inRun (x := x) (y := y) (a := c)).symm

/-- `x`'s in-run in a chain of the relations read backward is its out-run there. -/
lemma reverse_inRun (x : V) (c : Fin w) : G.reverse.inRun x c = G.outRun x c := by
  ext y
  exact ((G.reverse.mem_inRun (x := x) (y := y) (a := c)).trans
    (and_congr_left' G.mem_reverse_E)).trans (G.mem_outRun (x := x) (y := y) (b := c)).symm

/-- Read backward, the wedge `(x, a, b)` has the local degree of `(x, b, a)`. -/
lemma reverse_localDeg (x : V) (a b : Fin w) :
    G.reverse.localDeg x a b = G.localDeg x b a := by
  unfold localDeg
  rw [G.reverse_inRun, G.reverse_outRun, Nat.add_comm]

/-- Theorem K read backward: the tuples the wedge phase's backward walks pay for in their first
two steps number at most `w N + 4 w^2 N`. A high wedge `(x, a, b)` walks back from `x` along `a`
to each `u` of `x`'s in-run there, and from `u` back along each chain `c` whose wedge `(u, c, a)`
is not done, paying `u`'s in-run in `c`; the sum is indexed by the first tuple `(u, x)`. -/
theorem theoremK_back [Finite V] (τ : ℕ) (hτ : 2 ≤ τ) (wpos : V × Fin w × Fin w → ℕ)
    (hwinj : Function.Injective wpos)
    (hwL : ∀ W1 W2 : V × Fin w × Fin w, τ ≤ G.localDeg W1.1 W1.2.1 W1.2.2 →
      τ ≤ G.localDeg W2.1 W2.2.1 W2.2.2 → wpos W1 < wpos W2 →
      G.localDeg W2.1 W2.2.1 W2.2.2 ≤ G.localDeg W1.1 W1.2.1 W1.2.2)
    (hloop : ∀ e ∈ G.E, e.1 ≠ e.2) :
    ∑ e ∈ G.E, ∑ b, (if τ ≤ G.localDeg e.2 (G.chainOf e) b then
      1 + ∑ c, (if τ ≤ G.localDeg e.1 c (G.chainOf e) ∧
          wpos (e.1, c, G.chainOf e) < wpos (e.2, G.chainOf e, b)
        then 0 else (G.inRun e.1 c).card)
      else 0) ≤ w * G.E.card + 4 * w ^ 2 * G.E.card := by
  classical
  have hinj : Function.Injective (fun W : V × Fin w × Fin w => wpos (W.1, W.2.2, W.2.1)) := by
    intro W W' h
    have h' := hwinj h
    simp only [Prod.mk.injEq] at h'
    exact Prod.ext h'.1 (Prod.ext h'.2.2 h'.2.1)
  have hwL' : ∀ W1 W2 : V × Fin w × Fin w, τ ≤ G.reverse.localDeg W1.1 W1.2.1 W1.2.2 →
      τ ≤ G.reverse.localDeg W2.1 W2.2.1 W2.2.2 →
      wpos (W1.1, W1.2.2, W1.2.1) < wpos (W2.1, W2.2.2, W2.2.1) →
      G.reverse.localDeg W2.1 W2.2.1 W2.2.2 ≤ G.reverse.localDeg W1.1 W1.2.1 W1.2.2 := by
    intro W1 W2 h1 h2 h3
    simp only [G.reverse_localDeg] at h1 h2 ⊢
    exact hwL (W1.1, W1.2.2, W1.2.1) (W2.1, W2.2.2, W2.2.1) h1 h2 h3
  have hloop' : ∀ e ∈ G.reverse.E, e.1 ≠ e.2 :=
    fun e he h => hloop e.swap (G.mem_reverse_E.mp he) h.symm
  have hK := G.reverse.theoremK τ hτ (fun W => wpos (W.1, W.2.2, W.2.1)) hinj hwL' hloop'
  rw [G.reverse_E_card, G.reverse_E,
    Finset.sum_image (fun e _ e' _ h => Prod.swap_injective h)] at hK
  refine le_trans (le_of_eq ?_) hK
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro b _
  have hc : G.reverse.chainOf e.swap = G.chainOf e := by
    change G.chainOf e.swap.swap = G.chainOf e
    rw [Prod.swap_swap]
  simp only [Prod.fst_swap, Prod.snd_swap, hc, G.reverse_localDeg, G.reverse_outRun]

/-- A wedge's backward head in the keyed phase: its first level twice and each second-level state
with its predecessors. -/
def headB (D : Finset (V × Fin w × Fin w)) (q : V × Fin w × Fin w) : ℕ :=
  2 * (G.wb1 q).card + ∑ t ∈ G.wb2 D q, (1 + G.bpreds D (G.wb1 q) t)

/-- The tuples a wedge's backward walk pays for in its first two steps. -/
def walkB (D : Finset (V × Fin w × Fin w)) (q : V × Fin w × Fin w) : ℕ :=
  ∑ u ∈ G.inRun q.1 q.2.1,
    (1 + ∑ c, (if (u, c, q.2.1) ∈ D then 0 else (G.inRun u c).card))

/-- A wedge's backward second-level predecessors number at most the tuples its backward walk's
second step pays for. -/
lemma sum_bpreds_le (D : Finset (V × Fin w × Fin w)) (q : V × Fin w × Fin w) :
    ∑ t ∈ G.wb2 D q, G.bpreds D (G.wb1 q) t ≤ ∑ u ∈ G.inRun q.1 q.2.1,
      ∑ c, (if (u, c, q.2.1) ∈ D then 0 else (G.inRun u c).card) := by
  classical
  have hinj : Function.Injective (fun y : V => (y, q.2.1)) := fun y y' h => congrArg Prod.fst h
  have hswap : ∑ t ∈ G.wb2 D q, G.bpreds D (G.wb1 q) t =
      ∑ s ∈ G.wb1 q, ((G.wb2 D q).filter (fun t => (t.1, s.1) ∈ G.E ∧
        G.chainOf (t.1, s.1) = t.2 ∧ (s.1, t.2, s.2) ∉ D)).card := by
    unfold bpreds
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  rw [hswap]
  unfold wb1
  rw [Finset.sum_image (fun y _ y' _ h => hinj h)]
  apply Finset.sum_le_sum
  intro u _
  calc ((G.wb2 D q).filter (fun t => (t.1, u) ∈ G.E ∧ G.chainOf (t.1, u) = t.2 ∧
        (u, t.2, q.2.1) ∉ D)).card
      ≤ (Finset.univ.biUnion (fun c => if (u, c, q.2.1) ∈ D then ∅ else
          (G.inRun u c).image (fun y => (y, c)))).card := by
        apply Finset.card_le_card
        intro t ht
        obtain ⟨-, h1, h2, h3⟩ := Finset.mem_filter.mp ht
        refine Finset.mem_biUnion.mpr ⟨t.2, Finset.mem_univ _, ?_⟩
        simp only [h3, ↓reduceIte]
        exact Finset.mem_image.mpr ⟨t.1, (G.mem_inRun).mpr ⟨h1, h2⟩, rfl⟩
    _ ≤ ∑ c, (if (u, c, q.2.1) ∈ D then ∅ else
          (G.inRun u c).image (fun y => (y, c))).card := Finset.card_biUnion_le
    _ ≤ ∑ c, (if (u, c, q.2.1) ∈ D then 0 else (G.inRun u c).card) := by
        apply Finset.sum_le_sum
        intro c _
        split_ifs
        · simp
        · exact Finset.card_image_le

/-- A wedge's backward head costs at most twice its backward walk's first two steps. -/
theorem headB_le (D : Finset (V × Fin w × Fin w)) (q : V × Fin w × Fin w) :
    G.headB D q ≤ 2 * G.walkB D q := by
  classical
  have hinj : Function.Injective (fun y : V => (y, q.2.1)) := fun y y' h => congrArg Prod.fst h
  have h1 : (G.wb1 q).card = (G.inRun q.1 q.2.1).card :=
    Finset.card_image_of_injective _ hinj
  have h2 : ∑ t ∈ G.wb2 D q, (1 + G.bpreds D (G.wb1 q) t) ≤
      2 * ∑ t ∈ G.wb2 D q, G.bpreds D (G.wb1 q) t := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t ht
    have := G.bpreds_pos ht
    omega
  have h3 := G.sum_bpreds_le D q
  have h4 : ∑ u ∈ G.inRun q.1 q.2.1,
      (1 + ∑ c, (if (u, c, q.2.1) ∈ D then 0 else (G.inRun u c).card)) =
      (G.inRun q.1 q.2.1).card + ∑ u ∈ G.inRun q.1 q.2.1,
        ∑ c, (if (u, c, q.2.1) ∈ D then 0 else (G.inRun u c).card) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_one]
  unfold headB walkB
  rw [h4]
  omega

/-- A wedge's backward two-step states, one reference each, number at most its backward walk's
first two steps. -/
theorem card_wb2_le (D : Finset (V × Fin w × Fin w)) (q : V × Fin w × Fin w) :
    (G.wb2 D q).card ≤ G.walkB D q := by
  have h1 : (G.wb2 D q).card ≤ ∑ t ∈ G.wb2 D q, G.bpreds D (G.wb1 q) t := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum (fun t ht => G.bpreds_pos ht)
  have h2 := G.sum_bpreds_le D q
  have h3 : ∑ u ∈ G.inRun q.1 q.2.1,
      ∑ c, (if (u, c, q.2.1) ∈ D then 0 else (G.inRun u c).card) ≤ G.walkB D q := by
    unfold walkB
    exact Finset.sum_le_sum (fun u _ => Nat.le_add_left _ _)
  omega

/-- A sum over every wedge and its backward first-step values is a sum over the tuples and
out-chains, the form in which Theorem K read backward counts. -/
lemma sum_wedges_inRun [Fintype V] (g : V × Fin w × Fin w → V → ℕ) :
    ∑ q : V × Fin w × Fin w, ∑ u ∈ G.inRun q.1 q.2.1, g q u =
      ∑ e ∈ G.E, ∑ b, g (e.2, G.chainOf e, b) e.1 := by
  classical
  have h1 : ∀ q : V × Fin w × Fin w, ∑ u ∈ G.inRun q.1 q.2.1, g q u =
      ∑ e ∈ G.E, if e.2 = q.1 ∧ G.chainOf e = q.2.1 then g q e.1 else 0 := by
    intro q
    unfold inRun
    rw [Finset.sum_image, Finset.sum_filter]
    intro e he e' he' h
    have he2 := (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2.1
    have he2' := (Finset.mem_filter.mp (Finset.mem_coe.mp he')).2.1
    exact Prod.ext h (he2.trans he2'.symm)
  simp only [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [Fintype.sum_prod_type, Finset.sum_eq_single e.2]
  · rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    simp only [true_and]
    rw [Finset.sum_ite_eq]
    simp
  · intro x _ hx
    apply Finset.sum_eq_zero
    intro p _
    have hne : ¬ (e.2 = x ∧ G.chainOf e = p.1) := fun h => hx h.1.symm
    simp only [hne, ↓reduceIte]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Over the high wedges, each with the high wedges before it done, the backward walks' first two
steps pay for at most `w N + 4 w^2 N` tuples (Theorem K read backward). -/
theorem sum_walkB_le [Fintype V] (τ : ℕ) (hτ : 2 ≤ τ) (wpos : V × Fin w × Fin w → ℕ)
    (hwinj : Function.Injective wpos)
    (hwL : ∀ W1 W2 : V × Fin w × Fin w, τ ≤ G.localDeg W1.1 W1.2.1 W1.2.2 →
      τ ≤ G.localDeg W2.1 W2.2.1 W2.2.2 → wpos W1 < wpos W2 →
      G.localDeg W2.1 W2.2.1 W2.2.2 ≤ G.localDeg W1.1 W1.2.1 W1.2.2)
    (hloop : ∀ e ∈ G.E, e.1 ≠ e.2) :
    ∑ q ∈ Finset.univ.filter (fun q : V × Fin w × Fin w => τ ≤ G.localDeg q.1 q.2.1 q.2.2),
      G.walkB ((Finset.univ.filter (fun W : V × Fin w × Fin w =>
        τ ≤ G.localDeg W.1 W.2.1 W.2.2)).filter (fun W => wpos W < wpos q)) q ≤
      w * G.E.card + 4 * w ^ 2 * G.E.card := by
  classical
  have hK := G.theoremK_back τ hτ wpos hwinj hwL hloop
  have h2 := G.sum_wedges_inRun (fun q u => if τ ≤ G.localDeg q.1 q.2.1 q.2.2 then
    1 + ∑ c, (if (u, c, q.2.1) ∈ (Finset.univ.filter (fun W : V × Fin w × Fin w =>
        τ ≤ G.localDeg W.1 W.2.1 W.2.2)).filter (fun W => wpos W < wpos q)
      then 0 else (G.inRun u c).card) else 0)
  rw [Finset.sum_filter]
  have h3 : ∑ q : V × Fin w × Fin w, (if τ ≤ G.localDeg q.1 q.2.1 q.2.2 then
      G.walkB ((Finset.univ.filter (fun W : V × Fin w × Fin w =>
        τ ≤ G.localDeg W.1 W.2.1 W.2.2)).filter (fun W => wpos W < wpos q)) q else 0) =
      ∑ q : V × Fin w × Fin w, ∑ u ∈ G.inRun q.1 q.2.1,
        (if τ ≤ G.localDeg q.1 q.2.1 q.2.2 then
          1 + ∑ c, (if (u, c, q.2.1) ∈ (Finset.univ.filter (fun W : V × Fin w × Fin w =>
            τ ≤ G.localDeg W.1 W.2.1 W.2.2)).filter (fun W => wpos W < wpos q)
          then 0 else (G.inRun u c).card) else 0) := by
    apply Finset.sum_congr rfl
    intro q _
    by_cases hq : τ ≤ G.localDeg q.1 q.2.1 q.2.2
    · simp only [hq, ↓reduceIte, walkB]
    · simp only [hq, ↓reduceIte, Finset.sum_const_zero]
  rw [h3, h2]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact hK

/-- O1's backward heads: over the high wedges, each with the high wedges before it done, the
backward heads of the keyed phase cost at most `2 (w N + 4 w^2 N)`. -/
theorem sum_headB_le [Fintype V] (τ : ℕ) (hτ : 2 ≤ τ) (wpos : V × Fin w × Fin w → ℕ)
    (hwinj : Function.Injective wpos)
    (hwL : ∀ W1 W2 : V × Fin w × Fin w, τ ≤ G.localDeg W1.1 W1.2.1 W1.2.2 →
      τ ≤ G.localDeg W2.1 W2.2.1 W2.2.2 → wpos W1 < wpos W2 →
      G.localDeg W2.1 W2.2.1 W2.2.2 ≤ G.localDeg W1.1 W1.2.1 W1.2.2)
    (hloop : ∀ e ∈ G.E, e.1 ≠ e.2) :
    ∑ q ∈ Finset.univ.filter (fun q : V × Fin w × Fin w => τ ≤ G.localDeg q.1 q.2.1 q.2.2),
      G.headB ((Finset.univ.filter (fun W : V × Fin w × Fin w =>
        τ ≤ G.localDeg W.1 W.2.1 W.2.2)).filter (fun W => wpos W < wpos q)) q ≤
      2 * (w * G.E.card + 4 * w ^ 2 * G.E.card) := by
  have h := G.sum_walkB_le τ hτ wpos hwinj hwL hloop
  have h1 : ∑ q ∈ Finset.univ.filter
      (fun q : V × Fin w × Fin w => τ ≤ G.localDeg q.1 q.2.1 q.2.2),
      G.headB ((Finset.univ.filter (fun W : V × Fin w × Fin w =>
        τ ≤ G.localDeg W.1 W.2.1 W.2.2)).filter (fun W => wpos W < wpos q)) q ≤
      2 * ∑ q ∈ Finset.univ.filter
        (fun q : V × Fin w × Fin w => τ ≤ G.localDeg q.1 q.2.1 q.2.2),
        G.walkB ((Finset.univ.filter (fun W : V × Fin w × Fin w =>
          τ ≤ G.localDeg W.1 W.2.1 W.2.2)).filter (fun W => wpos W < wpos q)) q := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun q _ => G.headB_le _ q)
  omega

/-- O1's references: over the high wedges, each with the high wedges before it done, the backward
two-step states, one reference to a node `G` each, number at most `w N + 4 w^2 N`. -/
theorem sum_card_wb2_le [Fintype V] (τ : ℕ) (hτ : 2 ≤ τ) (wpos : V × Fin w × Fin w → ℕ)
    (hwinj : Function.Injective wpos)
    (hwL : ∀ W1 W2 : V × Fin w × Fin w, τ ≤ G.localDeg W1.1 W1.2.1 W1.2.2 →
      τ ≤ G.localDeg W2.1 W2.2.1 W2.2.2 → wpos W1 < wpos W2 →
      G.localDeg W2.1 W2.2.1 W2.2.2 ≤ G.localDeg W1.1 W1.2.1 W1.2.2)
    (hloop : ∀ e ∈ G.E, e.1 ≠ e.2) :
    ∑ q ∈ Finset.univ.filter (fun q : V × Fin w × Fin w => τ ≤ G.localDeg q.1 q.2.1 q.2.2),
      (G.wb2 ((Finset.univ.filter (fun W : V × Fin w × Fin w =>
        τ ≤ G.localDeg W.1 W.2.1 W.2.2)).filter (fun W => wpos W < wpos q)) q).card ≤
      w * G.E.card + 4 * w ^ 2 * G.E.card :=
  le_trans (Finset.sum_le_sum (fun q _ => G.card_wb2_le _ q))
    (G.sum_walkB_le τ hτ wpos hwinj hwL hloop)

/-- The wedges' local degrees sum to `2 w N`. -/
lemma sum_localDeg [Fintype V] :
    ∑ q : V × Fin w × Fin w, G.localDeg q.1 q.2.1 q.2.2 = 2 * (w * G.E.card) := by
  simp only [Fintype.sum_prod_type, localDeg, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum, G.sum_card_inRun,
    G.sum_card_outRun, G.sum_indeg, G.sum_outdeg]
  ring

/-- For `τ ≥ 2` the high wedges number at most `w N`. -/
lemma card_highWedges_le [Fintype V] (τ : ℕ) (hτ : 2 ≤ τ) :
    (Finset.univ.filter (fun q : V × Fin w × Fin w => τ ≤ G.localDeg q.1 q.2.1 q.2.2)).card ≤
      w * G.E.card := by
  have h1 : (Finset.univ.filter (fun q : V × Fin w × Fin w =>
      τ ≤ G.localDeg q.1 q.2.1 q.2.2)).card * 2 ≤
      ∑ q ∈ Finset.univ.filter (fun q : V × Fin w × Fin w => τ ≤ G.localDeg q.1 q.2.1 q.2.2),
        G.localDeg q.1 q.2.1 q.2.2 := by
    rw [Finset.card_eq_sum_ones, Finset.sum_mul]
    exact Finset.sum_le_sum (fun q hq => by have := (Finset.mem_filter.mp hq).2; omega)
  have h2 : ∑ q ∈ Finset.univ.filter (fun q : V × Fin w × Fin w =>
      τ ≤ G.localDeg q.1 q.2.1 q.2.2), G.localDeg q.1 q.2.1 q.2.2 ≤
      ∑ q : V × Fin w × Fin w, G.localDeg q.1 q.2.1 q.2.2 :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [G.sum_localDeg] at h2
  omega

/-- O1's keyed wedge phase apart from its stored contents: over the high wedges, each with the
high wedges before it done, one per wedge, its two heads and one reference per backward two-step
state cost at most `w N + 5 (w N + 4 w^2 N)`, by Theorem K and Theorem K read backward. -/
theorem keyed_heads_refs_le [Fintype V] (τ : ℕ) (hτ : 2 ≤ τ) (wpos : V × Fin w × Fin w → ℕ)
    (hwinj : Function.Injective wpos)
    (hwL : ∀ W1 W2 : V × Fin w × Fin w, τ ≤ G.localDeg W1.1 W1.2.1 W1.2.2 →
      τ ≤ G.localDeg W2.1 W2.2.1 W2.2.2 → wpos W1 < wpos W2 →
      G.localDeg W2.1 W2.2.1 W2.2.2 ≤ G.localDeg W1.1 W1.2.1 W1.2.2)
    (hloop : ∀ e ∈ G.E, e.1 ≠ e.2) :
    ∑ q ∈ Finset.univ.filter (fun q : V × Fin w × Fin w => τ ≤ G.localDeg q.1 q.2.1 q.2.2),
      (1 + G.headF ((Finset.univ.filter (fun W : V × Fin w × Fin w =>
          τ ≤ G.localDeg W.1 W.2.1 W.2.2)).filter (fun W => wpos W < wpos q)) q +
        G.headB ((Finset.univ.filter (fun W : V × Fin w × Fin w =>
          τ ≤ G.localDeg W.1 W.2.1 W.2.2)).filter (fun W => wpos W < wpos q)) q +
        (G.wb2 ((Finset.univ.filter (fun W : V × Fin w × Fin w =>
          τ ≤ G.localDeg W.1 W.2.1 W.2.2)).filter (fun W => wpos W < wpos q)) q).card) ≤
      w * G.E.card + 5 * (w * G.E.card + 4 * w ^ 2 * G.E.card) := by
  have h0 := G.card_highWedges_le τ hτ
  have h1 := G.sum_headF_le τ hτ wpos hwinj hwL hloop
  have h2 := G.sum_headB_le τ hτ wpos hwinj hwL hloop
  have h3 := G.sum_card_wb2_le τ hτ wpos hwinj hwL hloop
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    smul_eq_mul, Nat.mul_one]
  omega

end ChainGraph

end BaseMonoidLattice
