/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.TheoremK
public import BaseMonoidLattice.SixDomains

/-!
# The wedge phase's products

`docs/MULTI_BASE_LATTICE.md`, the two-phase value's wedge phase as `hybrid_value` of
`tools/multi_base/multi_base_hexagon_hybrid.py` builds it, with `meet`'s default storage. A wedge
`(x, a, b)` has the local degree of Theorem K (`ChainGraph.localDeg`). From a wedge each half walks
three levels of states `(value, chain)` (`half` of `multi_base_hexagon_wedge.py`), each step
through a wedge not yet done. The products are the meeting states `(z, c_in, c_out)` not done; a
wedge with a product pays one plus its predecessors for each state of its halves' first two
levels and for each meeting state a product needs, four per product, and one.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

variable {V : Type*} [LinearOrder V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

/-- The first level of a wedge's forward half: the values its out-run reaches. -/
def wf1 (q : V × Fin w × Fin w) : Finset (V × Fin w) :=
  (G.outRun q.1 q.2.2).image (fun y => (y, q.2.2))

/-- The first level of a wedge's backward half: the values its in-run comes from. -/
def wb1 (q : V × Fin w × Fin w) : Finset (V × Fin w) :=
  (G.inRun q.1 q.2.1).image (fun y => (y, q.2.1))

/-- A forward step: from each state `(u, c)` along each tuple out of `u` whose wedge at `u`,
`(u, c, its chain)`, is not done. -/
def fstep (D : Finset (V × Fin w × Fin w)) (S : Finset (V × Fin w)) : Finset (V × Fin w) :=
  S.biUnion (fun s => (G.E.filter (fun e => e.1 = s.1 ∧ (s.1, s.2, G.chainOf e) ∉ D)).image
    (fun e => (e.2, G.chainOf e)))

/-- A backward step: from each state `(u, c)` along each tuple into `u` whose wedge at `u`,
`(u, its chain, c)`, is not done. -/
def bstep (D : Finset (V × Fin w × Fin w)) (S : Finset (V × Fin w)) : Finset (V × Fin w) :=
  S.biUnion (fun s => (G.E.filter (fun e => e.2 = s.1 ∧ (s.1, G.chainOf e, s.2) ∉ D)).image
    (fun e => (e.1, G.chainOf e)))

/-- The predecessors of a state `t` in a forward step from `S`. -/
def fpreds (D : Finset (V × Fin w × Fin w)) (S : Finset (V × Fin w)) (t : V × Fin w) : ℕ :=
  (S.filter (fun s => (s.1, t.1) ∈ G.E ∧ G.chainOf (s.1, t.1) = t.2 ∧ (s.1, s.2, t.2) ∉ D)).card

/-- The predecessors of a state `t` in a backward step from `S`. -/
def bpreds (D : Finset (V × Fin w × Fin w)) (S : Finset (V × Fin w)) (t : V × Fin w) : ℕ :=
  (S.filter (fun s => (t.1, s.1) ∈ G.E ∧ G.chainOf (t.1, s.1) = t.2 ∧ (s.1, t.2, s.2) ∉ D)).card

/-- The forward half's second level. -/
def wf2 (D : Finset (V × Fin w × Fin w)) (q : V × Fin w × Fin w) : Finset (V × Fin w) :=
  G.fstep D (G.wf1 q)

/-- The forward half's third level, the forward meeting states. -/
def wf3 (D : Finset (V × Fin w × Fin w)) (q : V × Fin w × Fin w) : Finset (V × Fin w) :=
  G.fstep D (G.wf2 D q)

/-- The backward half's second level. -/
def wb2 (D : Finset (V × Fin w × Fin w)) (q : V × Fin w × Fin w) : Finset (V × Fin w) :=
  G.bstep D (G.wb1 q)

/-- The backward half's third level, the backward meeting states. -/
def wb3 (D : Finset (V × Fin w × Fin w)) (q : V × Fin w × Fin w) : Finset (V × Fin w) :=
  G.bstep D (G.wb2 D q)

/-- A wedge's products: the meeting states `(z, c_in, c_out)` not done, with `(z, c_in)`
reached forward and `(z, c_out)` backward. -/
def products (D : Finset (V × Fin w × Fin w)) (q : V × Fin w × Fin w) :
    Finset (V × Fin w × Fin w) :=
  ((G.wf3 D q ×ˢ G.wb3 D q).filter (fun p => p.1.1 = p.2.1 ∧ (p.1.1, p.1.2, p.2.2) ∉ D)).image
    (fun p => (p.1.1, p.1.2, p.2.2))

/-- The forward meeting states some product needs. -/
def needF (D : Finset (V × Fin w × Fin w)) (q : V × Fin w × Fin w) : Finset (V × Fin w) :=
  (G.wf3 D q).filter (fun f => ∃ b ∈ G.wb3 D q, b.1 = f.1 ∧ (f.1, f.2, b.2) ∉ D)

/-- The backward meeting states some product needs. -/
def needB (D : Finset (V × Fin w × Fin w)) (q : V × Fin w × Fin w) : Finset (V × Fin w) :=
  (G.wb3 D q).filter (fun b => ∃ f ∈ G.wf3 D q, f.1 = b.1 ∧ (b.1, f.2, b.2) ∉ D)

/-- A wedge's product as `meet` charges it with `split_all` and no sharing, after the wedges of
`D` are done: nothing without a product; otherwise two per first-level state, one plus its
predecessors per second-level state and per needed meeting state, four per product, and one. -/
def wedgeCost (D : Finset (V × Fin w × Fin w)) (q : V × Fin w × Fin w) : ℕ :=
  if (G.products D q).card = 0 then 0 else
    2 * (G.wf1 q).card + ∑ s ∈ G.wf2 D q, (1 + G.fpreds D (G.wf1 q) s) +
    2 * (G.wb1 q).card + ∑ s ∈ G.wb2 D q, (1 + G.bpreds D (G.wb1 q) s) +
    ∑ s ∈ G.needF D q, (1 + G.fpreds D (G.wf2 D q) s) +
    ∑ s ∈ G.needB D q, (1 + G.bpreds D (G.wb2 D q) s) +
    4 * (G.products D q).card + 1

/-- A wedge's meeting values: the values of its products. -/
def meetVals (D : Finset (V × Fin w × Fin w)) (q : V × Fin w × Fin w) : Finset V :=
  (G.products D q).image Prod.fst

/-- The useful forward two-step states (`useful_two_step`): those with a third step, through a
wedge not done, into a meeting value. -/
def usefulF (D : Finset (V × Fin w × Fin w)) (q : V × Fin w × Fin w) : Finset (V × Fin w) :=
  (G.wf2 D q).filter (fun s => ∃ e ∈ G.E, e.1 = s.1 ∧ (s.1, s.2, G.chainOf e) ∉ D ∧
    e.2 ∈ G.meetVals D q)

/-- The useful backward two-step states. -/
def usefulB (D : Finset (V × Fin w × Fin w)) (q : V × Fin w × Fin w) : Finset (V × Fin w) :=
  (G.wb2 D q).filter (fun s => ∃ e ∈ G.E, e.2 = s.1 ∧ (s.1, G.chainOf e, s.2) ∉ D ∧
    e.1 ∈ G.meetVals D q)

/-- A wedge's useful two-step states, forward and backward. -/
def useful (D : Finset (V × Fin w × Fin w)) (q : V × Fin w × Fin w) : ℕ :=
  (G.usefulF D q).card + (G.usefulB D q).card

/-- The third steps a wedge's product pays (`meet`'s detail `third`): the predecessors of each
needed meeting state, forward and backward. -/
def thirdSteps (D : Finset (V × Fin w × Fin w)) (q : V × Fin w × Fin w) : ℕ :=
  ∑ s ∈ G.needF D q, G.fpreds D (G.wf2 D q) s + ∑ s ∈ G.needB D q, G.bpreds D (G.wb2 D q) s

variable {G}

lemma mem_fstep {D : Finset (V × Fin w × Fin w)} {S : Finset (V × Fin w)} {t : V × Fin w} :
    t ∈ G.fstep D S ↔
      ∃ s ∈ S, (s.1, t.1) ∈ G.E ∧ G.chainOf (s.1, t.1) = t.2 ∧ (s.1, s.2, t.2) ∉ D := by
  unfold fstep
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨s, hs, ht⟩
    obtain ⟨e, he, het⟩ := Finset.mem_image.mp ht
    obtain ⟨he1, he2, he3⟩ := Finset.mem_filter.mp he
    have hee : e = (s.1, t.1) := by
      rw [← het]
      exact Prod.ext he2 rfl
    refine ⟨s, hs, hee ▸ he1, ?_, ?_⟩
    · rw [← hee, ← het]
    · rw [← het]
      exact he3
  · rintro ⟨s, hs, h1, h2, h3⟩
    refine ⟨s, hs, Finset.mem_image.mpr ⟨(s.1, t.1), Finset.mem_filter.mpr ⟨h1, rfl, ?_⟩, ?_⟩⟩
    · rw [h2]
      exact h3
    · rw [h2]

lemma mem_bstep {D : Finset (V × Fin w × Fin w)} {S : Finset (V × Fin w)} {t : V × Fin w} :
    t ∈ G.bstep D S ↔
      ∃ s ∈ S, (t.1, s.1) ∈ G.E ∧ G.chainOf (t.1, s.1) = t.2 ∧ (s.1, t.2, s.2) ∉ D := by
  unfold bstep
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨s, hs, ht⟩
    obtain ⟨e, he, het⟩ := Finset.mem_image.mp ht
    obtain ⟨he1, he2, he3⟩ := Finset.mem_filter.mp he
    have hee : e = (t.1, s.1) := by
      rw [← het]
      exact Prod.ext rfl he2
    refine ⟨s, hs, hee ▸ he1, ?_, ?_⟩
    · rw [← hee, ← het]
    · rw [← het]
      exact he3
  · rintro ⟨s, hs, h1, h2, h3⟩
    refine ⟨s, hs, Finset.mem_image.mpr ⟨(t.1, s.1), Finset.mem_filter.mpr ⟨h1, rfl, ?_⟩, ?_⟩⟩
    · rw [h2]
      exact h3
    · rw [h2]

lemma fpreds_pos {D : Finset (V × Fin w × Fin w)} {S : Finset (V × Fin w)} {t : V × Fin w}
    (ht : t ∈ G.fstep D S) : 1 ≤ G.fpreds D S t := by
  obtain ⟨s, hs, h1, h2, h3⟩ := mem_fstep.mp ht
  exact Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, h1, h2, h3⟩⟩

lemma bpreds_pos {D : Finset (V × Fin w × Fin w)} {S : Finset (V × Fin w)} {t : V × Fin w}
    (ht : t ∈ G.bstep D S) : 1 ≤ G.bpreds D S t := by
  obtain ⟨s, hs, h1, h2, h3⟩ := mem_bstep.mp ht
  exact Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, h1, h2, h3⟩⟩

/-- A meeting state reached both ways and not done is a product. -/
lemma mem_products {D : Finset (V × Fin w × Fin w)} {q : V × Fin w × Fin w} {z : V}
    {c c' : Fin w} (hf : (z, c) ∈ G.wf3 D q) (hb : (z, c') ∈ G.wb3 D q) (hD : (z, c, c') ∉ D) :
    (z, c, c') ∈ G.products D q :=
  Finset.mem_image.mpr ⟨((z, c), (z, c')),
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hf, hb⟩, rfl, hD⟩, rfl⟩

/-- A wedge with a product pays at least two per state of its forward half's second level. -/
theorem two_wf2_le_cost {D : Finset (V × Fin w × Fin w)} {q : V × Fin w × Fin w}
    (hp : (G.products D q).Nonempty) : 2 * (G.wf2 D q).card ≤ G.wedgeCost D q := by
  have h0 : (G.products D q).card ≠ 0 := Finset.card_ne_zero.mpr hp
  have hs : 2 * (G.wf2 D q).card ≤ ∑ s ∈ G.wf2 D q, (1 + G.fpreds D (G.wf1 q) s) := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro s hs
    have := fpreds_pos (D := D) (S := G.wf1 q) hs
    omega
  unfold wedgeCost
  split_ifs with h
  · exact absurd h h0
  · omega

/-- A wedge with a product pays at least two per state of its backward half's second level. -/
theorem two_wb2_le_cost {D : Finset (V × Fin w × Fin w)} {q : V × Fin w × Fin w}
    (hp : (G.products D q).Nonempty) : 2 * (G.wb2 D q).card ≤ G.wedgeCost D q := by
  have h0 : (G.products D q).card ≠ 0 := Finset.card_ne_zero.mpr hp
  have hs : 2 * (G.wb2 D q).card ≤ ∑ s ∈ G.wb2 D q, (1 + G.bpreds D (G.wb1 q) s) := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro s hs
    have := bpreds_pos (D := D) (S := G.wb1 q) hs
    omega
  unfold wedgeCost
  split_ifs with h
  · exact absurd h h0
  · omega

end ChainGraph

end BaseMonoidLattice
