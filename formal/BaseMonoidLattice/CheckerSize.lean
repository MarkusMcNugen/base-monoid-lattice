/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.SixDomains

/-!
# The fat-thin value's size as the checker counts it

`tools/multi_base/multi_base_hexagon_fat.py`, `fat_thin_value`: in the
fat-thin order each value `v` takes two products, its fat forward starts
with all its backward starts and its thin forward starts with its fat
backward starts. A product of forward starts `F0` and backward starts `B0`
over the live tuples is charged, when it has a meeting value, two per
start, one plus its predecessors per two-step value, six plus its
predecessors on both sides per meeting value, and one. The tuples thin at
both ends are left to the plain degree order of
`tools/multi_base/multi_base_k_cycle.py`, `k_cycle_value`, which charges
each value's product the same way, its starts being its neighbours, with
every value processed before it removed.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

variable {V : Type*} [LinearOrder V]

/-- The values one step after `F` along the tuples `L`. -/
def fwd1 (L : Finset (V × V)) (F : Finset V) : Finset V :=
  (L.filter (fun e => e.1 ∈ F)).image Prod.snd

/-- The values one step before `B` along the tuples `L`. -/
def bwd1 (L : Finset (V × V)) (B : Finset V) : Finset V :=
  (L.filter (fun e => e.2 ∈ B)).image Prod.fst

lemma mem_fwd1 {L : Finset (V × V)} {F : Finset V} {y : V} :
    y ∈ fwd1 L F ↔ ∃ x ∈ F, (x, y) ∈ L := by
  unfold fwd1
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨e, ⟨he, hx⟩, rfl⟩
    exact ⟨e.1, hx, he⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨(x, y), ⟨h, hx⟩, rfl⟩

lemma mem_bwd1 {L : Finset (V × V)} {B : Finset V} {x : V} :
    x ∈ bwd1 L B ↔ ∃ y ∈ B, (x, y) ∈ L := by
  unfold bwd1
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨e, ⟨he, hy⟩, rfl⟩
    exact ⟨e.2, hy, he⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨(x, y), ⟨h, hy⟩, rfl⟩

/-- The meeting values of the product of `F0` and `B0`: three steps on from
`F0`'s side and three steps back from `B0`'s, counting the starts as the
first step. -/
def meetZ (L : Finset (V × V)) (F0 B0 : Finset V) : Finset V :=
  fwd1 L (fwd1 L F0) ∩ bwd1 L (bwd1 L B0)

/-- The checker's charge for the product of forward starts `F0` and backward
starts `B0` over the tuples `L`. -/
def productSize (L : Finset (V × V)) (F0 B0 : Finset V) : ℕ :=
  if meetZ L F0 B0 = ∅ then 0 else
    2 * F0.card + (fwd1 L F0).card + (L.filter (fun e => e.1 ∈ F0)).card +
    2 * B0.card + (bwd1 L B0).card + (L.filter (fun e => e.2 ∈ B0)).card +
    6 * (meetZ L F0 B0).card +
    (L.filter (fun e => e.1 ∈ fwd1 L F0 ∧ e.2 ∈ meetZ L F0 B0)).card +
    (L.filter (fun e => e.1 ∈ meetZ L F0 B0 ∧ e.2 ∈ bwd1 L B0)).card + 1

lemma productSize_of_empty {L : Finset (V × V)} {F0 B0 : Finset V} (h : meetZ L F0 B0 = ∅) :
    productSize L F0 B0 = 0 := by
  unfold productSize
  split_ifs
  rfl

lemma productSize_of_ne {L : Finset (V × V)} {F0 B0 : Finset V} (h : meetZ L F0 B0 ≠ ∅) :
    productSize L F0 B0 =
      2 * F0.card + (fwd1 L F0).card + (L.filter (fun e => e.1 ∈ F0)).card +
      2 * B0.card + (bwd1 L B0).card + (L.filter (fun e => e.2 ∈ B0)).card +
      6 * (meetZ L F0 B0).card +
      (L.filter (fun e => e.1 ∈ fwd1 L F0 ∧ e.2 ∈ meetZ L F0 B0)).card +
      (L.filter (fun e => e.1 ∈ meetZ L F0 B0 ∧ e.2 ∈ bwd1 L B0)).card + 1 := by
  unfold productSize
  split_ifs with h'
  · exact absurd h' h
  · rfl

/-- A product whose starts are `v`'s neighbours along `L` has no meeting
value when `L` holds no closed walk through `v`. -/
lemma meetZ_eq_empty {L : Finset (V × V)} {F0 B0 : Finset V} {v : V}
    (hF : ∀ y ∈ F0, (v, y) ∈ L) (hB : ∀ x ∈ B0, (x, v) ∈ L)
    (hno : ∀ y1 y2 z x4 x5, (v, y1) ∈ L → (y1, y2) ∈ L → (y2, z) ∈ L → (z, x4) ∈ L →
      (x4, x5) ∈ L → (x5, v) ∈ L → False) :
    meetZ L F0 B0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro z hz
  unfold meetZ at hz
  rw [Finset.mem_inter, mem_fwd1, mem_bwd1] at hz
  obtain ⟨⟨y2, hy2, h23⟩, ⟨x4, hx4, h34⟩⟩ := hz
  obtain ⟨y1, hy1, h12⟩ := mem_fwd1.mp hy2
  obtain ⟨x5, hx5, h45⟩ := mem_bwd1.mp hx4
  exact hno y1 y2 z x4 x5 (hF y1 hy1) h12 h23 h34 h45 (hB x5 hx5)

/-- The tuples of `L` out of a set, counted value by value. -/
lemma card_filter_fst_mem (L : Finset (V × V)) (F : Finset V) :
    (L.filter (fun e => e.1 ∈ F)).card = ∑ u ∈ F, (L.filter (fun e => e.1 = u)).card := by
  have h := Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
    (s := L.filter (fun e => e.1 ∈ F)) (t := F) (fun e he => (Finset.mem_filter.mp he).2)
  rw [h]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  congr 1
  ext e
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨he, _⟩, h⟩
    exact ⟨he, h⟩
  · rintro ⟨he, h⟩
    exact ⟨⟨he, h ▸ ‹u ∈ F›⟩, h⟩

lemma card_filter_snd_mem (L : Finset (V × V)) (B : Finset V) :
    (L.filter (fun e => e.2 ∈ B)).card = ∑ u ∈ B, (L.filter (fun e => e.2 = u)).card := by
  have h := Finset.card_eq_sum_card_fiberwise (f := Prod.snd)
    (s := L.filter (fun e => e.2 ∈ B)) (t := B) (fun e he => (Finset.mem_filter.mp he).2)
  rw [h]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  congr 1
  ext e
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨⟨he, _⟩, h⟩
    exact ⟨he, h⟩
  · rintro ⟨he, h⟩
    exact ⟨⟨he, h ▸ ‹u ∈ B›⟩, h⟩

variable {ι : Type*} [DecidableEq ι] {w : ℕ} (G : ChainGraph V ι w)

/-- `v`'s live forward starts fat at `v`. -/
noncomputable def fatFwd (pos : V → ℕ) (v : V) : Finset V := by
  classical
  exact ((G.live pos v).filter (fun e => e.1 = v ∧ G.FatOut e)).image Prod.snd

/-- `v`'s live forward starts thin at `v`. -/
noncomputable def thinFwd (pos : V → ℕ) (v : V) : Finset V := by
  classical
  exact ((G.live pos v).filter (fun e => e.1 = v ∧ ¬ G.FatOut e)).image Prod.snd

/-- `v`'s live backward starts. -/
noncomputable def allBwd (pos : V → ℕ) (v : V) : Finset V :=
  ((G.live pos v).filter (fun e => e.2 = v)).image Prod.fst

/-- `v`'s live backward starts fat at `v`. -/
noncomputable def fatBwd (pos : V → ℕ) (v : V) : Finset V := by
  classical
  exact ((G.live pos v).filter (fun e => e.2 = v ∧ G.FatIn e)).image Prod.fst

lemma mem_fatFwd {pos : V → ℕ} {v y : V} :
    y ∈ G.fatFwd pos v ↔ (v, y) ∈ G.live pos v ∧ G.FatOut (v, y) := by
  classical
  unfold fatFwd
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨e, ⟨he, rfl, hf⟩, rfl⟩
    exact ⟨he, hf⟩
  · rintro ⟨h, hf⟩
    exact ⟨(v, y), ⟨h, rfl, hf⟩, rfl⟩

lemma mem_thinFwd {pos : V → ℕ} {v y : V} :
    y ∈ G.thinFwd pos v ↔ (v, y) ∈ G.live pos v ∧ ¬ G.FatOut (v, y) := by
  classical
  unfold thinFwd
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨e, ⟨he, rfl, hf⟩, rfl⟩
    exact ⟨he, hf⟩
  · rintro ⟨h, hf⟩
    exact ⟨(v, y), ⟨h, rfl, hf⟩, rfl⟩

lemma mem_allBwd {pos : V → ℕ} {v x : V} : x ∈ G.allBwd pos v ↔ (x, v) ∈ G.live pos v := by
  unfold allBwd
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨e, ⟨he, rfl⟩, rfl⟩
    exact he
  · intro h
    exact ⟨(x, v), ⟨h, rfl⟩, rfl⟩

lemma mem_fatBwd {pos : V → ℕ} {v x : V} :
    x ∈ G.fatBwd pos v ↔ (x, v) ∈ G.live pos v ∧ G.FatIn (x, v) := by
  classical
  unfold fatBwd
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨e, ⟨he, rfl, hf⟩, rfl⟩
    exact ⟨he, hf⟩
  · rintro ⟨h, hf⟩
    exact ⟨(x, v), ⟨h, rfl, hf⟩, rfl⟩

/-- The checker's charge at `v` in the fat-thin order: its two products. -/
noncomputable def pieceSize (pos : V → ℕ) (v : V) : ℕ :=
  productSize (G.live pos v) (G.fatFwd pos v) (G.allBwd pos v) +
    productSize (G.live pos v) (G.thinFwd pos v) (G.fatBwd pos v)

/-- The tuples the fat-thin order leaves: those of the pass thin at both
ends. -/
noncomputable def thinRest : Finset (V × V) := by
  classical
  exact G.pass.filter (fun e => ¬ G.FatOut e ∧ ¬ G.FatIn e)

lemma mem_thinRest {e : V × V} :
    e ∈ G.thinRest ↔ e ∈ G.pass ∧ ¬ G.FatOut e ∧ ¬ G.FatIn e := by
  classical
  unfold thinRest
  rw [Finset.mem_filter]

/-- The remainder's tuples when `v` is processed in the plain order `pos'`:
neither end processed before `v`. -/
noncomputable def restLive (pos' : V → ℕ) (v : V) : Finset (V × V) :=
  G.thinRest.filter (fun e => ¬ pos' e.1 < pos' v ∧ ¬ pos' e.2 < pos' v)

/-- The remainder's charge in the plain order `pos'`. -/
noncomputable def restSize (pos' : V → ℕ) : ℕ :=
  ∑ v ∈ G.support, productSize (G.restLive pos' v)
    (((G.restLive pos' v).filter (fun e => e.1 = v)).image Prod.snd)
    (((G.restLive pos' v).filter (fun e => e.2 = v)).image Prod.fst)

/-- The fat-thin value's size as `fat_thin_value` counts it, with `pos` the
fat-thin order and `pos'` the remainder's plain order. -/
noncomputable def checkerSize (pos pos' : V → ℕ) : ℕ :=
  ∑ v ∈ G.support, G.pieceSize pos v + G.restSize pos'

/-- A product at `v` from live starts has no meeting value when no live
closed walk passes through `v`. -/
lemma pieceSize_eq_zero {pos : V → ℕ} {v : V}
    (hno : ∀ y1 y2 z x4 x5, (v, y1) ∈ G.live pos v → (y1, y2) ∈ G.live pos v →
      (y2, z) ∈ G.live pos v → (z, x4) ∈ G.live pos v → (x4, x5) ∈ G.live pos v →
      (x5, v) ∈ G.live pos v → False) :
    G.pieceSize pos v = 0 := by
  unfold pieceSize
  rw [productSize_of_empty (meetZ_eq_empty (v := v) (fun y hy => (G.mem_fatFwd.mp hy).1)
      (fun x hx => G.mem_allBwd.mp hx) hno),
    productSize_of_empty (meetZ_eq_empty (v := v) (fun y hy => (G.mem_thinFwd.mp hy).1)
      (fun x hx => (G.mem_fatBwd.mp hx).1) hno)]

/-- The remainder charges nothing when it holds no closed walk. -/
lemma restSize_eq_zero (pos' : V → ℕ)
    (hno : ∀ v y1 y2 z x4 x5, (v, y1) ∈ G.thinRest → (y1, y2) ∈ G.thinRest →
      (y2, z) ∈ G.thinRest → (z, x4) ∈ G.thinRest → (x4, x5) ∈ G.thinRest →
      (x5, v) ∈ G.thinRest → False) :
    G.restSize pos' = 0 := by
  unfold restSize
  refine Finset.sum_eq_zero (fun v _ => productSize_of_empty (meetZ_eq_empty (v := v) ?_ ?_ ?_))
  · intro y hy
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
    have he' := Finset.mem_filter.mp he
    have hev : (v, e.2) = e := Prod.ext he'.2.symm rfl
    rw [hev]
    exact he'.1
  · intro x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    have he' := Finset.mem_filter.mp he
    have hev : (e.1, v) = e := Prod.ext rfl he'.2.symm
    rw [hev]
    exact he'.1
  · intro y1 y2 z x4 x5 h1 h2 h3 h4 h5 h6
    have sub : ∀ {e : V × V}, e ∈ G.restLive pos' v → e ∈ G.thinRest :=
      fun h => (Finset.mem_filter.mp h).1
    exact hno v y1 y2 z x4 x5 (sub h1) (sub h2) (sub h3) (sub h4) (sub h5) (sub h6)

end ChainGraph

namespace SixDomains

variable {R : ℕ → Finset (ℕ × ℕ)}

/-- In six domains, a closed walk through the six relations uses a tuple out
of domain `0`. -/
lemma closed_walk_dom_zero {L : Finset (ℕ × ℕ)} (hL : L ⊆ E R) {v y1 y2 z x4 x5 : ℕ}
    (h1 : (v, y1) ∈ L) (h2 : (y1, y2) ∈ L) (h3 : (y2, z) ∈ L) (h4 : (z, x4) ∈ L)
    (h5 : (x4, x5) ∈ L) (h6 : (x5, v) ∈ L) :
    ∃ e ∈ L, e.1 % 6 = 0 := by
  have d1 := dom_step (hL h1)
  have d2 := dom_step (hL h2)
  have d3 := dom_step (hL h3)
  have d4 := dom_step (hL h4)
  have d5 := dom_step (hL h5)
  have d6 := dom_step (hL h6)
  rcases (by omega : v % 6 = 0 ∨ y1 % 6 = 0 ∨ y2 % 6 = 0 ∨ z % 6 = 0 ∨ x4 % 6 = 0 ∨
      x5 % 6 = 0) with h | h | h | h | h | h
  · exact ⟨_, h1, h⟩
  · exact ⟨_, h2, h⟩
  · exact ⟨_, h3, h⟩
  · exact ⟨_, h4, h⟩
  · exact ⟨_, h5, h⟩
  · exact ⟨_, h6, h⟩

end SixDomains

end BaseMonoidLattice
