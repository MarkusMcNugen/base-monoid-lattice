/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.ThinCycles
public import BaseMonoidLattice.TakenOnceK

/-!
# The two products at the taker, for cycles of every length

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^⌈(k-2)/2⌉`. In the fat-thin order the value `v` takes the live cycles through a tuple fat at
`v` in two products (`TakenOnceK.lean`, `takenK_iff_products`). This file writes each product as a
union, over the split value `a` steps along, of a set of forward paths times a set of backward
paths, each cycle once.

* `ThinCycles.card_cyc_filter_eq`: the closed paths of `a + b` tuples whose two halves satisfy
  predicates `P` and `Q` number the sum, over the pair of first value and split value, of the
  products of the two filtered path sets.
* `ChainGraph.rot`: a cycle over `ZMod (a + b)` read from its value in domain `i` is a closed path
  of `a + b` tuples (`rot_mem_cyc`), and every closed path from a value of domain `i` is so read
  from exactly one cycle starting in domain 0 (`card_cycles_at_eq`).
* `ChainGraph.card_prod1_eq`, `ChainGraph.card_prod2_eq`: the cycles through `v` with all tuples
  in `T` whose tuple out of `v` is fat at `v` (product 1), or whose tuple out of `v` is thin there
  and whose tuple into `v` is fat at `v` (product 2), number the sum over split values of a forward
  path set times a backward path set.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ThinCycles

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The closed paths whose halves satisfy `P` and `Q` lie in exactly one product of a filtered
path set out of the first value and one back into it, keyed by the first value and split value. -/
theorem card_cyc_filter_eq (T : Finset (V × V)) (a b : ℕ) (hb : 0 < b)
    (P : (Fin (a + 1) → V) → Prop) [DecidablePred P]
    (Q : (Fin (b + 1) → V) → Prop) [DecidablePred Q] :
    ((cyc T a b).filter (fun p => P (fwd a b p) ∧ Q (bwd a b p))).card =
      ∑ uz : V × V, ((pathsFrom T a uz.1 uz.2).filter P).card *
        ((pathsFrom T b uz.2 uz.1).filter Q).card := by
  have hsig : ∑ uz : V × V, ((pathsFrom T a uz.1 uz.2).filter P).card *
        ((pathsFrom T b uz.2 uz.1).filter Q).card =
      ((Finset.univ : Finset (V × V)).sigma
        (fun uz => (pathsFrom T a uz.1 uz.2).filter P ×ˢ
          (pathsFrom T b uz.2 uz.1).filter Q)).card := by
    rw [Finset.card_sigma]
    apply Finset.sum_congr rfl
    intro uz _
    rw [Finset.card_product]
  have fwd_zero : ∀ p : Fin (a + b + 1) → V, fwd a b p 0 = p 0 := by
    intro p
    unfold fwd
    congr 1
  have fwd_last : ∀ p : Fin (a + b + 1) → V, fwd a b p (Fin.last a) = mid a b p := fun _ => rfl
  have bwd_zero : ∀ p : Fin (a + b + 1) → V, bwd a b p 0 = mid a b p := by
    intro p
    unfold bwd mid
    congr 1
  have bwd_last : ∀ p : Fin (a + b + 1) → V, bwd a b p (Fin.last b) = p (Fin.last (a + b)) :=
    fun _ => rfl
  have glue_zero : ∀ (f : Fin (a + 1) → V) (g : Fin (b + 1) → V), glue a b f g 0 = f 0 := by
    intro f g
    unfold glue
    have h0 : ((0 : Fin (a + b + 1)) : ℕ) ≤ a := by simp
    simp only [h0, ↓reduceDIte]
    congr 1
  have glue_last : ∀ (f : Fin (a + 1) → V) (g : Fin (b + 1) → V),
      glue a b f g (Fin.last (a + b)) = g (Fin.last b) := by
    intro f g
    unfold glue
    have hl : ¬ ((Fin.last (a + b) : Fin (a + b + 1)) : ℕ) ≤ a := by simp; omega
    simp only [hl, ↓reduceDIte]
    congr 1
    ext
    simp
  have mid_glue : ∀ (f : Fin (a + 1) → V) (g : Fin (b + 1) → V),
      mid a b (glue a b f g) = f (Fin.last a) := by
    intro f g
    unfold mid glue
    simp only [le_refl, ↓reduceDIte]
    rfl
  rw [hsig]
  apply Finset.card_nbij'
    (fun p => (⟨(p 0, mid a b p), (fwd a b p, bwd a b p)⟩ :
      Σ _ : V × V, (Fin (a + 1) → V) × (Fin (b + 1) → V)))
    (fun x => glue a b x.2.1 x.2.2)
  · intro p hp
    have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    have hc := Finset.mem_filter.mp hp'.1
    apply Finset.mem_coe.mpr
    rw [Finset.mem_sigma, Finset.mem_product]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [Finset.mem_filter]
      unfold pathsFrom
      rw [Finset.mem_filter]
      exact ⟨⟨fwd_mem_paths hc.1, fwd_zero p, fwd_last p⟩, hp'.2.1⟩
    · rw [Finset.mem_filter]
      unfold pathsFrom
      rw [Finset.mem_filter]
      exact ⟨⟨bwd_mem_paths hc.1, bwd_zero p, (bwd_last p).trans hc.2.symm⟩, hp'.2.2⟩
  · rintro ⟨⟨u, z⟩, f, g⟩ hx
    have hx' := Finset.mem_coe.mp hx
    rw [Finset.mem_sigma, Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hx'
    obtain ⟨_, ⟨hf, hfP⟩, ⟨hg, hgQ⟩⟩ := hx'
    unfold pathsFrom at hf hg
    rw [Finset.mem_filter] at hf hg
    simp only at hf hg hfP hgQ
    have hfg : f (Fin.last a) = g 0 := hf.2.2.trans hg.2.1.symm
    apply Finset.mem_coe.mpr
    rw [Finset.mem_filter, cyc, Finset.mem_filter]
    refine ⟨⟨glue_mem_paths hf.1 hg.1 hfg, ?_⟩, ?_, ?_⟩
    · change glue a b f g 0 = glue a b f g (Fin.last (a + b))
      rw [glue_zero, glue_last, hf.2.1, hg.2.2]
    · change P (fwd a b (glue a b f g))
      rw [fwd_glue]
      exact hfP
    · change Q (bwd a b (glue a b f g))
      rw [bwd_glue a b f g hfg]
      exact hgQ
  · intro p _
    exact glue_fwd_bwd a b p
  · rintro ⟨⟨u, z⟩, f, g⟩ hx
    have hx' := Finset.mem_coe.mp hx
    rw [Finset.mem_sigma, Finset.mem_product, Finset.mem_filter, Finset.mem_filter] at hx'
    obtain ⟨_, ⟨hf, _⟩, ⟨hg, _⟩⟩ := hx'
    unfold pathsFrom at hf hg
    rw [Finset.mem_filter] at hf hg
    simp only at hf hg
    have hfg : f (Fin.last a) = g 0 := hf.2.2.trans hg.2.1.symm
    simp only
    rw [fwd_glue, bwd_glue a b f g hfg, glue_zero, mid_glue, hf.2.1, hf.2.2]

section Rotation

variable {a b : ℕ} [NeZero (a + b)]

/-- A cycle over `ZMod (a + b)` read from index `i`: a closed path of `a + b` tuples. -/
def rot (x : ZMod (a + b) → V) (i : ZMod (a + b)) : Fin (a + b + 1) → V :=
  fun t => x (i + ((t : ℕ) : ZMod (a + b)))

/-- A closed path of `a + b` tuples read back as a cycle over `ZMod (a + b)` from index `i`. -/
def unrot (p : Fin (a + b + 1) → V) (i : ZMod (a + b)) : ZMod (a + b) → V :=
  fun s => p ⟨(s - i).val, by have := ZMod.val_lt (s - i); omega⟩

/-- The cycles over `ZMod (a + b)` with every tuple in `T`, starting in domain 0, through `v` in
`v`'s domain. -/
def cyclesAt (T : Finset (V × V)) (dom : V → ZMod (a + b)) (v : V) :
    Finset (ZMod (a + b) → V) :=
  Finset.univ.filter (fun x => (∀ j, (x j, x (j + 1)) ∈ T) ∧ dom (x 0) = 0 ∧ x (dom v) = v)

omit [Fintype V] [DecidableEq V] in
lemma unrot_rot (x : ZMod (a + b) → V) (i : ZMod (a + b)) : unrot (rot x i) i = x := by
  funext s
  unfold unrot rot
  simp only [ZMod.natCast_zmod_val, add_sub_cancel]

omit [Fintype V] [DecidableEq V] in
lemma unrot_add (p : Fin (a + b + 1) → V) (i : ZMod (a + b)) (t : ℕ) (ht : t < a + b) :
    unrot p i (i + (t : ZMod (a + b))) = p ⟨t, by omega⟩ := by
  unfold unrot
  congr 1
  ext
  simp only [add_sub_cancel_left, ZMod.val_natCast]
  exact Nat.mod_eq_of_lt ht

omit [Fintype V] [DecidableEq V] in
lemma rot_unrot (p : Fin (a + b + 1) → V) (hp : p 0 = p (Fin.last (a + b))) (i : ZMod (a + b)) :
    rot (unrot p i) i = p := by
  funext t
  unfold rot
  by_cases ht : (t : ℕ) < a + b
  · rw [unrot_add p i t ht]
  · have htl : (t : ℕ) = a + b := by have := t.isLt; omega
    have ht' : t = Fin.last (a + b) := Fin.ext htl
    rw [ht', ← hp, Fin.val_last, ZMod.natCast_self, add_zero]
    unfold unrot
    congr 1
    ext
    simp

omit [NeZero (a + b)] in
/-- Along a path of tuples that step the domain by one, the value `t` steps along lies in the
first value's domain plus `t`. -/
lemma dom_path {T : Finset (V × V)} {dom : V → ZMod (a + b)}
    (hT : ∀ e ∈ T, dom e.2 = dom e.1 + 1) {p : Fin (a + b + 1) → V} (hp : p ∈ paths T (a + b)) :
    ∀ (t : ℕ) (ht : t < a + b + 1), dom (p ⟨t, ht⟩) = dom (p 0) + t := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht
    have h := (mem_paths.mp hp) ⟨t, by omega⟩
    have hs := hT _ h
    have e1 : (⟨t, by omega⟩ : Fin (a + b)).castSucc = ⟨t, by omega⟩ := rfl
    have e2 : (⟨t, by omega⟩ : Fin (a + b)).succ = ⟨t + 1, ht⟩ := rfl
    rw [e1, e2] at hs
    rw [hs, ih (by omega), Nat.cast_succ, add_assoc]

/-- Read from `v`'s domain, the cycles through `v` with every tuple in `T` are exactly the closed
paths from `v`: the cycles satisfying `R` once so read number the closed paths from `v`
satisfying `R`. -/
theorem card_cyclesAt_filter_eq (T : Finset (V × V)) (dom : V → ZMod (a + b))
    (hT : ∀ e ∈ T, dom e.2 = dom e.1 + 1) (v : V)
    (R : (Fin (a + b + 1) → V) → Prop) [DecidablePred R] :
    ((cyclesAt T dom v).filter (fun x => R (rot x (dom v)))).card =
      ((cyc T a b).filter (fun p => p 0 = v ∧ R p)).card := by
  apply Finset.card_nbij' (fun x => rot x (dom v)) (fun p => unrot p (dom v))
  · intro x hx
    have hx' := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
    have hc := (Finset.mem_filter.mp hx'.1).2
    apply Finset.mem_coe.mpr
    beta_reduce
    rw [Finset.mem_filter, cyc, Finset.mem_filter]
    have h0 : rot x (dom v) 0 = v := by
      unfold rot
      simpa using hc.2.2
    refine ⟨⟨?_, ?_⟩, h0, hx'.2⟩
    · rw [mem_paths]
      intro t
      have h := hc.1 (dom v + ((t : ℕ) : ZMod (a + b)))
      unfold rot
      simpa [add_assoc] using h
    · rw [h0]
      unfold rot
      rw [Fin.val_last, ZMod.natCast_self, add_zero]
      exact hc.2.2.symm
  · intro p hp
    have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    have hcyc := Finset.mem_filter.mp hp'.1
    apply Finset.mem_coe.mpr
    beta_reduce
    rw [Finset.mem_filter, cyclesAt, Finset.mem_filter]
    refine ⟨⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩
    · intro s
      have ht : (s - dom v).val < a + b := ZMod.val_lt _
      have hs : s = dom v + (((s - dom v).val : ℕ) : ZMod (a + b)) := by
        rw [ZMod.natCast_zmod_val]
        abel
      have hstep := (mem_paths.mp hcyc.1) ⟨(s - dom v).val, ht⟩
      rw [hs]
      rw [unrot_add p (dom v) _ ht]
      by_cases ht1 : (s - dom v).val + 1 < a + b
      · have e1 : dom v + (((s - dom v).val : ℕ) : ZMod (a + b)) + 1 =
            dom v + (((s - dom v).val + 1 : ℕ) : ZMod (a + b)) := by
          push_cast
          ring
        rw [e1, unrot_add p (dom v) _ ht1]
        exact hstep
      · have htl : (s - dom v).val + 1 = a + b := by omega
        have e1 : dom v + (((s - dom v).val : ℕ) : ZMod (a + b)) + 1 = dom v := by
          have h0 : (((s - dom v).val + 1 : ℕ) : ZMod (a + b)) = 0 := by
            rw [htl]
            exact ZMod.natCast_self _
          push_cast at h0
          rw [add_assoc, h0, add_zero]
        rw [e1]
        have e2 : unrot p (dom v) (dom v) = p (Fin.last (a + b)) := by
          unfold unrot
          rw [← hcyc.2]
          congr 1
          ext
          simp
        rw [e2]
        have e3 : (⟨(s - dom v).val, ht⟩ : Fin (a + b)).succ = Fin.last (a + b) :=
          Fin.ext (by simp; omega)
        rw [e3] at hstep
        exact hstep
    · have hd := dom_path hT hcyc.1 ((0 - dom v).val)
        (by have := ZMod.val_lt (0 - dom v); omega)
      unfold unrot
      rw [hd, ZMod.natCast_zmod_val, hp'.2.1]
      abel
    · unfold unrot
      have e : (⟨(dom v - dom v).val, by have := ZMod.val_lt (dom v - dom v); omega⟩ :
          Fin (a + b + 1)) = 0 := Fin.ext (by simp)
      rw [e]
      exact hp'.2.1
    · rw [rot_unrot p hcyc.2]
      exact hp'.2.2
  · intro x _
    exact unrot_rot x (dom v)
  · intro p hp
    have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    exact rot_unrot p (Finset.mem_filter.mp hp'.1).2 (dom v)

omit [Fintype V] [DecidableEq V] [NeZero (a + b)] in
lemma rot_zero (x : ZMod (a + b) → V) (i : ZMod (a + b)) : rot x i 0 = x i := by
  simp [rot]

omit [Fintype V] [DecidableEq V] [NeZero (a + b)] in
lemma rot_one (x : ZMod (a + b) → V) (i : ZMod (a + b)) (h : 1 < a + b + 1) :
    rot x i ⟨1, h⟩ = x (i + 1) := by
  simp [rot]

omit [Fintype V] [DecidableEq V] [NeZero (a + b)] in
lemma rot_pred_last (x : ZMod (a + b) → V) (i : ZMod (a + b)) (h : a + b - 1 < a + b + 1)
    (hab : 0 < a + b) : rot x i ⟨a + b - 1, h⟩ = x (i - 1) := by
  unfold rot
  congr 1
  rw [Nat.cast_sub (by omega), ZMod.natCast_self]
  simp only [Nat.cast_one]
  ring

omit [Fintype V] [DecidableEq V] [NeZero (a + b)] in
lemma rot_last (x : ZMod (a + b) → V) (i : ZMod (a + b)) : rot x i (Fin.last (a + b)) = x i := by
  unfold rot
  rw [Fin.val_last, ZMod.natCast_self, add_zero]

end Rotation

end ThinCycles

namespace ChainGraph

variable {V : Type*} [LinearOrder V] [Fintype V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w) {a b : ℕ} [NeZero (a + b)]

open ThinCycles

open Classical in
/-- Product 1 at `v`: the cycles through `v` with every tuple in `T` whose tuple out of `v` is fat
at `v` number the sum, over the first value and split value, of the forward paths from `v` with a
fat first tuple times the backward paths. -/
theorem card_prod1_eq (T : Finset (V × V)) (dom : V → ZMod (a + b))
    (hT : ∀ e ∈ T, dom e.2 = dom e.1 + 1) (v : V) (ha : 0 < a) (hb : 0 < b) :
    ((cyclesAt T dom v).filter (fun x => G.FatOut (x (dom v), x (dom v + 1)))).card =
      ∑ uz : V × V, ((pathsFrom T a uz.1 uz.2).filter
          (fun f => f 0 = v ∧ G.FatOut (f 0, f ⟨1, by omega⟩))).card *
        ((pathsFrom T b uz.2 uz.1).filter (fun _ => True)).card := by
  have h1 : (1 : ℕ) < a + b + 1 := by omega
  have e1 : (cyclesAt T dom v).filter (fun x => G.FatOut (x (dom v), x (dom v + 1))) =
      (cyclesAt T dom v).filter
        (fun x => (fun p => G.FatOut (p 0, p ⟨1, h1⟩)) (rot x (dom v))) := by
    apply Finset.filter_congr
    intro x _
    simp only [rot_zero, rot_one]
  rw [e1]
  calc _ = ((cyc T a b).filter (fun p => p 0 = v ∧ G.FatOut (p 0, p ⟨1, h1⟩))).card :=
        card_cyclesAt_filter_eq T dom hT v _
    _ = ((cyc T a b).filter (fun p =>
          (fun f : Fin (a + 1) → V => f 0 = v ∧ G.FatOut (f 0, f ⟨1, by omega⟩)) (fwd a b p) ∧
            (fun _ : Fin (b + 1) → V => True) (bwd a b p))).card := by
        congr 1
        apply Finset.filter_congr
        intro p _
        simp only [and_true]
        rfl
    _ = _ := card_cyc_filter_eq T a b hb
          (fun f : Fin (a + 1) → V => f 0 = v ∧ G.FatOut (f 0, f ⟨1, by omega⟩))
          (fun _ : Fin (b + 1) → V => True)

open Classical in
/-- Product 2 at `v`: the cycles through `v` with every tuple in `T` whose tuple out of `v` is thin
at `v` and whose tuple into `v` is fat at `v` number the sum, over the first value and split value,
of the forward paths from `v` with a thin first tuple times the backward paths with a fat last
tuple. -/
theorem card_prod2_eq (T : Finset (V × V)) (dom : V → ZMod (a + b))
    (hT : ∀ e ∈ T, dom e.2 = dom e.1 + 1) (v : V) (ha : 0 < a) (hb : 0 < b) :
    ((cyclesAt T dom v).filter (fun x => ¬ G.FatOut (x (dom v), x (dom v + 1)) ∧
        G.FatIn (x (dom v - 1), x (dom v)))).card =
      ∑ uz : V × V, ((pathsFrom T a uz.1 uz.2).filter
          (fun f => f 0 = v ∧ ¬ G.FatOut (f 0, f ⟨1, by omega⟩))).card *
        ((pathsFrom T b uz.2 uz.1).filter
          (fun g => G.FatIn (g ⟨b - 1, by omega⟩, g (Fin.last b)))).card := by
  have h1 : (1 : ℕ) < a + b + 1 := by omega
  have hl : a + b - 1 < a + b + 1 := by omega
  have e1 : (cyclesAt T dom v).filter (fun x => ¬ G.FatOut (x (dom v), x (dom v + 1)) ∧
        G.FatIn (x (dom v - 1), x (dom v))) =
      (cyclesAt T dom v).filter (fun x => (fun p => ¬ G.FatOut (p 0, p ⟨1, h1⟩) ∧
        G.FatIn (p ⟨a + b - 1, hl⟩, p (Fin.last (a + b)))) (rot x (dom v))) := by
    apply Finset.filter_congr
    intro x _
    simp only [rot_zero, rot_one, rot_pred_last x (dom v) hl (by omega), rot_last]
  rw [e1]
  calc _ = ((cyc T a b).filter (fun p => p 0 = v ∧ (¬ G.FatOut (p 0, p ⟨1, h1⟩) ∧
          G.FatIn (p ⟨a + b - 1, hl⟩, p (Fin.last (a + b)))))).card :=
        card_cyclesAt_filter_eq T dom hT v _
    _ = ((cyc T a b).filter (fun p =>
          (fun f : Fin (a + 1) → V => f 0 = v ∧ ¬ G.FatOut (f 0, f ⟨1, by omega⟩)) (fwd a b p) ∧
            (fun g : Fin (b + 1) → V => G.FatIn (g ⟨b - 1, by omega⟩, g (Fin.last b)))
              (bwd a b p))).card := by
        congr 1
        apply Finset.filter_congr
        intro p _
        have eb : (bwd a b p ⟨b - 1, by omega⟩, bwd a b p (Fin.last b)) =
            (p ⟨a + b - 1, hl⟩, p (Fin.last (a + b))) := by
          unfold bwd
          congr 2
          · ext
            simp
            omega
        simp only
        rw [eb]
        constructor
        · rintro ⟨h0, hf, hi⟩
          exact ⟨⟨h0, hf⟩, hi⟩
        · rintro ⟨⟨h0, hf⟩, hi⟩
          exact ⟨h0, hf, hi⟩
    _ = _ := card_cyc_filter_eq T a b hb
          (fun f : Fin (a + 1) → V => f 0 = v ∧ ¬ G.FatOut (f 0, f ⟨1, by omega⟩))
          (fun g : Fin (b + 1) → V => G.FatIn (g ⟨b - 1, by omega⟩, g (Fin.last b)))

end ChainGraph

end BaseMonoidLattice
