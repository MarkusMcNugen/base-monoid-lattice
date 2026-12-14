/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.CheckerSize

/-!
# The split value

`tools/multi_base/multi_base_hexagon_split.py`, `split_value`, and
`docs/MULTI_BASE_LATTICE.md`, Theorem L. First, in an order `o1` on the
values of in-degree at least `θ`, each such value `u` takes the live
hexagons through its out-tuples that are thin at their far end (and, with
`nearFat`, fat at `u`) as one product with all its live in-neighbours, and
those tuples die. Then, in an order `o2` on the values of out-degree at
least `θ`, the mirror. The fat-thin order then runs on what is left with
the original runs, and the remainder on what that leaves. The value is the
sum of the checker's charges.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

variable {V : Type*} [LinearOrder V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

/-- The chain graph with another pass. -/
def withPass (P : Finset (V × V)) (hP : P ⊆ G.E) : ChainGraph V ι w :=
  { G with pass := P, pass_subset := hP }

/-- The values of in-degree at least `θ`. -/
def highIn (θ : ℕ) : Finset V := G.support.filter (fun u => θ ≤ G.indeg u)

/-- The values of out-degree at least `θ`. -/
def highOut (θ : ℕ) : Finset V := G.support.filter (fun u => θ ≤ G.outdeg u)

/-- A tuple the in-degree split takes at its first value: thin at its far
end and, with `nearFat`, fat at its near end. -/
def InTarget (nearFat : Bool) (e : V × V) : Prop :=
  ¬ G.FatIn e ∧ (nearFat = true → G.FatOut e)

/-- A tuple the out-degree split takes at its second value. -/
def OutSource (nearFat : Bool) (e : V × V) : Prop :=
  ¬ G.FatOut e ∧ (nearFat = true → G.FatIn e)

/-- The tuples the in-degree split has deleted when `u` comes in the order
`o1`: those out of a high value before `u` that it takes. -/
noncomputable def cut1 (θ : ℕ) (nearFat : Bool) (o1 : V → ℕ) (u : V) : Finset (V × V) := by
  classical
  exact G.E.filter (fun e => θ ≤ G.indeg e.1 ∧ o1 e.1 < o1 u ∧ G.InTarget nearFat e)

/-- The live tuples when the in-degree split reaches `u`. -/
noncomputable def live1 (θ : ℕ) (nearFat : Bool) (o1 : V → ℕ) (u : V) : Finset (V × V) :=
  G.E \ G.cut1 θ nearFat o1 u

/-- The forward starts `u` takes in the in-degree split. -/
noncomputable def targets1 (θ : ℕ) (nearFat : Bool) (o1 : V → ℕ) (u : V) : Finset V := by
  classical
  exact ((G.live1 θ nearFat o1 u).filter (fun e => e.1 = u ∧ G.InTarget nearFat e)).image
    Prod.snd

/-- `u`'s live in-neighbours in the in-degree split. -/
noncomputable def backs1 (θ : ℕ) (nearFat : Bool) (o1 : V → ℕ) (u : V) : Finset V :=
  ((G.live1 θ nearFat o1 u).filter (fun e => e.2 = u)).image Prod.fst

/-- The in-degree split's charge. -/
noncomputable def phase1 (θ : ℕ) (nearFat : Bool) (o1 : V → ℕ) : ℕ :=
  ∑ u ∈ G.highIn θ, productSize (G.live1 θ nearFat o1 u) (G.targets1 θ nearFat o1 u)
    (G.backs1 θ nearFat o1 u)

/-- Everything the in-degree split deletes. -/
noncomputable def cut1All (θ : ℕ) (nearFat : Bool) : Finset (V × V) := by
  classical
  exact G.E.filter (fun e => θ ≤ G.indeg e.1 ∧ G.InTarget nearFat e)

/-- The tuples the out-degree split has deleted when `u` comes in the order
`o2`. -/
noncomputable def cut2 (θ : ℕ) (nearFat : Bool) (o2 : V → ℕ) (u : V) : Finset (V × V) := by
  classical
  exact (G.E \ G.cut1All θ nearFat).filter
    (fun e => θ ≤ G.outdeg e.2 ∧ o2 e.2 < o2 u ∧ G.OutSource nearFat e)

/-- The live tuples when the out-degree split reaches `u`. -/
noncomputable def live2 (θ : ℕ) (nearFat : Bool) (o2 : V → ℕ) (u : V) : Finset (V × V) :=
  (G.E \ G.cut1All θ nearFat) \ G.cut2 θ nearFat o2 u

/-- The backward starts `u` takes in the out-degree split. -/
noncomputable def sources2 (θ : ℕ) (nearFat : Bool) (o2 : V → ℕ) (u : V) : Finset V := by
  classical
  exact ((G.live2 θ nearFat o2 u).filter (fun e => e.2 = u ∧ G.OutSource nearFat e)).image
    Prod.fst

/-- `u`'s live out-neighbours in the out-degree split. -/
noncomputable def fwds2 (θ : ℕ) (nearFat : Bool) (o2 : V → ℕ) (u : V) : Finset V :=
  ((G.live2 θ nearFat o2 u).filter (fun e => e.1 = u)).image Prod.snd

/-- The out-degree split's charge. -/
noncomputable def phase2 (θ : ℕ) (nearFat : Bool) (o2 : V → ℕ) : ℕ :=
  ∑ u ∈ G.highOut θ, productSize (G.live2 θ nearFat o2 u) (G.fwds2 θ nearFat o2 u)
    (G.sources2 θ nearFat o2 u)

/-- Everything the out-degree split deletes. -/
noncomputable def cut2All (θ : ℕ) (nearFat : Bool) : Finset (V × V) := by
  classical
  exact (G.E \ G.cut1All θ nearFat).filter (fun e => θ ≤ G.outdeg e.2 ∧ G.OutSource nearFat e)

/-- What the fat-thin order meets after the split. -/
noncomputable def splitPass (θ : ℕ) (nearFat : Bool) : Finset (V × V) :=
  (G.E \ G.cut1All θ nearFat) \ G.cut2All θ nearFat

lemma splitPass_subset (θ : ℕ) (nearFat : Bool) : G.splitPass θ nearFat ⊆ G.E :=
  fun _ he => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp he).1).1

/-- The split value: both splits, then the fat-thin order (`pos`) and the
remainder (`pos'`) on what is left. -/
noncomputable def splitValue (θ : ℕ) (nearFat : Bool) (o1 o2 pos pos' : V → ℕ) : ℕ :=
  G.phase1 θ nearFat o1 + G.phase2 θ nearFat o2 +
    (G.withPass (G.splitPass θ nearFat) (G.splitPass_subset θ nearFat)).checkerSize pos pos'

lemma phase1_le_splitValue (θ : ℕ) (nearFat : Bool) (o1 o2 pos pos' : V → ℕ) :
    G.phase1 θ nearFat o1 ≤ G.splitValue θ nearFat o1 o2 pos pos' := by
  unfold splitValue
  omega

lemma mem_live1 {θ : ℕ} {nearFat : Bool} {o1 : V → ℕ} {u : V} {e : V × V} :
    e ∈ G.live1 θ nearFat o1 u ↔
      e ∈ G.E ∧ ¬ (θ ≤ G.indeg e.1 ∧ o1 e.1 < o1 u ∧ G.InTarget nearFat e) := by
  classical
  unfold live1 cut1
  rw [Finset.mem_sdiff, Finset.mem_filter]
  constructor
  · rintro ⟨he, h⟩
    exact ⟨he, fun h' => h ⟨he, h'⟩⟩
  · rintro ⟨he, h⟩
    exact ⟨he, fun h' => h h'.2⟩

lemma mem_targets1 {θ : ℕ} {nearFat : Bool} {o1 : V → ℕ} {u y : V} :
    y ∈ G.targets1 θ nearFat o1 u ↔
      (u, y) ∈ G.live1 θ nearFat o1 u ∧ G.InTarget nearFat (u, y) := by
  classical
  unfold targets1
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨e, ⟨he, rfl, ht⟩, rfl⟩
    exact ⟨he, ht⟩
  · rintro ⟨h, ht⟩
    exact ⟨(u, y), ⟨h, rfl, ht⟩, rfl⟩

lemma mem_backs1 {θ : ℕ} {nearFat : Bool} {o1 : V → ℕ} {u x : V} :
    x ∈ G.backs1 θ nearFat o1 u ↔ (x, u) ∈ G.live1 θ nearFat o1 u := by
  unfold backs1
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨e, ⟨he, rfl⟩, rfl⟩
    exact he
  · intro h
    exact ⟨(x, u), ⟨h, rfl⟩, rfl⟩

/-- The order of a split: injective and monotone in `f` on the values it
orders. -/
def MonoOn (S : Finset V) (f o : V → ℕ) : Prop :=
  Set.InjOn o S ∧ ∀ x ∈ S, ∀ y ∈ S, o x < o y → f x ≤ f y

end ChainGraph

/-- Over the naturals every set has an order increasing in a given
function. -/
lemma exists_monoOn (S : Finset ℕ) (f : ℕ → ℕ) : ∃ o : ℕ → ℕ, ChainGraph.MonoOn S f o := by
  set B := S.sup id + 1 with hB
  have hS : ∀ x ∈ S, x < B := by
    intro x hx
    have : x ≤ S.sup id := Finset.le_sup (f := id) hx
    omega
  refine ⟨fun x => x + f x * B, ?_, ?_⟩
  · intro x hx y hy hxy
    have hx' := hS x (Finset.mem_coe.mp hx)
    have hy' := hS y (Finset.mem_coe.mp hy)
    have h := congrArg (· % B) hxy
    simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx', Nat.mod_eq_of_lt hy'] at h
    exact h
  · intro x hx y hy hxy
    simp only at hxy
    by_contra h
    have hlt : f y < f x := not_le.mp h
    have hy' := hS y hy
    have h1 : (f y + 1) * B ≤ f x * B := Nat.mul_le_mul_right B hlt
    rw [Nat.add_mul, one_mul] at h1
    omega

end BaseMonoidLattice
