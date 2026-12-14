/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.ClusterRows

/-!
# R19: a greedy keying per value or per rest start is not `O(w^2 N)`

`docs/MULTI_BASE_LATTICE.md`, refutation R19. The value keyed per value (mode 'mixed' of
`startkey_value` in `tools/multi_base/multi_base_hexagon_startkey.py`) and the value keyed per rest
start (mode 'perstart') choose, at each value's turn, a keying of its rest starts by pricing the
nodes it would add against those already shared: per value the cheapest uniform keying, per rest
start a pass from it that accepts only cheaper keyings. Either choice costs at most what uniform
joint keying would add there. On R8's subset closers with each meeting value reached from three
hubs and each value of the fourth domain feeding one closer, opposite-rest is the cheap keying
overall, its B contents shared by every alpha once built, but no alpha builds them: while none
exists, keying any closer opposite-wise adds the closer's B contents at every hub, more than joint
keying adds in all. So every alpha keys its closers start-wise or jointly, and each such alpha
adds a node of its own closer set at every meeting value.

`KNode`, `kNodes`, `kCost` and `kStore` transcribe the checker's join on a value's backward side
(`split_frontier` and `keyed_join`) under any keying of its rest starts, with the price that
`cheaper_keying` and `cheaper_assignment` compare. `Content`, `made` and `cost` model the nodes an
alpha adds at its turn under a keying `σ` of its closers (`0` start, `1` opposite, `2` joint), and
`lockIn` is the theorem there: along any run where each alpha's choice costs at most joint keying,
no alpha keys a closer opposite-wise and every alpha pays at least `H r (2 k + 1)`. On the family,
in any order non-increasing in degree, the join's nodes at each alpha's turn are the model's
translated by `tr` (`kNodes_alpha`) and the nodes shared before it are the earlier alphas'
(`kStore_alpha`), so the checker's price there is the model's cost (`kCost_alpha`).
`keyed_not_quadratic` is the refutation.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

/-- A node the value keyed per rest start adds on a value's backward side, by content: the
checker's `split_frontier` and `keyed_join` (`tools/multi_base/multi_base_hexagon_startkey.py`).
`P u S` is the frontier node of `u` with the starts `S` it reaches there; `Rs z s H` the R node of
start-keyed rest start `s` at meeting value `z`, holding the values `H` between them; `Ro H` an
opposite-keyed rest start's R node, keyed by `H` alone; `U z C` meeting value `z`'s node, with
frontier entries `(false, u, S)` and rest entries `(true, s, H)`; `B C` an opposite-keyed rest
start's pairs `(z, H)` at one two-step value; `G y CU CB` the join at two-step value `y`, holding
its meeting values' U contents and its opposite-keyed rest starts' B contents. -/
inductive KNode (V : Type*) where
  | P (u : V) (S : Finset V)
  | Rs (z s : V) (H : Finset V)
  | Ro (H : Finset V)
  | U (z : V) (C : Finset (Bool × V × Finset V))
  | B (C : Finset (V × Finset V))
  | G (y : V) (CU : Finset (V × Finset (Bool × V × Finset V)))
      (CB : Finset (V × Finset (V × Finset V)))
  deriving DecidableEq

/-- A node's entries. -/
def KNode.size {V : Type*} : KNode V → ℕ
  | .P _ S => S.card
  | .Rs _ _ H => H.card
  | .Ro H => H.card
  | .U _ C => C.card
  | .B C => C.card
  | .G _ CU CB => CU.card + CB.card

namespace ChainGraph

variable {V : Type*} [LinearOrder V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

/-- `v`'s starts over `A`: the sources of its in-tuples. -/
def starts (A : Finset (V × V)) (v : V) : Finset V := (A.filter (fun e => e.2 = v)).image Prod.fst

/-- The values after `x` over `A`. -/
def succs (A : Finset (V × V)) (x : V) : Finset V := (A.filter (fun e => e.1 = x)).image Prod.snd

lemma mem_starts {A : Finset (V × V)} {v s : V} : s ∈ starts A v ↔ (s, v) ∈ A := by
  unfold starts
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨e, ⟨he, h⟩, rfl⟩
    have : e = (e.1, v) := Prod.ext rfl h
    rwa [this] at he
  · intro h
    exact ⟨(s, v), ⟨h, rfl⟩, rfl⟩

lemma mem_succs {A : Finset (V × V)} {x y : V} : y ∈ succs A x ↔ (x, y) ∈ A := by
  unfold succs
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨e, ⟨he, h⟩, rfl⟩
    have : e = (x, e.2) := Prod.ext h rfl
    rwa [this] at he
  · intro h
    exact ⟨(x, y), ⟨h, rfl⟩, rfl⟩

lemma mem_fwdMeet_iff {A : Finset (V × V)} {v z : V} :
    z ∈ G.fwdMeet A v ↔ ∃ y ∈ G.fwdTwo A v, (y, z) ∈ A := by
  unfold fwdMeet fwdTwo
  exact mem_fwd1

/-- A forward two-step value is two tuples on. -/
lemma of_mem_fwdTwo {A : Finset (V × V)} {v y2 : V} (h : y2 ∈ G.fwdTwo A v) :
    ∃ y1, (v, y1) ∈ A ∧ (y1, y2) ∈ A := by
  classical
  unfold fwdTwo at h
  obtain ⟨y1, hy1, h12⟩ := mem_fwd1.mp h
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy1
  obtain ⟨heA, he1, -⟩ := Finset.mem_filter.mp he
  refine ⟨e.2, ?_, h12⟩
  have he' : e = (v, e.2) := Prod.ext he1 rfl
  rw [← he']
  exact heA

/-- The rest starts a keying `σ` keeps apart from the frontier: all but those keyed jointly. The
keyings are `0` start, `1` opposite and `2` joint. -/
noncomputable def kept (A : Finset (V × V)) (v : V) (σ : V → ℕ) : Finset V :=
  (G.restStarts A v).filter (fun s => σ s ≠ 2)

/-- The kept rest starts not keyed start-wise, which `keyed_join` keys opposite-wise. -/
noncomputable def opp (A : Finset (V × V)) (v : V) (σ : V → ℕ) : Finset V :=
  (G.kept A v σ).filter (fun s => σ s ≠ 0)

/-- The starts `u` reaches on the frontier: the starts not kept apart that it feeds, and the kept
ones it feeds by a tuple fat at `u`. -/
noncomputable def reach (A : Finset (V × V)) (v : V) (σ : V → ℕ) (u : V) : Finset V := by
  classical
  exact ((starts A v \ G.kept A v σ).filter (fun s => (u, s) ∈ A)) ∪
    (G.kept A v σ).filter (fun s => (u, s) ∈ A ∧ G.FatOut (u, s))

/-- `U(z)`: a frontier entry per value after `z` that reaches a start on the frontier, and a rest
entry per start-keyed rest start whose R node at `z` is not empty. -/
noncomputable def uCont (A : Finset (V × V)) (v : V) (σ : V → ℕ) (z : V) :
    Finset (Bool × V × Finset V) := by
  classical
  exact ((succs A z).filter (fun u => (G.reach A v σ u).Nonempty)).image
      (fun u => (false, u, G.reach A v σ u)) ∪
    ((G.kept A v σ).filter (fun s => σ s = 0 ∧ (G.rIn A z s).Nonempty)).image
      (fun s => (true, s, G.rIn A z s))

/-- The join at two-step value `y`: its meeting values' nonempty U contents. -/
noncomputable def gU (A : Finset (V × V)) (v : V) (σ : V → ℕ) (y : V) :
    Finset (V × Finset (Bool × V × Finset V)) := by
  classical
  exact ((succs A y).filter (fun z => (G.uCont A v σ z).Nonempty)).image
    (fun z => (z, G.uCont A v σ z))

/-- The join at two-step value `y`: its opposite-keyed rest starts' nonempty B contents. -/
noncomputable def gB (A : Finset (V × V)) (v : V) (σ : V → ℕ) (y : V) :
    Finset (V × Finset (V × Finset V)) := by
  classical
  exact ((G.opp A v σ).filter (fun s => (G.bnode A y s).Nonempty)).image
    (fun s => (s, G.bnode A y s))

/-- The frontier nodes. -/
noncomputable def kP (A : Finset (V × V)) (v : V) (σ : V → ℕ) : Finset (KNode V) := by
  classical
  exact ((A.image Prod.fst).filter (fun u => (G.reach A v σ u).Nonempty)).image
    (fun u => KNode.P u (G.reach A v σ u))

/-- The start-keyed R nodes. -/
noncomputable def kRs (A : Finset (V × V)) (v : V) (σ : V → ℕ) : Finset (KNode V) := by
  classical
  exact ((G.fwdMeet A v ×ˢ (G.kept A v σ).filter (fun s => σ s = 0)).filter
    (fun p => (G.rIn A p.1 p.2).Nonempty)).image (fun p => KNode.Rs p.1 p.2 (G.rIn A p.1 p.2))

/-- The opposite-keyed R nodes. -/
noncomputable def kRo (A : Finset (V × V)) (v : V) (σ : V → ℕ) : Finset (KNode V) := by
  classical
  exact ((G.fwdMeet A v ×ˢ G.opp A v σ).filter (fun p => (G.rIn A p.1 p.2).Nonempty)).image
    (fun p => KNode.Ro (G.rIn A p.1 p.2))

/-- The U nodes. -/
noncomputable def kU (A : Finset (V × V)) (v : V) (σ : V → ℕ) : Finset (KNode V) := by
  classical
  exact ((G.fwdMeet A v).filter (fun z => (G.uCont A v σ z).Nonempty)).image
    (fun z => KNode.U z (G.uCont A v σ z))

/-- The B nodes. -/
noncomputable def kB (A : Finset (V × V)) (v : V) (σ : V → ℕ) : Finset (KNode V) := by
  classical
  exact ((G.fwdTwo A v ×ˢ G.opp A v σ).filter (fun p => (G.bnode A p.1 p.2).Nonempty)).image
    (fun p => KNode.B (G.bnode A p.1 p.2))

/-- The joins. -/
noncomputable def kG (A : Finset (V × V)) (v : V) (σ : V → ℕ) : Finset (KNode V) := by
  classical
  exact ((G.fwdTwo A v).filter (fun y => (G.gU A v σ y).Nonempty ∨ (G.gB A v σ y).Nonempty)).image
    (fun y => KNode.G y (G.gU A v σ y) (G.gB A v σ y))

/-- The nodes the value keyed per rest start adds at `v`'s turn on its backward side under the
keying `σ` of its rest starts, over the live tuples `A`: none unless `v` has an out-tuple fat at
`v` and a start. -/
noncomputable def kNodes (A : Finset (V × V)) (v : V) (σ : V → ℕ) : Finset (KNode V) := by
  classical
  exact if (A.filter (fun e => e.1 = v ∧ G.FatOut e)).Nonempty ∧ (starts A v).Nonempty then
    (G.kU A v σ ∪ G.kG A v σ) ∪ (G.kB A v σ ∪ ((G.kP A v σ ∪ G.kRs A v σ) ∪ G.kRo A v σ))
  else ∅

/-- A value with an out-tuple fat at it and a start adds all six kinds of node. -/
lemma kNodes_of {A : Finset (V × V)} {v y : V} (σ : V → ℕ) (hy : (v, y) ∈ A)
    (hf : G.FatOut (v, y)) (hs : (starts A v).Nonempty) :
    G.kNodes A v σ =
      (G.kU A v σ ∪ G.kG A v σ) ∪ (G.kB A v σ ∪ ((G.kP A v σ ∪ G.kRs A v σ) ∪ G.kRo A v σ)) := by
  classical
  unfold kNodes
  split_ifs with hc
  · rfl
  · exact (hc ⟨⟨(v, y), Finset.mem_filter.mpr ⟨hy, rfl, hf⟩⟩, hs⟩).elim

/-- What `v`'s keying `σ` adds over the nodes `St` already shared, one plus two per entry for each
new node: the price `cheaper_keying` and `cheaper_assignment` compare. -/
noncomputable def kCost (St : Finset (KNode V)) (A : Finset (V × V)) (v : V) (σ : V → ℕ) : ℕ :=
  ∑ x ∈ G.kNodes A v σ \ St, (1 + 2 * x.size)

/-- The nodes shared before `v`'s turn in the order `pos`: every value `u` before it has added its
backward side's nodes under its keying `σ u`, over the tuples live at its turn. -/
noncomputable def kStore (pos : V → ℕ) (σ : V → V → ℕ) (v : V) : Finset (KNode V) :=
  (G.support.filter (fun u => pos u < pos v)).biUnion
    (fun u => G.kNodes (G.liveAt pos (pos u)) u (σ u))

end ChainGraph

namespace LockIn

/-- A node an alpha adds, by kind: `U z T` meeting value `z`'s node with entries `T` (keying,
closer); `G h T O` the join at hub `h`, holding the meeting values' nodes with entries `T` and the
B nodes of the closers `O`; `B h c` the node of hub `h`'s pairs for closer `c`; `P b c` the
frontier node of block `b`'s value for closer `c`; `Rs z c` and `Ro b c` the start-keyed and the
opposite-rest `R` nodes. -/
inductive Content where
  | U (z : ℕ) (T : Finset (ℕ × ℕ))
  | G (h : ℕ) (T : Finset (ℕ × ℕ)) (O : Finset ℕ)
  | B (h c : ℕ)
  | P (b c : ℕ)
  | Rs (z c : ℕ)
  | Ro (b c : ℕ)
  deriving DecidableEq

/-- The entries closer set `S` puts in each meeting value's node under `σ`: the closers not keyed
opposite-wise, with their keying. -/
def ents (σ : ℕ → ℕ) (S : Finset ℕ) : Finset (ℕ × ℕ) :=
  (S.filter (fun c => σ c ≠ 1)).image (fun c => (σ c, c))

/-- The closers keyed opposite-wise. -/
def ops (σ : ℕ → ℕ) (S : Finset ℕ) : Finset ℕ := S.filter (fun c => σ c = 1)

variable (H r : ℕ) (succ : ℕ → Finset ℕ)

/-- A node's entries. -/
def size : Content → ℕ
  | .U _ T => T.card
  | .G h T O => (if T.Nonempty then (succ h).card else 0) + O.card
  | .B h _ => (succ h).card
  | .P _ _ => 1
  | .Rs _ _ => 1
  | .Ro _ _ => 1

/-- The nodes an alpha with closers `S` adds under `σ`, over `H` hubs and blocks and `H r` meeting
values. -/
def made (σ : ℕ → ℕ) (S : Finset ℕ) : Finset Content :=
  ((if (ents σ S).Nonempty then (range (H * r)).image (fun z => Content.U z (ents σ S)) else ∅) ∪
    (range H).image (fun h => Content.G h (ents σ S) (ops σ S))) ∪
  (((range H ×ˢ ops σ S).image (fun x => Content.B x.1 x.2)) ∪
    (((range H ×ˢ S.filter (fun c => σ c = 2)).image (fun x => Content.P x.1 x.2) ∪
      (range (H * r) ×ˢ S.filter (fun c => σ c = 0)).image (fun x => Content.Rs x.1 x.2)) ∪
      (range H ×ˢ ops σ S).image (fun x => Content.Ro x.1 x.2)))

/-- What the alpha's choice adds against the nodes `St` already shared: one plus two per entry for
each new node. -/
def cost (St : Finset Content) (σ : ℕ → ℕ) (S : Finset ℕ) : ℕ :=
  ∑ x ∈ made H r σ S \ St, (1 + 2 * size succ x)

/-- Joint keying. -/
def joint : ℕ → ℕ := fun _ => 2

lemma card_ents {σ : ℕ → ℕ} {S : Finset ℕ} :
    (ents σ S).card = S.card - (ops σ S).card := by
  unfold ents ops
  rw [Finset.card_image_of_injective _ (fun c c' h => (Prod.mk.injEq _ _ _ _ ▸ h).2)]
  have := Finset.card_filter_add_card_filter_not (s := S) (fun c => σ c = 1)
  simp only [ne_eq] at this ⊢
  omega

lemma ents_snd {σ : ℕ → ℕ} {S : Finset ℕ} (h : ops σ S = ∅) : (ents σ S).image Prod.snd = S := by
  unfold ents
  rw [Finset.image_image]
  have h1 : S.filter (fun c => σ c ≠ 1) = S := by
    apply Finset.filter_true_of_mem
    intro c hc h2
    have : c ∈ ops σ S := Finset.mem_filter.mpr ⟨hc, h2⟩
    rw [h] at this
    exact absurd this (Finset.notMem_empty c)
  rw [h1]
  exact Finset.image_id'

lemma mem_made {σ : ℕ → ℕ} {S : Finset ℕ} {x : Content} (hx : x ∈ made H r σ S) :
    (∃ z, x = Content.U z (ents σ S)) ∨ (∃ h, x = Content.G h (ents σ S) (ops σ S)) ∨
    (∃ h c, c ∈ ops σ S ∧ x = Content.B h c) ∨ (∃ b c, x = Content.P b c) ∨
    (∃ z c, x = Content.Rs z c) ∨ (∃ b c, c ∈ ops σ S ∧ x = Content.Ro b c) := by
  unfold made at hx
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product] at hx
  rcases hx with (h1 | ⟨h, -, rfl⟩) | (⟨⟨h, c⟩, ⟨-, hc⟩, rfl⟩ |
      ((⟨⟨b, c⟩, -, rfl⟩ | ⟨⟨z, c⟩, -, rfl⟩) | ⟨⟨b, c⟩, ⟨-, hc⟩, rfl⟩))
  · split_ifs at h1 with hne
    · obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp h1
      exact Or.inl ⟨z, rfl⟩
    · exact absurd h1 (Finset.notMem_empty x)
  · exact Or.inr (Or.inl ⟨h, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h, c, hc, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b, c, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨z, c, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨b, c, hc, rfl⟩))))

lemma sum_union_le' {s t : Finset Content} (f : Content → ℕ) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  omega

lemma sum_uPart (T : Finset (ℕ × ℕ)) :
    ∑ x ∈ (range (H * r)).image (fun z => Content.U z T), (1 + 2 * size succ x) =
      H * r * (1 + 2 * T.card) := by
  rw [Finset.sum_image (fun a _ b _ h => (Content.U.inj h).1)]
  simp only [size, Finset.sum_const, Finset.card_range, smul_eq_mul]

lemma sum_gPart (T : Finset (ℕ × ℕ)) (O : Finset ℕ) :
    ∑ x ∈ (range H).image (fun h => Content.G h T O), (1 + 2 * size succ x) =
      ∑ h ∈ range H, (1 + 2 * ((if T.Nonempty then (succ h).card else 0) + O.card)) := by
  rw [Finset.sum_image (fun a _ b _ h => (Content.G.inj h).1)]
  rfl

lemma sum_bPart (O : Finset ℕ) :
    ∑ x ∈ (range H ×ˢ O).image (fun x => Content.B x.1 x.2), (1 + 2 * size succ x) =
      O.card * ∑ h ∈ range H, (1 + 2 * (succ h).card) := by
  rw [Finset.sum_image (fun a _ b _ h => Prod.ext (Content.B.inj h).1 (Content.B.inj h).2)]
  rw [Finset.sum_product, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  simp only [size, Finset.sum_const, smul_eq_mul]

lemma sum_pPart (J : Finset ℕ) :
    ∑ x ∈ (range H ×ˢ J).image (fun x => Content.P x.1 x.2), (1 + 2 * size succ x) =
      3 * (H * J.card) := by
  rw [Finset.sum_image (fun a _ b _ h => Prod.ext (Content.P.inj h).1 (Content.P.inj h).2)]
  simp only [size, Finset.sum_const, Finset.card_product, Finset.card_range, smul_eq_mul]
  ring

/-- Joint keying adds at most a node of every closer at every meeting value, a join at every hub,
and a frontier node per block and closer. -/
lemma cost_joint_le (St : Finset Content) {S : Finset ℕ} (hS : S.Nonempty) :
    cost H r succ St joint S ≤ H * r * (1 + 2 * S.card) + ∑ h ∈ range H, (1 + 2 * (succ h).card) +
      3 * (H * S.card) := by
  have hops : ops joint S = ∅ := by
    unfold ops joint
    simp
  have hents : (ents joint S).card = S.card := by
    rw [card_ents, hops, Finset.card_empty, Nat.sub_zero]
  have hne : (ents joint S).Nonempty := by
    rw [← Finset.card_pos, hents]
    exact Finset.card_pos.mpr hS
  have hJ : S.filter (fun c => joint c = 2) = S := Finset.filter_true_of_mem (fun _ _ => rfl)
  have h0 : S.filter (fun c => joint c = 0) = ∅ := by
    unfold joint
    simp
  unfold cost
  refine (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
    (fun _ _ _ => Nat.zero_le _)).trans ?_
  unfold made
  simp only [hne, ↓reduceIte]
  rw [hops, hJ, h0, Finset.product_empty, Finset.product_empty, Finset.image_empty,
    Finset.image_empty, Finset.image_empty, Finset.empty_union, Finset.union_empty,
    Finset.union_empty]
  refine (sum_union_le' _).trans ?_
  refine (Nat.add_le_add_right (sum_union_le' _) _).trans ?_
  rw [sum_uPart, sum_gPart, sum_pPart, hents]
  simp only [hne, ↓reduceIte, Finset.card_empty, Nat.add_zero, le_refl]

/-- What an alpha's choice holds against the nodes already shared, when no B node exists yet,
every node `U` already shared names `k` closers, and no join already shared holds a B node. -/
def Clean (St : Finset Content) (k : ℕ) : Prop :=
  (∀ h c, Content.B h c ∉ St) ∧ (∀ z T, Content.U z T ∈ St → T.card = k) ∧
    (∀ h T O, Content.G h T O ∈ St → O = ∅)

/-- Keying a closer opposite-wise while no B node exists costs more than joint keying, when every
meeting value is reached from at least two hubs on average and `2 r > 3 k`. -/
lemma cost_ops_gt {St : Finset Content} {k : ℕ} (hSt : Clean St k) {σ : ℕ → ℕ} {S : Finset ℕ}
    (hk : S.card = k) (hk3 : 3 ≤ k) (hH : 1 ≤ H) (hr : 3 * k < 2 * r)
    (hsucc : 2 * (H * r) ≤ ∑ h ∈ range H, (succ h).card) (hops : (ops σ S).Nonempty) :
    H * r * (1 + 2 * S.card) + ∑ h ∈ range H, (1 + 2 * (succ h).card) + 3 * (H * S.card) <
      cost H r succ St σ S := by
  classical
  obtain ⟨hB, hU, hG⟩ := hSt
  set t := (ops σ S).card with ht
  have ht1 : 1 ≤ t := Finset.card_pos.mpr hops
  have htk : t ≤ k := hk ▸ Finset.card_le_card (Finset.filter_subset _ _)
  have he : (ents σ S).card = k - t := by rw [card_ents, hk]
  set s := ∑ h ∈ range H, (succ h).card with hs
  have hsum1 : ∑ h ∈ range H, (1 + 2 * (succ h).card) = H + 2 * s := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, hs]
  set Gp := (range H).image (fun h => Content.G h (ents σ S) (ops σ S)) with hGp
  set Bp := (range H ×ˢ ops σ S).image (fun x => Content.B x.1 x.2) with hBp
  have hGnew : ∀ x ∈ Gp, x ∉ St := by
    intro x hx hxS
    obtain ⟨h, -, rfl⟩ := Finset.mem_image.mp hx
    have := hG _ _ _ hxS
    rw [this] at hops
    exact Finset.not_nonempty_empty hops
  have hBnew : ∀ x ∈ Bp, x ∉ St := by
    intro x hx hxS
    obtain ⟨⟨h, c⟩, -, rfl⟩ := Finset.mem_image.mp hx
    exact hB h c hxS
  have hdisj : Disjoint Gp Bp := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨h, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨⟨h', c⟩, -, hh⟩ := Finset.mem_image.mp hx'
    cases hh
  have hsubM : Gp ∪ Bp ⊆ made H r σ S := by
    intro x hx
    unfold made
    rcases Finset.mem_union.mp hx with h1 | h1
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h1)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ h1)
  have hsumB : ∑ x ∈ Bp, (1 + 2 * size succ x) = t * (H + 2 * s) := by
    rw [hBp, sum_bPart, hsum1]
  rcases Nat.eq_zero_or_pos (k - t) with hz | hpos
  · -- every closer is keyed opposite-wise
    have hne : ¬ (ents σ S).Nonempty := by
      rw [← Finset.card_pos, he, hz]
      exact lt_irrefl 0
    have hsumG : ∑ x ∈ Gp, (1 + 2 * size succ x) = H * (1 + 2 * t) := by
      rw [hGp, sum_gPart]
      simp only [hne, ↓reduceIte, Nat.zero_add, Finset.sum_const, Finset.card_range, smul_eq_mul,
        ← ht]
    have hlow : ∑ x ∈ Gp ∪ Bp, (1 + 2 * size succ x) ≤ cost H r succ St σ S := by
      unfold cost
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨hsubM hx, ?_⟩
      rcases Finset.mem_union.mp hx with h1 | h1
      · exact hGnew x h1
      · exact hBnew x h1
    rw [Finset.sum_union hdisj, hsumG, hsumB] at hlow
    rw [hsum1, hk]
    have htk' : t = k := by omega
    rw [htk'] at hlow
    have hX : 1 ≤ H * r := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hY1 : 3 * s ≤ s * k := by nlinarith
    have hY2 : 2 * (H * r) * k ≤ s * k := Nat.mul_le_mul_right k hsucc
    have hZ : 3 * (H * r) ≤ H * r * k := by nlinarith
    nlinarith [hlow, hY1, hY2, hZ, hX]
  · -- some closer keeps a node entry
    have hne : (ents σ S).Nonempty := by
      rw [← Finset.card_pos, he]
      exact hpos
    set Up := (range (H * r)).image (fun z => Content.U z (ents σ S)) with hUp
    have hUnew : ∀ x ∈ Up, x ∉ St := by
      intro x hx hxS
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hx
      have := hU _ _ hxS
      omega
    have hdisj2 : Disjoint Up (Gp ∪ Bp) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hx
      rcases Finset.mem_union.mp hx' with h1 | h1
      · obtain ⟨h, -, hh⟩ := Finset.mem_image.mp h1
        cases hh
      · obtain ⟨⟨h, c⟩, -, hh⟩ := Finset.mem_image.mp h1
        cases hh
    have hsubU : Up ⊆ made H r σ S := by
      intro x hx
      unfold made
      simp only [hne, ↓reduceIte]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
    have hlow : ∑ x ∈ Up ∪ (Gp ∪ Bp), (1 + 2 * size succ x) ≤ cost H r succ St σ S := by
      unfold cost
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
      intro x hx
      rcases Finset.mem_union.mp hx with h1 | h1
      · exact Finset.mem_sdiff.mpr ⟨hsubU h1, hUnew x h1⟩
      · refine Finset.mem_sdiff.mpr ⟨hsubM h1, ?_⟩
        rcases Finset.mem_union.mp h1 with h2 | h2
        · exact hGnew x h2
        · exact hBnew x h2
    have hsumG : ∑ x ∈ Gp, (1 + 2 * size succ x) = H + 2 * s + 2 * (H * t) := by
      rw [hGp, sum_gPart]
      simp only [hne, ↓reduceIte]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one, ← hs, ← ht]
      ring
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj, hUp, sum_uPart, he, hsumG,
      hsumB] at hlow
    rw [hsum1, hk]
    have h2 : 2 * (H * r) * t ≤ s * t := Nat.mul_le_mul_right _ hsucc
    have e1 : (k - t) + t = k := by omega
    have e2 : H * r * (1 + 2 * k) = H * r * (1 + 2 * (k - t)) + 2 * (H * r) * t := by
      conv_lhs => rw [← e1]
      ring
    have h5 : 3 * (H * k) < 2 * (H * r) := by
      have := Nat.mul_lt_mul_of_pos_left hr (show 0 < H by omega)
      nlinarith
    have h6 : 2 * (H * r) ≤ 2 * (H * r) * t := Nat.le_mul_of_pos_right _ (by omega)
    rw [e2]
    nlinarith [hlow, h2, h5, h6]

/-- With no closer keyed opposite-wise, the alpha adds a node of its own closer set at every
meeting value when no node already shared names that set. -/
lemma cost_ge {St : Finset Content} {σ : ℕ → ℕ} {S : Finset ℕ} {k : ℕ} (hk : S.card = k)
    (hops : ops σ S = ∅) (hS : S.Nonempty)
    (hU : ∀ z T, Content.U z T ∈ St → T.image Prod.snd ≠ S) :
    H * r * (1 + 2 * k) ≤ cost H r succ St σ S := by
  classical
  have he : (ents σ S).card = k := by rw [card_ents, hops, Finset.card_empty, Nat.sub_zero, hk]
  have hne : (ents σ S).Nonempty := by
    rw [← Finset.card_pos, he, ← hk]
    exact Finset.card_pos.mpr hS
  calc H * r * (1 + 2 * k) =
        ∑ x ∈ (range (H * r)).image (fun z => Content.U z (ents σ S)), (1 + 2 * size succ x) := by
        rw [sum_uPart, he]
    _ ≤ _ := by
        unfold cost
        apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
        intro x hx
        obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hx
        refine Finset.mem_sdiff.mpr ⟨?_, fun hxS => hU _ _ hxS (ents_snd hops)⟩
        unfold made
        simp only [hne, ↓reduceIte]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)

/-- The nodes the alphas `j < n` before alpha `i` in the processing order `p` have added. -/
def store (n : ℕ) (p : ℕ → ℕ) (Sq : ℕ → Finset ℕ) (σq : ℕ → ℕ → ℕ) (i : ℕ) : Finset Content :=
  ((range n).filter (fun j => p j < p i)).biUnion (fun j => made H r (σq j) (Sq j))

/-- Lock-in: along a run of `n` alphas in the order `p`, with distinct closer sets of `k ≥ 3`
closers, where each alpha's choice adds at most what joint keying would, no alpha keys a closer
opposite-wise and each adds at least `H r (2 k + 1)`, when the hubs reach every meeting value twice
on average and `2 r > 3 k`. -/
theorem lockIn {n k : ℕ} (p : ℕ → ℕ) (Sq : ℕ → Finset ℕ) (σq : ℕ → ℕ → ℕ)
    (hcard : ∀ i < n, (Sq i).card = k) (hinj : ∀ i < n, ∀ j < n, Sq i = Sq j → i = j)
    (hk3 : 3 ≤ k) (hH : 1 ≤ H) (hr : 3 * k < 2 * r)
    (hsucc : 2 * (H * r) ≤ ∑ h ∈ range H, (succ h).card)
    (hgreedy : ∀ i < n, cost H r succ (store H r n p Sq σq i) (σq i) (Sq i) ≤
      cost H r succ (store H r n p Sq σq i) joint (Sq i)) :
    ∀ i < n, ops (σq i) (Sq i) = ∅ ∧
      H * r * (1 + 2 * k) ≤ cost H r succ (store H r n p Sq σq i) (σq i) (Sq i) := by
  suffices hm : ∀ m, ∀ i < n, p i = m → ops (σq i) (Sq i) = ∅ ∧
      H * r * (1 + 2 * k) ≤ cost H r succ (store H r n p Sq σq i) (σq i) (Sq i) from
    fun i hi => hm (p i) i hi rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i hi hpi
    have hprev : ∀ j < n, p j < p i → ops (σq j) (Sq j) = ∅ :=
      fun j hj hji => (ih (p j) (by omega) j hj rfl).1
    have hSne : (Sq i).Nonempty := by
      rw [← Finset.card_pos, hcard i hi]
      omega
    have hmem : ∀ x ∈ store H r n p Sq σq i,
        ∃ j < n, p j < p i ∧ x ∈ made H r (σq j) (Sq j) := by
      intro x hx
      obtain ⟨j, hj, hx⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨hj, hji⟩ := Finset.mem_filter.mp hj
      exact ⟨j, Finset.mem_range.mp hj, hji, hx⟩
    have hclean : Clean (store H r n p Sq σq i) k := by
      refine ⟨fun h c hx => ?_, fun z T hx => ?_, fun h T O hx => ?_⟩
      · obtain ⟨j, hj, hji, hx⟩ := hmem _ hx
        rcases mem_made H r hx with ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, c', hc, -⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩ |
            ⟨_, c', hc, -⟩
        · cases he
        · cases he
        · rw [hprev j hj hji] at hc
          exact Finset.notMem_empty _ hc
        · cases he
        · cases he
        · rw [hprev j hj hji] at hc
          exact Finset.notMem_empty _ hc
      · obtain ⟨j, hj, hji, hx⟩ := hmem _ hx
        rcases mem_made H r hx with ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩ |
            ⟨_, _, _, he⟩
        · cases he
          rw [card_ents, hprev j hj hji, Finset.card_empty, Nat.sub_zero]
          exact hcard j hj
        all_goals cases he
      · obtain ⟨j, hj, hji, hx⟩ := hmem _ hx
        rcases mem_made H r hx with ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩ |
            ⟨_, _, _, he⟩
        · cases he
        · cases he
          exact hprev j hj hji
        all_goals cases he
    have hUsets : ∀ z T, Content.U z T ∈ store H r n p Sq σq i → T.image Prod.snd ≠ Sq i := by
      intro z T hx
      obtain ⟨j, hj, hji, hx⟩ := hmem _ hx
      rcases mem_made H r hx with ⟨_, he⟩ | ⟨_, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, he⟩ | ⟨_, _, he⟩ |
          ⟨_, _, _, he⟩
      · cases he
        rw [ents_snd (hprev j hj hji)]
        intro hij
        have hji' := hinj j hj i hi hij
        subst hji'
        exact lt_irrefl _ hji
      all_goals cases he
    have hops : ops (σq i) (Sq i) = ∅ := by
      by_contra hne
      have hlt := cost_ops_gt H r succ hclean (hcard i hi) hk3 hH hr hsucc
        (Finset.nonempty_iff_ne_empty.mpr hne)
      have hle := cost_joint_le H r succ (store H r n p Sq σq i) hSne
      have := hgreedy i hi
      omega
    exact ⟨hops, cost_ge H r succ (hcard i hi) hops hSne hUsets⟩

/-! ### The family -/

open SixDomains SubsetClosers ChainGraph

/-- The hubs, and the blocks of `r` meeting values. -/
def Hb (k : ℕ) : ℕ := 2 * k * (2 * k)

/-- A degree no value outside the alphas' domain exceeds. -/
def top (k M r : ℕ) : ℕ := 2 * M + 3 * r + Hb k + 2 * k + 2

/-- An alpha's padding run. -/
def pad (k M r : ℕ) : ℕ := top k M r + 1

/-- Hub `h`'s meeting values: the blocks `h`, `h - 1` and `h - 2`. -/
def band (r h : ℕ) : Finset ℕ :=
  (((range 3).filter (fun j => j ≤ h)) ×ˢ range r).image (fun x => (h - x.1) * r + x.2)

/-- Relation `i` of the lock-in family: R8's subset closers with each meeting value reached from
three hubs and each value of the fourth domain feeding one closer. -/
def rel (k M r : ℕ) : ℕ → Finset (ℕ × ℕ)
  | 0 => ((range M ×ˢ range (2 * k)) ×ˢ range 2).image
        (fun x => (x.1.1, 2 * (x.1.2 * M + x.1.1) + x.2)) ∪
      (range M ×ˢ range (pad k M r)).image (fun x => (x.1, 4 * k * M + x.1 * pad k M r + x.2))
  | 1 => (((range (2 * k) ×ˢ range M) ×ˢ range 2) ×ˢ range (2 * k)).image
      (fun x => (2 * (x.1.1.1 * M + x.1.1.2) + x.1.2, x.1.1.1 * (2 * k) + x.2))
  | 2 => ((range (Hb k)).biUnion (fun h => (band r h).image (fun z => (h, z))))
  | 3 => ((range (Hb k) ×ˢ range r) ×ˢ range (2 * k)).image
      (fun x => (x.1.1 * r + x.1.2, x.1.1 * (2 * k) + x.2))
  | 4 => (range (Hb k) ×ˢ range (2 * k)).image (fun x => (x.1 * (2 * k) + x.2, x.2))
  | 5 => (range M ×ˢ range k).image (fun x => (closer x.1 x.2, x.1)) ∪
      (range (2 * k)).image (fun j => (j, M + j))
  | _ => ∅

variable {k M r : ℕ}

lemma mem_band {h z : ℕ} : z ∈ band r h ↔ ∃ j u, (j < 3 ∧ j ≤ h) ∧ u < r ∧ (h - j) * r + u = z := by
  unfold band
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_filter, Finset.mem_range,
    Prod.exists]
  constructor
  · rintro ⟨j, u, ⟨⟨hj, hjh⟩, hu⟩, rfl⟩
    exact ⟨j, u, ⟨hj, hjh⟩, hu, rfl⟩
  · rintro ⟨j, u, ⟨hj, hjh⟩, hu, rfl⟩
    exact ⟨j, u, ⟨⟨hj, hjh⟩, hu⟩, rfl⟩

lemma mem_rel0 {t : ℕ × ℕ} : t ∈ rel k M r 0 ↔
    (∃ a c e, ((a < M ∧ c < 2 * k) ∧ e < 2) ∧ (a, 2 * (c * M + a) + e) = t) ∨
    (∃ a p, (a < M ∧ p < pad k M r) ∧ (a, 4 * k * M + a * pad k M r + p) = t) := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel1 {t : ℕ × ℕ} : t ∈ rel k M r 1 ↔
    ∃ c a e c2, (((c < 2 * k ∧ a < M) ∧ e < 2) ∧ c2 < 2 * k) ∧
      (2 * (c * M + a) + e, c * (2 * k) + c2) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel2 {t : ℕ × ℕ} : t ∈ rel k M r 2 ↔ t.1 < Hb k ∧ t.2 ∈ band r t.1 := by
  simp only [rel, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨h, hh, z, hz, rfl⟩
    exact ⟨hh, hz⟩
  · intro ⟨hh, hz⟩
    exact ⟨t.1, hh, t.2, hz, rfl⟩

lemma mem_rel3 {t : ℕ × ℕ} : t ∈ rel k M r 3 ↔
    ∃ h u c, ((h < Hb k ∧ u < r) ∧ c < 2 * k) ∧ (h * r + u, h * (2 * k) + c) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel4 {t : ℕ × ℕ} : t ∈ rel k M r 4 ↔
    ∃ b c, (b < Hb k ∧ c < 2 * k) ∧ (b * (2 * k) + c, c) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel5 {t : ℕ × ℕ} : t ∈ rel k M r 5 ↔
    (∃ a i, (a < M ∧ i < k) ∧ (closer a i, a) = t) ∨ (∃ j < 2 * k, (j, M + j) = t) := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

/-- The chains: R8's, with a hub tuple by the hub's residue mod 3 and a tuple of the fourth domain
by its closer. -/
def ch (k M _r : ℕ) : ℕ → ℕ × ℕ → Fin (2 * k + 1)
  | 0, t => if t.2 < 4 * k * M then ClosedWalker.fin (2 * k + 1) (t.2 / 2 / M)
      else ClosedWalker.fin (2 * k + 1) (2 * k)
  | 1, t => ClosedWalker.fin (2 * k + 1) (t.2 % (2 * k))
  | 2, t => ClosedWalker.fin (2 * k + 1) (t.1 % 3)
  | 3, t => ClosedWalker.fin (2 * k + 1) (t.2 % (2 * k))
  | 4, t => ClosedWalker.fin (2 * k + 1) t.2
  | 5, t => ClosedWalker.fin (2 * k + 1) t.1
  | _, _ => ClosedWalker.fin (2 * k + 1) 0

lemma ch0 {a c e : ℕ} (ha : a < M) (hc : c < 2 * k) (he : e < 2) :
    ch k M r 0 (a, 2 * (c * M + a) + e) = ClosedWalker.fin (2 * k + 1) c := by
  have h1 : (c + 1) * M ≤ 2 * k * M := Nat.mul_le_mul_right M (by omega)
  have h2 : 2 * (c * M + a) + e < 4 * k * M := by nlinarith
  simp only [ch, h2, ↓reduceIte]
  congr 1
  have h3 : (2 * (c * M + a) + e) / 2 = c * M + a := by omega
  rw [h3, radix_div ha]

lemma ch0_pad {a p : ℕ} :
    ch k M r 0 (a, 4 * k * M + a * pad k M r + p) = ClosedWalker.fin (2 * k + 1) (2 * k) := by
  have h1 : ¬ (4 * k * M + a * pad k M r + p < 4 * k * M) := by omega
  simp only [ch, h1, ↓reduceIte]

lemma ch1 {x c c2 : ℕ} (hc2 : c2 < 2 * k) :
    ch k M r 1 (x, c * (2 * k) + c2) = ClosedWalker.fin (2 * k + 1) c2 := by
  simp only [ch]
  rw [radix_mod hc2]

lemma ch3 {x h c : ℕ} (hc : c < 2 * k) :
    ch k M r 3 (x, h * (2 * k) + c) = ClosedWalker.fin (2 * k + 1) c := by
  simp only [ch]
  rw [radix_mod hc]

lemma band_lt {h z : ℕ} (hz : z ∈ band r h) : z < (h + 1) * r := by
  obtain ⟨j, u, -, hu, rfl⟩ := mem_band.mp hz
  have e1 : (h - j + 1) * r = (h - j) * r + r := Nat.succ_mul _ _
  have e2 : (h - j + 1) * r ≤ (h + 1) * r := Nat.mul_le_mul_right r (by omega)
  omega

lemma band_ge {h z : ℕ} (hz : z ∈ band r h) : (h - 2) * r ≤ z := by
  obtain ⟨j, u, ⟨hj, -⟩, -, rfl⟩ := mem_band.mp hz
  have := Nat.mul_le_mul_right r (show h - 2 ≤ h - j by omega)
  omega

lemma ch_chain (k M r : ℕ) :
    ∀ i < 6, ∀ t ∈ rel k M r i, ∀ t' ∈ rel k M r i, ch k M r i t = ch k M r i t' →
      Comparable t t' := by
  intro i hi t ht t' ht' h
  unfold Comparable
  interval_cases i
  · rcases mem_rel0.mp ht with ⟨a, c, e, ⟨⟨ha, hc⟩, he⟩, rfl⟩ | ⟨a, p, ⟨ha, hp⟩, rfl⟩ <;>
      rcases mem_rel0.mp ht' with ⟨a', c', e', ⟨⟨ha', hc'⟩, he'⟩, rfl⟩ | ⟨a', p', ⟨ha', hp'⟩, rfl⟩
    · rw [ch0 ha hc he, ch0 ha' hc' he'] at h
      have hcc := ClosedWalker.fin_inj (by omega) (by omega) h
      subst hcc
      dsimp only
      omega
    · rw [ch0 ha hc he, ch0_pad] at h
      have := ClosedWalker.fin_inj (by omega) (by omega) h
      omega
    · rw [ch0_pad, ch0 ha' hc' he'] at h
      have := ClosedWalker.fin_inj (by omega) (by omega) h
      omega
    · dsimp only
      rcases lt_trichotomy a a' with h1 | rfl | h1
      · exact Or.inl ⟨h1.le, by have := radix_lt (b' := p') hp h1; omega⟩
      · omega
      · exact Or.inr ⟨h1.le, by have := radix_lt (b' := p) hp' h1; omega⟩
  · obtain ⟨c, a, e, c2, ⟨⟨⟨hc, ha⟩, he⟩, hc2⟩, rfl⟩ := mem_rel1.mp ht
    obtain ⟨c', a', e', c2', ⟨⟨⟨hc', ha'⟩, he'⟩, hc2'⟩, rfl⟩ := mem_rel1.mp ht'
    rw [ch1 hc2, ch1 hc2'] at h
    have hcc := ClosedWalker.fin_inj (by omega) (by omega) h
    subst hcc
    dsimp only
    rcases lt_trichotomy c c' with h1 | rfl | h1
    · have h2 := radix_lt (b' := a') ha h1
      have h3 : c * (2 * k) < c' * (2 * k) := Nat.mul_lt_mul_of_pos_right h1 (by omega)
      exact Or.inl ⟨by omega, by omega⟩
    · omega
    · have h2 := radix_lt (b' := a) ha' h1
      have h3 : c' * (2 * k) < c * (2 * k) := Nat.mul_lt_mul_of_pos_right h1 (by omega)
      exact Or.inr ⟨by omega, by omega⟩
  · obtain ⟨hh, hz⟩ := mem_rel2.mp ht
    obtain ⟨-, hz'⟩ := mem_rel2.mp ht'
    have hk : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0
        simp [Hb] at hh
      · exact h0
    have h' : ClosedWalker.fin (2 * k + 1) (t.1 % 3) = ClosedWalker.fin (2 * k + 1) (t'.1 % 3) := h
    have hmod := ClosedWalker.fin_inj (by have := Nat.mod_lt t.1 (show 0 < 3 by norm_num); omega)
      (by have := Nat.mod_lt t'.1 (show 0 < 3 by norm_num); omega) h'
    rcases lt_trichotomy t.1 t'.1 with h1 | h1 | h1
    · have h2 := ClusterRows.add_le_of_mod_eq hmod h1
      have h3 := band_lt hz
      have h4 := band_ge hz'
      have h5 := Nat.mul_le_mul_right r (show t.1 + 1 ≤ t'.1 - 2 by omega)
      exact Or.inl ⟨h1.le, by omega⟩
    · rcases le_total t.2 t'.2 with h2 | h2
      · exact Or.inl ⟨h1.le, h2⟩
      · exact Or.inr ⟨h1.ge, h2⟩
    · have h2 := ClusterRows.add_le_of_mod_eq hmod.symm h1
      have h3 := band_lt hz'
      have h4 := band_ge hz
      have h5 := Nat.mul_le_mul_right r (show t'.1 + 1 ≤ t.1 - 2 by omega)
      exact Or.inr ⟨h1.le, by omega⟩
  · obtain ⟨h0, u, c, ⟨⟨-, hu⟩, hc⟩, rfl⟩ := mem_rel3.mp ht
    obtain ⟨h0', u', c', ⟨⟨-, hu'⟩, hc'⟩, rfl⟩ := mem_rel3.mp ht'
    rw [ch3 hc, ch3 hc'] at h
    have hcc := ClosedWalker.fin_inj (by omega) (by omega) h
    subst hcc
    dsimp only
    rcases lt_trichotomy h0 h0' with h1 | rfl | h1
    · have h3 : h0 * (2 * k) < h0' * (2 * k) := Nat.mul_lt_mul_of_pos_right h1 (by omega)
      exact Or.inl ⟨(radix_lt (b' := u') hu h1).le, by omega⟩
    · omega
    · have h3 : h0' * (2 * k) < h0 * (2 * k) := Nat.mul_lt_mul_of_pos_right h1 (by omega)
      exact Or.inr ⟨(radix_lt (b' := u) hu' h1).le, by omega⟩
  · obtain ⟨b, c, ⟨-, hc⟩, rfl⟩ := mem_rel4.mp ht
    obtain ⟨b', c', ⟨-, hc'⟩, rfl⟩ := mem_rel4.mp ht'
    have h' : ClosedWalker.fin (2 * k + 1) c = ClosedWalker.fin (2 * k + 1) c' := h
    have hcc := ClosedWalker.fin_inj (by omega) (by omega) h'
    subst hcc
    dsimp only
    rcases le_total b b' with h1 | h1
    · exact Or.inl ⟨by nlinarith, le_refl _⟩
    · exact Or.inr ⟨by nlinarith, le_refl _⟩
  · have hlt : ∀ s ∈ rel k M r 5, s.1 < 2 * k := by
      intro s hs
      rcases mem_rel5.mp hs with ⟨a, i, ⟨-, hi⟩, rfl⟩ | ⟨j, hj, rfl⟩
      · exact closer_lt hi
      · exact hj
    have h' : ClosedWalker.fin (2 * k + 1) t.1 = ClosedWalker.fin (2 * k + 1) t'.1 := h
    have hjj := ClosedWalker.fin_inj (by have := hlt t ht; omega)
      (by have := hlt t' ht'; omega) h'
    rcases le_total t.2 t'.2 with h1 | h1
    · exact Or.inl ⟨hjj.le, h1⟩
    · exact Or.inr ⟨hjj.ge, h1⟩

/-- The lock-in family as a chain graph with `2 k + 1` chains. -/
abbrev graph (k M r : ℕ) : ChainGraph ℕ ℕ (2 * k + 1) :=
  SixDomains.graph (ch k M r) (ch_chain k M r)

/-- `N`: the six relations' sizes summed, at most. -/
theorem card_N_le : (graph k M r).E.card ≤ M * (2 * k) * 2 + M * pad k M r +
    2 * k * M * 2 * (2 * k) + Hb k * (3 * r) + Hb k * r * (2 * k) + Hb k * (2 * k) +
    (M * k + 2 * k) := by
  change (E (rel k M r)).card ≤ _
  rw [card_E]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  have hb : ∀ h, (band r h).card ≤ 3 * r := by
    intro h
    unfold band
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_range]
    exact Nat.mul_le_mul_right r ((Finset.card_filter_le _ _).trans (Finset.card_range 3).le)
  have c0 : (rel k M r 0).card ≤ M * (2 * k) * 2 + M * pad k M r := by
    simp only [rel]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_) <;>
    exact Finset.card_image_le.trans (le_of_eq (by simp only [Finset.card_product,
      Finset.card_range]))
  have c1 : (rel k M r 1).card ≤ 2 * k * M * 2 * (2 * k) := by
    simp only [rel]
    exact Finset.card_image_le.trans (le_of_eq (by simp only [Finset.card_product,
      Finset.card_range]))
  have c2 : (rel k M r 2).card ≤ Hb k * (3 * r) := by
    simp only [rel]
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ h ∈ range (Hb k), ((band r h).image (fun z => (h, z))).card ≤
        ∑ _h ∈ range (Hb k), 3 * r :=
          Finset.sum_le_sum (fun h _ => Finset.card_image_le.trans (hb h))
      _ = Hb k * (3 * r) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have c3 : (rel k M r 3).card ≤ Hb k * r * (2 * k) := by
    simp only [rel]
    exact Finset.card_image_le.trans (le_of_eq (by simp only [Finset.card_product,
      Finset.card_range]))
  have c4 : (rel k M r 4).card ≤ Hb k * (2 * k) := by
    simp only [rel]
    exact Finset.card_image_le.trans (le_of_eq (by simp only [Finset.card_product,
      Finset.card_range]))
  have c5 : (rel k M r 5).card ≤ M * k + 2 * k := by
    simp only [rel]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · exact Finset.card_image_le.trans (le_of_eq (by simp only [Finset.card_product,
        Finset.card_range]))
    · exact Finset.card_image_le.trans (Finset.card_range _).le
  omega

/-- From the third hub on, each hub reaches three whole blocks. -/
lemma card_band {h : ℕ} (hh : 2 ≤ h) : (band r h).card = 3 * r := by
  unfold band
  have hf : (range 3).filter (fun j => j ≤ h) = range 3 :=
    Finset.filter_true_of_mem (fun j hj => by have := Finset.mem_range.mp hj; omega)
  rw [hf, Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
  intro x hx y hy hxy
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
  obtain ⟨h1, h2⟩ := radix_inj hx.2 hy.2 hxy
  exact Prod.ext (by omega) h2

/-- Over the hubs, the bands hold at least twice the meeting values. -/
lemma sum_band_ge (hH : 6 ≤ Hb k) : 2 * (Hb k * r) ≤ ∑ h ∈ range (Hb k), (band r h).card := by
  have hI : (range (Hb k)).filter (fun h => 2 ≤ h) = Finset.Ico 2 (Hb k) := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  calc 2 * (Hb k * r) ≤ (Hb k - 2) * (3 * r) := by
        have : 2 * Hb k ≤ 3 * (Hb k - 2) := by omega
        nlinarith
    _ = ∑ h ∈ (range (Hb k)).filter (fun h => 2 ≤ h), 3 * r := by
        rw [Finset.sum_const, hI, Nat.card_Ico, smul_eq_mul]
    _ = ∑ h ∈ (range (Hb k)).filter (fun h => 2 ≤ h), (band r h).card := by
        apply Finset.sum_congr rfl
        intro h hh
        exact (card_band (Finset.mem_filter.mp hh).2).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => Nat.zero_le _)

lemma mem_band_self {h u : ℕ} (hu : u < r) : h * r + u ∈ band r h :=
  mem_band.mpr ⟨0, u, ⟨by norm_num, Nat.zero_le _⟩, hu, by rw [Nat.sub_zero]⟩

lemma band_nonempty (hr : 0 < r) (h : ℕ) : (band r h).Nonempty := ⟨_, mem_band_self (u := 0) hr⟩

/-- A hub's band lies in the blocks below `Hb k`. -/
lemma band_div_lt {h z : ℕ} (hh : h < Hb k) (hz : z ∈ band r h) : z / r < Hb k := by
  have h1 := band_lt hz
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · subst h0
      simp at h1
    · exact h0
  rw [Nat.div_lt_iff_lt_mul hr]
  calc z < (h + 1) * r := h1
    _ ≤ Hb k * r := Nat.mul_le_mul_right r hh

lemma t0 {a c e : ℕ} (ha : a < M) (hc : c < 2 * k) (he : e < 2) :
    (6 * a, 6 * (2 * (c * M + a) + e) + 1) ∈ (graph k M r).E := by
  change _ ∈ E (rel k M r)
  simpa using mem_E_of (R := rel k M r) (i := 0) (a := a) (b := 2 * (c * M + a) + e)
    (by norm_num) (mem_rel0.mpr (Or.inl ⟨a, c, e, ⟨⟨ha, hc⟩, he⟩, rfl⟩))

lemma t1 {c a e c2 : ℕ} (hc : c < 2 * k) (ha : a < M) (he : e < 2) (hc2 : c2 < 2 * k) :
    (6 * (2 * (c * M + a) + e) + 1, 6 * (c * (2 * k) + c2) + 2) ∈ (graph k M r).E := by
  change _ ∈ E (rel k M r)
  simpa using mem_E_of (R := rel k M r) (i := 1) (a := 2 * (c * M + a) + e)
    (b := c * (2 * k) + c2) (by norm_num)
    (mem_rel1.mpr ⟨c, a, e, c2, ⟨⟨⟨hc, ha⟩, he⟩, hc2⟩, rfl⟩)

lemma t2 {h z : ℕ} (hh : h < Hb k) (hz : z ∈ band r h) :
    (6 * h + 2, 6 * z + 3) ∈ (graph k M r).E := by
  change _ ∈ E (rel k M r)
  simpa using mem_E_of (R := rel k M r) (i := 2) (a := h) (b := z) (by norm_num)
    (mem_rel2.mpr ⟨hh, hz⟩)

lemma t3 {b u c : ℕ} (hb : b < Hb k) (hu : u < r) (hc : c < 2 * k) :
    (6 * (b * r + u) + 3, 6 * (b * (2 * k) + c) + 4) ∈ (graph k M r).E := by
  change _ ∈ E (rel k M r)
  simpa using mem_E_of (R := rel k M r) (i := 3) (a := b * r + u) (b := b * (2 * k) + c)
    (by norm_num) (mem_rel3.mpr ⟨b, u, c, ⟨⟨hb, hu⟩, hc⟩, rfl⟩)

lemma t4 {b c : ℕ} (hb : b < Hb k) (hc : c < 2 * k) :
    (6 * (b * (2 * k) + c) + 4, 6 * c + 5) ∈ (graph k M r).E := by
  change _ ∈ E (rel k M r)
  simpa using mem_E_of (R := rel k M r) (i := 4) (a := b * (2 * k) + c) (b := c) (by norm_num)
    (mem_rel4.mpr ⟨b, c, ⟨hb, hc⟩, rfl⟩)

lemma t5 {a i : ℕ} (ha : a < M) (hi : i < k) :
    (6 * closer a i + 5, 6 * a) ∈ (graph k M r).E := by
  change _ ∈ E (rel k M r)
  simpa using mem_E_of (R := rel k M r) (i := 5) (a := closer a i) (b := a) (by norm_num)
    (mem_rel5.mpr (Or.inl ⟨a, i, ⟨ha, hi⟩, rfl⟩))

lemma t5d {j : ℕ} (hj : j < 2 * k) : (6 * j + 5, 6 * (M + j)) ∈ (graph k M r).E := by
  change _ ∈ E (rel k M r)
  simpa using mem_E_of (R := rel k M r) (i := 5) (a := j) (b := M + j) (by norm_num)
    (mem_rel5.mpr (Or.inr ⟨j, hj, rfl⟩))

lemma k0 {a c e : ℕ} (ha : a < M) (hc : c < 2 * k) (he : e < 2) :
    (graph k M r).chainOf (6 * a, 6 * (2 * (c * M + a) + e) + 1) =
      ClosedWalker.fin (2 * k + 1) c := by
  rw [chainOf_eq]
  have h1 : 6 * a % 6 = 0 := by omega
  have h2 : 6 * a / 6 = a := by omega
  have h3 : (6 * (2 * (c * M + a) + e) + 1) / 6 = 2 * (c * M + a) + e := by omega
  simp only [h1, h2, h3]
  exact ch0 ha hc he

lemma k4 {q j : ℕ} :
    (graph k M r).chainOf (6 * q + 4, 6 * j + 5) = ClosedWalker.fin (2 * k + 1) j := by
  rw [chainOf_eq]
  have h1 : (6 * q + 4) % 6 = 4 := by omega
  have h2 : (6 * q + 4) / 6 = q := by omega
  have h3 : (6 * j + 5) / 6 = j := by omega
  simp only [h1, h2, h3]
  rfl

lemma k5 {a i : ℕ} :
    (graph k M r).chainOf (6 * closer a i + 5, 6 * a) =
      ClosedWalker.fin (2 * k + 1) (closer a i) := by
  rw [chainOf_eq]
  have h1 : (6 * closer a i + 5) % 6 = 5 := by omega
  have h2 : (6 * closer a i + 5) / 6 = closer a i := by omega
  have h3 : 6 * a / 6 = a := by omega
  simp only [h1, h2, h3]
  rfl

lemma k5d {j : ℕ} :
    (graph k M r).chainOf (6 * j + 5, 6 * (M + j)) = ClosedWalker.fin (2 * k + 1) j := by
  rw [chainOf_eq]
  have h1 : (6 * j + 5) % 6 = 5 := by omega
  have h2 : (6 * j + 5) / 6 = j := by omega
  have h3 : 6 * (M + j) / 6 = M + j := by omega
  simp only [h1, h2, h3]
  rfl

section Degrees

lemma out1 (y : ℕ) : ((rel k M r 1).filter (fun t => t.1 = y)).card ≤ 2 * k := by
  have hsub : (rel k M r 1).filter (fun t => t.1 = y) ⊆
      (range (2 * k)).image (fun c2 => (y, y / 2 / M * (2 * k) + c2)) := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨c, a, e, c2, ⟨⟨⟨-, ha⟩, he⟩, hc2⟩, rfl⟩ := mem_rel1.mp ht
    dsimp only at h1
    subst h1
    refine Finset.mem_image.mpr ⟨c2, Finset.mem_range.mpr hc2, ?_⟩
    have h2 : (2 * (c * M + a) + e) / 2 = c * M + a := by omega
    rw [h2, radix_div ha]
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range (2 * k)).card := Finset.card_image_le
    _ = 2 * k := Finset.card_range _

lemma in1 (y : ℕ) : ((rel k M r 0).filter (fun t => t.2 = y)).card ≤ 2 := by
  have hsub : (rel k M r 0).filter (fun t => t.2 = y) ⊆
      {(y / 2 % M, y), ((y - 4 * k * M) / pad k M r, y)} := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    rcases mem_rel0.mp ht with ⟨a, c, e, ⟨⟨ha, -⟩, he⟩, rfl⟩ | ⟨a, p, ⟨-, hp⟩, rfl⟩
    · dsimp only at h1
      subst h1
      refine Finset.mem_insert.mpr (Or.inl (Prod.ext ?_ rfl))
      dsimp only
      have h2 : (2 * (c * M + a) + e) / 2 = c * M + a := by omega
      rw [h2, radix_mod ha]
    · dsimp only at h1
      subst h1
      refine Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Prod.ext ?_ rfl)))
      dsimp only
      have h2 : 4 * k * M + a * pad k M r + p - 4 * k * M = a * pad k M r + p := by omega
      rw [h2, radix_div hp]
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

lemma out2 (h : ℕ) : ((rel k M r 2).filter (fun t => t.1 = h)).card ≤ 3 * r := by
  have hsub : (rel k M r 2).filter (fun t => t.1 = h) ⊆ (band r h).image (fun z => (h, z)) := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨-, hz⟩ := mem_rel2.mp ht
    rw [h1] at hz
    exact Finset.mem_image.mpr ⟨t.2, hz, Prod.ext h1.symm rfl⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (band r h).card := Finset.card_image_le
    _ ≤ (((range 3).filter (fun j => j ≤ h)) ×ˢ range r).card := Finset.card_image_le
    _ ≤ 3 * r := by
        rw [Finset.card_product, Finset.card_range]
        exact Nat.mul_le_mul_right r ((Finset.card_filter_le _ _).trans (Finset.card_range 3).le)

lemma in2 (h : ℕ) : ((rel k M r 1).filter (fun t => t.2 = h)).card ≤ 2 * M := by
  have hsub : (rel k M r 1).filter (fun t => t.2 = h) ⊆
      (range M ×ˢ range 2).image (fun x => (2 * (h / (2 * k) * M + x.1) + x.2, h)) := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨c, a, e, c2, ⟨⟨⟨-, ha⟩, he⟩, hc2⟩, rfl⟩ := mem_rel1.mp ht
    dsimp only at h1
    subst h1
    refine Finset.mem_image.mpr ⟨(a, e), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr ha, Finset.mem_range.mpr he⟩, ?_⟩
    dsimp only
    rw [radix_div hc2]
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range M ×ˢ range 2).card := Finset.card_image_le
    _ = 2 * M := by rw [Finset.card_product, Finset.card_range, Finset.card_range, Nat.mul_comm]

lemma out3 (z : ℕ) : ((rel k M r 3).filter (fun t => t.1 = z)).card ≤ 2 * k := by
  have hsub : (rel k M r 3).filter (fun t => t.1 = z) ⊆
      (range (2 * k)).image (fun c => (z, z / r * (2 * k) + c)) := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨h0, u, c, ⟨⟨-, hu⟩, hc⟩, rfl⟩ := mem_rel3.mp ht
    dsimp only at h1
    subst h1
    refine Finset.mem_image.mpr ⟨c, Finset.mem_range.mpr hc, ?_⟩
    rw [radix_div hu]
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range (2 * k)).card := Finset.card_image_le
    _ = 2 * k := Finset.card_range _

lemma in3 (z : ℕ) : ((rel k M r 2).filter (fun t => t.2 = z)).card ≤ 3 := by
  have hsub : (rel k M r 2).filter (fun t => t.2 = z) ⊆
      (range 3).image (fun j => (z / r + j, z)) := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨-, hz⟩ := mem_rel2.mp ht
    obtain ⟨j, u, ⟨hj, hjh⟩, hu, he⟩ := mem_band.mp hz
    refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, Prod.ext ?_ h1.symm⟩
    dsimp only
    rw [← h1, ← he, radix_div hu]
    omega
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range 3).card := Finset.card_image_le
    _ = 3 := Finset.card_range _

lemma out4 (q : ℕ) : ((rel k M r 4).filter (fun t => t.1 = q)).card ≤ 1 := by
  have hsub : (rel k M r 4).filter (fun t => t.1 = q) ⊆ {(q, q % (2 * k))} := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨b, c, ⟨-, hc⟩, rfl⟩ := mem_rel4.mp ht
    dsimp only at h1
    subst h1
    refine Finset.mem_singleton.mpr (Prod.ext rfl ?_)
    dsimp only
    rw [radix_mod hc]
  exact (Finset.card_le_card hsub).trans (Finset.card_singleton _).le

lemma in4 (q : ℕ) : ((rel k M r 3).filter (fun t => t.2 = q)).card ≤ r := by
  have hsub : (rel k M r 3).filter (fun t => t.2 = q) ⊆
      (range r).image (fun u => (q / (2 * k) * r + u, q)) := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨h0, u, c, ⟨⟨-, hu⟩, hc⟩, rfl⟩ := mem_rel3.mp ht
    dsimp only at h1
    subst h1
    refine Finset.mem_image.mpr ⟨u, Finset.mem_range.mpr hu, ?_⟩
    rw [radix_div hc]
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range r).card := Finset.card_image_le
    _ = r := Finset.card_range _

lemma out5 (j : ℕ) : ((rel k M r 5).filter (fun t => t.1 = j)).card ≤ M + 1 := by
  have hsub : (rel k M r 5).filter (fun t => t.1 = j) ⊆
      (range M).image (fun a => (j, a)) ∪ {(j, M + j)} := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    rcases mem_rel5.mp ht with ⟨a, i, ⟨ha, -⟩, rfl⟩ | ⟨j', -, rfl⟩
    · dsimp only at h1
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨a, Finset.mem_range.mpr ha, Prod.ext h1.symm rfl⟩)
    · dsimp only at h1
      subst h1
      exact Finset.mem_union_right _ (Finset.mem_singleton.mpr rfl)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le ((range M).image (fun a => (j, a))) {(j, M + j)}
  have h3 : ((range M).image (fun a => (j, a))).card ≤ M :=
    Finset.card_image_le.trans (Finset.card_range M).le
  rw [Finset.card_singleton] at h2
  omega

lemma in5 (j : ℕ) : ((rel k M r 4).filter (fun t => t.2 = j)).card ≤ Hb k := by
  have hsub : (rel k M r 4).filter (fun t => t.2 = j) ⊆
      (range (Hb k)).image (fun b => (b * (2 * k) + j, j)) := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨b, c, ⟨hb, -⟩, rfl⟩ := mem_rel4.mp ht
    dsimp only at h1
    subst h1
    exact Finset.mem_image.mpr ⟨b, Finset.mem_range.mpr hb, rfl⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range (Hb k)).card := Finset.card_image_le
    _ = Hb k := Finset.card_range _

lemma in0 (x : ℕ) (hx : M ≤ x) : ((rel k M r 5).filter (fun t => t.2 = x)).card ≤ 1 := by
  have hsub : (rel k M r 5).filter (fun t => t.2 = x) ⊆ {(x - M, x)} := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    rcases mem_rel5.mp ht with ⟨a, i, ⟨ha, -⟩, rfl⟩ | ⟨j, -, rfl⟩
    · dsimp only at h1
      omega
    · dsimp only at h1
      subst h1
      exact Finset.mem_singleton.mpr (Prod.ext (by dsimp only; omega) rfl)
  exact (Finset.card_le_card hsub).trans (Finset.card_singleton _).le

lemma out0 (x : ℕ) (hx : M ≤ x) : ((rel k M r 0).filter (fun t => t.1 = x)) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro t ht
  obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
  rcases mem_rel0.mp ht with ⟨a, c, e, ⟨⟨ha, -⟩, -⟩, rfl⟩ | ⟨a, p, ⟨ha, -⟩, rfl⟩
  · dsimp only at h1
    omega
  · dsimp only at h1
    omega

/-- Every value other than the alphas has degree at most `top`. -/
lemma deg_le (hk : 0 < k) {v : ℕ} (hv : v % 6 ≠ 0 ∨ M ≤ v / 6) :
    (graph k M r).deg v ≤ top k M r := by
  unfold ChainGraph.deg
  rw [outdeg_eq, indeg_eq]
  have hHb : 1 ≤ Hb k := by unfold Hb; nlinarith
  unfold top
  rcases Nat.eq_zero_or_pos (v % 6) with h0 | h0
  · have hM : M ≤ v / 6 := by omega
    rw [h0]
    simp only [Nat.reduceMod, Nat.zero_add]
    rw [out0 (k := k) (M := M) (r := r) (v / 6) hM, Finset.card_empty]
    have := in0 (k := k) (M := M) (r := r) (v / 6) hM
    omega
  · have h6 : v % 6 = 1 ∨ v % 6 = 2 ∨ v % 6 = 3 ∨ v % 6 = 4 ∨ v % 6 = 5 := by omega
    rcases h6 with h | h | h | h | h <;> rw [h] <;> simp only [Nat.reduceAdd, Nat.reduceMod]
    · have h1 := out1 (k := k) (M := M) (r := r) (v / 6)
      have h2 := in1 (k := k) (M := M) (r := r) (v / 6)
      omega
    · have h1 := out2 (k := k) (M := M) (r := r) (v / 6)
      have h2 := in2 (k := k) (M := M) (r := r) (v / 6)
      omega
    · have h1 := out3 (k := k) (M := M) (r := r) (v / 6)
      have h2 := in3 (k := k) (M := M) (r := r) (v / 6)
      omega
    · have h1 := out4 (k := k) (M := M) (r := r) (v / 6)
      have h2 := in4 (k := k) (M := M) (r := r) (v / 6)
      omega
    · have h1 := out5 (k := k) (M := M) (r := r) (v / 6)
      have h2 := in5 (k := k) (M := M) (r := r) (v / 6)
      omega

/-- An alpha's padding alone lifts its degree past `top`. -/
lemma deg_alpha {a : ℕ} (ha : a < M) : top k M r < (graph k M r).deg (6 * a) := by
  have hsub : (range (pad k M r)).image (fun p => (a, 4 * k * M + a * pad k M r + p)) ⊆
      (rel k M r 0).filter (fun t => t.1 = a) := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_filter.mpr
      ⟨mem_rel0.mpr (Or.inr ⟨a, p, ⟨ha, Finset.mem_range.mp hp⟩, rfl⟩), rfl⟩
  have hinj : Function.Injective (fun p => (a, 4 * k * M + a * pad k M r + p)) := by
    intro p p' h
    simp only [Prod.mk.injEq] at h
    omega
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at h1
  unfold ChainGraph.deg
  rw [outdeg_eq]
  have h6 : 6 * a % 6 = 0 := by omega
  have h7 : 6 * a / 6 = a := by omega
  rw [h6, h7]
  unfold pad at h1
  omega

end Degrees

/-- A closer's value: `6 c + 5` for `c < 2 k`. -/
def IsCloser (k s : ℕ) : Prop := s % 6 = 5 ∧ s / 6 < 2 * k

lemma isCloser_of_mem_S {a s : ℕ} (hs : s ∈ S k a) : IsCloser k s := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
  have := closer_lt (a := a) (Finset.mem_range.mp hi)
  constructor <;> omega

/-- The fourth-domain value between block `b` and closer value `s`. -/
def x4 (k b s : ℕ) : ℕ := 6 * (b * (2 * k) + s / 6) + 4

/-- Hub `h`'s B node for closer value `s`: each meeting value of its band with its R node, the
fourth-domain value between them. -/
def bCont (k r h s : ℕ) : Finset (ℕ × Finset ℕ) :=
  (band r h).image (fun z => (6 * z + 3, {x4 k (z / r) s}))

/-- A U entry at meeting value `z`: a start-keyed closer's rest entry, or a jointly keyed closer's
frontier entry. -/
def uEnt (k r z : ℕ) (e : ℕ × ℕ) : Bool × ℕ × Finset ℕ :=
  if e.1 = 0 then (true, e.2, {x4 k (z / r) e.2}) else (false, x4 k (z / r) e.2, {e.2})

/-- The checker's node for each model node: meeting value `z` is `6 z + 3`, hub `h` is `6 h + 2`,
and a closer is named by its value. -/
def tr (k r : ℕ) : Content → KNode ℕ
  | .U z T => .U (6 * z + 3) (T.image (uEnt k r z))
  | .G h T O => .G (6 * h + 2)
      (if T.Nonempty then (band r h).image (fun z => (6 * z + 3, T.image (uEnt k r z))) else ∅)
      (O.image (fun c => (c, bCont k r h c)))
  | .B h c => .B (bCont k r h c)
  | .P b c => .P (x4 k b c) {c}
  | .Rs z c => .Rs (6 * z + 3) c {x4 k (z / r) c}
  | .Ro b c => .Ro {x4 k b c}

/-- A U entry keyed start-wise or jointly, naming a closer. -/
def GoodEnt (k : ℕ) (e : ℕ × ℕ) : Prop := (e.1 = 0 ∨ e.1 = 2) ∧ IsCloser k e.2

/-- The model nodes an alpha adds: every closer named is a closer's value, every U entry keyed
start-wise or jointly. -/
def Good (k : ℕ) : Content → Prop
  | .U _ T => ∀ e ∈ T, GoodEnt k e
  | .G _ T O => (∀ e ∈ T, GoodEnt k e) ∧ ∀ c ∈ O, IsCloser k c
  | .B _ c => IsCloser k c
  | .P _ c => IsCloser k c
  | .Rs _ c => IsCloser k c
  | .Ro _ c => IsCloser k c

lemma x4_inj {b b' s s' : ℕ} (hs : IsCloser k s) (hs' : IsCloser k s')
    (h : x4 k b s = x4 k b' s') : b = b' ∧ s = s' := by
  unfold x4 at h
  obtain ⟨h1, h2⟩ := radix_inj hs.2 hs'.2 (show b * (2 * k) + s / 6 = b' * (2 * k) + s' / 6 by
    omega)
  have := hs.1
  have := hs'.1
  exact ⟨h1, by omega⟩

lemma uEnt_inj {z : ℕ} {e e' : ℕ × ℕ} (he : e.1 = 0 ∨ e.1 = 2) (he' : e'.1 = 0 ∨ e'.1 = 2)
    (h : uEnt k r z e = uEnt k r z e') : e = e' := by
  unfold uEnt at h
  split_ifs at h with h1 h2 h2
  · simp only [Prod.mk.injEq] at h
    exact Prod.ext (by omega) h.2.1
  · simp only [Prod.mk.injEq, Bool.true_eq_false, false_and] at h
  · simp only [Prod.mk.injEq, Bool.false_eq_true, false_and] at h
  · simp only [Prod.mk.injEq, Finset.singleton_inj] at h
    exact Prod.ext (by omega) h.2.2

lemma image_uEnt_inj {z : ℕ} {T T' : Finset (ℕ × ℕ)} (hT : ∀ e ∈ T, e.1 = 0 ∨ e.1 = 2)
    (hT' : ∀ e ∈ T', e.1 = 0 ∨ e.1 = 2) (h : T.image (uEnt k r z) = T'.image (uEnt k r z)) :
    T = T' := by
  ext e
  constructor
  · intro he
    have hm : uEnt k r z e ∈ T'.image (uEnt k r z) := h ▸ Finset.mem_image_of_mem _ he
    obtain ⟨e', he', hee⟩ := Finset.mem_image.mp hm
    rw [← uEnt_inj (hT' e' he') (hT e he) hee]
    exact he'
  · intro he
    have hm : uEnt k r z e ∈ T.image (uEnt k r z) := h ▸ Finset.mem_image_of_mem _ he
    obtain ⟨e', he', hee⟩ := Finset.mem_image.mp hm
    rw [← uEnt_inj (hT e' he') (hT' e he) hee]
    exact he'

/-- Every node an alpha with closers `S k a` adds, under a keying by `0`, `1` and `2`, is good. -/
lemma made_good {σ : ℕ → ℕ} (hσ : ∀ s, σ s ≤ 2) {a : ℕ} {x : Content}
    (hx : x ∈ made (Hb k) r σ (S k a)) : Good k x := by
  have hE : ∀ e ∈ ents σ (S k a), GoodEnt k e := by
    intro e he
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hcS, hc1⟩ := Finset.mem_filter.mp hc
    have := hσ c
    exact ⟨by dsimp only; omega, isCloser_of_mem_S hcS⟩
  have hO : ∀ c ∈ ops σ (S k a), IsCloser k c :=
    fun c hc => isCloser_of_mem_S (Finset.mem_filter.mp hc).1
  unfold made at hx
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product] at hx
  rcases hx with (h1 | ⟨h, -, rfl⟩) | (⟨⟨h, c⟩, ⟨-, hc⟩, rfl⟩ |
      ((⟨⟨b, c⟩, ⟨-, hc⟩, rfl⟩ | ⟨⟨z, c⟩, ⟨-, hc⟩, rfl⟩) | ⟨⟨b, c⟩, ⟨-, hc⟩, rfl⟩))
  · split_ifs at h1 with hne
    · obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp h1
      exact hE
    · exact absurd h1 (Finset.notMem_empty x)
  · exact ⟨hE, hO⟩
  · exact hO c hc
  · exact isCloser_of_mem_S (Finset.mem_filter.mp hc).1
  · exact isCloser_of_mem_S (Finset.mem_filter.mp hc).1
  · exact hO c hc

lemma card_bCont (h s : ℕ) : (bCont k r h s).card = (band r h).card := by
  unfold bCont
  exact Finset.card_image_of_injective _ (fun z z' hz => by
    simp only [Prod.mk.injEq] at hz
    omega)

/-- The translation keeps every good node's entries. -/
lemma tr_size {x : Content} (hx : Good k x) :
    (tr k r x).size = size (band r) x := by
  cases x with
  | U z T =>
    simp only [tr, KNode.size, size]
    exact Finset.card_image_of_injOn (fun e he e' he' h => uEnt_inj (hx e he).1 (hx e' he').1 h)
  | G h T O =>
    simp only [tr, KNode.size, size]
    congr 1
    · split_ifs with hT
      · exact Finset.card_image_of_injective _ (fun z z' hz => by
          simp only [Prod.mk.injEq] at hz
          omega)
      · rfl
    · exact Finset.card_image_of_injective _ (fun c c' hc => by
        simp only [Prod.mk.injEq] at hc
        exact hc.1)
  | B h c =>
    simp only [tr, KNode.size, size]
    exact card_bCont h c
  | P b c => simp only [tr, KNode.size, size, Finset.card_singleton]
  | Rs z c => simp only [tr, KNode.size, size, Finset.card_singleton]
  | Ro b c => simp only [tr, KNode.size, size, Finset.card_singleton]

lemma bCont_inj (hr : 0 < r) {h h' s s' : ℕ} (hs : IsCloser k s) (hs' : IsCloser k s')
    (he : bCont k r h s = bCont k r h' s') : h = h' ∧ s = s' := by
  have key : ∀ {h h' s s'}, IsCloser k s → IsCloser k s' → bCont k r h s = bCont k r h' s' →
      h ≤ h' ∧ s = s' := by
    intro h h' s s' hs hs' he
    have hm : (6 * (h * r + 0) + 3, ({x4 k ((h * r + 0) / r) s} : Finset ℕ)) ∈ bCont k r h' s' :=
      he ▸ Finset.mem_image_of_mem _ (mem_band_self hr)
    obtain ⟨z, hz, hzz⟩ := Finset.mem_image.mp hm
    simp only [Prod.mk.injEq, Finset.singleton_inj] at hzz
    obtain ⟨h1, h2⟩ := hzz
    have hz' : z = h * r := by omega
    rw [hz'] at hz h2
    have hlt := band_lt hz
    have hhh : h < h' + 1 := by
      by_contra hne
      have := Nat.mul_le_mul_right r (show h' + 1 ≤ h by omega)
      omega
    exact ⟨by omega, (x4_inj hs' hs h2).2.symm⟩
  obtain ⟨h1, h2⟩ := key hs hs' he
  obtain ⟨h3, -⟩ := key hs' hs he.symm
  exact ⟨by omega, h2⟩

/-- The translation is one to one on good nodes. -/
lemma tr_inj (hr : 0 < r) {x y : Content} (hx : Good k x) (hy : Good k y)
    (h : tr k r x = tr k r y) : x = y := by
  cases x with
  | U z T =>
    cases y with
    | U z' T' =>
      simp only [tr, KNode.U.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have hz : z = z' := by omega
      subst hz
      rw [image_uEnt_inj (fun e he => (hx e he).1) (fun e he => (hy e he).1) h2]
    | _ => simp only [tr, reduceCtorEq] at h
  | G g T O =>
    cases y with
    | G g' T' O' =>
      simp only [tr, KNode.G.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      have hg : g = g' := by omega
      subst hg
      have hO : O = O' := by
        ext c
        constructor
        · intro hc
          have hm : (c, bCont k r g c) ∈ O'.image (fun c => (c, bCont k r g c)) :=
            h3 ▸ Finset.mem_image_of_mem _ hc
          obtain ⟨c', hc', hcc⟩ := Finset.mem_image.mp hm
          have hcc1 : c' = c := congrArg Prod.fst hcc
          rw [← hcc1]
          exact hc'
        · intro hc
          have hm : (c, bCont k r g c) ∈ O.image (fun c => (c, bCont k r g c)) :=
            h3 ▸ Finset.mem_image_of_mem _ hc
          obtain ⟨c', hc', hcc⟩ := Finset.mem_image.mp hm
          have hcc1 : c' = c := congrArg Prod.fst hcc
          rw [← hcc1]
          exact hc'
      subst hO
      have hT : T = T' := by
        by_cases hT1 : T.Nonempty <;> by_cases hT2 : T'.Nonempty
        · simp only [hT1, hT2, ↓reduceIte] at h2
          have hm : (6 * (g * r + 0) + 3, T.image (uEnt k r (g * r + 0))) ∈
              (band r g).image (fun z => (6 * z + 3, T'.image (uEnt k r z))) :=
            h2 ▸ Finset.mem_image_of_mem _ (mem_band_self hr)
          obtain ⟨z, -, hzz⟩ := Finset.mem_image.mp hm
          simp only [Prod.mk.injEq] at hzz
          obtain ⟨hz1, hz2⟩ := hzz
          have hz : z = g * r + 0 := by omega
          rw [hz] at hz2
          exact (image_uEnt_inj (fun e he => (hy.1 e he).1) (fun e he => (hx.1 e he).1) hz2).symm
        · simp only [hT1, hT2, ↓reduceIte] at h2
          exact absurd h2 (Finset.Nonempty.ne_empty
            ((band_nonempty hr g).image _))
        · simp only [hT1, hT2, ↓reduceIte] at h2
          exact absurd h2.symm (Finset.Nonempty.ne_empty
            ((band_nonempty hr g).image _))
        · rw [Finset.not_nonempty_iff_eq_empty.mp hT1, Finset.not_nonempty_iff_eq_empty.mp hT2]
      rw [hT]
    | _ => simp only [tr, reduceCtorEq] at h
  | B g c =>
    cases y with
    | B g' c' =>
      simp only [tr, KNode.B.injEq] at h
      obtain ⟨h1, h2⟩ := bCont_inj hr hx hy h
      rw [h1, h2]
    | _ => simp only [tr, reduceCtorEq] at h
  | P b c =>
    cases y with
    | P b' c' =>
      simp only [tr, KNode.P.injEq, Finset.singleton_inj] at h
      obtain ⟨h1, h2⟩ := x4_inj hx hy h.1
      rw [h1, h2]
    | _ => simp only [tr, reduceCtorEq] at h
  | Rs z c =>
    cases y with
    | Rs z' c' =>
      simp only [tr, KNode.Rs.injEq] at h
      obtain ⟨h1, h2, -⟩ := h
      have hz : z = z' := by omega
      rw [hz, h2]
    | _ => simp only [tr, reduceCtorEq] at h
  | Ro b c =>
    cases y with
    | Ro b' c' =>
      simp only [tr, KNode.Ro.injEq, Finset.singleton_inj] at h
      obtain ⟨h1, h2⟩ := x4_inj hx hy h
      rw [h1, h2]
    | _ => simp only [tr, reduceCtorEq] at h

section Alpha

variable {pos : ℕ → ℕ}
  (hpos : ∀ u v, pos u < pos v → (graph k M r).deg v ≤ (graph k M r).deg u)

include hpos in
/-- In an order non-increasing in degree, only alphas come before an alpha. -/
lemma before_alpha (hk : 0 < k) {a u : ℕ} (ha : a < M) (hu : pos u < pos (6 * a)) :
    u % 6 = 0 ∧ u / 6 < M := by
  by_contra hne
  have h1 : u % 6 ≠ 0 ∨ M ≤ u / 6 := by omega
  have h3 := hpos u (6 * a) hu
  have h4 := deg_le (M := M) (r := r) hk h1
  have h5 := deg_alpha (k := k) (r := r) ha
  omega

include hpos in
/-- In an order non-increasing in degree, at alpha `a`'s turn every tuple with no other value of
the alphas' domain is live. -/
lemma mem_live_alpha (hk : 0 < k) {a : ℕ} (ha : a < M) {e : ℕ × ℕ} (he : e ∈ (graph k M r).E)
    (h1 : e.1 = 6 * a ∨ e.1 % 6 ≠ 0) (h2 : e.2 = 6 * a ∨ e.2 % 6 ≠ 0) :
    e ∈ (graph k M r).liveAt pos (pos (6 * a)) := by
  rw [ChainGraph.mem_liveAt]
  have hdom : ∀ u, pos u < pos (6 * a) → u % 6 = 0 := fun u hu =>
    (before_alpha hpos hk ha hu).1
  refine ⟨he, fun hp => ?_, fun hp => ?_⟩
  · rcases h1 with h | h
    · rw [h] at hp
      exact lt_irrefl _ hp.1
    · exact h (hdom _ hp.1)
  · rcases h2 with h | h
    · rw [h] at hp
      exact lt_irrefl _ hp.1
    · exact h (hdom _ hp.1)

include hpos in
/-- At its turn, alpha `a`'s starts are its closers. -/
lemma starts_alpha (hk : 0 < k) {a : ℕ} (ha : a < M) :
    starts ((graph k M r).liveAt pos (pos (6 * a))) (6 * a) = S k a := by
  ext x
  rw [mem_starts]
  constructor
  · intro hl
    have hE : (x, 6 * a) ∈ (graph k M r).E := ((graph k M r).mem_liveAt.mp hl).1
    have hd := decode (R := rel k M r) hE
    have h5 : x % 6 = 5 := by omega
    have h6 : 6 * a / 6 = a := by omega
    rw [h5, h6] at hd
    rcases mem_rel5.mp hd.1 with ⟨a', i, ⟨-, hi⟩, h⟩ | ⟨j, -, h⟩
    · have haa : a' = a := congrArg Prod.snd h
      have hx : closer a' i = x / 6 := congrArg Prod.fst h
      subst haa
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, by omega⟩
    · have : M + j = a := congrArg Prod.snd h
      omega
  · intro hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact mem_live_alpha hpos hk ha (t5 ha (Finset.mem_range.mp hi)) (Or.inr (by omega))
      (Or.inl rfl)

include hpos in
/-- At its turn, alpha `a`'s rest starts are exactly its closers. -/
lemma restStarts_alpha (hk : 0 < k) {a : ℕ} (ha : a < M) :
    (graph k M r).restStarts ((graph k M r).liveAt pos (pos (6 * a))) (6 * a) = S k a := by
  ext x5
  rw [(graph k M r).mem_restStarts]
  constructor
  · rintro ⟨hl, -, -⟩
    rw [← starts_alpha hpos hk ha]
    exact mem_starts.mpr hl
  · intro hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi' := Finset.mem_range.mp hi
    have hc := closer_lt (a := a) hi'
    refine ⟨mem_live_alpha hpos hk ha (t5 ha hi') (Or.inr (by omega)) (Or.inl rfl), ?_, ?_⟩
    · rintro ⟨e', he', h2, h1, hch⟩
      have hd := decode (R := rel k M r) (a := e'.1) (b := e'.2) he'
      rw [h2] at hd
      have h5 : e'.1 % 6 = 5 := by omega
      have h6 : 6 * a / 6 = a := by omega
      rw [h5, h6] at hd
      rcases mem_rel5.mp hd.1 with ⟨a', i', ⟨-, hi''⟩, h⟩ | ⟨j, -, h⟩
      · have haa : a' = a := congrArg Prod.snd h
        have hx : closer a' i' = e'.1 / 6 := congrArg Prod.fst h
        subst haa
        have he1 : e' = (6 * closer a' i' + 5, 6 * a') := Prod.ext (by omega) h2
        rw [he1, k5, k5] at hch
        have := ClosedWalker.fin_inj (by have := closer_lt (a := a') hi''; omega)
          (by omega) hch
        apply h1
        rw [he1]
        dsimp only
        rw [this]
      · have : M + j = a := congrArg Prod.snd h
        omega
    · refine ⟨(6 * closer a i + 5, 6 * (M + closer a i)), t5d hc, rfl, ?_, ?_⟩
      · dsimp only
        omega
      · rw [k5d, k5]

include hpos in
/-- At alpha `a`'s turn, the values feeding a closer are the fourth-domain values of its blocks. -/
lemma x4_in (hk : 0 < k) {a s u : ℕ} (ha : a < M) (hs : IsCloser k s) :
    (u, s) ∈ (graph k M r).liveAt pos (pos (6 * a)) ↔ ∃ b < Hb k, u = x4 k b s := by
  obtain ⟨hs5, hs2⟩ := hs
  constructor
  · intro hl
    have hE := ((graph k M r).mem_liveAt.mp hl).1
    have hd := decode (R := rel k M r) hE
    have h4 : u % 6 = 4 := by omega
    rw [h4] at hd
    obtain ⟨b, c, ⟨hb, -⟩, h⟩ := mem_rel4.mp hd.1
    have h1 : b * (2 * k) + c = u / 6 := congrArg Prod.fst h
    have h2 : c = s / 6 := congrArg Prod.snd h
    refine ⟨b, hb, ?_⟩
    unfold x4
    omega
  · rintro ⟨b, hb, rfl⟩
    have hs' : 6 * (s / 6) + 5 = s := by omega
    have h4 := t4 (M := M) (r := r) hb hs2
    rw [hs'] at h4
    exact mem_live_alpha hpos hk ha h4 (Or.inr (by dsimp only [x4]; omega)) (Or.inr (by omega))

/-- A fourth-domain value's one tuple is thin at it. -/
lemma thin4 {b s : ℕ} (hs : IsCloser k s) : ¬ (graph k M r).FatOut (x4 k b s, s) := by
  rintro ⟨e', he', h1, h2, -⟩
  have h1' : e'.1 = x4 k b s := h1
  have h2' : e'.2 ≠ s := h2
  have hd := decode (R := rel k M r) (a := e'.1) (b := e'.2) he'
  have h4 : e'.1 % 6 = 4 := by rw [h1']; unfold x4; omega
  rw [h4] at hd
  obtain ⟨b', c, ⟨-, hc⟩, h⟩ := mem_rel4.mp hd.1
  have e1 : b' * (2 * k) + c = e'.1 / 6 := congrArg Prod.fst h
  have e2 : c = e'.2 / 6 := congrArg Prod.snd h
  have e3 : e'.1 / 6 = b * (2 * k) + s / 6 := by rw [h1']; unfold x4; omega
  obtain ⟨-, hcs⟩ := radix_inj hc hs.2 (e1.trans e3)
  have := hs.1
  omega

include hpos in
/-- At alpha `a`'s turn its forward two-step values are the hubs. -/
lemma fwdTwo_alpha (hk : 0 < k) {a : ℕ} (ha : a < M) :
    (graph k M r).fwdTwo ((graph k M r).liveAt pos (pos (6 * a))) (6 * a) =
      (range (Hb k)).image (fun h => 6 * h + 2) := by
  ext y2
  constructor
  · intro hy
    obtain ⟨y1, h01, h12⟩ := (graph k M r).of_mem_fwdTwo hy
    have hE0 := ((graph k M r).mem_liveAt.mp h01).1
    have hE1 := ((graph k M r).mem_liveAt.mp h12).1
    have hd0 := decode (R := rel k M r) hE0
    have hd1 := decode (R := rel k M r) hE1
    have h1 : y1 % 6 = 1 := by omega
    rw [h1] at hd1
    obtain ⟨c, a', e', c2, ⟨⟨⟨hc, -⟩, -⟩, hc2⟩, h⟩ := mem_rel1.mp hd1.1
    have hy : c * (2 * k) + c2 = y2 / 6 := congrArg Prod.snd h
    refine Finset.mem_image.mpr ⟨y2 / 6, Finset.mem_range.mpr ?_, by omega⟩
    have := radix_lt (b' := 0) hc2 hc
    unfold Hb
    omega
  · intro hy
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hy
    have hh' := Finset.mem_range.mp hh
    unfold Hb at hh'
    have h2k : 0 < 2 * k := by omega
    have hdiv : h / (2 * k) * (2 * k) + h % (2 * k) = h := Nat.div_add_mod' h (2 * k)
    have hc : h / (2 * k) < 2 * k := by
      rw [Nat.div_lt_iff_lt_mul h2k]
      exact hh'
    have hc2 : h % (2 * k) < 2 * k := Nat.mod_lt _ h2k
    have e1 := t1 (r := r) hc ha (by norm_num : 0 < 2) hc2
    rw [hdiv] at e1
    refine (graph k M r).mem_fwdTwo
      (mem_live_alpha hpos hk ha (t0 ha hc (by norm_num : 0 < 2)) (Or.inl rfl) (Or.inr (by omega)))
      ⟨(6 * a, 6 * (2 * (h / (2 * k) * M + a) + 1) + 1), t0 ha hc (by norm_num), rfl,
        by dsimp only; omega, by rw [k0 ha hc (by norm_num), k0 ha hc (by norm_num)]⟩
      (mem_live_alpha hpos hk ha e1 (Or.inr (by omega)) (Or.inr (by omega)))

include hpos in
/-- At alpha `a`'s turn a hub's live successors are its band. -/
lemma succs_hub (hk : 0 < k) {a h : ℕ} (ha : a < M) (hh : h < Hb k) :
    succs ((graph k M r).liveAt pos (pos (6 * a))) (6 * h + 2) =
      (band r h).image (fun z => 6 * z + 3) := by
  ext y
  rw [mem_succs]
  constructor
  · intro hl
    have hE := ((graph k M r).mem_liveAt.mp hl).1
    have hd := decode (R := rel k M r) hE
    have h2 : (6 * h + 2) % 6 = 2 := by omega
    have h2' : (6 * h + 2) / 6 = h := by omega
    rw [h2, h2'] at hd
    obtain ⟨-, hz⟩ := mem_rel2.mp hd.1
    exact Finset.mem_image.mpr ⟨y / 6, hz, by omega⟩
  · intro hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    exact mem_live_alpha hpos hk ha (t2 hh hz) (Or.inr (by omega)) (Or.inr (by omega))

include hpos in
/-- At alpha `a`'s turn a meeting value's live successors are its block's fourth-domain values. -/
lemma succs_meet (hk : 0 < k) {a z : ℕ} (ha : a < M) (hz : z / r < Hb k) (hr : 0 < r) :
    succs ((graph k M r).liveAt pos (pos (6 * a))) (6 * z + 3) =
      (range (2 * k)).image (fun c => x4 k (z / r) (6 * c + 5)) := by
  ext y
  rw [mem_succs]
  constructor
  · intro hl
    have hE := ((graph k M r).mem_liveAt.mp hl).1
    have hd := decode (R := rel k M r) hE
    have h3 : (6 * z + 3) % 6 = 3 := by omega
    have h3' : (6 * z + 3) / 6 = z := by omega
    rw [h3, h3'] at hd
    obtain ⟨b, u, c, ⟨⟨-, hu⟩, hc⟩, h⟩ := mem_rel3.mp hd.1
    have e1 : b * r + u = z := congrArg Prod.fst h
    have e2 : b * (2 * k) + c = y / 6 := congrArg Prod.snd h
    have hb : z / r = b := by rw [← e1, radix_div hu]
    refine Finset.mem_image.mpr ⟨c, Finset.mem_range.mpr hc, ?_⟩
    unfold x4
    rw [hb]
    omega
  · intro hy
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hy
    have hc' := Finset.mem_range.mp hc
    have hzr : z / r * r + z % r = z := Nat.div_add_mod' z r
    have h3 := t3 (M := M) (b := z / r) (u := z % r) (c := c) hz (Nat.mod_lt _ hr) hc'
    rw [hzr] at h3
    have hx : x4 k (z / r) (6 * c + 5) = 6 * (z / r * (2 * k) + c) + 4 := by unfold x4; omega
    rw [hx]
    exact mem_live_alpha hpos hk ha h3 (Or.inr (by omega)) (Or.inr (by omega))

include hpos in
/-- At alpha `a`'s turn each R node holds the one fourth-domain value between its ends. -/
lemma rIn_alpha (hk : 0 < k) {a z s : ℕ} (ha : a < M) (hz : z / r < Hb k) (hr : 0 < r)
    (hs : IsCloser k s) :
    (graph k M r).rIn ((graph k M r).liveAt pos (pos (6 * a))) (6 * z + 3) s =
      {x4 k (z / r) s} := by
  ext u
  rw [(graph k M r).mem_rIn, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2, -⟩
    have h1' : u ∈ succs ((graph k M r).liveAt pos (pos (6 * a))) (6 * z + 3) := mem_succs.mpr h1
    rw [succs_meet hpos hk ha hz hr] at h1'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp h1'
    obtain ⟨b, -, hbe⟩ := (x4_in hpos hk ha hs).mp h2
    have hc' := Finset.mem_range.mp hc
    unfold x4 at hbe ⊢
    have e : (6 * c + 5) / 6 = c := by omega
    rw [e] at hbe ⊢
    have := radix_inj hc' hs.2 (show z / r * (2 * k) + c = b * (2 * k) + s / 6 by omega)
    omega
  · rintro rfl
    refine ⟨?_, (x4_in hpos hk ha hs).mpr ⟨z / r, hz, rfl⟩, thin4 hs⟩
    rw [← mem_succs, succs_meet hpos hk ha hz hr]
    refine Finset.mem_image.mpr ⟨s / 6, Finset.mem_range.mpr hs.2, ?_⟩
    have := hs.1
    unfold x4
    omega

include hpos in
/-- At alpha `a`'s turn its walk meets every meeting value. -/
lemma fwdMeet_alpha (hk : 0 < k) {a : ℕ} (ha : a < M) (hr : 0 < r) :
    (graph k M r).fwdMeet ((graph k M r).liveAt pos (pos (6 * a))) (6 * a) =
      (range (Hb k * r)).image (fun z => 6 * z + 3) := by
  ext y
  rw [(graph k M r).mem_fwdMeet_iff, fwdTwo_alpha hpos hk ha]
  constructor
  · rintro ⟨y2, hy2, hl⟩
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hy2
    have hh' := Finset.mem_range.mp hh
    have hy : y ∈ succs ((graph k M r).liveAt pos (pos (6 * a))) (6 * h + 2) := mem_succs.mpr hl
    rw [succs_hub hpos hk ha hh'] at hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨z, Finset.mem_range.mpr ?_, rfl⟩
    have := band_div_lt hh' hz
    rwa [Nat.div_lt_iff_lt_mul hr] at this
  · intro hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    have hz' := Finset.mem_range.mp hz
    have hzr : z / r < Hb k := by rwa [Nat.div_lt_iff_lt_mul hr]
    refine ⟨6 * (z / r) + 2, Finset.mem_image.mpr ⟨z / r, Finset.mem_range.mpr hzr, rfl⟩, ?_⟩
    rw [← mem_succs, succs_hub hpos hk ha hzr]
    have hmem := mem_band_self (r := r) (h := z / r) (Nat.mod_lt z hr)
    rw [Nat.div_add_mod'] at hmem
    exact Finset.mem_image.mpr ⟨z, hmem, rfl⟩

include hpos in
/-- At alpha `a`'s turn hub `h`'s B node for a closer pairs its band with their R nodes. -/
lemma bnode_alpha (hk : 0 < k) {a h s : ℕ} (ha : a < M) (hh : h < Hb k) (hr : 0 < r)
    (hs : IsCloser k s) :
    (graph k M r).bnode ((graph k M r).liveAt pos (pos (6 * a))) (6 * h + 2) s =
      bCont k r h s := by
  ext p
  constructor
  · intro hp
    obtain ⟨h1, h2⟩ := (graph k M r).of_mem_bnode hp
    have hy : p.1 ∈ succs ((graph k M r).liveAt pos (pos (6 * a))) (6 * h + 2) := mem_succs.mpr h1
    rw [succs_hub hpos hk ha hh] at hy
    obtain ⟨z, hz, hz3⟩ := Finset.mem_image.mp hy
    rw [← hz3, rIn_alpha hpos hk ha (band_div_lt hh hz) hr hs] at h2
    exact Finset.mem_image.mpr ⟨z, hz, Prod.ext hz3 h2.symm⟩
  · intro hp
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
    have hl : (6 * h + 2, 6 * z + 3) ∈ (graph k M r).liveAt pos (pos (6 * a)) := by
      rw [← mem_succs, succs_hub hpos hk ha hh]
      exact Finset.mem_image.mpr ⟨z, hz, rfl⟩
    have hR := rIn_alpha hpos hk ha (band_div_lt hh hz) hr hs
    have := (graph k M r).mem_bnode (x5 := s) hl (by rw [hR]; exact Finset.singleton_nonempty _)
    rwa [hR] at this

include hpos in
lemma kept_alpha (hk : 0 < k) {a : ℕ} (ha : a < M) (σ' : ℕ → ℕ) :
    (graph k M r).kept ((graph k M r).liveAt pos (pos (6 * a))) (6 * a) σ' =
      (S k a).filter (fun s => σ' s ≠ 2) := by
  unfold ChainGraph.kept
  rw [restStarts_alpha hpos hk ha]

include hpos in
lemma opp_alpha (hk : 0 < k) {a : ℕ} (ha : a < M) {σ' : ℕ → ℕ} (hσ : ∀ s, σ' s ≤ 2) :
    (graph k M r).opp ((graph k M r).liveAt pos (pos (6 * a))) (6 * a) σ' = ops σ' (S k a) := by
  unfold ChainGraph.opp ops
  rw [kept_alpha hpos hk ha, Finset.filter_filter]
  apply Finset.filter_congr
  intro s _
  have := hσ s
  constructor
  · intro h
    omega
  · intro h
    omega

include hpos in
/-- At alpha `a`'s turn a value reaches on the frontier exactly the jointly keyed closers it is the
fourth-domain value of. -/
lemma mem_reach_alpha (hk : 0 < k) {a : ℕ} (ha : a < M) (σ' : ℕ → ℕ) {u s : ℕ} :
    s ∈ (graph k M r).reach ((graph k M r).liveAt pos (pos (6 * a))) (6 * a) σ' u ↔
      s ∈ S k a ∧ σ' s = 2 ∧ ∃ b < Hb k, u = x4 k b s := by
  classical
  unfold ChainGraph.reach
  rw [starts_alpha hpos hk ha, kept_alpha hpos hk ha]
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_sdiff,
    Finset.mem_filter]
  constructor
  · rintro (⟨⟨hsS, hnk⟩, hl⟩ | ⟨⟨hsS, -⟩, hl, hfat⟩)
    · have hσ2 : σ' s = 2 := by
        by_contra hne
        exact hnk ⟨hsS, hne⟩
      exact ⟨hsS, hσ2, (x4_in hpos hk ha (isCloser_of_mem_S hsS)).mp hl⟩
    · obtain ⟨b, -, rfl⟩ := (x4_in hpos hk ha (isCloser_of_mem_S hsS)).mp hl
      exact absurd hfat (thin4 (isCloser_of_mem_S hsS))
  · rintro ⟨hsS, hσ2, b, hb, rfl⟩
    exact Or.inl ⟨⟨hsS, fun h => h.2 hσ2⟩,
      (x4_in hpos hk ha (isCloser_of_mem_S hsS)).mpr ⟨b, hb, rfl⟩⟩

include hpos in
lemma reach_x4 (hk : 0 < k) {a b s : ℕ} (ha : a < M) (σ' : ℕ → ℕ) (hb : b < Hb k)
    (hs : s ∈ S k a) (hσ2 : σ' s = 2) :
    (graph k M r).reach ((graph k M r).liveAt pos (pos (6 * a))) (6 * a) σ' (x4 k b s) = {s} := by
  ext s'
  rw [mem_reach_alpha hpos hk ha, Finset.mem_singleton]
  constructor
  · rintro ⟨hs', -, b', -, he⟩
    exact ((x4_inj (isCloser_of_mem_S hs) (isCloser_of_mem_S hs') he).2).symm
  · rintro rfl
    exact ⟨hs, hσ2, b, hb, rfl⟩

include hpos in
lemma reach_nonempty (hk : 0 < k) {a u : ℕ} (ha : a < M) (σ' : ℕ → ℕ)
    (h : ((graph k M r).reach ((graph k M r).liveAt pos (pos (6 * a))) (6 * a) σ' u).Nonempty) :
    ∃ b < Hb k, ∃ s ∈ S k a, σ' s = 2 ∧ u = x4 k b s := by
  obtain ⟨s, hs⟩ := h
  obtain ⟨hsS, hσ2, b, hb, rfl⟩ := (mem_reach_alpha hpos hk ha σ').mp hs
  exact ⟨b, hb, s, hsS, hσ2, rfl⟩

include hpos in
/-- At alpha `a`'s turn `U(z)` holds one entry per closer not keyed opposite-wise. -/
lemma uCont_alpha (hk : 0 < k) {a z : ℕ} (ha : a < M) (hr : 0 < r) (hz : z < Hb k * r)
    {σ' : ℕ → ℕ} (hσ : ∀ s, σ' s ≤ 2) :
    (graph k M r).uCont ((graph k M r).liveAt pos (pos (6 * a))) (6 * a) σ' (6 * z + 3) =
      (ents σ' (S k a)).image (uEnt k r z) := by
  classical
  have hzr : z / r < Hb k := by rwa [Nat.div_lt_iff_lt_mul hr]
  ext t
  unfold ChainGraph.uCont
  rw [succs_meet hpos hk ha hzr hr, kept_alpha hpos hk ha, Finset.mem_union]
  constructor
  · rintro (ht | ht)
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hu, hne⟩ := Finset.mem_filter.mp hu
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hu
      have hc' := Finset.mem_range.mp hc
      obtain ⟨b, -, s, hsS, hσ2, he⟩ := reach_nonempty hpos hk ha σ' hne
      have hcl : IsCloser k (6 * c + 5) := ⟨by omega, by omega⟩
      obtain ⟨-, hcs⟩ := x4_inj hcl (isCloser_of_mem_S hsS) he
      subst hcs
      rw [reach_x4 hpos hk ha σ' hzr hsS hσ2]
      refine Finset.mem_image.mpr ⟨(2, 6 * c + 5), Finset.mem_image.mpr ⟨6 * c + 5,
        Finset.mem_filter.mpr ⟨hsS, by omega⟩, by rw [hσ2]⟩, ?_⟩
      simp [uEnt]
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hs, hs0, -⟩ := Finset.mem_filter.mp hs
      obtain ⟨hsS, -⟩ := Finset.mem_filter.mp hs
      rw [rIn_alpha hpos hk ha hzr hr (isCloser_of_mem_S hsS)]
      refine Finset.mem_image.mpr ⟨(0, s), Finset.mem_image.mpr ⟨s,
        Finset.mem_filter.mpr ⟨hsS, by omega⟩, by rw [hs0]⟩, ?_⟩
      simp [uEnt]
  · intro ht
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hcS, hc1⟩ := Finset.mem_filter.mp hc
    have hcl := isCloser_of_mem_S hcS
    have h2 := hσ c
    rcases (show σ' c = 0 ∨ σ' c = 2 by omega) with h0 | h2'
    · right
      refine Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨hcS, by omega⟩, h0, ?_⟩, ?_⟩
      · rw [rIn_alpha hpos hk ha hzr hr hcl]
        exact Finset.singleton_nonempty _
      · rw [rIn_alpha hpos hk ha hzr hr hcl]
        simp [uEnt, h0]
    · left
      have hR := reach_x4 hpos hk ha σ' hzr hcS h2'
      refine Finset.mem_image.mpr ⟨x4 k (z / r) c, Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨c / 6, Finset.mem_range.mpr hcl.2, ?_⟩, ?_⟩, ?_⟩
      · have := hcl.1
        unfold x4
        omega
      · rw [hR]
        exact Finset.singleton_nonempty _
      · rw [hR]
        simp [uEnt, h2']

include hpos in
lemma gU_alpha (hk : 0 < k) {a h : ℕ} (ha : a < M) (hr : 0 < r) (hh : h < Hb k)
    {σ' : ℕ → ℕ} (hσ : ∀ s, σ' s ≤ 2) :
    (graph k M r).gU ((graph k M r).liveAt pos (pos (6 * a))) (6 * a) σ' (6 * h + 2) =
      if (ents σ' (S k a)).Nonempty then
        (band r h).image (fun z => (6 * z + 3, (ents σ' (S k a)).image (uEnt k r z))) else ∅ := by
  classical
  have hU : ∀ z ∈ band r h, (graph k M r).uCont ((graph k M r).liveAt pos (pos (6 * a)))
      (6 * a) σ' (6 * z + 3) = (ents σ' (S k a)).image (uEnt k r z) := by
    intro z hz
    have := band_div_lt hh hz
    exact uCont_alpha hpos hk ha hr (by rwa [Nat.div_lt_iff_lt_mul hr] at this) hσ
  ext p
  unfold ChainGraph.gU
  rw [succs_hub hpos hk ha hh]
  split_ifs with hne
  · constructor
    · intro hp
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hy, -⟩ := Finset.mem_filter.mp hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_image.mpr ⟨z, hz, by rw [hU z hz]⟩
    · intro hp
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
      refine Finset.mem_image.mpr ⟨6 * z + 3, Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨z, hz, rfl⟩, ?_⟩, by rw [hU z hz]⟩
      rw [hU z hz]
      exact hne.image _
  · constructor
    · intro hp
      obtain ⟨y, hy, -⟩ := Finset.mem_image.mp hp
      obtain ⟨hy, hne'⟩ := Finset.mem_filter.mp hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      rw [hU z hz] at hne'
      exact absurd (Finset.image_nonempty.mp hne') hne
    · intro hp
      exact absurd hp (Finset.notMem_empty p)

include hpos in
lemma gB_alpha (hk : 0 < k) {a h : ℕ} (ha : a < M) (hr : 0 < r) (hh : h < Hb k)
    {σ' : ℕ → ℕ} (hσ : ∀ s, σ' s ≤ 2) :
    (graph k M r).gB ((graph k M r).liveAt pos (pos (6 * a))) (6 * a) σ' (6 * h + 2) =
      (ops σ' (S k a)).image (fun c => (c, bCont k r h c)) := by
  classical
  have hB : ∀ c ∈ ops σ' (S k a), (graph k M r).bnode ((graph k M r).liveAt pos (pos (6 * a)))
      (6 * h + 2) c = bCont k r h c :=
    fun c hc => bnode_alpha hpos hk ha hh hr (isCloser_of_mem_S (Finset.mem_filter.mp hc).1)
  ext p
  unfold ChainGraph.gB
  rw [opp_alpha hpos hk ha hσ]
  constructor
  · intro hp
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hc, -⟩ := Finset.mem_filter.mp hc
    exact Finset.mem_image.mpr ⟨c, hc, by rw [hB c hc]⟩
  · intro hp
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hp
    refine Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, ?_⟩, by rw [hB c hc]⟩
    rw [hB c hc]
    exact (band_nonempty hr h).image _

include hpos in
lemma kP_alpha (hk : 0 < k) {a : ℕ} (ha : a < M) (σ' : ℕ → ℕ) :
    (graph k M r).kP ((graph k M r).liveAt pos (pos (6 * a))) (6 * a) σ' =
      ((range (Hb k) ×ˢ (S k a).filter (fun c => σ' c = 2)).image
        (fun x => Content.P x.1 x.2)).image (tr k r) := by
  classical
  ext y
  rw [Finset.image_image]
  unfold ChainGraph.kP
  constructor
  · intro hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨-, hne⟩ := Finset.mem_filter.mp hu
    obtain ⟨b, hb, s, hsS, hσ2, rfl⟩ := reach_nonempty hpos hk ha σ' hne
    refine Finset.mem_image.mpr ⟨(b, s), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hb,
      Finset.mem_filter.mpr ⟨hsS, hσ2⟩⟩, ?_⟩
    rw [reach_x4 hpos hk ha σ' hb hsS hσ2]
    rfl
  · intro hy
    obtain ⟨⟨b, s⟩, hbs, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hb, hs⟩ := Finset.mem_product.mp hbs
    obtain ⟨hsS, hσ2⟩ := Finset.mem_filter.mp hs
    have hb' := Finset.mem_range.mp hb
    have hR := reach_x4 hpos hk ha σ' hb' hsS hσ2
    refine Finset.mem_image.mpr ⟨x4 k b s, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_image.mpr ⟨(x4 k b s, s),
        (x4_in hpos hk ha (isCloser_of_mem_S hsS)).mpr ⟨b, hb', rfl⟩, rfl⟩
    · rw [hR]
      exact Finset.singleton_nonempty _
    · rw [hR]
      rfl

include hpos in
lemma kRs_alpha (hk : 0 < k) {a : ℕ} (ha : a < M) (hr : 0 < r) (σ' : ℕ → ℕ) :
    (graph k M r).kRs ((graph k M r).liveAt pos (pos (6 * a))) (6 * a) σ' =
      ((range (Hb k * r) ×ˢ (S k a).filter (fun c => σ' c = 0)).image
        (fun x => Content.Rs x.1 x.2)).image (tr k r) := by
  classical
  ext y
  rw [Finset.image_image]
  unfold ChainGraph.kRs
  rw [fwdMeet_alpha hpos hk ha hr, kept_alpha hpos hk ha]
  constructor
  · intro hy
    obtain ⟨⟨z', s⟩, hp, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hp, -⟩ := Finset.mem_filter.mp hp
    obtain ⟨hz', hs⟩ := Finset.mem_product.mp hp
    obtain ⟨hs, hs0⟩ := Finset.mem_filter.mp hs
    obtain ⟨hsS, -⟩ := Finset.mem_filter.mp hs
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hz'
    have hzr : z / r < Hb k := by rwa [Nat.div_lt_iff_lt_mul hr, ← Finset.mem_range]
    refine Finset.mem_image.mpr ⟨(z, s), Finset.mem_product.mpr ⟨hz,
      Finset.mem_filter.mpr ⟨hsS, hs0⟩⟩, ?_⟩
    dsimp only
    rw [rIn_alpha hpos hk ha hzr hr (isCloser_of_mem_S hsS)]
    rfl
  · intro hy
    obtain ⟨⟨z, s⟩, hp, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hz, hs⟩ := Finset.mem_product.mp hp
    obtain ⟨hsS, hs0⟩ := Finset.mem_filter.mp hs
    have hzr : z / r < Hb k := by rwa [Nat.div_lt_iff_lt_mul hr, ← Finset.mem_range]
    have hR := rIn_alpha hpos hk ha hzr hr (isCloser_of_mem_S hsS)
    have hne2 : σ' s ≠ 2 := by
      have h0 : σ' s = 0 := hs0
      omega
    refine Finset.mem_image.mpr ⟨(6 * z + 3, s), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨z, hz, rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hsS, hne2⟩, hs0⟩⟩, ?_⟩, ?_⟩
    · dsimp only
      rw [hR]
      exact Finset.singleton_nonempty _
    · dsimp only
      rw [hR]
      rfl

include hpos in
lemma kRo_alpha (hk : 0 < k) {a : ℕ} (ha : a < M) (hr : 0 < r) {σ' : ℕ → ℕ}
    (hσ : ∀ s, σ' s ≤ 2) :
    (graph k M r).kRo ((graph k M r).liveAt pos (pos (6 * a))) (6 * a) σ' =
      ((range (Hb k) ×ˢ ops σ' (S k a)).image (fun x => Content.Ro x.1 x.2)).image (tr k r) := by
  classical
  ext y
  rw [Finset.image_image]
  unfold ChainGraph.kRo
  rw [fwdMeet_alpha hpos hk ha hr, opp_alpha hpos hk ha hσ]
  constructor
  · intro hy
    obtain ⟨⟨z', s⟩, hp, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hp, -⟩ := Finset.mem_filter.mp hp
    obtain ⟨hz', hs⟩ := Finset.mem_product.mp hp
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hz'
    have hzr : z / r < Hb k := by rwa [Nat.div_lt_iff_lt_mul hr, ← Finset.mem_range]
    refine Finset.mem_image.mpr ⟨(z / r, s), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hzr, hs⟩, ?_⟩
    dsimp only
    rw [rIn_alpha hpos hk ha hzr hr (isCloser_of_mem_S (Finset.mem_filter.mp hs).1)]
    rfl
  · intro hy
    obtain ⟨⟨b, s⟩, hp, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hb, hs⟩ := Finset.mem_product.mp hp
    have hb' := Finset.mem_range.mp hb
    have hz : b * r < Hb k * r := Nat.mul_lt_mul_of_pos_right hb' hr
    have hzr : b * r / r = b := Nat.mul_div_cancel b hr
    have hcl := isCloser_of_mem_S (Finset.mem_filter.mp hs).1
    have hR := rIn_alpha hpos hk ha (show b * r / r < Hb k by rw [hzr]; exact hb') hr hcl
    refine Finset.mem_image.mpr ⟨(6 * (b * r) + 3, s), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨b * r, Finset.mem_range.mpr hz, rfl⟩, hs⟩,
        ?_⟩, ?_⟩
    · dsimp only
      rw [hR]
      exact Finset.singleton_nonempty _
    · dsimp only
      rw [hR, hzr]
      rfl

include hpos in
lemma kU_alpha (hk : 0 < k) {a : ℕ} (ha : a < M) (hr : 0 < r) {σ' : ℕ → ℕ}
    (hσ : ∀ s, σ' s ≤ 2) :
    (graph k M r).kU ((graph k M r).liveAt pos (pos (6 * a))) (6 * a) σ' =
      (if (ents σ' (S k a)).Nonempty then
        (range (Hb k * r)).image (fun z => Content.U z (ents σ' (S k a))) else ∅).image
        (tr k r) := by
  classical
  have hU : ∀ z < Hb k * r, (graph k M r).uCont ((graph k M r).liveAt pos (pos (6 * a)))
      (6 * a) σ' (6 * z + 3) = (ents σ' (S k a)).image (uEnt k r z) :=
    fun z hz => uCont_alpha hpos hk ha hr hz hσ
  ext y
  unfold ChainGraph.kU
  rw [fwdMeet_alpha hpos hk ha hr]
  split_ifs with hne
  · rw [Finset.image_image]
    constructor
    · intro hy
      obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hz', -⟩ := Finset.mem_filter.mp hz'
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hz'
      refine Finset.mem_image.mpr ⟨z, hz, ?_⟩
      rw [hU z (Finset.mem_range.mp hz)]
      rfl
    · intro hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      have hU' := hU z (Finset.mem_range.mp hz)
      refine Finset.mem_image.mpr ⟨6 * z + 3, Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨z, hz, rfl⟩, ?_⟩, ?_⟩
      · rw [hU']
        exact hne.image _
      · rw [hU']
        rfl
  · rw [Finset.image_empty]
    constructor
    · intro hy
      obtain ⟨z', hz', -⟩ := Finset.mem_image.mp hy
      obtain ⟨hz', hne'⟩ := Finset.mem_filter.mp hz'
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hz'
      rw [hU z (Finset.mem_range.mp hz)] at hne'
      exact absurd (Finset.image_nonempty.mp hne') hne
    · intro hy
      exact absurd hy (Finset.notMem_empty y)

include hpos in
lemma kB_alpha (hk : 0 < k) {a : ℕ} (ha : a < M) (hr : 0 < r) {σ' : ℕ → ℕ}
    (hσ : ∀ s, σ' s ≤ 2) :
    (graph k M r).kB ((graph k M r).liveAt pos (pos (6 * a))) (6 * a) σ' =
      ((range (Hb k) ×ˢ ops σ' (S k a)).image (fun x => Content.B x.1 x.2)).image (tr k r) := by
  classical
  ext y
  rw [Finset.image_image]
  unfold ChainGraph.kB
  rw [fwdTwo_alpha hpos hk ha, opp_alpha hpos hk ha hσ]
  constructor
  · intro hy
    obtain ⟨⟨y2, s⟩, hp, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hp, -⟩ := Finset.mem_filter.mp hp
    obtain ⟨hy2, hs⟩ := Finset.mem_product.mp hp
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hy2
    have hh' := Finset.mem_range.mp hh
    refine Finset.mem_image.mpr ⟨(h, s), Finset.mem_product.mpr ⟨hh, hs⟩, ?_⟩
    dsimp only
    rw [bnode_alpha hpos hk ha hh' hr (isCloser_of_mem_S (Finset.mem_filter.mp hs).1)]
    rfl
  · intro hy
    obtain ⟨⟨h, s⟩, hp, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hh, hs⟩ := Finset.mem_product.mp hp
    have hh' := Finset.mem_range.mp hh
    have hB := bnode_alpha hpos hk ha hh' hr (isCloser_of_mem_S (Finset.mem_filter.mp hs).1)
    refine Finset.mem_image.mpr ⟨(6 * h + 2, s), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_image.mpr ⟨h, hh, rfl⟩, hs⟩, ?_⟩, ?_⟩
    · dsimp only
      rw [hB]
      exact (band_nonempty hr h).image _
    · dsimp only
      rw [hB]
      rfl

include hpos in
lemma kG_alpha (hk : 0 < k) {a : ℕ} (ha : a < M) (hr : 0 < r) {σ' : ℕ → ℕ}
    (hσ : ∀ s, σ' s ≤ 2) :
    (graph k M r).kG ((graph k M r).liveAt pos (pos (6 * a))) (6 * a) σ' =
      ((range (Hb k)).image (fun h => Content.G h (ents σ' (S k a)) (ops σ' (S k a)))).image
        (tr k r) := by
  classical
  have hEO : (ents σ' (S k a)).Nonempty ∨ (ops σ' (S k a)).Nonempty := by
    rcases (ops σ' (S k a)).eq_empty_or_nonempty with h0 | h0
    · left
      rw [← Finset.card_pos, card_ents, h0, Finset.card_empty, Nat.sub_zero, card_S]
      exact hk
    · exact Or.inr h0
  ext y
  rw [Finset.image_image]
  unfold ChainGraph.kG
  rw [fwdTwo_alpha hpos hk ha]
  constructor
  · intro hy
    obtain ⟨y2, hy2, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hy2, -⟩ := Finset.mem_filter.mp hy2
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hy2
    have hh' := Finset.mem_range.mp hh
    refine Finset.mem_image.mpr ⟨h, hh, ?_⟩
    rw [gU_alpha hpos hk ha hr hh' hσ, gB_alpha hpos hk ha hr hh' hσ]
    rfl
  · intro hy
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hy
    have hh' := Finset.mem_range.mp hh
    refine Finset.mem_image.mpr ⟨6 * h + 2, Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨h, hh, rfl⟩, ?_⟩, ?_⟩
    · rw [gU_alpha hpos hk ha hr hh' hσ, gB_alpha hpos hk ha hr hh' hσ]
      rcases hEO with hE | hO
      · left
        simp only [hE, ↓reduceIte]
        exact (band_nonempty hr h).image _
      · right
        exact hO.image _
    · rw [gU_alpha hpos hk ha hr hh' hσ, gB_alpha hpos hk ha hr hh' hσ]
      rfl

include hpos in
/-- At alpha `a`'s turn the checker's join under a keying by `0`, `1` and `2` adds exactly the
model's nodes, translated. -/
lemma kNodes_alpha (hk : 0 < k) {a : ℕ} (ha : a < M) (hr : 0 < r) {σ' : ℕ → ℕ}
    (hσ : ∀ s, σ' s ≤ 2) :
    (graph k M r).kNodes ((graph k M r).liveAt pos (pos (6 * a))) (6 * a) σ' =
      (made (Hb k) r σ' (S k a)).image (tr k r) := by
  have h2k : 0 < 2 * k := by omega
  have hl := mem_live_alpha hpos hk ha (t0 ha h2k (by norm_num : 0 < 2)) (Or.inl rfl)
    (Or.inr (by omega))
  have hf : (graph k M r).FatOut (6 * a, 6 * (2 * (0 * M + a) + 0) + 1) :=
    ⟨(6 * a, 6 * (2 * (0 * M + a) + 1) + 1), t0 ha h2k (by norm_num), rfl,
      by dsimp only; omega, by rw [k0 ha h2k (by norm_num), k0 ha h2k (by norm_num)]⟩
  have hst : (starts ((graph k M r).liveAt pos (pos (6 * a))) (6 * a)).Nonempty := by
    rw [starts_alpha hpos hk ha, ← Finset.card_pos, card_S]
    exact hk
  rw [(graph k M r).kNodes_of σ' hl hf hst, kP_alpha hpos hk ha σ', kRs_alpha hpos hk ha hr σ',
    kRo_alpha hpos hk ha hr hσ, kU_alpha hpos hk ha hr hσ, kB_alpha hpos hk ha hr hσ,
    kG_alpha hpos hk ha hr hσ]
  unfold made
  simp only [Finset.image_union]

include hpos in
/-- Before alpha `a`'s turn, the shared nodes are the earlier alphas' model nodes, translated. -/
lemma kStore_alpha (hk : 0 < k) {a : ℕ} (ha : a < M) (hr : 0 < r) {σ : ℕ → ℕ → ℕ}
    (hσ : ∀ v s, σ v s ≤ 2) :
    (graph k M r).kStore pos σ (6 * a) =
      (store (Hb k) r M (fun a => pos (6 * a)) (S k) (fun a => σ (6 * a)) a).image (tr k r) := by
  classical
  ext y
  unfold ChainGraph.kStore store
  rw [Finset.biUnion_image]
  constructor
  · intro hy
    obtain ⟨u, hu, hy⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨-, hu⟩ := Finset.mem_filter.mp hu
    obtain ⟨h0, hM⟩ := before_alpha hpos hk ha hu
    obtain ⟨a', rfl⟩ : ∃ a', u = 6 * a' := ⟨u / 6, by omega⟩
    have hM' : a' < M := by omega
    rw [kNodes_alpha hpos hk hM' hr (hσ _)] at hy
    exact Finset.mem_biUnion.mpr ⟨a', Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hM', hu⟩, hy⟩
  · intro hy
    obtain ⟨a', ha', hy⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨ha', hpa⟩ := Finset.mem_filter.mp ha'
    have ha'' := Finset.mem_range.mp ha'
    refine Finset.mem_biUnion.mpr ⟨6 * a', Finset.mem_filter.mpr ⟨?_, hpa⟩, ?_⟩
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨_, t0 (r := r) (e := 0) ha'' (by omega : 0 < 2 * k) (by norm_num), rfl⟩)
    · rw [kNodes_alpha hpos hk ha'' hr (hσ _)]
      exact hy

include hpos in
/-- At alpha `a`'s turn, what a keying by `0`, `1` and `2` adds over the nodes shared before it is
the model's cost along the alphas' run in the order `pos`. -/
lemma kCost_alpha (hk : 0 < k) {a : ℕ} (ha : a < M) (hr : 0 < r) {σ : ℕ → ℕ → ℕ}
    (hσ : ∀ v s, σ v s ≤ 2) {σ' : ℕ → ℕ} (hσ' : ∀ s, σ' s ≤ 2) :
    (graph k M r).kCost ((graph k M r).kStore pos σ (6 * a))
        ((graph k M r).liveAt pos (pos (6 * a))) (6 * a) σ' =
      cost (Hb k) r (band r) (store (Hb k) r M (fun a => pos (6 * a)) (S k)
        (fun a => σ (6 * a)) a) σ' (S k a) := by
  classical
  have hgoodSt : ∀ x ∈ store (Hb k) r M (fun a => pos (6 * a)) (S k) (fun a => σ (6 * a)) a,
      Good k x := by
    intro x hx
    obtain ⟨j, -, hx⟩ := Finset.mem_biUnion.mp hx
    exact made_good (hσ _) hx
  have hgoodM : ∀ x ∈ made (Hb k) r σ' (S k a), Good k x := fun x hx => made_good hσ' hx
  unfold ChainGraph.kCost cost
  rw [kNodes_alpha hpos hk ha hr hσ', kStore_alpha hpos hk ha hr hσ]
  have hsd : (made (Hb k) r σ' (S k a)).image (tr k r) \
      (store (Hb k) r M (fun a => pos (6 * a)) (S k) (fun a => σ (6 * a)) a).image (tr k r) =
      (made (Hb k) r σ' (S k a) \
        store (Hb k) r M (fun a => pos (6 * a)) (S k) (fun a => σ (6 * a)) a).image (tr k r) := by
    ext y
    constructor
    · intro hy
      obtain ⟨hy1, hy2⟩ := Finset.mem_sdiff.mp hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy1
      exact Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, fun hxs =>
        hy2 (Finset.mem_image_of_mem _ hxs)⟩, rfl⟩
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ hx1, fun hxs => ?_⟩
      obtain ⟨x', hx', he⟩ := Finset.mem_image.mp hxs
      exact hx2 (tr_inj hr (hgoodSt x' hx') (hgoodM x hx1) he ▸ hx')
  rw [hsd, Finset.sum_image (fun x hx x' hx' he =>
    tr_inj hr (hgoodM x (Finset.mem_sdiff.mp hx).1) (hgoodM x' (Finset.mem_sdiff.mp hx').1) he)]
  apply Finset.sum_congr rfl
  intro x hx
  rw [tr_size (hgoodM x (Finset.mem_sdiff.mp hx).1)]

end Alpha

/-- Along any run of the `2^k` alphas in any order `p` whose choices add at most what joint keying
would, each alpha adds at least `H r (2 k + 1)`. -/
lemma run_ge (hk : 25 ≤ k) (p : ℕ → ℕ) (σq : ℕ → ℕ → ℕ)
    (hgreedy : ∀ a < 2 ^ k,
      cost (Hb k) (2 ^ k) (band (2 ^ k)) (store (Hb k) (2 ^ k) (2 ^ k) p (S k) σq a) (σq a)
        (S k a) ≤
      cost (Hb k) (2 ^ k) (band (2 ^ k)) (store (Hb k) (2 ^ k) (2 ^ k) p (S k) σq a) joint
        (S k a)) :
    2 ^ k * (Hb k * 2 ^ k * (1 + 2 * k)) ≤ ∑ a ∈ range (2 ^ k),
      cost (Hb k) (2 ^ k) (band (2 ^ k)) (store (Hb k) (2 ^ k) (2 ^ k) p (S k) σq a) (σq a)
        (S k a) := by
  have hX := SubsetClosers.pow_ge (k := k) hk
  have p1 : 25 * k ≤ k * k := Nat.mul_le_mul_right k hk
  have p4 : k ^ 4 = k * k * k * k := by ring
  have p3 : k * k * 25 ≤ k * k * k := Nat.mul_le_mul_left (k * k) hk
  have p5 : k * k * k * 25 ≤ k * k * k * k := Nat.mul_le_mul_left (k * k * k) hk
  have hHb : 6 ≤ Hb k := by unfold Hb; nlinarith
  have hr : 3 * k < 2 * 2 ^ k := by omega
  have hlow := lockIn (Hb k) (2 ^ k) (band (2 ^ k)) (n := 2 ^ k) p (S k) σq
    (fun a _ => SubsetClosers.card_S k a) (fun a ha b hb h => SubsetClosers.S_inj ha hb h)
    (by omega) (by omega) hr (sum_band_ge hHb) hgreedy
  calc 2 ^ k * (Hb k * 2 ^ k * (1 + 2 * k)) =
      ∑ _a ∈ range (2 ^ k), Hb k * 2 ^ k * (1 + 2 * k) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum (fun a ha => (hlow a (Finset.mem_range.mp ha)).2)

/-- `2^k` alphas adding `H r (2 k + 1)` each outgrow `C (2 k + 1)^2 N` once `k ≥ 6 C + 25`. -/
lemma bound_lt (C : ℕ) (hk : 6 * C + 25 ≤ k) :
    C * (2 * k + 1) ^ 2 * (graph k (2 ^ k) (2 ^ k)).E.card <
      2 ^ k * (Hb k * 2 ^ k * (1 + 2 * k)) := by
  have hX := SubsetClosers.pow_ge (k := k) (by omega)
  have hk1 : 1 ≤ k := by omega
  have hk25 : 25 ≤ k := by omega
  have p1 : 25 * k ≤ k * k := Nat.mul_le_mul_right k hk25
  have p2 : k * k * 25 ≤ k * k * k := Nat.mul_le_mul_left (k * k) hk25
  have p3 : k * k * k * 25 ≤ k * k * k * k := Nat.mul_le_mul_left (k * k * k) hk25
  have p4 : k ^ 4 = k * k * k * k := by ring
  have hN := card_N_le (k := k) (M := 2 ^ k) (r := 2 ^ k)
  generalize hXdef : 2 ^ k = X at hX hN ⊢
  have hk3 : 8 * (k * k * k) + 24 * (k * k) + 7 * k + 3 ≤ X := by omega
  have hk4 : 8 * (k * k * k) + 2 * k ≤ X := by omega
  have hX1 : 1 ≤ X := by omega
  have hN7 : (graph k X X).E.card ≤ 7 * (X * X) := by
    have e1 : X * (2 * k) * 2 + X * pad k X X + 2 * k * X * 2 * (2 * k) + Hb k * (3 * X) +
        Hb k * X * (2 * k) + Hb k * (2 * k) + (X * k + 2 * k) =
        5 * (X * X) + X * (8 * (k * k * k) + 24 * (k * k) + 7 * k + 3) +
          (8 * (k * k * k) + 2 * k) := by
      unfold pad top Hb
      ring
    have e2 : X * (8 * (k * k * k) + 24 * (k * k) + 7 * k + 3) ≤ X * X :=
      Nat.mul_le_mul_left X hk3
    have e3 : 8 * (k * k * k) + 2 * k ≤ X * X := le_trans hk4 (Nat.le_mul_self X)
    omega
  have h7 : 7 * C * (2 * k + 1) < 4 * k * k := by nlinarith [Nat.mul_le_mul_left k hk]
  have hpos : 0 < (2 * k + 1) * (X * X) := by positivity
  calc C * (2 * k + 1) ^ 2 * (graph k X X).E.card ≤ C * (2 * k + 1) ^ 2 * (7 * (X * X)) :=
        Nat.mul_le_mul_left _ hN7
    _ = 7 * C * (2 * k + 1) * ((2 * k + 1) * (X * X)) := by ring
    _ < 4 * k * k * ((2 * k + 1) * (X * X)) := (Nat.mul_lt_mul_right hpos).mpr h7
    _ = X * (Hb k * X * (1 + 2 * k)) := by unfold Hb; ring

/-- R19 refuted: the value keyed per value (mode 'mixed') and the value keyed per rest start (mode
'perstart') are not `O(w^2 N)`. On the lock-in family with `k` pairs of closers, `2^k` alphas and
`2^k` meeting values per block, in any order non-increasing in degree, let each value `v` key its
rest starts by `σ v` (`0` start, `1` opposite, `2` joint) at no more than joint keying's price over
the nodes already shared, as the cheapest of the three uniform keyings does and as a pass from it
that accepts only cheaper keyings does. Then the alphas' backward sides alone add more than
`C (2 k + 1)^2 N` once `k ≥ 6 C + 25`, for the stated cover of `2 k + 1` chains. -/
theorem keyed_not_quadratic (C : ℕ) (hk : 6 * C + 25 ≤ k) {pos : ℕ → ℕ}
    (hpos : ∀ u v, pos u < pos v →
      (graph k (2 ^ k) (2 ^ k)).deg v ≤ (graph k (2 ^ k) (2 ^ k)).deg u)
    (σ : ℕ → ℕ → ℕ) (hσ : ∀ v s, σ v s ≤ 2)
    (hgreedy : ∀ a < 2 ^ k,
      (graph k (2 ^ k) (2 ^ k)).kCost ((graph k (2 ^ k) (2 ^ k)).kStore pos σ (6 * a))
        ((graph k (2 ^ k) (2 ^ k)).liveAt pos (pos (6 * a))) (6 * a) (σ (6 * a)) ≤
      (graph k (2 ^ k) (2 ^ k)).kCost ((graph k (2 ^ k) (2 ^ k)).kStore pos σ (6 * a))
        ((graph k (2 ^ k) (2 ^ k)).liveAt pos (pos (6 * a))) (6 * a) (fun _ => 2)) :
    C * (2 * k + 1) ^ 2 * (graph k (2 ^ k) (2 ^ k)).E.card <
      ∑ a ∈ range (2 ^ k), (graph k (2 ^ k) (2 ^ k)).kCost
        ((graph k (2 ^ k) (2 ^ k)).kStore pos σ (6 * a))
        ((graph k (2 ^ k) (2 ^ k)).liveAt pos (pos (6 * a))) (6 * a) (σ (6 * a)) := by
  have hk0 : 0 < k := by omega
  have hr : 0 < 2 ^ k := pow_pos (by norm_num) k
  have hcost : ∀ a < 2 ^ k, ∀ σ' : ℕ → ℕ, (∀ s, σ' s ≤ 2) →
      (graph k (2 ^ k) (2 ^ k)).kCost ((graph k (2 ^ k) (2 ^ k)).kStore pos σ (6 * a))
        ((graph k (2 ^ k) (2 ^ k)).liveAt pos (pos (6 * a))) (6 * a) σ' =
      cost (Hb k) (2 ^ k) (band (2 ^ k)) (store (Hb k) (2 ^ k) (2 ^ k) (fun a => pos (6 * a))
        (S k) (fun a => σ (6 * a)) a) σ' (S k a) :=
    fun a ha σ' hσ' => kCost_alpha hpos hk0 ha hr hσ hσ'
  have hrun := run_ge (k := k) (by omega) (fun a => pos (6 * a)) (fun a => σ (6 * a))
    (fun a ha => by
      have h := hgreedy a ha
      rw [hcost a ha (σ (6 * a)) (hσ _), hcost a ha (fun _ => 2) (fun _ => le_refl 2)] at h
      exact h)
  calc C * (2 * k + 1) ^ 2 * (graph k (2 ^ k) (2 ^ k)).E.card <
        2 ^ k * (Hb k * 2 ^ k * (1 + 2 * k)) := bound_lt C hk
    _ ≤ _ := hrun
    _ = _ := Finset.sum_congr rfl
        (fun a ha => (hcost a (Finset.mem_range.mp ha) (σ (6 * a)) (hσ _)).symm)

end LockIn

end BaseMonoidLattice
