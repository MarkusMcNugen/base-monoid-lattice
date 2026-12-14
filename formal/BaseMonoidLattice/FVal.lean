/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import Mathlib

/-!
# Factorized values

`docs/MULTI_BASE_LATTICE.md`, What must be proved: a factorized value's expansion is the joint set,
with every union disjoint. A value is a term over leaves of type `α`: a leaf, the empty union
`zero`, the empty product `one`, a binary union `add` or a binary product `mul`. It stands for a
set of leaf sets (`exp`): a leaf for the set holding it, a union for both children's sets, a
product for the unions of one set from each child. It is valid for keys `κ` (`Valid`) when every
union is disjoint and every product joins leaf sets whose keys are disjoint, so a union's sets
number the sum of its children's (`card_exp_add`) and a product's the product (`card_exp_mul`).
Its size is the number of its distinct subterms (`nodes`, `size`): kept hash-consed, each shared
node once.

* `sumList`, `sumOver`: a union over a list or over a finite set; valid when the values' sets are
  pairwise disjoint, of size at most the count plus one plus the values' sizes.
* `prodList`: a product over a list; over the leaves of a list with distinct keys it stands for
  the single set of the list's elements.
* `subst`: each leaf replaced by a value. Its size is at most the value's plus the replacing
  values' (`size_subst_le`); its sets are the unions, over a set of the value, of one set of each
  leaf's replacing value (`mem_exp_subst`); it is valid when the replacing values keep their keys in
  disjoint regions, one per leaf key, and each of their sets is nonempty and names its leaf
  (`valid_subst`). In a valid value the leaves of a set have distinct keys (`injOn_of_mem_exp`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

/-- A factorized value over leaves of type `α`. -/
inductive FVal (α : Type*) where
  | leaf (a : α)
  | zero
  | one
  | add (s t : FVal α)
  | mul (s t : FVal α)
  deriving DecidableEq

namespace FVal

variable {α : Type*} [DecidableEq α] {ι : Type*} [DecidableEq ι]

/-- The leaf sets a value stands for. -/
def exp : FVal α → Finset (Finset α)
  | leaf a => {{a}}
  | zero => ∅
  | one => {∅}
  | add s t => s.exp ∪ t.exp
  | mul s t => image₂ (· ∪ ·) s.exp t.exp

/-- Every union disjoint, and every product joining leaf sets whose keys are disjoint. -/
def Valid (κ : α → ι) : FVal α → Prop
  | leaf _ => True
  | zero => True
  | one => True
  | add s t => s.Valid κ ∧ t.Valid κ ∧ Disjoint s.exp t.exp
  | mul s t => s.Valid κ ∧ t.Valid κ ∧ ∀ a ∈ s.exp, ∀ b ∈ t.exp, Disjoint (a.image κ) (b.image κ)

/-- The distinct subterms of a value. -/
def nodes : FVal α → Finset (FVal α)
  | leaf a => {leaf a}
  | zero => {zero}
  | one => {one}
  | add s t => insert (add s t) (s.nodes ∪ t.nodes)
  | mul s t => insert (mul s t) (s.nodes ∪ t.nodes)

/-- The size of a value kept hash-consed: its distinct subterms. -/
def size (t : FVal α) : ℕ := t.nodes.card

lemma exp_add (s t : FVal α) : (add s t).exp = s.exp ∪ t.exp := rfl

lemma exp_mul (s t : FVal α) : (mul s t).exp = image₂ (· ∪ ·) s.exp t.exp := rfl

lemma valid_add {κ : α → ι} {s t : FVal α} :
    (add s t).Valid κ ↔ s.Valid κ ∧ t.Valid κ ∧ Disjoint s.exp t.exp := Iff.rfl

lemma valid_mul {κ : α → ι} {s t : FVal α} :
    (mul s t).Valid κ ↔
      s.Valid κ ∧ t.Valid κ ∧ ∀ a ∈ s.exp, ∀ b ∈ t.exp, Disjoint (a.image κ) (b.image κ) :=
  Iff.rfl

omit [DecidableEq α] in
/-- Leaf sets with disjoint keys are disjoint. -/
lemma disjoint_of_image {κ : α → ι} {a b : Finset α} (h : Disjoint (a.image κ) (b.image κ)) :
    Disjoint a b := by
  rw [Finset.disjoint_left]
  intro x hxa hxb
  exact Finset.disjoint_left.mp h (Finset.mem_image_of_mem κ hxa) (Finset.mem_image_of_mem κ hxb)

/-- A valid union's sets number the sum of its children's. -/
lemma card_exp_add {κ : α → ι} {s t : FVal α} (h : (add s t).Valid κ) :
    (add s t).exp.card = s.exp.card + t.exp.card :=
  Finset.card_union_of_disjoint h.2.2

/-- A valid product's sets number the product of its children's: joined with disjoint keys, the
two parts of a union are recovered from it. -/
lemma card_exp_mul {κ : α → ι} {s t : FVal α} (h : (mul s t).Valid κ) :
    (mul s t).exp.card = s.exp.card * t.exp.card := by
  rw [exp_mul]
  apply Finset.card_image₂_iff.mpr
  rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' heq
  simp only [Set.mem_prod, Finset.mem_coe] at hab hab'
  simp only at heq
  have hab'' : Disjoint a b' := disjoint_of_image (h.2.2 a hab.1 b' hab'.2)
  have ha'b : Disjoint a' b := disjoint_of_image (h.2.2 a' hab'.1 b hab.2)
  have h1 : a ⊆ a' := by
    intro x hx
    have hx' : x ∈ a' ∪ b' := heq ▸ Finset.mem_union_left b hx
    rcases Finset.mem_union.mp hx' with h' | h'
    · exact h'
    · exact absurd h' (Finset.disjoint_left.mp hab'' hx)
  have h2 : a' ⊆ a := by
    intro x hx
    have hx' : x ∈ a ∪ b := heq.symm ▸ Finset.mem_union_left b' hx
    rcases Finset.mem_union.mp hx' with h' | h'
    · exact h'
    · exact absurd h' (Finset.disjoint_left.mp ha'b hx)
  have h3 : b ⊆ b' := by
    intro x hx
    have hx' : x ∈ a' ∪ b' := heq ▸ Finset.mem_union_right a hx
    rcases Finset.mem_union.mp hx' with h' | h'
    · exact absurd hx (Finset.disjoint_left.mp ha'b h')
    · exact h'
  have h4 : b' ⊆ b := by
    intro x hx
    have hx' : x ∈ a ∪ b := heq.symm ▸ Finset.mem_union_right a' hx
    rcases Finset.mem_union.mp hx' with h' | h'
    · exact absurd hx (Finset.disjoint_left.mp hab'' h')
    · exact h'
  exact Prod.ext (Finset.Subset.antisymm h1 h2) (Finset.Subset.antisymm h3 h4)

lemma size_leaf (a : α) : (leaf a).size = 1 := by
  simp [size, nodes]

lemma size_zero : (zero : FVal α).size = 1 := by
  simp [size, nodes]

lemma size_one : (one : FVal α).size = 1 := by
  simp [size, nodes]

lemma nodes_add (s t : FVal α) : (add s t).nodes = insert (add s t) (s.nodes ∪ t.nodes) := rfl

lemma nodes_mul (s t : FVal α) : (mul s t).nodes = insert (mul s t) (s.nodes ∪ t.nodes) := rfl

lemma size_add_le (s t : FVal α) : (add s t).size ≤ 1 + s.size + t.size := by
  have h1 := Finset.card_insert_le (add s t) (s.nodes ∪ t.nodes)
  have h2 := Finset.card_union_le s.nodes t.nodes
  change (add s t).nodes.card ≤ 1 + s.nodes.card + t.nodes.card
  rw [nodes_add]
  omega

lemma size_mul_le (s t : FVal α) : (mul s t).size ≤ 1 + s.size + t.size := by
  have h1 := Finset.card_insert_le (mul s t) (s.nodes ∪ t.nodes)
  have h2 := Finset.card_union_le s.nodes t.nodes
  change (mul s t).nodes.card ≤ 1 + s.nodes.card + t.nodes.card
  rw [nodes_mul]
  omega

/-- A union over a list. -/
def sumList : List (FVal α) → FVal α
  | [] => zero
  | s :: l => add s (sumList l)

lemma mem_exp_sumList {l : List (FVal α)} {x : Finset α} :
    x ∈ (sumList l).exp ↔ ∃ s ∈ l, x ∈ s.exp := by
  induction l with
  | nil => simp [sumList, exp]
  | cons s l ih =>
      simp only [sumList, exp_add, Finset.mem_union, ih, List.mem_cons]
      constructor
      · rintro (h | ⟨t, ht, hx⟩)
        · exact ⟨s, Or.inl rfl, h⟩
        · exact ⟨t, Or.inr ht, hx⟩
      · rintro ⟨t, rfl | ht, hx⟩
        · exact Or.inl hx
        · exact Or.inr ⟨t, ht, hx⟩

lemma valid_sumList {κ : α → ι} {l : List (FVal α)} (hv : ∀ s ∈ l, s.Valid κ)
    (hd : l.Pairwise (fun s t => Disjoint s.exp t.exp)) : (sumList l).Valid κ := by
  induction l with
  | nil => exact trivial
  | cons s l ih =>
      rw [List.pairwise_cons] at hd
      refine ⟨hv s List.mem_cons_self, ih (fun t ht => hv t (List.mem_cons_of_mem s ht)) hd.2,
        ?_⟩
      rw [Finset.disjoint_left]
      intro x hxs hxl
      obtain ⟨t, ht, hxt⟩ := mem_exp_sumList.mp hxl
      exact Finset.disjoint_left.mp (hd.1 t ht) hxs hxt

lemma size_sumList_le (l : List (FVal α)) :
    (sumList l).size ≤ l.length + 1 + (l.map size).sum := by
  induction l with
  | nil => simp [sumList, size_zero]
  | cons s l ih =>
      calc (sumList (s :: l)).size ≤ 1 + s.size + (sumList l).size := size_add_le _ _
        _ ≤ 1 + s.size + (l.length + 1 + (l.map size).sum) := by omega
        _ = (s :: l).length + 1 + ((s :: l).map size).sum := by
            simp only [List.length_cons, List.map_cons, List.sum_cons]
            ring

/-- A union over a finite set, through its list. -/
noncomputable def sumOver {β : Type*} (S : Finset β) (f : β → FVal α) : FVal α :=
  sumList (S.toList.map f)

variable {β : Type*}

lemma mem_exp_sumOver {S : Finset β} {f : β → FVal α} {x : Finset α} :
    x ∈ (sumOver S f).exp ↔ ∃ b ∈ S, x ∈ (f b).exp := by
  unfold sumOver
  rw [mem_exp_sumList]
  simp only [List.mem_map, Finset.mem_toList]
  constructor
  · rintro ⟨s, ⟨b, hb, rfl⟩, hx⟩
    exact ⟨b, hb, hx⟩
  · rintro ⟨b, hb, hx⟩
    exact ⟨f b, ⟨b, hb, rfl⟩, hx⟩

lemma valid_sumOver {κ : α → ι} {S : Finset β} {f : β → FVal α}
    (hv : ∀ b ∈ S, (f b).Valid κ)
    (hd : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → Disjoint (f b).exp (f c).exp) :
    (sumOver S f).Valid κ := by
  unfold sumOver
  apply valid_sumList
  · intro s hs
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hs
    exact hv b (Finset.mem_toList.mp hb)
  · rw [List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun hb hc hbc =>
      hd _ (Finset.mem_toList.mp hb) _ (Finset.mem_toList.mp hc) hbc) S.nodup_toList

lemma size_sumOver_le (S : Finset β) (f : β → FVal α) :
    (sumOver S f).size ≤ S.card + 1 + ∑ b ∈ S, (f b).size := by
  unfold sumOver
  calc (sumList (S.toList.map f)).size
      ≤ (S.toList.map f).length + 1 + ((S.toList.map f).map size).sum := size_sumList_le _
    _ = S.card + 1 + ∑ b ∈ S, (f b).size := by
        rw [List.length_map, Finset.length_toList, List.map_map]
        congr 1
        exact Finset.sum_map_toList S (fun b => (f b).size)

/-- A union over a finite set stands for the union of its values' sets; disjoint, they number
the sum of the values' counts. -/
lemma card_exp_sumOver {S : Finset β} {f : β → FVal α}
    (hd : ∀ b ∈ S, ∀ c ∈ S, b ≠ c → Disjoint (f b).exp (f c).exp) :
    (sumOver S f).exp.card = ∑ b ∈ S, (f b).exp.card := by
  have hset : (sumOver S f).exp = S.biUnion (fun b => (f b).exp) := by
    ext x
    rw [mem_exp_sumOver, Finset.mem_biUnion]
  rw [hset]
  exact Finset.card_biUnion (fun b hb c hc hbc => hd b hb c hc hbc)

/-- A product over a list. -/
def prodList : List (FVal α) → FVal α
  | [] => one
  | s :: l => mul s (prodList l)

/-- The product of the leaves of a list stands for the one set of its elements. -/
lemma exp_prodList_leaf (l : List α) : (prodList (l.map leaf)).exp = {l.toFinset} := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.map_cons, prodList, exp_mul, ih, exp, List.toFinset_cons]
      rw [Finset.image₂_singleton]
      rfl

/-- With distinct keys along the list, the product of its leaves is valid. -/
lemma valid_prodList_leaf {κ : α → ι} {l : List α} (hl : (l.map κ).Nodup) :
    (prodList (l.map leaf)).Valid κ := by
  induction l with
  | nil => exact trivial
  | cons a l ih =>
      rw [List.map_cons, List.nodup_cons] at hl
      refine ⟨trivial, ih hl.2, ?_⟩
      intro x hx y hy
      rw [exp, Finset.mem_singleton] at hx
      rw [exp_prodList_leaf, Finset.mem_singleton] at hy
      subst hx hy
      rw [Finset.image_singleton, Finset.disjoint_singleton_left, Finset.mem_image]
      rintro ⟨b, hb, hba⟩
      exact hl.1 (List.mem_map.mpr ⟨b, List.mem_toFinset.mp hb, hba⟩)

lemma size_prodList_le (l : List (FVal α)) :
    (prodList l).size ≤ l.length + 1 + (l.map size).sum := by
  induction l with
  | nil => simp [prodList, size_one]
  | cons s l ih =>
      calc (prodList (s :: l)).size ≤ 1 + s.size + (prodList l).size := size_mul_le _ _
        _ ≤ 1 + s.size + (l.length + 1 + (l.map size).sum) := by omega
        _ = (s :: l).length + 1 + ((s :: l).map size).sum := by
            simp only [List.length_cons, List.map_cons, List.sum_cons]
            ring

/-- The product of the leaves of a list has size at most twice its length plus one. -/
lemma size_prodList_leaf_le (l : List α) : (prodList (l.map leaf)).size ≤ 2 * l.length + 1 := by
  have h := size_prodList_le (l.map (leaf : α → FVal α))
  rw [List.length_map, List.map_map] at h
  have hc : (l.map (size ∘ (leaf : α → FVal α))).sum = l.length := by
    have hf : (size ∘ (leaf : α → FVal α)) = fun _ => 1 := by
      funext a
      exact size_leaf a
    rw [hf, List.map_const', List.sum_replicate, smul_eq_mul, mul_one]
  omega

/-- In a valid value, the leaves of each set have distinct keys. -/
lemma injOn_of_mem_exp {κ : α → ι} : ∀ {t : FVal α}, t.Valid κ → ∀ S ∈ t.exp, Set.InjOn κ S
  | leaf a, _, S, hS => by
      rw [exp, Finset.mem_singleton] at hS
      subst hS
      intro x hx y hy _
      rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
      rw [hx, hy]
  | zero, _, S, hS => by simp [exp] at hS
  | one, _, S, hS => by
      rw [exp, Finset.mem_singleton] at hS
      subst hS
      simp
  | add s t, ht, S, hS => by
      rcases Finset.mem_union.mp hS with h | h
      · exact injOn_of_mem_exp ht.1 S h
      · exact injOn_of_mem_exp ht.2.1 S h
  | mul s t, ht, S, hS => by
      obtain ⟨A, hA, B, hB, rfl⟩ := Finset.mem_image₂.mp hS
      have hAi := injOn_of_mem_exp ht.1 A hA
      have hBi := injOn_of_mem_exp ht.2.1 B hB
      have hd := ht.2.2 A hA B hB
      intro x hx y hy hxy
      rw [Finset.coe_union, Set.mem_union] at hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact hAi hx hy hxy
      · exact absurd (hxy ▸ Finset.mem_image_of_mem κ hx)
          (Finset.disjoint_right.mp hd (Finset.mem_image_of_mem κ hy))
      · exact absurd (hxy ▸ Finset.mem_image_of_mem κ hx)
          (Finset.disjoint_left.mp hd (Finset.mem_image_of_mem κ hy))
      · exact hBi hx hy hxy

variable [DecidableEq β]

/-- The leaves of a value. -/
def leaves : FVal β → Finset β
  | leaf b => {b}
  | zero => ∅
  | one => ∅
  | add s t => s.leaves ∪ t.leaves
  | mul s t => s.leaves ∪ t.leaves

/-- Each leaf of a value is one of its nodes. -/
lemma leaf_mem_nodes : ∀ {t : FVal β} {b : β}, b ∈ t.leaves → leaf b ∈ t.nodes
  | leaf a, b, hb => by
      rw [leaves, Finset.mem_singleton] at hb
      rw [hb]
      exact Finset.mem_singleton_self _
  | zero, b, hb => by simp [leaves] at hb
  | one, b, hb => by simp [leaves] at hb
  | add s t, b, hb => by
      rw [nodes_add]
      apply Finset.mem_insert_of_mem
      rcases Finset.mem_union.mp hb with h | h
      · exact Finset.mem_union_left _ (leaf_mem_nodes h)
      · exact Finset.mem_union_right _ (leaf_mem_nodes h)
  | mul s t, b, hb => by
      rw [nodes_mul]
      apply Finset.mem_insert_of_mem
      rcases Finset.mem_union.mp hb with h | h
      · exact Finset.mem_union_left _ (leaf_mem_nodes h)
      · exact Finset.mem_union_right _ (leaf_mem_nodes h)

/-- A value has at most as many leaves as nodes. -/
lemma card_leaves_le_size (t : FVal β) : t.leaves.card ≤ t.size :=
  Finset.card_le_card_of_injOn leaf (fun _ hb => leaf_mem_nodes hb)
    (fun _ _ _ _ h => leaf.inj h)

/-- Each leaf replaced by a value. -/
def subst (f : β → FVal α) : FVal β → FVal α
  | leaf b => f b
  | zero => zero
  | one => one
  | add s t => add (subst f s) (subst f t)
  | mul s t => mul (subst f s) (subst f t)

/-- The nodes of a substituted value are the images of its own nodes and the replacing values'
nodes. -/
lemma nodes_subst_subset (f : β → FVal α) : ∀ t : FVal β,
    (subst f t).nodes ⊆ t.nodes.image (subst f) ∪ t.leaves.biUnion (fun b => (f b).nodes)
  | leaf b => by
      intro x hx
      apply Finset.mem_union_right
      rw [leaves, Finset.singleton_biUnion]
      exact hx
  | zero => by
      intro x hx
      apply Finset.mem_union_left
      rw [nodes, Finset.image_singleton]
      exact hx
  | one => by
      intro x hx
      apply Finset.mem_union_left
      rw [nodes, Finset.image_singleton]
      exact hx
  | add s t => by
      intro x hx
      change x ∈ insert (add (subst f s) (subst f t)) ((subst f s).nodes ∪ (subst f t).nodes) at hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨add s t, Finset.mem_insert_self _ _, rfl⟩
      · have hs := nodes_subst_subset f s
        have ht := nodes_subst_subset f t
        have hsub1 : s.nodes ⊆ (add s t).nodes :=
          (Finset.subset_union_left).trans (Finset.subset_insert _ _)
        have hsub2 : t.nodes ⊆ (add s t).nodes :=
          (Finset.subset_union_right).trans (Finset.subset_insert _ _)
        have hl1 : s.leaves ⊆ (add s t).leaves := Finset.subset_union_left
        have hl2 : t.leaves ⊆ (add s t).leaves := Finset.subset_union_right
        rcases Finset.mem_union.mp hx with hx | hx
        · exact Finset.union_subset_union (Finset.image_subset_image hsub1)
            (Finset.biUnion_subset_biUnion_of_subset_left _ hl1) (hs hx)
        · exact Finset.union_subset_union (Finset.image_subset_image hsub2)
            (Finset.biUnion_subset_biUnion_of_subset_left _ hl2) (ht hx)
  | mul s t => by
      intro x hx
      change x ∈ insert (mul (subst f s) (subst f t)) ((subst f s).nodes ∪ (subst f t).nodes) at hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨mul s t, Finset.mem_insert_self _ _, rfl⟩
      · have hs := nodes_subst_subset f s
        have ht := nodes_subst_subset f t
        have hsub1 : s.nodes ⊆ (mul s t).nodes :=
          (Finset.subset_union_left).trans (Finset.subset_insert _ _)
        have hsub2 : t.nodes ⊆ (mul s t).nodes :=
          (Finset.subset_union_right).trans (Finset.subset_insert _ _)
        have hl1 : s.leaves ⊆ (mul s t).leaves := Finset.subset_union_left
        have hl2 : t.leaves ⊆ (mul s t).leaves := Finset.subset_union_right
        rcases Finset.mem_union.mp hx with hx | hx
        · exact Finset.union_subset_union (Finset.image_subset_image hsub1)
            (Finset.biUnion_subset_biUnion_of_subset_left _ hl1) (hs hx)
        · exact Finset.union_subset_union (Finset.image_subset_image hsub2)
            (Finset.biUnion_subset_biUnion_of_subset_left _ hl2) (ht hx)

/-- A substituted value has size at most its own plus its leaves' replacing values'. -/
lemma size_subst_le (f : β → FVal α) (t : FVal β) :
    (subst f t).size ≤ t.size + ∑ b ∈ t.leaves, (f b).size :=
  calc (subst f t).nodes.card
      ≤ (t.nodes.image (subst f) ∪ t.leaves.biUnion (fun b => (f b).nodes)).card :=
        Finset.card_le_card (nodes_subst_subset f t)
    _ ≤ (t.nodes.image (subst f)).card + (t.leaves.biUnion (fun b => (f b).nodes)).card :=
        Finset.card_union_le _ _
    _ ≤ t.nodes.card + ∑ b ∈ t.leaves, (f b).nodes.card :=
        Nat.add_le_add Finset.card_image_le Finset.card_biUnion_le

/-- In a valid value, the sets of a substituted value are the unions, over a set of the value, of
one set of each leaf's replacing value. -/
lemma mem_exp_subst {κ : β → ι} (f : β → FVal α) :
    ∀ {t : FVal β}, t.Valid κ → ∀ {x : Finset α},
      x ∈ (subst f t).exp ↔
        ∃ S ∈ t.exp, ∃ c : β → Finset α, (∀ b ∈ S, c b ∈ (f b).exp) ∧ x = S.biUnion c
  | leaf b, _, x => by
      change x ∈ (f b).exp ↔ _
      constructor
      · intro hx
        refine ⟨{b}, Finset.mem_singleton_self _, fun _ => x, ?_, ?_⟩
        · intro b' hb'
          rw [Finset.mem_singleton] at hb'
          subst hb'
          exact hx
        · rw [Finset.singleton_biUnion]
      · rintro ⟨S, hS, c, hc, rfl⟩
        rw [exp, Finset.mem_singleton] at hS
        subst hS
        rw [Finset.singleton_biUnion]
        exact hc b (Finset.mem_singleton_self _)
  | zero, _, x => by simp [subst, exp]
  | one, _, x => by
      change x ∈ ({∅} : Finset (Finset α)) ↔ _
      constructor
      · intro hx
        rw [Finset.mem_singleton] at hx
        exact ⟨∅, Finset.mem_singleton_self _, fun _ => ∅, by simp, by simp [hx]⟩
      · rintro ⟨S, hS, c, _, rfl⟩
        change S ∈ ({∅} : Finset (Finset β)) at hS
        rw [Finset.mem_singleton] at hS
        subst hS
        simp
  | add s t, ht, x => by
      change x ∈ (subst f s).exp ∪ (subst f t).exp ↔ _
      rw [Finset.mem_union, mem_exp_subst f ht.1, mem_exp_subst f ht.2.1]
      constructor
      · rintro (⟨S, hS, h⟩ | ⟨S, hS, h⟩)
        · exact ⟨S, Finset.mem_union_left _ hS, h⟩
        · exact ⟨S, Finset.mem_union_right _ hS, h⟩
      · rintro ⟨S, hS, h⟩
        rcases Finset.mem_union.mp hS with hS | hS
        · exact Or.inl ⟨S, hS, h⟩
        · exact Or.inr ⟨S, hS, h⟩
  | mul s t, ht, x => by
      change x ∈ image₂ (· ∪ ·) (subst f s).exp (subst f t).exp ↔ _
      rw [Finset.mem_image₂]
      constructor
      · rintro ⟨y, hy, z, hz, rfl⟩
        obtain ⟨S, hS, c, hc, rfl⟩ := (mem_exp_subst f ht.1).mp hy
        obtain ⟨S', hS', c', hc', rfl⟩ := (mem_exp_subst f ht.2.1).mp hz
        have hd : Disjoint S S' := disjoint_of_image (ht.2.2 S hS S' hS')
        classical
        refine ⟨S ∪ S', Finset.mem_image₂.mpr ⟨S, hS, S', hS', rfl⟩,
          fun b => if b ∈ S then c b else c' b, ?_, ?_⟩
        · intro b hb
          by_cases hbS : b ∈ S
          · simp only [hbS, ↓reduceIte]
            exact hc b hbS
          · simp only [hbS, ↓reduceIte]
            exact hc' b ((Finset.mem_union.mp hb).resolve_left hbS)
        · rw [Finset.union_biUnion]
          congr 1
          · apply Finset.biUnion_congr rfl
            intro b hb
            simp only [hb, ↓reduceIte]
          · apply Finset.biUnion_congr rfl
            intro b hb
            simp only [Finset.disjoint_right.mp hd hb, ↓reduceIte]
      · rintro ⟨S'', hS'', c, hc, rfl⟩
        obtain ⟨S, hS, S', hS', rfl⟩ := Finset.mem_image₂.mp hS''
        refine ⟨S.biUnion c, (mem_exp_subst f ht.1).mpr ⟨S, hS, c,
            fun b hb => hc b (Finset.mem_union_left _ hb), rfl⟩,
          S'.biUnion c, (mem_exp_subst f ht.2.1).mpr ⟨S', hS', c,
            fun b hb => hc b (Finset.mem_union_right _ hb), rfl⟩, ?_⟩
        rw [Finset.union_biUnion]

variable {ι' : Type*} [DecidableEq ι']

omit [DecidableEq ι] [DecidableEq β] in
/-- When each replacing value's sets keep their keys in the region of their leaf's key, a union
over leaves with distinct keys, cut to one region, is the set of the leaf with that key. -/
lemma filter_biUnion_eq {κ : β → ι} {κ' : α → ι'} {f : β → FVal α} (R : ι → Finset ι')
    (hR : ∀ b, ∀ y ∈ (f b).exp, y.image κ' ⊆ R (κ b))
    (hRd : ∀ i j, i ≠ j → Disjoint (R i) (R j)) {T : Finset β} (hT : Set.InjOn κ T)
    {d : β → Finset α} (hd : ∀ b ∈ T, d b ∈ (f b).exp) {b₀ : β} (hb₀ : b₀ ∈ T) :
    (T.biUnion d).filter (fun a => κ' a ∈ R (κ b₀)) = d b₀ := by
  ext a
  rw [Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨b, hb, ha⟩, hR0⟩
    have hRb : κ' a ∈ R (κ b) := hR b (d b) (hd b hb) (Finset.mem_image_of_mem κ' ha)
    by_cases hk : κ b = κ b₀
    · rw [hT hb hb₀ hk] at ha
      exact ha
    · exact absurd hR0 (Finset.disjoint_left.mp (hRd _ _ hk) hRb)
  · intro ha
    exact ⟨⟨b₀, hb₀, ha⟩, hR b₀ (d b₀) (hd b₀ hb₀) (Finset.mem_image_of_mem κ' ha)⟩

/-- A substituted value is valid when the value is, the replacing values are, their sets keep
their keys in the region of their leaf's key with distinct keys' regions disjoint, and each of
their sets is nonempty and belongs to the replacing values of one leaf among those sharing its
key. -/
lemma valid_subst {κ : β → ι} {κ' : α → ι'} {f : β → FVal α} (R : ι → Finset ι')
    (hf : ∀ b, (f b).Valid κ') (hR : ∀ b, ∀ y ∈ (f b).exp, y.image κ' ⊆ R (κ b))
    (hRd : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (hdet : ∀ b b', κ b = κ b' → ∀ y ∈ (f b).exp, y ∈ (f b').exp → b = b')
    (hne : ∀ b, ∀ y ∈ (f b).exp, y.Nonempty) :
    ∀ {t : FVal β}, t.Valid κ → (subst f t).Valid κ'
  | leaf b, _ => hf b
  | zero, _ => trivial
  | one, _ => trivial
  | add s t, ht => by
      refine ⟨valid_subst R hf hR hRd hdet hne ht.1, valid_subst R hf hR hRd hdet hne ht.2.1, ?_⟩
      rw [Finset.disjoint_left]
      intro x hxs hxt
      obtain ⟨S, hS, c, hc, rfl⟩ := (mem_exp_subst f ht.1).mp hxs
      obtain ⟨S', hS', c', hc', hx⟩ := (mem_exp_subst f ht.2.1).mp hxt
      have hSi := injOn_of_mem_exp ht.1 S hS
      have hS'i := injOn_of_mem_exp ht.2.1 S' hS'
      have hsub : ∀ (A B : Finset β) (cA cB : β → Finset α), Set.InjOn κ A → Set.InjOn κ B →
          (∀ b ∈ A, cA b ∈ (f b).exp) → (∀ b ∈ B, cB b ∈ (f b).exp) →
          A.biUnion cA = B.biUnion cB → A ⊆ B := by
        intro A B cA cB hAi hBi hcA hcB hAB b hb
        obtain ⟨a, ha⟩ := hne b (cA b) (hcA b hb)
        have haB : a ∈ B.biUnion cB := hAB ▸ Finset.mem_biUnion.mpr ⟨b, hb, ha⟩
        obtain ⟨b', hb', ha'⟩ := Finset.mem_biUnion.mp haB
        have hk : κ b = κ b' := by
          by_contra hk
          exact Finset.disjoint_left.mp (hRd _ _ hk)
            (hR b (cA b) (hcA b hb) (Finset.mem_image_of_mem κ' ha))
            (hR b' (cB b') (hcB b' hb') (Finset.mem_image_of_mem κ' ha'))
        have heq : cA b = cB b' := by
          rw [← filter_biUnion_eq R hR hRd hAi hcA hb, ← filter_biUnion_eq R hR hRd hBi hcB hb',
            hAB, hk]
        have hbb : b = b' := hdet b b' hk (cA b) (hcA b hb) (heq ▸ hcB b' hb')
        rw [hbb]
        exact hb'
      have h1 := hsub S S' c c' hSi hS'i hc hc' hx
      have h2 := hsub S' S c' c hS'i hSi hc' hc hx.symm
      have hSS : S = S' := Finset.Subset.antisymm h1 h2
      exact Finset.disjoint_left.mp ht.2.2 hS (hSS ▸ hS')
  | mul s t, ht => by
      refine ⟨valid_subst R hf hR hRd hdet hne ht.1, valid_subst R hf hR hRd hdet hne ht.2.1, ?_⟩
      intro y hy z hz
      obtain ⟨S, hS, c, hc, rfl⟩ := (mem_exp_subst f ht.1).mp hy
      obtain ⟨S', hS', c', hc', rfl⟩ := (mem_exp_subst f ht.2.1).mp hz
      rw [Finset.disjoint_left]
      intro i hi hi'
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨a', ha', hkey⟩ := Finset.mem_image.mp hi'
      obtain ⟨b, hb, hab⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨b', hb', hab'⟩ := Finset.mem_biUnion.mp ha'
      have hk : κ b ≠ κ b' := by
        intro hk
        exact Finset.disjoint_left.mp (ht.2.2 S hS S' hS') (Finset.mem_image_of_mem κ hb)
          (hk ▸ Finset.mem_image_of_mem κ hb')
      exact Finset.disjoint_left.mp (hRd _ _ hk)
        (hR b (c b) (hc b hb) (Finset.mem_image_of_mem κ' hab))
        (hkey ▸ hR b' (c' b') (hc' b' hb') (Finset.mem_image_of_mem κ' hab'))

end FVal

end BaseMonoidLattice
