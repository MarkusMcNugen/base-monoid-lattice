/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.LinearValue

/-!
# A four-cycle value peeled pair by pair

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`. Over four positions, with the pairs `E` stepping one position at a time, the
four-cycles `x, y, b, b'` are kept as a union over the pairs `(x, y)` at position `0` of the pair
times its closing paths `y, b, b', x` (`peelVal`). The closing paths of a pair are peeled at their
first pair, a union over the pairs `(y, b)` of the pair times the two-step paths from `b` to `x`, or
at their last, a union over the pairs `(b', x)` of the two-step paths from `y` to `b'` times the
pair (`longPeel`), as a choice `ch` decides pair by pair. The two-step paths are one node per pair
of ends (`twoPath`), shared by every pair that uses them.

The value is valid for the positions of its pairs' first values and stands for the four-cycles
(`valid_peelVal`, `exp_peelVal`). Its distinct subterms number at most `5 |E| + 5` plus three per
pair peeled at each closing path's chosen end, plus three per two-step path from position `1` or
`2` (`size_peelVal_le`); the spine of a union over a finite set has one node per element plus one
(`FVal.nodes_sumOver_subset`, `FVal.card_spineOver_le`), and the nodes it holds below are counted
once however many unions share them.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace FVal

variable {α : Type*} [DecidableEq α]

/-- The spine of a union over a list: its value and the values of its suffixes. -/
def spine : List (FVal α) → Finset (FVal α)
  | [] => {zero}
  | s :: l => insert (sumList (s :: l)) (spine l)

lemma card_spine_le : ∀ l : List (FVal α), (spine l).card ≤ l.length + 1
  | [] => by simp [spine]
  | s :: l => by
      have := card_spine_le l
      calc (spine (s :: l)).card ≤ (spine l).card + 1 := Finset.card_insert_le _ _
        _ ≤ (s :: l).length + 1 := by simp only [List.length_cons]; omega

/-- A union over a list has as nodes its spine and its members' nodes. -/
lemma nodes_sumList_subset : ∀ l : List (FVal α),
    (sumList l).nodes ⊆ spine l ∪ l.toFinset.biUnion nodes
  | [] => by
      intro x hx
      exact Finset.mem_union_left _ hx
  | s :: l => by
      intro x hx
      change x ∈ insert (add s (sumList l)) (s.nodes ∪ (sumList l).nodes) at hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
      · rcases Finset.mem_union.mp hx with hx | hx
        · exact Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨s, List.mem_toFinset.mpr List.mem_cons_self, hx⟩)
        · rcases Finset.mem_union.mp (nodes_sumList_subset l hx) with h | h
          · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem h)
          · obtain ⟨t, ht, hxt⟩ := Finset.mem_biUnion.mp h
            exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨t, List.mem_toFinset.mpr (List.mem_cons_of_mem s (List.mem_toFinset.mp ht)), hxt⟩)

variable {β : Type*}

/-- The spine of a union over a finite set. -/
noncomputable def spineOver (S : Finset β) (f : β → FVal α) : Finset (FVal α) :=
  spine (S.toList.map f)

lemma card_spineOver_le (S : Finset β) (f : β → FVal α) : (spineOver S f).card ≤ S.card + 1 := by
  unfold spineOver
  have := card_spine_le (S.toList.map f)
  rwa [List.length_map, Finset.length_toList] at this

/-- A union over a finite set has as nodes its spine and its members' nodes. -/
lemma nodes_sumOver_subset (S : Finset β) (f : β → FVal α) :
    (sumOver S f).nodes ⊆ spineOver S f ∪ S.biUnion (fun b => (f b).nodes) := by
  unfold sumOver spineOver
  refine (nodes_sumList_subset _).trans (Finset.union_subset_union (Finset.Subset.refl _) ?_)
  intro x hx
  obtain ⟨t, ht, hxt⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ht)
  exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_toList.mp hb, hxt⟩

end FVal

namespace CutValue

variable {V : Type*} [DecidableEq V]

/-- The pairs of `E` out of `u`. -/
def outOf (E : Finset (V × V)) (u : V) : Finset (V × V) := E.filter (fun q => q.1 = u)

/-- The pairs of `E` into `v`. -/
def inTo (E : Finset (V × V)) (v : V) : Finset (V × V) := E.filter (fun q => q.2 = v)

/-- The first pairs of the two-step paths of `E` from `u` to `v`. -/
def stepsVia (E : Finset (V × V)) (u v : V) : Finset (V × V) :=
  (outOf E u).filter (fun q => (q.2, v) ∈ E)

/-- The two-step paths of `E` from `u` to `v`, each a product of its two pairs. -/
noncomputable def twoPath (E : Finset (V × V)) (u v : V) : FVal (V × V) :=
  FVal.sumOver (stepsVia E u v) (fun q => FVal.mul (FVal.leaf q) (FVal.leaf (q.2, v)))

/-- The closing paths of `p = (x, y)`, from `y` back to `x` in three pairs: peeled at their first
pair when `ch p`, at their last otherwise. -/
noncomputable def longPeel (E : Finset (V × V)) (ch : V × V → Bool) (p : V × V) :
    FVal (V × V) :=
  if ch p then FVal.sumOver (outOf E p.2) (fun q => FVal.mul (FVal.leaf q) (twoPath E q.2 p.1))
  else FVal.sumOver (inTo E p.1) (fun q => FVal.mul (twoPath E p.2 q.1) (FVal.leaf q))

/-- The four-cycle value: each pair at position `0` times its peeled closing paths. -/
noncomputable def peelVal (E : Finset (V × V)) (κ : V → ZMod 4) (ch : V × V → Bool) :
    FVal (V × V) :=
  FVal.sumOver (E.filter (fun p => κ p.1 = 0))
    (fun p => FVal.mul (FVal.leaf p) (longPeel E ch p))

lemma mem_outOf {E : Finset (V × V)} {u : V} {q : V × V} : q ∈ outOf E u ↔ q ∈ E ∧ q.1 = u := by
  unfold outOf
  rw [Finset.mem_filter]

lemma mem_inTo {E : Finset (V × V)} {v : V} {q : V × V} : q ∈ inTo E v ↔ q ∈ E ∧ q.2 = v := by
  unfold inTo
  rw [Finset.mem_filter]

lemma mem_stepsVia {E : Finset (V × V)} {u v : V} {q : V × V} :
    q ∈ stepsVia E u v ↔ q ∈ E ∧ q.1 = u ∧ (q.2, v) ∈ E := by
  unfold stepsVia
  rw [Finset.mem_filter, mem_outOf, and_assoc]

lemma mem_exp_mul_leaf_left {a : V × V} {t : FVal (V × V)} {X : Finset (V × V)} :
    X ∈ (FVal.mul (FVal.leaf a) t).exp ↔ ∃ S ∈ t.exp, X = {a} ∪ S := by
  rw [FVal.exp_mul, Finset.mem_image₂]
  constructor
  · rintro ⟨u, hu, S, hS, rfl⟩
    have hu' : u = {a} := Finset.mem_singleton.mp hu
    exact ⟨S, hS, by rw [hu']⟩
  · rintro ⟨S, hS, rfl⟩
    exact ⟨{a}, Finset.mem_singleton_self _, S, hS, rfl⟩

lemma mem_exp_mul_leaf_right {a : V × V} {t : FVal (V × V)} {X : Finset (V × V)} :
    X ∈ (FVal.mul t (FVal.leaf a)).exp ↔ ∃ S ∈ t.exp, X = S ∪ {a} := by
  rw [FVal.exp_mul, Finset.mem_image₂]
  constructor
  · rintro ⟨S, hS, u, hu, rfl⟩
    have hu' : u = {a} := Finset.mem_singleton.mp hu
    exact ⟨S, hS, by rw [hu']⟩
  · rintro ⟨S, hS, rfl⟩
    exact ⟨S, hS, {a}, Finset.mem_singleton_self _, rfl⟩

lemma mem_exp_twoPath {E : Finset (V × V)} {u v : V} {X : Finset (V × V)} :
    X ∈ (twoPath E u v).exp ↔ ∃ b, (u, b) ∈ E ∧ (b, v) ∈ E ∧ X = {(u, b), (b, v)} := by
  unfold twoPath
  rw [FVal.mem_exp_sumOver]
  constructor
  · rintro ⟨q, hq, hX⟩
    obtain ⟨hqE, hq1, hqv⟩ := mem_stepsVia.mp hq
    obtain ⟨S, hS, rfl⟩ := mem_exp_mul_leaf_left.mp hX
    have hS' : S = {(q.2, v)} := Finset.mem_singleton.mp hS
    refine ⟨q.2, ?_, hqv, ?_⟩
    · have : q = (u, q.2) := Prod.ext hq1 rfl
      rw [← this]
      exact hqE
    · rw [hS', ← hq1, Finset.insert_eq]
  · rintro ⟨b, hub, hbv, rfl⟩
    refine ⟨(u, b), mem_stepsVia.mpr ⟨hub, rfl, hbv⟩, mem_exp_mul_leaf_left.mpr
      ⟨{(b, v)}, Finset.mem_singleton_self _, ?_⟩⟩
    rw [Finset.insert_eq]

lemma mem_exp_longPeel {E : Finset (V × V)} {ch : V × V → Bool} {p : V × V}
    {X : Finset (V × V)} :
    X ∈ (longPeel E ch p).exp ↔ ∃ b b', (p.2, b) ∈ E ∧ (b, b') ∈ E ∧ (b', p.1) ∈ E ∧
      X = {(p.2, b), (b, b'), (b', p.1)} := by
  unfold longPeel
  split_ifs with hch
  · rw [FVal.mem_exp_sumOver]
    constructor
    · rintro ⟨⟨u, b⟩, hq, hX⟩
      obtain ⟨hqE, hq1⟩ := mem_outOf.mp hq
      change u = p.2 at hq1
      subst hq1
      obtain ⟨S, hS, rfl⟩ := mem_exp_mul_leaf_left.mp hX
      obtain ⟨b', h1, h2, rfl⟩ := mem_exp_twoPath.mp hS
      exact ⟨b, b', hqE, h1, h2, by rw [← Finset.insert_eq]⟩
    · rintro ⟨b, b', h1, h2, h3, rfl⟩
      refine ⟨(p.2, b), mem_outOf.mpr ⟨h1, rfl⟩, mem_exp_mul_leaf_left.mpr
        ⟨{(b, b'), (b', p.1)}, mem_exp_twoPath.mpr ⟨b', h2, h3, rfl⟩, ?_⟩⟩
      rw [← Finset.insert_eq]
  · rw [FVal.mem_exp_sumOver]
    constructor
    · rintro ⟨q, hq, hX⟩
      obtain ⟨hqE, hq2⟩ := mem_inTo.mp hq
      obtain ⟨S, hS, rfl⟩ := mem_exp_mul_leaf_right.mp hX
      obtain ⟨b, h1, h2, rfl⟩ := mem_exp_twoPath.mp hS
      refine ⟨b, q.1, h1, h2, ?_, ?_⟩
      · have : q = (q.1, p.1) := Prod.ext rfl hq2
        rw [← this]
        exact hqE
      · have : q = (q.1, p.1) := Prod.ext rfl hq2
        rw [← this]
        ext e
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        tauto
    · rintro ⟨b, b', h1, h2, h3, rfl⟩
      refine ⟨(b', p.1), mem_inTo.mpr ⟨h3, rfl⟩, mem_exp_mul_leaf_right.mpr
        ⟨{(p.2, b), (b, b')}, mem_exp_twoPath.mpr ⟨b, h1, h2, rfl⟩, ?_⟩⟩
      ext e
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto

lemma mem_exp_peelVal {E : Finset (V × V)} {κ : V → ZMod 4} {ch : V × V → Bool}
    {X : Finset (V × V)} :
    X ∈ (peelVal E κ ch).exp ↔ ∃ x y b b', κ x = 0 ∧ (x, y) ∈ E ∧ (y, b) ∈ E ∧ (b, b') ∈ E ∧
      (b', x) ∈ E ∧ X = {(x, y), (y, b), (b, b'), (b', x)} := by
  unfold peelVal
  rw [FVal.mem_exp_sumOver]
  constructor
  · rintro ⟨p, hp, hX⟩
    obtain ⟨hpE, hp0⟩ := Finset.mem_filter.mp hp
    obtain ⟨S, hS, rfl⟩ := mem_exp_mul_leaf_left.mp hX
    obtain ⟨b, b', h1, h2, h3, rfl⟩ := mem_exp_longPeel.mp hS
    refine ⟨p.1, p.2, b, b', hp0, hpE, h1, h2, h3, ?_⟩
    rw [← Finset.insert_eq]
  · rintro ⟨x, y, b, b', hx, hxy, h1, h2, h3, rfl⟩
    refine ⟨(x, y), Finset.mem_filter.mpr ⟨hxy, hx⟩, mem_exp_mul_leaf_left.mpr
      ⟨{(y, b), (b, b'), (b', x)}, mem_exp_longPeel.mpr ⟨b, b', h1, h2, h3, rfl⟩, ?_⟩⟩
    rw [← Finset.insert_eq]

/-- A cycle over four positions has the tuples of its four consecutive values. -/
lemma tupleSet_four (c : ZMod 4 → V) :
    tupleSet c = {(c 0, c 1), (c 1, c 2), (c 2, c 3), (c 3, c 0)} := by
  ext e
  simp only [tupleSet, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

/-- The four-cycle value stands for the four-cycles of `E`. -/
theorem exp_peelVal [Fintype V] (E : Finset (V × V)) (κ : V → ZMod 4) (ch : V × V → Bool) :
    (peelVal E κ ch).exp = (cycles κ E).image tupleSet := by
  ext X
  rw [mem_exp_peelVal, Finset.mem_image]
  constructor
  · rintro ⟨x, y, b, b', hx, h0, h1, h2, h3, rfl⟩
    set c : ZMod 4 → V := ![x, y, b, b'] with hc
    refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, fun i => ?_⟩, ?_⟩
    · fin_cases i
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    · rw [tupleSet_four]
      rfl
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨-, h0, hcE⟩ := Finset.mem_filter.mp hc
    refine ⟨c 0, c 1, c 2, c 3, h0, hcE 0, hcE 1, hcE 2, hcE 3, ?_⟩
    rw [tupleSet_four]

/-- The positions in `ZMod 4` differ from their successors. -/
lemma add_one_ne (a : ZMod 4) : a + 1 ≠ a := by
  intro h
  have h1 : (1 : ZMod 4) = 0 := by simpa using congrArg (· - a) h
  exact absurd h1 (by decide)

variable {E : Finset (V × V)} {κ : V → ZMod 4}

/-- A two-step path of `E` is valid for the positions of its pairs' first values. -/
lemma valid_twoPath (hE : ∀ b ∈ E, κ b.2 = κ b.1 + 1) (u v : V) :
    (twoPath E u v).Valid (fun e : V × V => κ e.1) := by
  unfold twoPath
  apply FVal.valid_sumOver
  · intro q hq
    obtain ⟨hqE, -, -⟩ := mem_stepsVia.mp hq
    refine ⟨trivial, trivial, ?_⟩
    intro a ha c hc
    rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hc, Finset.image_singleton,
      Finset.image_singleton, Finset.disjoint_singleton]
    change κ q.1 ≠ κ q.2
    rw [hE q hqE]
    exact (add_one_ne _).symm
  · intro q hq q' hq' hne
    rw [Finset.disjoint_left]
    intro X hX hX'
    obtain ⟨S, hS, rfl⟩ := mem_exp_mul_leaf_left.mp hX
    obtain ⟨S', hS', hSS⟩ := mem_exp_mul_leaf_left.mp hX'
    rw [Finset.mem_singleton.mp hS] at hSS
    rw [Finset.mem_singleton.mp hS'] at hSS
    have hmem : q ∈ ({q'} : Finset (V × V)) ∪ {(q'.2, v)} := hSS ▸ Finset.mem_union_left _
      (Finset.mem_singleton_self q)
    obtain ⟨hq'E, hq'1, -⟩ := mem_stepsVia.mp hq'
    obtain ⟨-, hq1, -⟩ := mem_stepsVia.mp hq
    rcases Finset.mem_union.mp hmem with h | h
    · exact hne (Finset.mem_singleton.mp h)
    · have h' := Finset.mem_singleton.mp h
      have hk : κ q.1 = κ q'.2 := by rw [h']
      rw [hE q' hq'E, hq1, hq'1] at hk
      exact add_one_ne _ hk.symm

/-- Distinct positions in `ZMod 4`: a position differs from its next three. -/
lemma add_ne_self (a : ZMod 4) {c : ZMod 4} (hc : c ≠ 0) : a + c ≠ a := by
  intro h
  exact hc (by simpa using congrArg (· - a) h)

omit [DecidableEq V] in
/-- Two pairs whose first values sit at different positions are different. -/
lemma ne_of_key {e f : V × V} (h : κ e.1 ≠ κ f.1) : e ≠ f := fun h' => h (by rw [h'])

/-- The closing paths of a pair of `E` are valid for the positions of their pairs' first values. -/
lemma valid_longPeel (hE : ∀ b ∈ E, κ b.2 = κ b.1 + 1) (ch : V × V → Bool) {p : V × V}
    (hp : p ∈ E) : (longPeel E ch p).Valid (fun e : V × V => κ e.1) := by
  have hp2 := hE p hp
  unfold longPeel
  split_ifs with hch
  · apply FVal.valid_sumOver
    · intro q hq
      obtain ⟨hqE, hq1⟩ := mem_outOf.mp hq
      refine ⟨trivial, valid_twoPath hE _ _, ?_⟩
      intro a ha S hS
      rw [Finset.mem_singleton.mp ha, Finset.image_singleton, Finset.disjoint_singleton_left]
      obtain ⟨b', h1, h2, rfl⟩ := mem_exp_twoPath.mp hS
      have hq2 := hE q hqE
      have hb' := hE _ h1
      simp only at hb'
      rw [Finset.mem_image]
      rintro ⟨f, hf, hfk⟩
      rw [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl
      · simp only at hfk
        rw [hq2] at hfk
        exact add_one_ne _ hfk
      · simp only at hfk
        rw [hb', hq2, add_assoc] at hfk
        exact add_ne_self _ (by decide) hfk
    · intro q hq q' hq' hne
      rw [Finset.disjoint_left]
      intro X hX hX'
      obtain ⟨S, hS, rfl⟩ := mem_exp_mul_leaf_left.mp hX
      obtain ⟨S', hS', hSS⟩ := mem_exp_mul_leaf_left.mp hX'
      obtain ⟨b'', h1, h2, rfl⟩ := mem_exp_twoPath.mp hS'
      obtain ⟨hqE, hq1⟩ := mem_outOf.mp hq
      obtain ⟨hq'E, hq'1⟩ := mem_outOf.mp hq'
      have hmem : q ∈ ({q'} : Finset (V × V)) ∪ {(q'.2, b''), (b'', p.1)} :=
        hSS ▸ Finset.mem_union_left _ (Finset.mem_singleton_self q)
      have hq'2 := hE q' hq'E
      have hb'' := hE _ h1
      simp only at hb''
      rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h | h
      · exact hne h
      · apply ne_of_key (κ := κ) _ h
        simp only
        rw [hq1, hq'2, hq'1]
        exact (add_one_ne _).symm
      · apply ne_of_key (κ := κ) _ h
        simp only
        rw [hq1, hb'', hq'2, hq'1, add_assoc]
        exact (add_ne_self _ (by decide)).symm
  · apply FVal.valid_sumOver
    · intro q hq
      obtain ⟨hqE, hq2⟩ := mem_inTo.mp hq
      refine ⟨valid_twoPath hE _ _, trivial, ?_⟩
      intro S hS a ha
      rw [Finset.mem_singleton.mp ha, Finset.image_singleton, Finset.disjoint_singleton_right]
      obtain ⟨b, h1, h2, rfl⟩ := mem_exp_twoPath.mp hS
      have hqk := hE q hqE
      rw [hq2] at hqk
      have hb := hE _ h1
      simp only at hb
      have hp2' : κ p.2 = κ q.1 + 2 := by rw [hp2, hqk]; ring
      rw [Finset.mem_image]
      rintro ⟨f, hf, hfk⟩
      rw [Finset.mem_insert, Finset.mem_singleton] at hf
      rcases hf with rfl | rfl
      · simp only at hfk
        rw [hp2'] at hfk
        exact add_ne_self _ (by decide) hfk
      · simp only at hfk
        rw [hb, hp2', add_assoc] at hfk
        exact add_ne_self _ (by decide) hfk
    · intro q hq q' hq' hne
      rw [Finset.disjoint_left]
      intro X hX hX'
      obtain ⟨S, hS, rfl⟩ := mem_exp_mul_leaf_right.mp hX
      obtain ⟨S', hS', hSS⟩ := mem_exp_mul_leaf_right.mp hX'
      obtain ⟨b, h1, h2, rfl⟩ := mem_exp_twoPath.mp hS'
      obtain ⟨hqE, hq2⟩ := mem_inTo.mp hq
      obtain ⟨hq'E, hq'2⟩ := mem_inTo.mp hq'
      have hmem : q ∈ ({(p.2, b), (b, q'.1)} : Finset (V × V)) ∪ {q'} :=
        hSS ▸ Finset.mem_union_right _ (Finset.mem_singleton_self q)
      have hqk := hE q hqE
      rw [hq2] at hqk
      have hq'k := hE q' hq'E
      rw [hq'2] at hq'k
      have hp2' : κ p.2 = κ q.1 + 2 := by rw [hp2, hqk]; ring
      rw [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_singleton] at hmem
      rcases hmem with (h | h) | h
      · have hk : κ q.1 = κ p.2 := by rw [h]
        rw [hp2'] at hk
        exact add_ne_self _ (by decide) hk.symm
      · have h2' : q.2 = q'.1 := by rw [h]
        rw [hq2] at h2'
        rw [← h2'] at hq'k
        exact add_one_ne _ hq'k.symm
      · exact hne h

/-- The four-cycle value is valid for the positions of its pairs' first values. -/
theorem valid_peelVal (hE : ∀ b ∈ E, κ b.2 = κ b.1 + 1) (ch : V × V → Bool) :
    (peelVal E κ ch).Valid (fun e : V × V => κ e.1) := by
  unfold peelVal
  apply FVal.valid_sumOver
  · intro p hp
    obtain ⟨hpE, hp0⟩ := Finset.mem_filter.mp hp
    refine ⟨trivial, valid_longPeel hE ch hpE, ?_⟩
    intro a ha S hS
    rw [Finset.mem_singleton.mp ha, Finset.image_singleton, Finset.disjoint_singleton_left]
    obtain ⟨b, b', h1, h2, h3, rfl⟩ := mem_exp_longPeel.mp hS
    have hp2 := hE p hpE
    have hb := hE _ h1
    have hb' := hE _ h2
    simp only at hb hb'
    rw [hp0, zero_add] at hp2
    rw [hp2] at hb
    rw [hb] at hb'
    rw [Finset.mem_image]
    rintro ⟨f, hf, hfk⟩
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl <;> simp only at hfk <;> rw [hp0] at hfk
    · rw [hp2] at hfk
      exact absurd hfk (by decide)
    · rw [hb] at hfk
      exact absurd hfk (by decide)
    · rw [hb'] at hfk
      exact absurd hfk (by decide)
  · intro p hp p' hp' hne
    rw [Finset.disjoint_left]
    intro X hX hX'
    obtain ⟨S, hS, rfl⟩ := mem_exp_mul_leaf_left.mp hX
    obtain ⟨S', hS', hSS⟩ := mem_exp_mul_leaf_left.mp hX'
    obtain ⟨b, b', h1, h2, h3, rfl⟩ := mem_exp_longPeel.mp hS'
    obtain ⟨hpE, hp0⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp'E, hp'0⟩ := Finset.mem_filter.mp hp'
    have hmem : p ∈ ({p'} : Finset (V × V)) ∪ {(p'.2, b), (b, b'), (b', p'.1)} :=
      hSS ▸ Finset.mem_union_left _ (Finset.mem_singleton_self p)
    have hp2 := hE p' hp'E
    have hb := hE _ h1
    have hb' := hE _ h2
    simp only at hb hb'
    rw [hp'0, zero_add] at hp2
    rw [hp2] at hb
    rw [hb] at hb'
    rw [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert, Finset.mem_insert,
      Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h
    · exact hne h
    · exact ne_of_key (κ := κ) (by simp only; rw [hp0, hp2]; decide) h
    · exact ne_of_key (κ := κ) (by simp only; rw [hp0, hb]; decide) h
    · exact ne_of_key (κ := κ) (by simp only; rw [hp0, hb']; decide) h

variable (E) in
/-- A two-step path value's nodes other than leaves: its spine and its products. -/
noncomputable def core (uv : V × V) : Finset (FVal (V × V)) :=
  FVal.spineOver (stepsVia E uv.1 uv.2)
      (fun q => FVal.mul (FVal.leaf q) (FVal.leaf (q.2, uv.2))) ∪
    (stepsVia E uv.1 uv.2).image (fun q => FVal.mul (FVal.leaf q) (FVal.leaf (q.2, uv.2)))

lemma card_core_le (uv : V × V) : (core E uv).card ≤ 2 * (stepsVia E uv.1 uv.2).card + 1 := by
  unfold core
  have h1 := FVal.card_spineOver_le (stepsVia E uv.1 uv.2)
    (fun q => FVal.mul (FVal.leaf q) (FVal.leaf (q.2, uv.2)))
  have h2 := Finset.card_image_le (s := stepsVia E uv.1 uv.2)
    (f := fun q => FVal.mul (FVal.leaf q) (FVal.leaf (q.2, uv.2)))
  have h3 := Finset.card_union_le (FVal.spineOver (stepsVia E uv.1 uv.2)
    (fun q => FVal.mul (FVal.leaf q) (FVal.leaf (q.2, uv.2))))
    ((stepsVia E uv.1 uv.2).image (fun q => FVal.mul (FVal.leaf q) (FVal.leaf (q.2, uv.2))))
  omega

lemma nodes_twoPath_subset (u v : V) :
    (twoPath E u v).nodes ⊆ core E (u, v) ∪ E.image FVal.leaf := by
  intro x hx
  unfold twoPath at hx
  rcases Finset.mem_union.mp (FVal.nodes_sumOver_subset _ _ hx) with h | h
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
  · obtain ⟨q, hq, hxq⟩ := Finset.mem_biUnion.mp h
    obtain ⟨hqE, -, hqv⟩ := mem_stepsVia.mp hq
    change x ∈ insert (FVal.mul (FVal.leaf q) (FVal.leaf (q.2, v)))
      (({FVal.leaf q} : Finset (FVal (V × V))) ∪ {FVal.leaf (q.2, v)}) at hxq
    rcases Finset.mem_insert.mp hxq with rfl | hxq
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem
        (fun q => FVal.mul (FVal.leaf q) (FVal.leaf (q.2, v))) hq))
    · rcases Finset.mem_union.mp hxq with h' | h'
      · rw [Finset.mem_singleton.mp h']
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hqE)
      · rw [Finset.mem_singleton.mp h']
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hqv)

variable (E) in
/-- The pairs a pair's closing paths are peeled over: the pairs out of its second value, or into
its first. -/
def cost (ch : V × V → Bool) (p : V × V) : ℕ :=
  if ch p then (outOf E p.2).card else (inTo E p.1).card

variable (E) in
/-- A pair's closing-path nodes other than leaves and two-step paths: the spine and the products of
its peeled union. -/
noncomputable def ownNodes (ch : V × V → Bool) (p : V × V) : Finset (FVal (V × V)) :=
  if ch p then
    FVal.spineOver (outOf E p.2) (fun q => FVal.mul (FVal.leaf q) (twoPath E q.2 p.1)) ∪
      (outOf E p.2).image (fun q => FVal.mul (FVal.leaf q) (twoPath E q.2 p.1))
  else
    FVal.spineOver (inTo E p.1) (fun q => FVal.mul (twoPath E p.2 q.1) (FVal.leaf q)) ∪
      (inTo E p.1).image (fun q => FVal.mul (twoPath E p.2 q.1) (FVal.leaf q))

variable (E) in
/-- The ends of the two-step paths a pair's closing paths use. -/
def keysOf (ch : V × V → Bool) (p : V × V) : Finset (V × V) :=
  if ch p then (outOf E p.2).image (fun q => (q.2, p.1))
  else (inTo E p.1).image (fun q => (p.2, q.1))

lemma card_ownNodes_le (ch : V × V → Bool) (p : V × V) :
    (ownNodes E ch p).card ≤ 2 * cost E ch p + 1 := by
  unfold ownNodes cost
  split_ifs with hch
  · have h1 := FVal.card_spineOver_le (outOf E p.2)
      (fun q => FVal.mul (FVal.leaf q) (twoPath E q.2 p.1))
    have h2 := Finset.card_image_le (s := outOf E p.2)
      (f := fun q => FVal.mul (FVal.leaf q) (twoPath E q.2 p.1))
    have h3 := Finset.card_union_le (FVal.spineOver (outOf E p.2)
      (fun q => FVal.mul (FVal.leaf q) (twoPath E q.2 p.1)))
      ((outOf E p.2).image (fun q => FVal.mul (FVal.leaf q) (twoPath E q.2 p.1)))
    omega
  · have h1 := FVal.card_spineOver_le (inTo E p.1)
      (fun q => FVal.mul (twoPath E p.2 q.1) (FVal.leaf q))
    have h2 := Finset.card_image_le (s := inTo E p.1)
      (f := fun q => FVal.mul (twoPath E p.2 q.1) (FVal.leaf q))
    have h3 := Finset.card_union_le (FVal.spineOver (inTo E p.1)
      (fun q => FVal.mul (twoPath E p.2 q.1) (FVal.leaf q)))
      ((inTo E p.1).image (fun q => FVal.mul (twoPath E p.2 q.1) (FVal.leaf q)))
    omega

lemma card_keysOf_le (ch : V × V → Bool) (p : V × V) : (keysOf E ch p).card ≤ cost E ch p := by
  unfold keysOf cost
  split_ifs
  · exact Finset.card_image_le
  · exact Finset.card_image_le

lemma nodes_longPeel_subset (ch : V × V → Bool) (p : V × V) :
    (longPeel E ch p).nodes ⊆
      ownNodes E ch p ∪ E.image FVal.leaf ∪ (keysOf E ch p).biUnion (core E) := by
  intro x hx
  unfold longPeel at hx
  unfold ownNodes keysOf
  split_ifs at hx ⊢ with hch
  · rcases Finset.mem_union.mp (FVal.nodes_sumOver_subset _ _ hx) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    · obtain ⟨q, hq, hxq⟩ := Finset.mem_biUnion.mp h
      obtain ⟨hqE, -⟩ := mem_outOf.mp hq
      change x ∈ insert (FVal.mul (FVal.leaf q) (twoPath E q.2 p.1))
        ({FVal.leaf q} ∪ (twoPath E q.2 p.1).nodes) at hxq
      rcases Finset.mem_insert.mp hxq with rfl | hxq
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem (fun q => FVal.mul (FVal.leaf q) (twoPath E q.2 p.1)) hq)))
      · rcases Finset.mem_union.mp hxq with h' | h'
        · rw [Finset.mem_singleton.mp h']
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hqE))
        · rcases Finset.mem_union.mp (nodes_twoPath_subset q.2 p.1 h') with h'' | h''
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(q.2, p.1),
              Finset.mem_image_of_mem (fun q => (q.2, p.1)) hq, h''⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ h'')
  · rcases Finset.mem_union.mp (FVal.nodes_sumOver_subset _ _ hx) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    · obtain ⟨q, hq, hxq⟩ := Finset.mem_biUnion.mp h
      obtain ⟨hqE, -⟩ := mem_inTo.mp hq
      change x ∈ insert (FVal.mul (twoPath E p.2 q.1) (FVal.leaf q))
        ((twoPath E p.2 q.1).nodes ∪ ({FVal.leaf q} : Finset (FVal (V × V)))) at hxq
      rcases Finset.mem_insert.mp hxq with hx' | hxq
      · apply Finset.mem_union_left
        apply Finset.mem_union_left
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨q, hq, hx'.symm⟩
      · rcases Finset.mem_union.mp hxq with h' | h'
        · rcases Finset.mem_union.mp (nodes_twoPath_subset p.2 q.1 h') with h'' | h''
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(p.2, q.1),
              Finset.mem_image_of_mem (fun q => (p.2, q.1)) hq, h''⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ h'')
        · rw [Finset.mem_singleton.mp h']
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hqE))

variable (E κ) in
/-- The two-step paths of `E` whose first value sits at position `j`. -/
def pathsFrom (j : ZMod 4) : Finset ((V × V) × (V × V)) :=
  (E ×ˢ E).filter (fun qr => qr.1.2 = qr.2.1 ∧ κ qr.1.1 = j)

/-- Over pairs of ends whose first value sits at `j`, the two-step paths between them number at
most the two-step paths from `j`. -/
lemma sum_card_stepsVia_le {j : ZMod 4} (K : Finset (V × V)) (hK : ∀ uv ∈ K, κ uv.1 = j) :
    ∑ uv ∈ K, (stepsVia E uv.1 uv.2).card ≤ (pathsFrom E κ j).card := by
  classical
  rw [← Finset.card_sigma]
  apply Finset.card_le_card_of_injOn (fun s => (s.2, (s.2.2, s.1.2)))
  · intro s hs
    obtain ⟨huv, hq⟩ := Finset.mem_sigma.mp (Finset.mem_coe.mp hs)
    obtain ⟨hqE, hq1, hqv⟩ := mem_stepsVia.mp hq
    refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hqE, hqv⟩, rfl, ?_⟩)
    change κ s.2.1 = j
    rw [hq1]
    exact hK _ huv
  · intro s hs s' hs' h
    obtain ⟨-, hq⟩ := Finset.mem_sigma.mp (Finset.mem_coe.mp hs)
    obtain ⟨-, hq'⟩ := Finset.mem_sigma.mp (Finset.mem_coe.mp hs')
    obtain ⟨-, hq1, -⟩ := mem_stepsVia.mp hq
    obtain ⟨-, hq'1, -⟩ := mem_stepsVia.mp hq'
    have h1 : s.2 = s'.2 := (Prod.mk.inj h).1
    have h2 : s.1.2 = s'.1.2 := (Prod.mk.inj (Prod.mk.inj h).2).2
    have h0 : s.1 = s'.1 := Prod.ext (by rw [← hq1, ← hq'1, h1]) h2
    exact Sigma.ext h0 (heq_of_eq h1)

/-- The four-cycle value's distinct subterms number at most `4 |E| + 1`, plus three per pair its
closing paths are peeled over, plus two per two-step path from positions `1` and `2`. -/
theorem size_peelVal_le (hE : ∀ b ∈ E, κ b.2 = κ b.1 + 1) (ch : V × V → Bool) :
    (peelVal E κ ch).size ≤ 4 * E.card + 1 +
      3 * ∑ p ∈ E.filter (fun p => κ p.1 = 0), cost E ch p +
      2 * ((pathsFrom E κ 1).card + (pathsFrom E κ 2).card) := by
  classical
  set E0 := E.filter (fun p => κ p.1 = 0) with hE0
  set fRoot : V × V → FVal (V × V) := fun p => FVal.mul (FVal.leaf p) (longPeel E ch p)
    with hfRoot
  set Keys := E0.biUnion (keysOf E ch) with hKeys
  have hsub : (peelVal E κ ch).nodes ⊆ FVal.spineOver E0 fRoot ∪ E0.image fRoot ∪
      E.image FVal.leaf ∪ E0.biUnion (ownNodes E ch) ∪ Keys.biUnion (core E) := by
    intro x hx
    unfold peelVal at hx
    rcases Finset.mem_union.mp (FVal.nodes_sumOver_subset _ _ hx) with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ h)))
    · obtain ⟨p, hp, hxp⟩ := Finset.mem_biUnion.mp h
      have hpE := (Finset.mem_filter.mp hp).1
      change x ∈ insert (fRoot p) ({FVal.leaf p} ∪ (longPeel E ch p).nodes) at hxp
      rcases Finset.mem_insert.mp hxp with rfl | hxp
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))))
      · rcases Finset.mem_union.mp hxp with h' | h'
        · rw [Finset.mem_singleton.mp h']
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ hpE)))
        · rcases Finset.mem_union.mp (nodes_longPeel_subset ch p h') with h'' | h''
          · rcases Finset.mem_union.mp h'' with h3 | h3
            · exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_biUnion.mpr ⟨p, hp, h3⟩))
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                h3))
          · obtain ⟨uv, huv, hx'⟩ := Finset.mem_biUnion.mp h''
            exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨uv, Finset.mem_biUnion.mpr ⟨p, hp, huv⟩, hx'⟩)
  have hkeys : ∀ uv ∈ Keys, κ uv.1 = 1 ∨ κ uv.1 = 2 := by
    intro uv huv
    obtain ⟨p, hp, huv⟩ := Finset.mem_biUnion.mp huv
    obtain ⟨hpE, hp0⟩ := Finset.mem_filter.mp hp
    have hp1 : κ p.2 = 1 := by rw [hE p hpE, hp0, zero_add]
    unfold keysOf at huv
    split_ifs at huv
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp huv
      obtain ⟨hqE, hq1⟩ := mem_outOf.mp hq
      right
      change κ q.2 = 2
      rw [hE q hqE, hq1, hp1]
      decide
    · obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp huv
      exact Or.inl hp1
  have hsteps : ∑ uv ∈ Keys, (stepsVia E uv.1 uv.2).card ≤
      (pathsFrom E κ 1).card + (pathsFrom E κ 2).card := by
    rw [← Finset.sum_filter_add_sum_filter_not Keys (fun uv => κ uv.1 = 1)]
    refine Nat.add_le_add (sum_card_stepsVia_le _ (fun uv huv => (Finset.mem_filter.mp huv).2))
      (sum_card_stepsVia_le _ (fun uv huv => ?_))
    obtain ⟨huv, hne⟩ := Finset.mem_filter.mp huv
    exact (hkeys uv huv).resolve_left hne
  have hcore : (Keys.biUnion (core E)).card ≤ ∑ p ∈ E0, cost E ch p +
      2 * ((pathsFrom E κ 1).card + (pathsFrom E κ 2).card) := by
    calc (Keys.biUnion (core E)).card ≤ ∑ uv ∈ Keys, (core E uv).card := Finset.card_biUnion_le
      _ ≤ ∑ uv ∈ Keys, (2 * (stepsVia E uv.1 uv.2).card + 1) :=
          Finset.sum_le_sum (fun uv _ => card_core_le uv)
      _ = 2 * ∑ uv ∈ Keys, (stepsVia E uv.1 uv.2).card + Keys.card := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ 2 * ((pathsFrom E κ 1).card + (pathsFrom E κ 2).card) + ∑ p ∈ E0, cost E ch p := by
          refine Nat.add_le_add (Nat.mul_le_mul_left _ hsteps) ?_
          exact Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun p _ => card_keysOf_le ch p))
      _ = _ := by ring
  have hown : (E0.biUnion (ownNodes E ch)).card ≤ 2 * ∑ p ∈ E0, cost E ch p + E0.card := by
    calc (E0.biUnion (ownNodes E ch)).card ≤ ∑ p ∈ E0, (ownNodes E ch p).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ p ∈ E0, (2 * cost E ch p + 1) := Finset.sum_le_sum (fun p _ => card_ownNodes_le ch p)
      _ = 2 * ∑ p ∈ E0, cost E ch p + E0.card := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one]
  have hspine := FVal.card_spineOver_le E0 fRoot
  have himg : (E0.image fRoot).card ≤ E0.card := Finset.card_image_le
  have hleaf : (E.image FVal.leaf).card ≤ E.card := Finset.card_image_le
  have hE0 : E0.card ≤ E.card := Finset.card_filter_le _ _
  have hcard := Finset.card_le_card hsub
  have hu1 := Finset.card_union_le (FVal.spineOver E0 fRoot ∪ E0.image fRoot ∪
    E.image FVal.leaf ∪ E0.biUnion (ownNodes E ch)) (Keys.biUnion (core E))
  have hu2 := Finset.card_union_le (FVal.spineOver E0 fRoot ∪ E0.image fRoot ∪
    E.image FVal.leaf) (E0.biUnion (ownNodes E ch))
  have hu3 := Finset.card_union_le (FVal.spineOver E0 fRoot ∪ E0.image fRoot)
    (E.image FVal.leaf)
  have hu4 := Finset.card_union_le (FVal.spineOver E0 fRoot) (E0.image fRoot)
  change (peelVal E κ ch).nodes.card ≤ _
  omega

end CutValue

end BaseMonoidLattice
