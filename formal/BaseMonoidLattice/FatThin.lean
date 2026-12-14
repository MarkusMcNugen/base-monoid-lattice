/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.LemmaA

/-!
# The fat-thin setting, Lemma C and Lemma D

`docs/MULTI_BASE_LATTICE.md`, appendix, Setting. The values of all six
domains form one linearly ordered type `V`; each domain's order is its
restriction. Every tuple carries a relation index and a chain index; the
tuples of one relation in one chain form a chain, and the out-tuples of a
value all lie in one relation, as do its in-tuples. A tuple is fat at its
first value when that value has another out-tuple in its chain, and fat at
its second value likewise. The fat-thin order processes values by a
position `pos`, non-increasing in degree; processing `u` deletes the
tuples fat at `u`, so the tuples live when `v` is processed are those fat
at no value processed before `v`.

Lemma D's sum over tuples of the smaller end degree is bounded here
without forests: in a chain every tuple is the first of its out-run or the
first of its in-run, so each value is charged at most once per chain on
each side, `2 w` times in all.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

/-- In a chain every tuple is the first of its out-run or the first of its
in-run. -/
lemma chain_first_of_run {α β : Type*} [LinearOrder α] [LinearOrder β] {C : Finset (α × β)}
    (hC : IsChain' C) {e : α × β} (_he : e ∈ C) :
    (∀ e' ∈ C, e'.1 = e.1 → e.2 ≤ e'.2) ∨ (∀ e' ∈ C, e'.2 = e.2 → e.1 ≤ e'.1) := by
  rcases Classical.em (∀ e' ∈ C, e'.1 = e.1 → e.2 ≤ e'.2) with h | h
  · exact Or.inl h
  · right
    intro b hb hb2
    by_contra hb1
    have hb1' : b.1 < e.1 := not_le.mp hb1
    apply h
    intro a ha ha1
    by_contra ha2
    have ha2' : a.2 < e.2 := not_le.mp ha2
    rcases hC a ha b hb with ⟨h3, _⟩ | ⟨_, h4⟩
    · rw [ha1] at h3
      exact absurd h3 (not_le.mpr hb1')
    · rw [hb2] at h4
      exact absurd h4 (not_le.mpr ha2')

/-- Over a chain, the smaller of two end weights sums to at most the
weights of the chain's first values plus those of its second values. -/
theorem chain_sum_min_le {α β : Type*} [LinearOrder α] [LinearOrder β] {C : Finset (α × β)}
    (hC : IsChain' C) (f : α → ℕ) (g : β → ℕ) :
    ∑ e ∈ C, min (f e.1) (g e.2) ≤ ∑ x ∈ C.image Prod.fst, f x + ∑ y ∈ C.image Prod.snd, g y := by
  classical
  set A := C.filter (fun e => ∀ e' ∈ C, e'.1 = e.1 → e.2 ≤ e'.2) with hA
  set B := C.filter (fun e => ¬ ∀ e' ∈ C, e'.1 = e.1 → e.2 ≤ e'.2) with hB
  have hsplit : ∑ e ∈ C, min (f e.1) (g e.2)
      = ∑ e ∈ A, min (f e.1) (g e.2) + ∑ e ∈ B, min (f e.1) (g e.2) :=
    (Finset.sum_filter_add_sum_filter_not C _ _).symm
  have hAinj : Set.InjOn Prod.fst (A : Set (α × β)) := by
    intro a ha b hb hab
    have ha' := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
    have hb' := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
    have h1 : a.2 ≤ b.2 := ha'.2 b hb'.1 hab.symm
    have h2 : b.2 ≤ a.2 := hb'.2 a ha'.1 hab
    exact Prod.ext hab (le_antisymm h1 h2)
  have hBfirst : ∀ e ∈ B, ∀ e' ∈ C, e'.2 = e.2 → e.1 ≤ e'.1 := by
    intro e he
    have he' := Finset.mem_filter.mp he
    rcases chain_first_of_run hC he'.1 with h | h
    · exact absurd h he'.2
    · exact h
  have hBinj : Set.InjOn Prod.snd (B : Set (α × β)) := by
    intro a ha b hb hab
    have ha' := Finset.mem_coe.mp ha
    have hb' := Finset.mem_coe.mp hb
    have h1 : a.1 ≤ b.1 := hBfirst a ha' b (Finset.mem_filter.mp hb').1 hab.symm
    have h2 : b.1 ≤ a.1 := hBfirst b hb' a (Finset.mem_filter.mp ha').1 hab
    exact Prod.ext (le_antisymm h1 h2) hab
  have hAsum : ∑ e ∈ A, min (f e.1) (g e.2) ≤ ∑ x ∈ C.image Prod.fst, f x := by
    calc ∑ e ∈ A, min (f e.1) (g e.2) ≤ ∑ e ∈ A, f e.1 :=
          Finset.sum_le_sum (fun e _ => min_le_left _ _)
      _ = ∑ x ∈ A.image Prod.fst, f x := (Finset.sum_image hAinj).symm
      _ ≤ ∑ x ∈ C.image Prod.fst, f x :=
          Finset.sum_le_sum_of_subset (Finset.image_subset_image (Finset.filter_subset _ _))
  have hBsum : ∑ e ∈ B, min (f e.1) (g e.2) ≤ ∑ y ∈ C.image Prod.snd, g y := by
    calc ∑ e ∈ B, min (f e.1) (g e.2) ≤ ∑ e ∈ B, g e.2 :=
          Finset.sum_le_sum (fun e _ => min_le_right _ _)
      _ = ∑ y ∈ B.image Prod.snd, g y := (Finset.sum_image hBinj).symm
      _ ≤ ∑ y ∈ C.image Prod.snd, g y :=
          Finset.sum_le_sum_of_subset (Finset.image_subset_image (Finset.filter_subset _ _))
  rw [hsplit]
  exact Nat.add_le_add hAsum hBsum

/-- Tuples between values of `V`, each with a relation index in `ι` and a
chain index in `Fin w`: the tuples of one relation in one chain form a
chain, and a value's out-tuples lie in one relation, as do its in-tuples. -/
structure ChainGraph (V : Type*) [LinearOrder V] (ι : Type*) [DecidableEq ι] (w : ℕ) where
  E : Finset (V × V)
  rel : V × V → ι
  chainOf : V × V → Fin w
  isChain : ∀ r c, IsChain' (E.filter (fun e => rel e = r ∧ chainOf e = c))
  rel_out : ∀ e ∈ E, ∀ e' ∈ E, e.1 = e'.1 → rel e = rel e'
  rel_in : ∀ e ∈ E, ∀ e' ∈ E, e.2 = e'.2 → rel e = rel e'
  /-- The tuples the fat-thin order processes: all of `E` for the fat-thin
  value, the tuples left after splitting for the split value's pass. Fat
  and thin are read from `E`'s runs either way. -/
  pass : Finset (V × V)
  pass_subset : pass ⊆ E

namespace ChainGraph

variable {V : Type*} [LinearOrder V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

/-- The tuples of relation `r` in chain `c`. -/
def cls (r : ι) (c : Fin w) : Finset (V × V) := G.E.filter (fun e => G.rel e = r ∧ G.chainOf e = c)

lemma mem_cls {r : ι} {c : Fin w} {e : V × V} :
    e ∈ G.cls r c ↔ e ∈ G.E ∧ G.rel e = r ∧ G.chainOf e = c := by
  unfold cls
  rw [Finset.mem_filter]

/-- Each tuple charged the smaller weight of its two ends: at most
`2 w` times the total weight. -/
theorem sum_min_le [Finite ι] [Fintype V] (f : V → ℕ) :
    ∑ e ∈ G.E, min (f e.1) (f e.2) ≤ 2 * w * ∑ v, f v := by
  classical
  have := Fintype.ofFinite ι
  have hE : G.E = (Finset.univ : Finset (ι × Fin w)).biUnion (fun rc => G.cls rc.1 rc.2) := by
    ext e
    rw [Finset.mem_biUnion]
    constructor
    · intro he
      exact ⟨(G.rel e, G.chainOf e), Finset.mem_univ _, G.mem_cls.mpr ⟨he, rfl, rfl⟩⟩
    · rintro ⟨_, _, he⟩
      exact (G.mem_cls.mp he).1
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (ι × Fin w)) : Set (ι × Fin w))
      (fun rc : ι × Fin w => G.cls rc.1 rc.2) := by
    intro rc _ rc' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he he'
    have h1 := G.mem_cls.mp he
    have h2 := G.mem_cls.mp he'
    exact hne (Prod.ext (h1.2.1.symm.trans h2.2.1) (h1.2.2.symm.trans h2.2.2))
  have htails : ∀ c : Fin w, ∑ r : ι, ∑ x ∈ (G.cls r c).image Prod.fst, f x ≤ ∑ v, f v := by
    intro c
    have hd : Set.PairwiseDisjoint ((Finset.univ : Finset ι) : Set ι)
        (fun r : ι => (G.cls r c).image Prod.fst) := by
      intro r _ r' _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨e', he', hee'⟩ := Finset.mem_image.mp hx'
      have h1 := G.mem_cls.mp he
      have h2 := G.mem_cls.mp he'
      apply hne
      rw [← h1.2.1, ← h2.2.1]
      exact G.rel_out e h1.1 e' h2.1 hee'.symm
    calc ∑ r : ι, ∑ x ∈ (G.cls r c).image Prod.fst, f x
        = ∑ x ∈ Finset.univ.biUnion (fun r => (G.cls r c).image Prod.fst), f x :=
          (Finset.sum_biUnion hd).symm
      _ ≤ ∑ v, f v := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hheads : ∀ c : Fin w, ∑ r : ι, ∑ y ∈ (G.cls r c).image Prod.snd, f y ≤ ∑ v, f v := by
    intro c
    have hd : Set.PairwiseDisjoint ((Finset.univ : Finset ι) : Set ι)
        (fun r : ι => (G.cls r c).image Prod.snd) := by
      intro r _ r' _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro y hy hy'
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨e', he', hee'⟩ := Finset.mem_image.mp hy'
      have h1 := G.mem_cls.mp he
      have h2 := G.mem_cls.mp he'
      apply hne
      rw [← h1.2.1, ← h2.2.1]
      exact G.rel_in e h1.1 e' h2.1 hee'.symm
    calc ∑ r : ι, ∑ y ∈ (G.cls r c).image Prod.snd, f y
        = ∑ y ∈ Finset.univ.biUnion (fun r => (G.cls r c).image Prod.snd), f y :=
          (Finset.sum_biUnion hd).symm
      _ ≤ ∑ v, f v := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [hE, Finset.sum_biUnion hdisj]
  calc ∑ rc : ι × Fin w, ∑ e ∈ G.cls rc.1 rc.2, min (f e.1) (f e.2)
      ≤ ∑ rc : ι × Fin w, (∑ x ∈ (G.cls rc.1 rc.2).image Prod.fst, f x
          + ∑ y ∈ (G.cls rc.1 rc.2).image Prod.snd, f y) :=
        Finset.sum_le_sum (fun rc _ => chain_sum_min_le (G.isChain rc.1 rc.2) f f)
    _ = ∑ c : Fin w, ∑ r : ι, ∑ x ∈ (G.cls r c).image Prod.fst, f x
          + ∑ c : Fin w, ∑ r : ι, ∑ y ∈ (G.cls r c).image Prod.snd, f y := by
        simp only [Finset.sum_add_distrib, Fintype.sum_prod_type_right]
    _ ≤ ∑ _c : Fin w, ∑ v, f v + ∑ _c : Fin w, ∑ v, f v :=
        Nat.add_le_add (Finset.sum_le_sum (fun c _ => htails c))
          (Finset.sum_le_sum (fun c _ => hheads c))
    _ = 2 * w * ∑ v, f v := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring

/-- `e` is fat at its first value: that value has another out-tuple in
`e`'s chain. -/
def FatOut (e : V × V) : Prop :=
  ∃ e' ∈ G.E, e'.1 = e.1 ∧ e'.2 ≠ e.2 ∧ G.chainOf e' = G.chainOf e

/-- `e` is fat at its second value. -/
def FatIn (e : V × V) : Prop :=
  ∃ e' ∈ G.E, e'.2 = e.2 ∧ e'.1 ≠ e.1 ∧ G.chainOf e' = G.chainOf e

/-- `e` is fat at `x`: `x` is an end of `e` and `e` is fat there. -/
def FatAt (x : V) (e : V × V) : Prop := (e.1 = x ∧ G.FatOut e) ∨ (e.2 = x ∧ G.FatIn e)

/-- Lemma C, out-side: if no tuple of `L` is fat at `x`, then `x` has at
most one out-tuple of `L` per chain, so at most `w`. -/
theorem lemmaC_out (L : Finset (V × V)) (hL : L ⊆ G.E) (x : V)
    (hfat : ∀ e ∈ L, ¬ G.FatAt x e) : (L.filter (fun e => e.1 = x)).card ≤ w := by
  calc (L.filter (fun e => e.1 = x)).card ≤ (Finset.univ : Finset (Fin w)).card := by
        apply Finset.card_le_card_of_injOn G.chainOf (fun _ _ => Finset.mem_univ _)
        intro a ha b hb hab
        have ha' := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
        have hb' := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
        by_contra hne
        apply hfat a ha'.1
        left
        refine ⟨ha'.2, b, hL hb'.1, hb'.2.trans ha'.2.symm, ?_, hab.symm⟩
        intro h2
        exact hne (Prod.ext (ha'.2.trans hb'.2.symm) h2.symm)
    _ = w := by simp

/-- Lemma C, in-side. -/
theorem lemmaC_in (L : Finset (V × V)) (hL : L ⊆ G.E) (x : V)
    (hfat : ∀ e ∈ L, ¬ G.FatAt x e) : (L.filter (fun e => e.2 = x)).card ≤ w := by
  calc (L.filter (fun e => e.2 = x)).card ≤ (Finset.univ : Finset (Fin w)).card := by
        apply Finset.card_le_card_of_injOn G.chainOf (fun _ _ => Finset.mem_univ _)
        intro a ha b hb hab
        have ha' := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
        have hb' := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
        by_contra hne
        apply hfat a ha'.1
        right
        refine ⟨ha'.2, b, hL hb'.1, hb'.2.trans ha'.2.symm, ?_, hab.symm⟩
        intro h1
        exact hne (Prod.ext h1.symm (ha'.2.trans hb'.2.symm))
    _ = w := by simp

/-- The tuples of the pass live when `v` is processed: fat at no value
processed before `v`. -/
noncomputable def live (pos : V → ℕ) (v : V) : Finset (V × V) := by
  classical
  exact G.pass.filter (fun e => ∀ u, pos u < pos v → ¬ G.FatAt u e)

lemma mem_live {pos : V → ℕ} {v : V} {e : V × V} :
    e ∈ G.live pos v ↔ e ∈ G.pass ∧ ∀ u, pos u < pos v → ¬ G.FatAt u e := by
  classical
  unfold live
  rw [Finset.mem_filter]

lemma live_subset (pos : V → ℕ) (v : V) : G.live pos v ⊆ G.E :=
  fun _ he => G.pass_subset (G.mem_live.mp he).1

lemma not_fat_of_live {pos : V → ℕ} {v e : V} {t : V × V} (ht : t ∈ G.live pos v)
    (he : pos e < pos v) : ¬ G.FatAt e t :=
  (G.mem_live.mp ht).2 e he

/-- Out-degree, in-degree and degree in the original relations. -/
def outdeg (x : V) : ℕ := (G.E.filter (fun e => e.1 = x)).card

def indeg (x : V) : ℕ := (G.E.filter (fun e => e.2 = x)).card

def deg (x : V) : ℕ := G.outdeg x + G.indeg x

lemma sum_outdeg [Fintype V] : ∑ x, G.outdeg x = G.E.card :=
  (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := G.E) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)).symm

lemma sum_indeg [Fintype V] : ∑ x, G.indeg x = G.E.card :=
  (Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := G.E) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)).symm

lemma sum_deg [Fintype V] : ∑ x, G.deg x = 2 * G.E.card := by
  unfold deg
  rw [Finset.sum_add_distrib, G.sum_outdeg, G.sum_indeg]
  ring

/-- `B2(v)`: the live in-neighbours of `v`'s live in-neighbours when `v`
is processed. -/
noncomputable def B2 [Fintype V] (pos : V → ℕ) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun x4 => ∃ x5, (x4, x5) ∈ G.live pos v ∧ (x5, v) ∈ G.live pos v)

lemma mem_B2 [Fintype V] {pos : V → ℕ} {v x4 : V} :
    x4 ∈ G.B2 pos v ↔ ∃ x5, (x4, x5) ∈ G.live pos v ∧ (x5, v) ∈ G.live pos v := by
  classical
  unfold B2
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- Lemma D, counted by paths: the live backward two-step paths from `v`,
summed over `v`, number at most `5 w N`. -/
theorem lemmaD_paths [Fintype V] [Finite ι] (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u) (hloop : ∀ e ∈ G.E, e.1 ≠ e.2) :
    ∑ v, ∑ e ∈ (G.live pos v).filter (fun e => e.2 = v),
      ((G.live pos v).filter (fun e' => e'.2 = e.1)).card ≤ 5 * w * G.E.card := by
  classical
  have h2 : ∀ v, ∀ e ∈ (G.live pos v).filter (fun e => e.2 = v),
      ((G.live pos v).filter (fun e' => e'.2 = e.1)).card ≤ w + min (G.deg e.1) (G.deg e.2) := by
    intro v e he
    obtain ⟨hev, he2⟩ := Finset.mem_filter.mp he
    rcases lt_or_ge (pos e.1) (pos v) with hlt | hge
    · have := G.lemmaC_in (G.live pos v) (G.live_subset pos v) e.1
        (fun t ht => G.not_fat_of_live ht hlt)
      omega
    · have hne : e.1 ≠ v := by
        rw [← he2]
        exact hloop e (G.live_subset pos v hev)
      have hlt : pos v < pos e.1 := lt_of_le_of_ne hge (fun h => hne (hpos h.symm))
      have hdv : G.deg e.1 ≤ G.deg e.2 := by
        rw [he2]
        exact hdeg v e.1 hlt
      have hcard : ((G.live pos v).filter (fun e' => e'.2 = e.1)).card ≤ G.deg e.1 := by
        calc ((G.live pos v).filter (fun e' => e'.2 = e.1)).card
            ≤ (G.E.filter (fun e' => e'.2 = e.1)).card :=
              Finset.card_le_card (Finset.filter_subset_filter _ (G.live_subset pos v))
          _ = G.indeg e.1 := rfl
          _ ≤ G.deg e.1 := Nat.le_add_left _ _
      have hmin : min (G.deg e.1) (G.deg e.2) = G.deg e.1 := min_eq_left hdv
      omega
  calc ∑ v, ∑ e ∈ (G.live pos v).filter (fun e => e.2 = v),
        ((G.live pos v).filter (fun e' => e'.2 = e.1)).card
      ≤ ∑ v, ∑ e ∈ (G.live pos v).filter (fun e => e.2 = v),
          (w + min (G.deg e.1) (G.deg e.2)) :=
        Finset.sum_le_sum (fun v _ => Finset.sum_le_sum (h2 v))
    _ ≤ ∑ v, ∑ e ∈ G.E.filter (fun e => e.2 = v), (w + min (G.deg e.1) (G.deg e.2)) :=
        Finset.sum_le_sum (fun v _ => Finset.sum_le_sum_of_subset
          (Finset.filter_subset_filter _ (G.live_subset pos v)))
    _ = ∑ e ∈ G.E, (w + min (G.deg e.1) (G.deg e.2)) :=
        Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    _ = w * G.E.card + ∑ e ∈ G.E, min (G.deg e.1) (G.deg e.2) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ w * G.E.card + 2 * w * ∑ v, G.deg v := Nat.add_le_add_left (G.sum_min_le G.deg) _
    _ = 5 * w * G.E.card := by
        rw [G.sum_deg]
        ring

/-- Lemma D: over a processing order non-increasing in degree, the sizes of
the backward two-step frontiers sum to at most `5 w N`. -/
theorem lemmaD [Fintype V] [Finite ι] (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u) (hloop : ∀ e ∈ G.E, e.1 ≠ e.2) :
    ∑ v, (G.B2 pos v).card ≤ 5 * w * G.E.card := by
  classical
  have h1 : ∀ v, (G.B2 pos v).card ≤ ∑ e ∈ (G.live pos v).filter (fun e => e.2 = v),
      ((G.live pos v).filter (fun e' => e'.2 = e.1)).card := by
    intro v
    calc (G.B2 pos v).card
        ≤ (((G.live pos v).filter (fun e => e.2 = v)).biUnion
            (fun e => ((G.live pos v).filter (fun e' => e'.2 = e.1)).image Prod.fst)).card := by
          apply Finset.card_le_card
          intro x4 hx4
          obtain ⟨x5, h45, h5v⟩ := G.mem_B2.mp hx4
          refine Finset.mem_biUnion.mpr ⟨(x5, v), Finset.mem_filter.mpr ⟨h5v, rfl⟩, ?_⟩
          exact Finset.mem_image.mpr ⟨(x4, x5), Finset.mem_filter.mpr ⟨h45, rfl⟩, rfl⟩
      _ ≤ ∑ e ∈ (G.live pos v).filter (fun e => e.2 = v),
            (((G.live pos v).filter (fun e' => e'.2 = e.1)).image Prod.fst).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ e ∈ (G.live pos v).filter (fun e => e.2 = v),
            ((G.live pos v).filter (fun e' => e'.2 = e.1)).card :=
          Finset.sum_le_sum (fun e _ => Finset.card_image_le)
  exact le_trans (Finset.sum_le_sum (fun v _ => h1 v)) (G.lemmaD_paths pos hpos hdeg hloop)

/-- The forward two-step frontier: the live out-neighbours of `v`'s live
out-neighbours when `v` is processed. -/
noncomputable def F2 [Fintype V] (pos : V → ℕ) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun y2 => ∃ y1, (v, y1) ∈ G.live pos v ∧ (y1, y2) ∈ G.live pos v)

lemma mem_F2 [Fintype V] {pos : V → ℕ} {v y2 : V} :
    y2 ∈ G.F2 pos v ↔ ∃ y1, (v, y1) ∈ G.live pos v ∧ (y1, y2) ∈ G.live pos v := by
  classical
  unfold F2
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- Lemma D, forward, counted by paths. -/
theorem lemmaD_forward_paths [Fintype V] [Finite ι] (pos : V → ℕ)
    (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u) (hloop : ∀ e ∈ G.E, e.1 ≠ e.2) :
    ∑ v, ∑ e ∈ (G.live pos v).filter (fun e => e.1 = v),
      ((G.live pos v).filter (fun e' => e'.1 = e.2)).card ≤ 5 * w * G.E.card := by
  classical
  have h2 : ∀ v, ∀ e ∈ (G.live pos v).filter (fun e => e.1 = v),
      ((G.live pos v).filter (fun e' => e'.1 = e.2)).card ≤ w + min (G.deg e.1) (G.deg e.2) := by
    intro v e he
    obtain ⟨hev, he1⟩ := Finset.mem_filter.mp he
    rcases lt_or_ge (pos e.2) (pos v) with hlt | hge
    · have := G.lemmaC_out (G.live pos v) (G.live_subset pos v) e.2
        (fun t ht => G.not_fat_of_live ht hlt)
      omega
    · have hne : e.2 ≠ v := by
        rw [← he1]
        exact (hloop e (G.live_subset pos v hev)).symm
      have hlt : pos v < pos e.2 := lt_of_le_of_ne hge (fun h => hne (hpos h.symm))
      have hdv : G.deg e.2 ≤ G.deg e.1 := by
        rw [he1]
        exact hdeg v e.2 hlt
      have hcard : ((G.live pos v).filter (fun e' => e'.1 = e.2)).card ≤ G.deg e.2 := by
        calc ((G.live pos v).filter (fun e' => e'.1 = e.2)).card
            ≤ (G.E.filter (fun e' => e'.1 = e.2)).card :=
              Finset.card_le_card (Finset.filter_subset_filter _ (G.live_subset pos v))
          _ = G.outdeg e.2 := rfl
          _ ≤ G.deg e.2 := Nat.le_add_right _ _
      have hmin : min (G.deg e.1) (G.deg e.2) = G.deg e.2 := min_eq_right hdv
      omega
  calc ∑ v, ∑ e ∈ (G.live pos v).filter (fun e => e.1 = v),
        ((G.live pos v).filter (fun e' => e'.1 = e.2)).card
      ≤ ∑ v, ∑ e ∈ (G.live pos v).filter (fun e => e.1 = v),
          (w + min (G.deg e.1) (G.deg e.2)) :=
        Finset.sum_le_sum (fun v _ => Finset.sum_le_sum (h2 v))
    _ ≤ ∑ v, ∑ e ∈ G.E.filter (fun e => e.1 = v), (w + min (G.deg e.1) (G.deg e.2)) :=
        Finset.sum_le_sum (fun v _ => Finset.sum_le_sum_of_subset
          (Finset.filter_subset_filter _ (G.live_subset pos v)))
    _ = ∑ e ∈ G.E, (w + min (G.deg e.1) (G.deg e.2)) :=
        Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _
    _ = w * G.E.card + ∑ e ∈ G.E, min (G.deg e.1) (G.deg e.2) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ w * G.E.card + 2 * w * ∑ v, G.deg v := Nat.add_le_add_left (G.sum_min_le G.deg) _
    _ = 5 * w * G.E.card := by
        rw [G.sum_deg]
        ring

/-- Lemma D, forward: the forward two-step frontiers obey the same bound. -/
theorem lemmaD_forward [Fintype V] [Finite ι] (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u) (hloop : ∀ e ∈ G.E, e.1 ≠ e.2) :
    ∑ v, (G.F2 pos v).card ≤ 5 * w * G.E.card := by
  classical
  have h1 : ∀ v, (G.F2 pos v).card ≤ ∑ e ∈ (G.live pos v).filter (fun e => e.1 = v),
      ((G.live pos v).filter (fun e' => e'.1 = e.2)).card := by
    intro v
    calc (G.F2 pos v).card
        ≤ (((G.live pos v).filter (fun e => e.1 = v)).biUnion
            (fun e => ((G.live pos v).filter (fun e' => e'.1 = e.2)).image Prod.snd)).card := by
          apply Finset.card_le_card
          intro y2 hy2
          obtain ⟨y1, hv1, h12⟩ := G.mem_F2.mp hy2
          refine Finset.mem_biUnion.mpr ⟨(v, y1), Finset.mem_filter.mpr ⟨hv1, rfl⟩, ?_⟩
          exact Finset.mem_image.mpr ⟨(y1, y2), Finset.mem_filter.mpr ⟨h12, rfl⟩, rfl⟩
      _ ≤ ∑ e ∈ (G.live pos v).filter (fun e => e.1 = v),
            (((G.live pos v).filter (fun e' => e'.1 = e.2)).image Prod.snd).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ e ∈ (G.live pos v).filter (fun e => e.1 = v),
            ((G.live pos v).filter (fun e' => e'.1 = e.2)).card :=
          Finset.sum_le_sum (fun e _ => Finset.card_image_le)
  exact le_trans (Finset.sum_le_sum (fun v _ => h1 v)) (G.lemmaD_forward_paths pos hpos hdeg hloop)

/-- The paths `x0, x1, x2, x3` whose second and third tuples are thin at
their first values. -/
noncomputable def thinPaths : Finset ((V × V) × (V × V) × (V × V)) := by
  classical
  exact (G.E ×ˢ G.E ×ˢ G.E).filter (fun t => t.1.2 = t.2.1.1 ∧ t.2.1.2 = t.2.2.1 ∧
    ¬ G.FatOut t.2.1 ∧ ¬ G.FatOut t.2.2)

lemma mem_thinPaths {t : (V × V) × (V × V) × (V × V)} :
    t ∈ G.thinPaths ↔ t ∈ G.E ×ˢ G.E ×ˢ G.E ∧ t.1.2 = t.2.1.1 ∧ t.2.1.2 = t.2.2.1 ∧
      ¬ G.FatOut t.2.1 ∧ ¬ G.FatOut t.2.2 := by
  classical
  unfold thinPaths
  rw [Finset.mem_filter]

/-- The all-thin remainder: the paths `x0, x1, x2, x3` whose second and
third tuples are thin at their first values number at most `w^2 N`; given
the first tuple, the chains of the other two fix the path. -/
theorem thin_paths_card_le : G.thinPaths.card ≤ w ^ 2 * G.E.card := by
  classical
  calc G.thinPaths.card
      ≤ (G.E ×ˢ (Finset.univ : Finset (Fin w)) ×ˢ (Finset.univ : Finset (Fin w))).card := by
        apply Finset.card_le_card_of_injOn (fun t => (t.1, G.chainOf t.2.1, G.chainOf t.2.2))
        · intro t ht
          have ht' := G.mem_thinPaths.mp (Finset.mem_coe.mp ht)
          exact Finset.mem_coe.mpr (Finset.mem_product.mpr
            ⟨(Finset.mem_product.mp ht'.1).1, Finset.mem_product.mpr
              ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩)
        · intro t ht u hu htu
          obtain ⟨htE, h12, h23, hthin2, hthin3⟩ := G.mem_thinPaths.mp (Finset.mem_coe.mp ht)
          obtain ⟨huE, h12', h23', _, _⟩ := G.mem_thinPaths.mp (Finset.mem_coe.mp hu)
          have hE2 := (Finset.mem_product.mp (Finset.mem_product.mp htE).2).1
          have hE3 := (Finset.mem_product.mp (Finset.mem_product.mp htE).2).2
          have hE2' := (Finset.mem_product.mp (Finset.mem_product.mp huE).2).1
          have hE3' := (Finset.mem_product.mp (Finset.mem_product.mp huE).2).2
          have h1 : t.1 = u.1 := (Prod.mk.inj htu).1
          have hc2 : G.chainOf t.2.1 = G.chainOf u.2.1 := (Prod.mk.inj (Prod.mk.inj htu).2).1
          have hc3 : G.chainOf t.2.2 = G.chainOf u.2.2 := (Prod.mk.inj (Prod.mk.inj htu).2).2
          have htail2 : u.2.1.1 = t.2.1.1 := by rw [← h12', ← h12, h1]
          have h2 : t.2.1 = u.2.1 := by
            by_contra hne
            apply hthin2
            refine ⟨u.2.1, hE2', htail2, ?_, hc2.symm⟩
            intro hh
            exact hne (Prod.ext htail2.symm hh.symm)
          have htail3 : u.2.2.1 = t.2.2.1 := by rw [← h23', ← h23, h2]
          have h3 : t.2.2 = u.2.2 := by
            by_contra hne
            apply hthin3
            refine ⟨u.2.2, hE3', htail3, ?_, hc3.symm⟩
            intro hh
            exact hne (Prod.ext htail3.symm hh.symm)
          exact Prod.ext h1 (Prod.ext h2 h3)
    _ = w ^ 2 * G.E.card := by
        rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin]
        ring

end ChainGraph

end BaseMonoidLattice
