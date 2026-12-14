/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.LemmaA
public import BaseMonoidLattice.FatThin

/-!
# Width bounds mixed minors and bicliques

`docs/MULTI_BASE_LATTICE.md`, "Linear time at fixed width also follows from general theory". Read
in its domains' orders, a relation covered by `W` chains meets few cells of a division of its rows
and columns into `k` intervals each, given by monotone maps into `Fin k`: the cells one chain
meets form a chain of the `k` by `k` grid, at most `2 k - 1` of them (Lemma A for one chain), so
at most `W (2 k - 1)` cells hold a tuple (`card_cells_le`). A mixed cell, neither horizontal nor
vertical, holds a tuple (`mem_cells_of_mixed`), so no division into `2 W` intervals each way has
every cell mixed: no mixed minor of order `2 W` (`no_mixed_minor`). The six relations together,
with each tuple read both ways, are covered by `12 w` chains in one order of the values, so they
have no mixed minor of order `24 w` (`ChainGraph.no_mixed_minor_six`). And by Lemma A a relation
covered by `w` chains holds no biclique `K_{t,t}` with `t ≥ 2 w` (`card_biclique_lt`), so none of
`K_{2w+1, 2w+1}`.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- The cells of a division of rows and columns into `k` intervals each, given by maps into
`Fin k`, that hold a tuple of `R`. -/
def cells {k : ℕ} (R : Finset (α × β)) (r : α → Fin k) (c : β → Fin k) :
    Finset (Fin k × Fin k) :=
  R.image (fun t => (r t.1, c t.2))

/-- A relation covered by the chains of a finite family meets at most `2 k - 1` cells per chain
of a division into intervals by monotone maps. -/
theorem card_cells_le {κ : Type*} [Fintype κ] {k : ℕ} (R : Finset (α × β))
    (chains : κ → Finset (α × β)) (hcover : R ⊆ Finset.univ.biUnion chains)
    (hchains : ∀ i, IsChain' (chains i)) (r : α → Fin k) (c : β → Fin k) (hr : Monotone r)
    (hc : Monotone c) : (cells R r c).card ≤ Fintype.card κ * (2 * k - 1) := by
  classical
  calc (cells R r c).card
      ≤ (Finset.univ.biUnion (fun i => (chains i).image (fun t => (r t.1, c t.2)))).card := by
        apply Finset.card_le_card
        intro p hp
        obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨i, -, hti⟩ := Finset.mem_biUnion.mp (hcover ht)
        exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨t, hti, rfl⟩⟩
    _ ≤ ∑ i, ((chains i).image (fun t => (r t.1, c t.2))).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : κ, (2 * k - 1) := by
        apply Finset.sum_le_sum
        intro i _
        have h := chain_card_le (Finset.univ : Finset (Fin k)) (Finset.univ : Finset (Fin k))
          ((chains i).image (fun t => (r t.1, c t.2)))
          (fun p _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩) (by
            intro a ha b hb
            obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
            obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
            rcases hchains i s hs t ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inl ⟨hr h1, hc h2⟩
            · exact Or.inr ⟨hr h1, hc h2⟩)
        rw [Finset.card_univ, Fintype.card_fin] at h
        omega
    _ = Fintype.card κ * (2 * k - 1) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- The cell `(i, j)` is horizontal: each of its rows is constant. -/
def Horizontal {k : ℕ} (R : Finset (α × β)) (r : α → Fin k) (c : β → Fin k) (i j : Fin k) :
    Prop :=
  ∀ a b b', r a = i → c b = j → c b' = j → ((a, b) ∈ R ↔ (a, b') ∈ R)

/-- The cell `(i, j)` is vertical: each of its columns is constant. -/
def Vertical {k : ℕ} (R : Finset (α × β)) (r : α → Fin k) (c : β → Fin k) (i j : Fin k) :
    Prop :=
  ∀ a a' b, r a = i → r a' = i → c b = j → ((a, b) ∈ R ↔ (a', b) ∈ R)

/-- The cell `(i, j)` is mixed: neither horizontal nor vertical. -/
def Mixed {k : ℕ} (R : Finset (α × β)) (r : α → Fin k) (c : β → Fin k) (i j : Fin k) : Prop :=
  ¬ Horizontal R r c i j ∧ ¬ Vertical R r c i j

omit [LinearOrder α] [LinearOrder β] in
/-- A mixed cell holds a tuple: an empty cell is constant, so horizontal. -/
lemma mem_cells_of_mixed {k : ℕ} {R : Finset (α × β)} {r : α → Fin k} {c : β → Fin k}
    {i j : Fin k} (h : Mixed R r c i j) : (i, j) ∈ cells R r c := by
  classical
  by_contra hno
  apply h.1
  intro a b b' ha hb hb'
  have h1 : (a, b) ∉ R := fun hab =>
    hno (Finset.mem_image.mpr ⟨(a, b), hab, by rw [ha, hb]⟩)
  have h2 : (a, b') ∉ R := fun hab =>
    hno (Finset.mem_image.mpr ⟨(a, b'), hab, by rw [ha, hb']⟩)
  exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩

/-- No mixed minor of order `2 W`: a relation covered by `W ≥ 1` chains has no division into
`2 W` intervals each way, by monotone maps, with every cell mixed. -/
theorem no_mixed_minor {κ : Type*} [Fintype κ] (hW : 1 ≤ Fintype.card κ) (R : Finset (α × β))
    (chains : κ → Finset (α × β)) (hcover : R ⊆ Finset.univ.biUnion chains)
    (hchains : ∀ i, IsChain' (chains i)) (r : α → Fin (2 * Fintype.card κ))
    (c : β → Fin (2 * Fintype.card κ)) (hr : Monotone r) (hc : Monotone c) :
    ¬ ∀ i j, Mixed R r c i j := by
  classical
  intro hall
  have hfull : cells R r c = Finset.univ :=
    Finset.eq_univ_of_forall (fun p => mem_cells_of_mixed (hall p.1 p.2))
  have h := card_cells_le R chains hcover hchains r c hr hc
  rw [hfull, Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h
  set W := Fintype.card κ with hWdef
  obtain ⟨m, hm⟩ : ∃ m, 2 * (2 * W) = m + 1 := ⟨2 * (2 * W) - 1, by omega⟩
  rw [hm, Nat.add_sub_cancel] at h
  have hm' : W * (2 * (2 * W)) = W * (m + 1) := by rw [hm]
  nlinarith

/-- No large biclique: a relation covered by `w` chains holding all of `P × Q`, with `|P| = |Q|`
and `P` not empty, has `|P| < 2 w`. -/
theorem card_biclique_lt {w : ℕ} (P : Finset α) (Q : Finset β) (R : Finset (α × β))
    (chains : Fin w → Finset (α × β)) (hcover : R ⊆ Finset.univ.biUnion chains)
    (hchains : ∀ i, IsChain' (chains i)) (hPQ : P ×ˢ Q ⊆ R) (hcard : P.card = Q.card)
    (hne : P.Nonempty) : P.card < 2 * w := by
  classical
  have hA := lemmaA P Q R chains hcover hchains
  have hfilt : R.filter (fun t => t ∈ P ×ˢ Q) = P ×ˢ Q := by
    ext t
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hPQ h, h⟩⟩
  rw [hfilt, Finset.card_product, ← hcard] at hA
  have hpos : 0 < P.card := Finset.card_pos.mpr hne
  obtain ⟨m, hm⟩ : ∃ m, P.card + P.card = m + 1 := ⟨P.card + P.card - 1, by omega⟩
  rw [hm, Nat.add_sub_cancel] at hA
  have hm' : w * (P.card + P.card) = w * (m + 1) := by rw [hm]
  by_contra hge
  have h2 : 2 * w * P.card ≤ P.card * P.card := Nat.mul_le_mul_right _ (not_lt.mp hge)
  nlinarith

namespace ChainGraph

variable {V : Type*} [LinearOrder V] {w : ℕ}

/-- The six relations together, each tuple read both ways, have no mixed minor of order `24 w`:
read in the order of the values they are covered by `12 w` chains, each relation's chains and
their mirror images. -/
theorem no_mixed_minor_six (G : ChainGraph V (ZMod 6) w) (hw : 1 ≤ w)
    (r : V → Fin (2 * Fintype.card (Bool × ZMod 6 × Fin w)))
    (c : V → Fin (2 * Fintype.card (Bool × ZMod 6 × Fin w))) (hr : Monotone r)
    (hc : Monotone c) :
    ¬ ∀ i j, Mixed (G.E ∪ G.E.image Prod.swap) r c i j := by
  classical
  have hcard : Fintype.card (Bool × ZMod 6 × Fin w) = 12 * w := by
    simp only [Fintype.card_prod, Fintype.card_bool, ZMod.card, Fintype.card_fin]
    ring
  refine no_mixed_minor (by rw [hcard]; omega) (G.E ∪ G.E.image Prod.swap)
    (fun q => if q.1 then G.cls q.2.1 q.2.2 else (G.cls q.2.1 q.2.2).image Prod.swap)
    ?_ ?_ r c hr hc
  · intro e he
    rw [Finset.mem_biUnion]
    rcases Finset.mem_union.mp he with he | he
    · exact ⟨(true, G.rel e, G.chainOf e), Finset.mem_univ _, by
        simp only [↓reduceIte]
        exact G.mem_cls.mpr ⟨he, rfl, rfl⟩⟩
    · obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
      exact ⟨(false, G.rel e', G.chainOf e'), Finset.mem_univ _, by
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact Finset.mem_image.mpr ⟨e', G.mem_cls.mpr ⟨he', rfl, rfl⟩, rfl⟩⟩
  · intro q
    by_cases hq : q.1 = true
    · simp only [hq, ↓reduceIte]
      exact G.isChain q.2.1 q.2.2
    · simp only [hq, Bool.false_eq_true, ↓reduceIte]
      intro a ha b hb
      obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
      rcases G.isChain q.2.1 q.2.2 a' ha' b' hb' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr ⟨h2, h1⟩

end ChainGraph

end BaseMonoidLattice
