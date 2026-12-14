/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.HubDegree
public import BaseMonoidLattice.FlatCycles

/-!
# The hub's hexagons are one product

`docs/MULTI_BASE_LATTICE.md`, the hexagon, first bullet: on the width-2 hub instance the degree
order lists the middle once per alpha (`HubDegree.lean`), while the instance's best value, one
product, is about `1.1 N`. The hub's hexagons as raw value tuples (`hexagons`, the flat 6-cycles
of `FlatCycles.lean` through its six relations) are exactly the hub hexagons
`(s, 0, j, j d + u, j, 0)`, one for each alpha `s` and middle path `(j, u)`, and each alpha's `d`
private hexagons (`hexagon_cases`, `hubHex_mem`, `privHex_mem`, `hexagons_eq`). So the hub
hexagons are the product of the `d` alphas with the `d^2` middle paths (`hubSet`,
`card_hubSet`), apart from the `d^2` private ones (`privSet`, `card_privSet`,
`disjoint_hub_priv`). Stored as one product, each alpha once and each middle path by its three
middle values, with four entries for the product and its shared ends and the private hexagons
listed by their six tuples, the value costs `9 d^2 + d + 4` (`productCost_eq`) against
`N = 8 d^2 + 4 d` (`card_hub_E`), at most `1.125 N + 4` (`productCost_le`). Every tuple lies on
a hexagon (`tuple_on_hexagon`), so a value holding every hexagon holds every one of the `N`
tuples.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace HubWedge

variable {d : ℕ}

/-- The hub's hexagons as raw value tuples: closed walks through its six relations. -/
def hexagons (d : ℕ) : Finset (Fin 6 → ℕ) :=
  FlatCycles.cycles 6 (by norm_num) (range (rawB d)) (rel d)

lemma mem_hexagons {x : Fin 6 → ℕ} :
    x ∈ hexagons d ↔ (∀ i, x i < rawB d) ∧ (x 0, x 1) ∈ rel d 0 ∧ (x 1, x 2) ∈ rel d 1 ∧
      (x 2, x 3) ∈ rel d 2 ∧ (x 3, x 4) ∈ rel d 3 ∧ (x 4, x 5) ∈ rel d 4 ∧
      (x 5, x 0) ∈ rel d 5 := by
  unfold hexagons FlatCycles.cycles
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  simp only [Finset.mem_range]
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨hx, h 0, h 1, h 2, h 3, h 4, h 5⟩
  · rintro ⟨hx, h0, h1, h2, h3, h4, h5⟩
    refine ⟨hx, fun i => ?_⟩
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5

/-- The hub hexagon through alpha `s` and middle path `(j, u)`. -/
def hubHex (d s j u : ℕ) : Fin 6 → ℕ := ![s, 0, j, j * d + u, j, 0]

/-- Alpha `s`'s private hexagon `u`. -/
def privHex (d s u : ℕ) : Fin 6 → ℕ :=
  ![s, 1 + (s * d + u), d + (s * d + u), d * d + (s * d + u), d + (s * d + u), 1 + (s * d + u)]

lemma hubHex_mem {s j u : ℕ} (hs : s < d) (hj : j < d) (hu : u < d) :
    hubHex d s j u ∈ hexagons d := by
  have hlt := radix_lt_sq hj hu
  refine mem_hexagons.mpr ⟨fun i => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold rawB
    fin_cases i <;> simp [hubHex] <;> omega
  · exact mem_rel0.mpr (Or.inl ⟨s, hs, rfl⟩)
  · exact mem_rel1.mpr (Or.inl ⟨j, hj, rfl⟩)
  · exact mem_rel2.mpr (Or.inl ⟨j, u, ⟨hj, hu⟩, rfl⟩)
  · exact mem_rel3.mpr (Or.inl ⟨j, u, ⟨hj, hu⟩, rfl⟩)
  · exact mem_rel4.mpr (Or.inl ⟨j, hj, rfl⟩)
  · exact mem_rel5.mpr (Or.inl ⟨s, hs, rfl⟩)

lemma privHex_mem {s u : ℕ} (hs : s < d) (hu : u < d) : privHex d s u ∈ hexagons d := by
  have hlt := radix_lt_sq hs hu
  refine mem_hexagons.mpr ⟨fun i => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold rawB
    fin_cases i <;> simp [privHex] <;> omega
  · exact mem_rel0.mpr (Or.inr ⟨s, u, ⟨hs, hu⟩, rfl⟩)
  · exact mem_rel1.mpr (Or.inr ⟨s, u, ⟨hs, hu⟩, rfl⟩)
  · exact mem_rel2.mpr (Or.inr ⟨s, u, ⟨hs, hu⟩, rfl⟩)
  · exact mem_rel3.mpr (Or.inr ⟨s, u, ⟨hs, hu⟩, rfl⟩)
  · exact mem_rel4.mpr (Or.inr ⟨s, u, ⟨hs, hu⟩, rfl⟩)
  · exact mem_rel5.mpr (Or.inr ⟨s, u, ⟨hs, hu⟩, rfl⟩)

/-- Every hexagon of the hub is a hub hexagon or a private one: each step is forced. -/
lemma hexagon_cases {x : Fin 6 → ℕ} (hx : x ∈ hexagons d) :
    (∃ s < d, ∃ j < d, ∃ u < d, x = hubHex d s j u) ∨
      (∃ s < d, ∃ u < d, x = privHex d s u) := by
  obtain ⟨-, h0, h1, h2, h3, h4, -⟩ := mem_hexagons.mp hx
  rcases mem_rel0.mp h0 with ⟨s, hs, e0⟩ | ⟨s, u, ⟨hs, hu⟩, e0⟩
  · have x0 : s = x 0 := congrArg Prod.fst e0
    have x1 : 0 = x 1 := congrArg Prod.snd e0
    rw [← x1] at h1
    rcases mem_rel1.mp h1 with ⟨j, hj, e1⟩ | ⟨s1, u1, -, e1⟩
    · have x2 : j = x 2 := congrArg Prod.snd e1
      rw [← x2] at h2
      rcases mem_rel2.mp h2 with ⟨j2, u, ⟨-, hu⟩, e2⟩ | ⟨s2, u2, -, e2⟩
      · have hjj : j2 = j := congrArg Prod.fst e2
        have x3 : j2 * d + u = x 3 := congrArg Prod.snd e2
        have hj2 : j2 < d := by omega
        rw [← x3] at h3
        rcases mem_rel3.mp h3 with ⟨j3, u3, ⟨-, hu3⟩, e3⟩ | ⟨s3, u3, -, e3⟩
        · have e3a : j3 * d + u3 = j2 * d + u := congrArg Prod.fst e3
          have x4 : j3 = x 4 := congrArg Prod.snd e3
          obtain ⟨hj3, -⟩ := radix_inj hu3 hu e3a
          rw [← x4] at h4
          rcases mem_rel4.mp h4 with ⟨j4, -, e4⟩ | ⟨s4, u4, -, e4⟩
          · have x5 : 0 = x 5 := congrArg Prod.snd e4
            left
            refine ⟨s, hs, j, hj, u, hu, ?_⟩
            funext i
            fin_cases i
            · exact x0.symm
            · exact x1.symm
            · exact x2.symm
            · change x 3 = j * d + u
              rw [← x3, hjj]
            · change x 4 = j
              rw [← x4, hj3, hjj]
            · exact x5.symm
          · have := congrArg Prod.fst e4
            dsimp only at this
            omega
        · have := congrArg Prod.fst e3
          dsimp only at this
          have := radix_lt_sq hj2 hu
          omega
      · have := congrArg Prod.fst e2
        dsimp only at this
        omega
    · have := congrArg Prod.fst e1
      dsimp only at this
      omega
  · have x0 : s = x 0 := congrArg Prod.fst e0
    have x1 : 1 + (s * d + u) = x 1 := congrArg Prod.snd e0
    rw [← x1] at h1
    rcases mem_rel1.mp h1 with ⟨j, -, e1⟩ | ⟨s1, u1, ⟨-, hu1⟩, e1⟩
    · have := congrArg Prod.fst e1
      dsimp only at this
      omega
    · have e1a : 1 + (s1 * d + u1) = 1 + (s * d + u) := congrArg Prod.fst e1
      have x2 : d + (s1 * d + u1) = x 2 := congrArg Prod.snd e1
      obtain ⟨hs1, hu1'⟩ := radix_inj hu1 hu (by omega : s1 * d + u1 = s * d + u)
      rw [← x2] at h2
      rcases mem_rel2.mp h2 with ⟨j, u2, ⟨hj, -⟩, e2⟩ | ⟨s2, u2, ⟨-, hu2⟩, e2⟩
      · have := congrArg Prod.fst e2
        dsimp only at this
        omega
      · have e2a : d + (s2 * d + u2) = d + (s1 * d + u1) := congrArg Prod.fst e2
        have x3 : d * d + (s2 * d + u2) = x 3 := congrArg Prod.snd e2
        obtain ⟨hs2, hu2'⟩ := radix_inj hu2 hu1 (by omega : s2 * d + u2 = s1 * d + u1)
        rw [← x3] at h3
        rcases mem_rel3.mp h3 with ⟨j, u3, ⟨hj, hu3⟩, e3⟩ | ⟨s3, u3, ⟨-, hu3⟩, e3⟩
        · have := congrArg Prod.fst e3
          dsimp only at this
          have := radix_lt_sq hj hu3
          omega
        · have e3a : d * d + (s3 * d + u3) = d * d + (s2 * d + u2) := congrArg Prod.fst e3
          have x4 : d + (s3 * d + u3) = x 4 := congrArg Prod.snd e3
          obtain ⟨hs3, hu3'⟩ := radix_inj hu3 hu2 (by omega : s3 * d + u3 = s2 * d + u2)
          rw [← x4] at h4
          rcases mem_rel4.mp h4 with ⟨j, hj, e4⟩ | ⟨s4, u4, ⟨-, hu4⟩, e4⟩
          · have := congrArg Prod.fst e4
            dsimp only at this
            omega
          · have e4a : d + (s4 * d + u4) = d + (s3 * d + u3) := congrArg Prod.fst e4
            have x5 : 1 + (s4 * d + u4) = x 5 := congrArg Prod.snd e4
            obtain ⟨hs4, hu4'⟩ := radix_inj hu4 hu3 (by omega : s4 * d + u4 = s3 * d + u3)
            right
            refine ⟨s, hs, u, hu, ?_⟩
            funext i
            fin_cases i
            · exact x0.symm
            · exact x1.symm
            · change x 2 = d + (s * d + u)
              rw [← x2, hs1, hu1']
            · change x 3 = d * d + (s * d + u)
              rw [← x3, hs2, hu2', hs1, hu1']
            · change x 4 = d + (s * d + u)
              rw [← x4, hs3, hu3', hs2, hu2', hs1, hu1']
            · change x 5 = 1 + (s * d + u)
              rw [← x5, hs4, hu4', hs3, hu3', hs2, hu2', hs1, hu1']

/-- The hub hexagons: the product of the `d` alphas with the `d^2` middle paths `(j, u)`. -/
def hubSet (d : ℕ) : Finset (Fin 6 → ℕ) :=
  (range d ×ˢ (range d ×ˢ range d)).image (fun p => hubHex d p.1 p.2.1 p.2.2)

/-- The private hexagons, `d` per alpha. -/
def privSet (d : ℕ) : Finset (Fin 6 → ℕ) :=
  (range d ×ˢ range d).image (fun p => privHex d p.1 p.2)

/-- The hexagons are the product of the alphas with the middle paths, and the private ones. -/
theorem hexagons_eq : hexagons d = hubSet d ∪ privSet d := by
  ext x
  rw [Finset.mem_union, hubSet, privSet, Finset.mem_image, Finset.mem_image]
  constructor
  · intro hx
    rcases hexagon_cases hx with ⟨s, hs, j, hj, u, hu, rfl⟩ | ⟨s, hs, u, hu, rfl⟩
    · left
      refine ⟨(s, j, u), ?_, rfl⟩
      simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨hs, hj, hu⟩
    · right
      refine ⟨(s, u), ?_, rfl⟩
      simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨hs, hu⟩
  · rintro (⟨⟨s, j, u⟩, hp, rfl⟩ | ⟨⟨s, u⟩, hp, rfl⟩)
    · simp only [Finset.mem_product, Finset.mem_range] at hp
      exact hubHex_mem hp.1 hp.2.1 hp.2.2
    · simp only [Finset.mem_product, Finset.mem_range] at hp
      exact privHex_mem hp.1 hp.2

/-- One hub hexagon per alpha and middle path: `d^3`. -/
theorem card_hubSet : (hubSet d).card = d * (d * d) := by
  unfold hubSet
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_product, Finset.card_range]
  rintro ⟨s, j, u⟩ hp ⟨s', j', u'⟩ hp' h
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hp hp'
  have h0 : s = s' := congrFun h 0
  have h2 : j = j' := congrFun h 2
  have h3 : j * d + u = j' * d + u' := congrFun h 3
  obtain ⟨-, hu⟩ := radix_inj hp.2.2 hp'.2.2 h3
  rw [h0, h2, hu]

/-- One private hexagon per alpha and `u < d`: `d^2`. -/
theorem card_privSet : (privSet d).card = d * d := by
  unfold privSet
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range]
  rintro ⟨s, u⟩ hp ⟨s', u'⟩ hp' h
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hp hp'
  have h1 : 1 + (s * d + u) = 1 + (s' * d + u') := congrFun h 1
  obtain ⟨hs, hu⟩ := radix_inj hp.2 hp'.2 (by omega : s * d + u = s' * d + u')
  rw [hs, hu]

/-- No private hexagon passes `x1`: the two kinds are disjoint. -/
theorem disjoint_hub_priv : Disjoint (hubSet d) (privSet d) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨⟨s, j, u⟩, -, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨⟨s', u'⟩, -, h⟩ := Finset.mem_image.mp hx'
  have h1 : 1 + (s' * d + u') = 0 := congrFun h 1
  omega

/-- Two images with no common member and injective on their sources. -/
lemma card_union_inj {α β : Type*} (S : Finset α) (T : Finset β) (f : α → ℕ × ℕ)
    (g : β → ℕ × ℕ) (hf : Set.InjOn f S) (hg : Set.InjOn g T)
    (hfg : ∀ a ∈ S, ∀ b ∈ T, f a ≠ g b) :
    (S.image f ∪ T.image g).card = S.card + T.card := by
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injOn hf,
    Finset.card_image_of_injOn hg]
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, hb, hab⟩ := Finset.mem_image.mp hx'
  exact hfg a ha b hb hab.symm

/-- A private tuple's number `s d + u` names its alpha and index. -/
lemma priv_inj {s u s' u' : ℕ} (hp : (s, u) ∈ ((range d ×ˢ range d : Finset (ℕ × ℕ)) :
    Set (ℕ × ℕ))) (hp' : (s', u') ∈ ((range d ×ˢ range d : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)))
    (h : s * d + u = s' * d + u') : (s, u) = (s', u') := by
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hp hp'
  obtain ⟨hs, hu⟩ := radix_inj hp.2 hp'.2 h
  rw [hs, hu]

lemma card_rel0 : (rel d 0).card = d + d * d := by
  refine (card_union_inj (range d) (range d ×ˢ range d) (fun s => (s, 0))
    (fun x => (x.1, 1 + (x.1 * d + x.2))) ?_ ?_ ?_).trans ?_
  · intro s _ s' _ h
    exact congrArg Prod.fst h
  · rintro ⟨s, u⟩ hp ⟨s', u'⟩ hp' h
    have h1 : s = s' := congrArg Prod.fst h
    have h2 : 1 + (s * d + u) = 1 + (s' * d + u') := congrArg Prod.snd h
    exact priv_inj hp hp' (by omega)
  · intro s _ x _ h
    have : 0 = 1 + (x.1 * d + x.2) := congrArg Prod.snd h
    omega
  · rw [Finset.card_range, Finset.card_product, Finset.card_range]

lemma card_rel1 : (rel d 1).card = d + d * d := by
  refine (card_union_inj (range d) (range d ×ˢ range d) (fun j => (0, j))
    (fun x => (1 + (x.1 * d + x.2), d + (x.1 * d + x.2))) ?_ ?_ ?_).trans ?_
  · intro j _ j' _ h
    exact congrArg Prod.snd h
  · rintro ⟨s, u⟩ hp ⟨s', u'⟩ hp' h
    have h1 : 1 + (s * d + u) = 1 + (s' * d + u') := congrArg Prod.fst h
    exact priv_inj hp hp' (by omega)
  · intro j _ x _ h
    have : 0 = 1 + (x.1 * d + x.2) := congrArg Prod.fst h
    omega
  · rw [Finset.card_range, Finset.card_product, Finset.card_range]

lemma card_rel2 : (rel d 2).card = d * d + d * d := by
  refine (card_union_inj (range d ×ˢ range d) (range d ×ˢ range d)
    (fun x => (x.1, x.1 * d + x.2)) (fun x => (d + (x.1 * d + x.2), d * d + (x.1 * d + x.2)))
    ?_ ?_ ?_).trans ?_
  · rintro ⟨j, u⟩ hp ⟨j', u'⟩ hp' h
    have h2 : j * d + u = j' * d + u' := congrArg Prod.snd h
    exact priv_inj hp hp' h2
  · rintro ⟨s, u⟩ hp ⟨s', u'⟩ hp' h
    have h1 : d + (s * d + u) = d + (s' * d + u') := congrArg Prod.fst h
    exact priv_inj hp hp' (by omega)
  · rintro ⟨j, u⟩ hp x _ h
    have : j = d + (x.1 * d + x.2) := congrArg Prod.fst h
    simp only [Finset.mem_product, Finset.mem_range] at hp
    omega
  · rw [Finset.card_product, Finset.card_range]

lemma card_rel3 : (rel d 3).card = d * d + d * d := by
  refine (card_union_inj (range d ×ˢ range d) (range d ×ˢ range d)
    (fun x => (x.1 * d + x.2, x.1)) (fun x => (d * d + (x.1 * d + x.2), d + (x.1 * d + x.2)))
    ?_ ?_ ?_).trans ?_
  · rintro ⟨j, u⟩ hp ⟨j', u'⟩ hp' h
    have h1 : j * d + u = j' * d + u' := congrArg Prod.fst h
    exact priv_inj hp hp' h1
  · rintro ⟨s, u⟩ hp ⟨s', u'⟩ hp' h
    have h2 : d + (s * d + u) = d + (s' * d + u') := congrArg Prod.snd h
    exact priv_inj hp hp' (by omega)
  · rintro ⟨j, u⟩ hp x _ h
    have : j * d + u = d * d + (x.1 * d + x.2) := congrArg Prod.fst h
    simp only [Finset.mem_product, Finset.mem_range] at hp
    have := radix_lt_sq hp.1 hp.2
    omega
  · rw [Finset.card_product, Finset.card_range]

lemma card_rel4 : (rel d 4).card = d + d * d := by
  refine (card_union_inj (range d) (range d ×ˢ range d) (fun j => (j, 0))
    (fun x => (d + (x.1 * d + x.2), 1 + (x.1 * d + x.2))) ?_ ?_ ?_).trans ?_
  · intro j _ j' _ h
    exact congrArg Prod.fst h
  · rintro ⟨s, u⟩ hp ⟨s', u'⟩ hp' h
    have h1 : d + (s * d + u) = d + (s' * d + u') := congrArg Prod.fst h
    exact priv_inj hp hp' (by omega)
  · intro j hj x _ h
    have : j = d + (x.1 * d + x.2) := congrArg Prod.fst h
    have hj' := Finset.mem_range.mp hj
    omega
  · rw [Finset.card_range, Finset.card_product, Finset.card_range]

lemma card_rel5 : (rel d 5).card = d + d * d := by
  refine (card_union_inj (range d) (range d ×ˢ range d) (fun s => (0, s))
    (fun x => (1 + (x.1 * d + x.2), x.1)) ?_ ?_ ?_).trans ?_
  · intro s _ s' _ h
    exact congrArg Prod.snd h
  · rintro ⟨s, u⟩ hp ⟨s', u'⟩ hp' h
    have h1 : 1 + (s * d + u) = 1 + (s' * d + u') := congrArg Prod.fst h
    exact priv_inj hp hp' (by omega)
  · intro s _ x _ h
    have : 0 = 1 + (x.1 * d + x.2) := congrArg Prod.fst h
    omega
  · rw [Finset.card_range, Finset.card_product, Finset.card_range]

/-- The hub's size: `N = 8 d^2 + 4 d`. -/
theorem card_hub_E : (hub d).E.card = 8 * (d * d) + 4 * d := by
  unfold hub
  rw [ChainGraph.restrict_card hub_lt]
  change (SixDomains.E (rel d)).card = _
  rw [SixDomains.card_E]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  rw [card_rel0, card_rel1, card_rel2, card_rel3, card_rel4, card_rel5]
  ring

/-- Every tuple of the hub lies on a hexagon. -/
theorem tuple_on_hexagon {i : ℕ} (hi : i < 6) {t : ℕ × ℕ} (ht : t ∈ rel d i) :
    ∃ x ∈ hexagons d, (x ⟨i, hi⟩, x ⟨(i + 1) % 6, Nat.mod_lt _ (by norm_num)⟩) = t := by
  interval_cases i
  · rcases mem_rel0.mp ht with ⟨s, hs, rfl⟩ | ⟨s, u, ⟨hs, hu⟩, rfl⟩
    · exact ⟨hubHex d s 0 0, hubHex_mem hs (by omega) (by omega), rfl⟩
    · exact ⟨privHex d s u, privHex_mem hs hu, rfl⟩
  · rcases mem_rel1.mp ht with ⟨j, hj, rfl⟩ | ⟨s, u, ⟨hs, hu⟩, rfl⟩
    · exact ⟨hubHex d 0 j 0, hubHex_mem (by omega) hj (by omega), rfl⟩
    · exact ⟨privHex d s u, privHex_mem hs hu, rfl⟩
  · rcases mem_rel2.mp ht with ⟨j, u, ⟨hj, hu⟩, rfl⟩ | ⟨s, u, ⟨hs, hu⟩, rfl⟩
    · exact ⟨hubHex d 0 j u, hubHex_mem (by omega) hj hu, rfl⟩
    · exact ⟨privHex d s u, privHex_mem hs hu, rfl⟩
  · rcases mem_rel3.mp ht with ⟨j, u, ⟨hj, hu⟩, rfl⟩ | ⟨s, u, ⟨hs, hu⟩, rfl⟩
    · exact ⟨hubHex d 0 j u, hubHex_mem (by omega) hj hu, rfl⟩
    · exact ⟨privHex d s u, privHex_mem hs hu, rfl⟩
  · rcases mem_rel4.mp ht with ⟨j, hj, rfl⟩ | ⟨s, u, ⟨hs, hu⟩, rfl⟩
    · exact ⟨hubHex d 0 j 0, hubHex_mem (by omega) hj (by omega), rfl⟩
    · exact ⟨privHex d s u, privHex_mem hs hu, rfl⟩
  · rcases mem_rel5.mp ht with ⟨s, hs, rfl⟩ | ⟨s, u, ⟨hs, hu⟩, rfl⟩
    · exact ⟨hubHex d s 0 0, hubHex_mem hs (by omega) (by omega), rfl⟩
    · exact ⟨privHex d s u, privHex_mem hs hu, rfl⟩

/-- The one-product value's cost: the product stores each alpha once and each middle path by its
three middle values `x2`, `z`, `x4`, four entries more for the product, its root and the shared
ends `x1` and `x5`, and each private hexagon by its six tuples. -/
def productCost (d : ℕ) : ℕ :=
  (range d).card + 3 * (range d ×ˢ range d).card + 4 + 6 * (range d ×ˢ range d).card

theorem productCost_eq : productCost d = 9 * (d * d) + d + 4 := by
  unfold productCost
  rw [Finset.card_product, Finset.card_range]
  ring

/-- The one-product value costs at most `1.125 N + 4`. -/
theorem productCost_le : 8 * productCost d ≤ 9 * (hub d).E.card + 32 := by
  rw [productCost_eq, card_hub_E]
  omega

end HubWedge

end BaseMonoidLattice
