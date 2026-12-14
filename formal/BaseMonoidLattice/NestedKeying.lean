/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.HubProduct
public import BaseMonoidLattice.TheoremV

/-!
# The fixed keyings are not linear at width 2

`docs/MULTI_BASE_LATTICE.md`, the hexagon: refuted, every fixed keying (by the opposite value,
by the content of the middle, or the cheaper of the two at each value), each superlinear on a
width-2 instance whose best value is linear. The keyings transcribe
`tools/multi_base/multi_base_hexagon_nested.py`: values are taken in an order non-increasing in
degree, and a value `v` with meeting values (`dwMeet`, both live three-step frontiers) prices its
live hexagons. The opposite-value keying pays the degree-ordered walk's levels and meeting values
(`costOpp`, the script's `cost_a`). The middle-content keying groups `v`'s outer pairs
`(x1, x5)` by the content of their middle 4-paths (`midContent`: each `x3` with its `x2` and `x4`
sets), and stores each group's rows as rectangles of rows with equal partner sets (`rect`,
`pairsCost`, the script's `pairs`), plus the middles it has not stored before, whatever those
cost (`nestedSize`). The cheaper keying takes the smaller of the two at each value
(`cheaperSize`). All three are at least `keyFloor`, the smaller of `costOpp` and `pairsCost`
summed over the values with meeting values (`keyFloor_le_opp`, `keyFloor_le_nested`,
`keyFloor_le_cheaper`).

The family (`HubFan`): the hexagon hub's shared middle, through which every alpha meets `d^2`
middle values, and per alpha `s` a fan `x1_{s,a} → x2_{s,a} → z_s → hub4_s → x5_{s,b}` for all
`a, b < d`, whose middle contents name each row's own `x2`, so every row is its own group with
all `d` partners. Every relation is two chains (`ch_chain`), `N = 7 d^2 + 5 d` (`card_fan_E`),
the alphas have degree at least `2 d + 2` and every value they reach at most `2 d`, so every
order non-increasing in degree takes the alphas while all they reach is live
(`deg_alpha`, `deg_X1` … `deg_x5`). At each alpha both keyings cost at least `d^2`
(`costOpp_alpha`, `pairsCost_alpha`), so `keyFloor ≥ d^3` (`keyFloor_ge`) and each keying's
value has `N^3 ≤ 1728 size^2` (`fan_keyings`); while Theorem V's per-pair keyed value of the same
graph is at most `272 N` (`fan_best_linear`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

variable {V : Type*} [LinearOrder V] [Fintype V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

/-- The values one live step forward from `v` at its turn. -/
def dwF1 (pos : V → ℕ) (v : V) : Finset V :=
  Finset.univ.filter (fun x => (v, x) ∈ G.elimLive pos v)

/-- The values two live steps forward from `v`. -/
def dwF2 (pos : V → ℕ) (v : V) : Finset V :=
  Finset.univ.filter (fun y => ∃ x ∈ G.dwF1 pos v, (x, y) ∈ G.elimLive pos v)

/-- The values three live steps forward from `v`. -/
def dwF3 (pos : V → ℕ) (v : V) : Finset V :=
  Finset.univ.filter (fun z => ∃ y ∈ G.dwF2 pos v, (y, z) ∈ G.elimLive pos v)

/-- The values one live step backward from `v`. -/
def dwB1 (pos : V → ℕ) (v : V) : Finset V :=
  Finset.univ.filter (fun x => (x, v) ∈ G.elimLive pos v)

/-- The values two live steps backward from `v`. -/
def dwB2 (pos : V → ℕ) (v : V) : Finset V :=
  Finset.univ.filter (fun y => ∃ x ∈ G.dwB1 pos v, (y, x) ∈ G.elimLive pos v)

/-- The values three live steps backward from `v`. -/
def dwB3 (pos : V → ℕ) (v : V) : Finset V :=
  Finset.univ.filter (fun z => ∃ y ∈ G.dwB2 pos v, (z, y) ∈ G.elimLive pos v)

/-- `v`'s meeting values: reached three live steps each way. -/
def dwMeet (pos : V → ℕ) (v : V) : Finset V := G.dwF3 pos v ∩ G.dwB3 pos v

/-- A second-level value's predecessors on the first level. -/
def predF2 (pos : V → ℕ) (v y : V) : ℕ :=
  ((G.dwF1 pos v).filter (fun x => (x, y) ∈ G.elimLive pos v)).card

/-- A third-level value's predecessors on the second level. -/
def predF3 (pos : V → ℕ) (v z : V) : ℕ :=
  ((G.dwF2 pos v).filter (fun y => (y, z) ∈ G.elimLive pos v)).card

/-- The backward second level's predecessors. -/
def predB2 (pos : V → ℕ) (v y : V) : ℕ :=
  ((G.dwB1 pos v).filter (fun x => (y, x) ∈ G.elimLive pos v)).card

/-- The backward third level's predecessors. -/
def predB3 (pos : V → ℕ) (v z : V) : ℕ :=
  ((G.dwB2 pos v).filter (fun y => (z, y) ∈ G.elimLive pos v)).card

/-- The opposite-value keying's cost at `v` (`cost_a`): the first two levels each way, one plus
its predecessors per value, each meeting value two plus its third-level predecessors both ways,
four more per meeting value and one. -/
def costOpp (pos : V → ℕ) (v : V) : ℕ :=
  (∑ _x ∈ G.dwF1 pos v, 2) + (∑ y ∈ G.dwF2 pos v, (1 + G.predF2 pos v y)) +
    (∑ _x ∈ G.dwB1 pos v, 2) + (∑ y ∈ G.dwB2 pos v, (1 + G.predB2 pos v y)) +
    (∑ z ∈ G.dwMeet pos v, (2 + G.predF3 pos v z + G.predB3 pos v z)) +
    4 * (G.dwMeet pos v).card + 1

/-- The `x2` values of the middle 4-paths from `x1` to `x3`. -/
def midL (pos : V → ℕ) (v x1 x3 : V) : Finset V :=
  Finset.univ.filter (fun x2 => (x1, x2) ∈ G.elimLive pos v ∧ (x2, x3) ∈ G.elimLive pos v)

/-- The `x4` values of the middle 4-paths from `x3` to `x5`. -/
def midR (pos : V → ℕ) (v x3 x5 : V) : Finset V :=
  Finset.univ.filter (fun x4 => (x3, x4) ∈ G.elimLive pos v ∧ (x4, x5) ∈ G.elimLive pos v)

/-- The content of the middle of the outer pair `(x1, x5)`: each `x3` with its `x2` and `x4`
sets. -/
def midContent (pos : V → ℕ) (v x1 x5 : V) : Finset (V × Finset V × Finset V) :=
  (Finset.univ.filter (fun x3 => (G.midL pos v x1 x3).Nonempty ∧
    (G.midR pos v x3 x5).Nonempty)).image (fun x3 => (x3, G.midL pos v x1 x3, G.midR pos v x3 x5))

/-- The groups at `v`: the distinct nonempty contents of its outer pairs. -/
def midContents (pos : V → ℕ) (v : V) : Finset (Finset (V × Finset V × Finset V)) :=
  ((G.dwF1 pos v ×ˢ G.dwB1 pos v).filter
    (fun p => (G.midContent pos v p.1 p.2).Nonempty)).image (fun p => G.midContent pos v p.1 p.2)

/-- A group's rows: the `x1` with a partner of that content. -/
def rows (pos : V → ℕ) (v : V) (g : Finset (V × Finset V × Finset V)) : Finset V :=
  (G.dwF1 pos v).filter (fun x1 => ∃ x5 ∈ G.dwB1 pos v, G.midContent pos v x1 x5 = g)

/-- A row's partners in a group. -/
def partners (pos : V → ℕ) (v : V) (g : Finset (V × Finset V × Finset V)) (x1 : V) :
    Finset V :=
  (G.dwB1 pos v).filter (fun x5 => G.midContent pos v x1 x5 = g)

/-- A group's rectangles: rows with equal partner sets form one, costing two, its rows and its
partners. -/
def rect (pos : V → ℕ) (v : V) (g : Finset (V × Finset V × Finset V)) : ℕ :=
  ∑ P ∈ (G.rows pos v g).image (G.partners pos v g),
    (2 + ((G.rows pos v g).filter (fun x1 => G.partners pos v g x1 = P)).card + P.card)

/-- The middle-content keying's pairs at `v` (`pairs`): one, and per group one and its
rectangles. -/
def pairsCost (pos : V → ℕ) (v : V) : ℕ :=
  1 + ∑ g ∈ G.midContents pos v, (1 + G.rect pos v g)

/-- The opposite-value keying's size: `costOpp` at each value with meeting values. -/
def oppSize (pos : V → ℕ) : ℕ :=
  ∑ v, if (G.dwMeet pos v).Nonempty then G.costOpp pos v else 0

/-- The middle-content keying's size, `mid v` the middles it stores new at `v`. -/
def nestedSize (pos : V → ℕ) (mid : V → ℕ) : ℕ :=
  ∑ v, if (G.dwMeet pos v).Nonempty then G.pairsCost pos v + mid v else 0

/-- The cheaper keying's size: the smaller of the two at each value, `mid v` the middles the
middle-content side stores new there. -/
def cheaperSize (pos : V → ℕ) (mid : V → ℕ) : ℕ :=
  ∑ v, if (G.dwMeet pos v).Nonempty then min (G.costOpp pos v) (G.pairsCost pos v + mid v)
    else 0

/-- The floor under all three: the smaller of `costOpp` and `pairsCost` at each value with
meeting values. -/
def keyFloor (pos : V → ℕ) : ℕ :=
  ∑ v, if (G.dwMeet pos v).Nonempty then min (G.costOpp pos v) (G.pairsCost pos v) else 0

lemma keyFloor_le_opp (pos : V → ℕ) : G.keyFloor pos ≤ G.oppSize pos := by
  unfold keyFloor oppSize
  refine Finset.sum_le_sum (fun v _ => ?_)
  split_ifs
  · exact min_le_left _ _
  · exact le_refl _

lemma keyFloor_le_nested (pos : V → ℕ) (mid : V → ℕ) : G.keyFloor pos ≤ G.nestedSize pos mid := by
  unfold keyFloor nestedSize
  refine Finset.sum_le_sum (fun v _ => ?_)
  split_ifs
  · exact le_trans (min_le_right _ _) (Nat.le_add_right _ _)
  · exact le_refl _

lemma keyFloor_le_cheaper (pos : V → ℕ) (mid : V → ℕ) :
    G.keyFloor pos ≤ G.cheaperSize pos mid := by
  unfold keyFloor cheaperSize
  refine Finset.sum_le_sum (fun v _ => ?_)
  split_ifs
  · exact min_le_min (le_refl _) (Nat.le_add_right _ _)
  · exact le_refl _

section Members

variable {G} {pos : V → ℕ} {v : V}

lemma mem_dwF1 {x : V} : x ∈ G.dwF1 pos v ↔ (v, x) ∈ G.elimLive pos v := by
  unfold dwF1
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma mem_dwF2 {y : V} : y ∈ G.dwF2 pos v ↔ ∃ x ∈ G.dwF1 pos v, (x, y) ∈ G.elimLive pos v := by
  unfold dwF2
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma mem_dwF3 {z : V} : z ∈ G.dwF3 pos v ↔ ∃ y ∈ G.dwF2 pos v, (y, z) ∈ G.elimLive pos v := by
  unfold dwF3
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma mem_dwB1 {x : V} : x ∈ G.dwB1 pos v ↔ (x, v) ∈ G.elimLive pos v := by
  unfold dwB1
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma mem_dwB2 {y : V} : y ∈ G.dwB2 pos v ↔ ∃ x ∈ G.dwB1 pos v, (y, x) ∈ G.elimLive pos v := by
  unfold dwB2
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma mem_dwB3 {z : V} : z ∈ G.dwB3 pos v ↔ ∃ y ∈ G.dwB2 pos v, (z, y) ∈ G.elimLive pos v := by
  unfold dwB3
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma mem_midL {x1 x3 x2 : V} :
    x2 ∈ G.midL pos v x1 x3 ↔ (x1, x2) ∈ G.elimLive pos v ∧ (x2, x3) ∈ G.elimLive pos v := by
  unfold midL
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma mem_midR {x3 x5 x4 : V} :
    x4 ∈ G.midR pos v x3 x5 ↔ (x3, x4) ∈ G.elimLive pos v ∧ (x4, x5) ∈ G.elimLive pos v := by
  unfold midR
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- A content with one middle value. -/
lemma midContent_eq {x1 x5 x3 : V}
    (h : ∀ y, ((G.midL pos v x1 y).Nonempty ∧ (G.midR pos v y x5).Nonempty) ↔ y = x3) :
    G.midContent pos v x1 x5 = {(x3, G.midL pos v x1 x3, G.midR pos v x3 x5)} := by
  unfold midContent
  have e : Finset.univ.filter (fun y => (G.midL pos v x1 y).Nonempty ∧
      (G.midR pos v y x5).Nonempty) = {x3} := by
    ext y
    rw [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun hy => (h y).mp hy.2, fun hy => ⟨Finset.mem_univ _, (h y).mpr hy⟩⟩
  rw [e, Finset.image_singleton]

lemma mem_midContents {x1 x5 : V} (h1 : x1 ∈ G.dwF1 pos v) (h5 : x5 ∈ G.dwB1 pos v)
    (hne : (G.midContent pos v x1 x5).Nonempty) :
    G.midContent pos v x1 x5 ∈ G.midContents pos v := by
  unfold midContents
  exact Finset.mem_image.mpr ⟨(x1, x5), Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨h1, h5⟩, hne⟩, rfl⟩

lemma mem_rows {g : Finset (V × Finset V × Finset V)} {x1 x5 : V} (h1 : x1 ∈ G.dwF1 pos v)
    (h5 : x5 ∈ G.dwB1 pos v) (hg : G.midContent pos v x1 x5 = g) : x1 ∈ G.rows pos v g := by
  unfold rows
  exact Finset.mem_filter.mpr ⟨h1, x5, h5, hg⟩

lemma mem_partners {g : Finset (V × Finset V × Finset V)} {x1 x5 : V}
    (h5 : x5 ∈ G.dwB1 pos v) (hg : G.midContent pos v x1 x5 = g) :
    x5 ∈ G.partners pos v g x1 := by
  unfold partners
  exact Finset.mem_filter.mpr ⟨h5, hg⟩

end Members

/-- The opposite-value keying pays at least one per meeting value. -/
lemma card_dwMeet_le_costOpp (pos : V → ℕ) (v : V) :
    (G.dwMeet pos v).card ≤ G.costOpp pos v := by
  unfold costOpp
  omega

/-- A group's rectangles cost at least any of its rows' partners. -/
lemma partners_le_rect (pos : V → ℕ) (v : V) {g : Finset (V × Finset V × Finset V)} {x1 : V}
    (hx1 : x1 ∈ G.rows pos v g) : (G.partners pos v g x1).card ≤ G.rect pos v g := by
  unfold rect
  calc (G.partners pos v g x1).card
      ≤ 2 + ((G.rows pos v g).filter (fun y => G.partners pos v g y =
          G.partners pos v g x1)).card + (G.partners pos v g x1).card := by omega
    _ ≤ _ := Finset.single_le_sum
        (f := fun P => 2 + ((G.rows pos v g).filter (fun y => G.partners pos v g y = P)).card +
          P.card)
        (fun _ _ => Nat.zero_le _) (Finset.mem_image_of_mem _ hx1)

/-- The middle-content keying pays at least the rectangles of any of its groups. -/
lemma rect_sum_le_pairsCost (pos : V → ℕ) (v : V)
    {S : Finset (Finset (V × Finset V × Finset V))} (hS : S ⊆ G.midContents pos v) :
    ∑ g ∈ S, G.rect pos v g ≤ G.pairsCost pos v := by
  unfold pairsCost
  calc ∑ g ∈ S, G.rect pos v g ≤ ∑ g ∈ G.midContents pos v, G.rect pos v g :=
        Finset.sum_le_sum_of_subset hS
    _ ≤ ∑ g ∈ G.midContents pos v, (1 + G.rect pos v g) :=
        Finset.sum_le_sum (fun _ _ => Nat.le_add_left _ _)
    _ ≤ _ := Nat.le_add_left _ _

end ChainGraph

namespace HubFan

open SixDomains HubWedge

/-- Relation `i` of the hub fan: the hexagon hub's shared middle, and alpha `s`'s fan, its `x1`
values `1 + (s d + a)` each to its own `x2` value `d + (s d + a)`, all of them to
`z_s = d^2 + s`, on to `hub4_s = d + s`, out to the `x5` values `1 + (s d + b)` and back. -/
def rel (d : ℕ) : ℕ → Finset (ℕ × ℕ)
  | 0 => (range d).image (fun s => (s, 0)) ∪
      (range d ×ˢ range d).image (fun x => (x.1, 1 + (x.1 * d + x.2)))
  | 1 => (range d).image (fun j => (0, j)) ∪
      (range d ×ˢ range d).image (fun x => (1 + (x.1 * d + x.2), d + (x.1 * d + x.2)))
  | 2 => (range d ×ˢ range d).image (fun x => (x.1, x.1 * d + x.2)) ∪
      (range d ×ˢ range d).image (fun x => (d + (x.1 * d + x.2), d * d + x.1))
  | 3 => (range d ×ˢ range d).image (fun x => (x.1 * d + x.2, x.1)) ∪
      (range d).image (fun s => (d * d + s, d + s))
  | 4 => (range d).image (fun j => (j, 0)) ∪
      (range d ×ˢ range d).image (fun x => (d + x.1, 1 + (x.1 * d + x.2)))
  | 5 => (range d).image (fun s => (0, s)) ∪
      (range d ×ˢ range d).image (fun x => (1 + (x.1 * d + x.2), x.1))
  | _ => ∅

variable {d : ℕ}

lemma mem_rel0 {t : ℕ × ℕ} :
    t ∈ rel d 0 ↔
      (∃ s < d, (s, 0) = t) ∨ ∃ s a, (s < d ∧ a < d) ∧ (s, 1 + (s * d + a)) = t := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel1 {t : ℕ × ℕ} :
    t ∈ rel d 1 ↔ (∃ j < d, (0, j) = t) ∨
      ∃ s a, (s < d ∧ a < d) ∧ (1 + (s * d + a), d + (s * d + a)) = t := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel2 {t : ℕ × ℕ} :
    t ∈ rel d 2 ↔ (∃ j u, (j < d ∧ u < d) ∧ (j, j * d + u) = t) ∨
      ∃ s a, (s < d ∧ a < d) ∧ (d + (s * d + a), d * d + s) = t := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel3 {t : ℕ × ℕ} :
    t ∈ rel d 3 ↔ (∃ j u, (j < d ∧ u < d) ∧ (j * d + u, j) = t) ∨
      ∃ s < d, (d * d + s, d + s) = t := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel4 {t : ℕ × ℕ} :
    t ∈ rel d 4 ↔ (∃ j < d, (j, 0) = t) ∨
      ∃ s b, (s < d ∧ b < d) ∧ (d + s, 1 + (s * d + b)) = t := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel5 {t : ℕ × ℕ} :
    t ∈ rel d 5 ↔
      (∃ s < d, (0, s) = t) ∨ ∃ s b, (s < d ∧ b < d) ∧ (1 + (s * d + b), s) = t := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

/-- The private tuples of relations 0 and 5 are chain 1, every other class chain 0, as on the
hub. -/
lemma ch_chain (d : ℕ) :
    ∀ i < 6, ∀ t ∈ rel d i, ∀ t' ∈ rel d i, HubWedge.ch i t = HubWedge.ch i t' →
      Comparable t t' := by
  intro i hi t ht t' ht' h
  unfold Comparable
  interval_cases i
  · rcases mem_rel0.mp ht with ⟨s, -, rfl⟩ | ⟨s, u, ⟨-, hu⟩, rfl⟩ <;>
      rcases mem_rel0.mp ht' with ⟨s', -, rfl⟩ | ⟨s', u', ⟨-, hu'⟩, rfl⟩
    · dsimp only
      omega
    · simp [HubWedge.ch] at h
    · simp [HubWedge.ch] at h
    · dsimp only
      rcases lt_trichotomy s s' with h1 | rfl | h1
      · have := radix_lt (b' := u') hu h1
        exact Or.inl ⟨h1.le, by omega⟩
      · omega
      · have := radix_lt (b' := u) hu' h1
        exact Or.inr ⟨h1.le, by omega⟩
  · rcases mem_rel1.mp ht with ⟨j, hj, rfl⟩ | ⟨s, u, -, rfl⟩ <;>
      rcases mem_rel1.mp ht' with ⟨j', hj', rfl⟩ | ⟨s', u', -, rfl⟩
    · dsimp only
      omega
    · dsimp only
      omega
    · dsimp only
      omega
    · dsimp only
      rcases le_total (s * d + u) (s' * d + u') with h1 | h1 <;> omega
  · rcases mem_rel2.mp ht with ⟨j, u, ⟨hj, hu⟩, rfl⟩ | ⟨s, u, ⟨-, hu⟩, rfl⟩ <;>
      rcases mem_rel2.mp ht' with ⟨j', u', ⟨hj', hu'⟩, rfl⟩ | ⟨s', u', ⟨-, hu'⟩, rfl⟩
    · dsimp only
      rcases lt_trichotomy j j' with h1 | rfl | h1
      · have := radix_lt (b' := u') hu h1
        exact Or.inl ⟨h1.le, by omega⟩
      · omega
      · have := radix_lt (b' := u) hu' h1
        exact Or.inr ⟨h1.le, by omega⟩
    · dsimp only
      have := radix_lt_sq hj hu
      omega
    · dsimp only
      have := radix_lt_sq hj' hu'
      omega
    · dsimp only
      rcases lt_trichotomy s s' with h1 | rfl | h1
      · have := radix_lt (b' := u') hu h1
        exact Or.inl ⟨by omega, by omega⟩
      · omega
      · have := radix_lt (b' := u) hu' h1
        exact Or.inr ⟨by omega, by omega⟩
  · rcases mem_rel3.mp ht with ⟨j, u, ⟨hj, hu⟩, rfl⟩ | ⟨s, -, rfl⟩ <;>
      rcases mem_rel3.mp ht' with ⟨j', u', ⟨hj', hu'⟩, rfl⟩ | ⟨s', -, rfl⟩
    · dsimp only
      rcases lt_trichotomy j j' with h1 | rfl | h1
      · have := radix_lt (b' := u') hu h1
        exact Or.inl ⟨by omega, h1.le⟩
      · omega
      · have := radix_lt (b' := u) hu' h1
        exact Or.inr ⟨by omega, h1.le⟩
    · dsimp only
      have := radix_lt_sq hj hu
      omega
    · dsimp only
      have := radix_lt_sq hj' hu'
      omega
    · dsimp only
      omega
  · rcases mem_rel4.mp ht with ⟨j, hj, rfl⟩ | ⟨s, u, ⟨-, hu⟩, rfl⟩ <;>
      rcases mem_rel4.mp ht' with ⟨j', hj', rfl⟩ | ⟨s', u', ⟨-, hu'⟩, rfl⟩
    · dsimp only
      omega
    · dsimp only
      omega
    · dsimp only
      omega
    · dsimp only
      rcases lt_trichotomy s s' with h1 | rfl | h1
      · have := radix_lt (b' := u') hu h1
        exact Or.inl ⟨by omega, by omega⟩
      · omega
      · have := radix_lt (b' := u) hu' h1
        exact Or.inr ⟨by omega, by omega⟩
  · rcases mem_rel5.mp ht with ⟨s, -, rfl⟩ | ⟨s, u, ⟨-, hu⟩, rfl⟩ <;>
      rcases mem_rel5.mp ht' with ⟨s', -, rfl⟩ | ⟨s', u', ⟨-, hu'⟩, rfl⟩
    · dsimp only
      omega
    · simp [HubWedge.ch] at h
    · simp [HubWedge.ch] at h
    · dsimp only
      rcases lt_trichotomy s s' with h1 | rfl | h1
      · have := radix_lt (b' := u') hu h1
        exact Or.inl ⟨by omega, h1.le⟩
      · omega
      · have := radix_lt (b' := u) hu' h1
        exact Or.inr ⟨by omega, h1.le⟩

/-- The hub fan as a chain graph on `ℕ`, `W = 2`. -/
abbrev graph (d : ℕ) : ChainGraph ℕ ℕ 2 := SixDomains.graph HubWedge.ch (ch_chain d)

lemma raw_lt {i : ℕ} (hi : i < 6) {t : ℕ × ℕ} (h : t ∈ rel d i) :
    t.1 < rawB d ∧ t.2 < rawB d := by
  have hdd := Nat.le_mul_self d
  unfold rawB
  interval_cases i
  · rcases mem_rel0.mp h with ⟨s, hs, rfl⟩ | ⟨s, u, ⟨hs, hu⟩, rfl⟩
    · dsimp only
      constructor <;> omega
    · have := radix_lt_sq hs hu
      dsimp only
      constructor <;> omega
  · rcases mem_rel1.mp h with ⟨j, hj, rfl⟩ | ⟨s, u, ⟨hs, hu⟩, rfl⟩
    · dsimp only
      constructor <;> omega
    · have := radix_lt_sq hs hu
      dsimp only
      constructor <;> omega
  · rcases mem_rel2.mp h with ⟨j, u, ⟨hj, hu⟩, rfl⟩ | ⟨s, u, ⟨hs, hu⟩, rfl⟩
    · have := radix_lt_sq hj hu
      dsimp only
      constructor <;> omega
    · have := radix_lt_sq hs hu
      dsimp only
      constructor <;> omega
  · rcases mem_rel3.mp h with ⟨j, u, ⟨hj, hu⟩, rfl⟩ | ⟨s, hs, rfl⟩
    · have := radix_lt_sq hj hu
      dsimp only
      constructor <;> omega
    · have := Nat.le_mul_self d
      dsimp only
      constructor <;> omega
  · rcases mem_rel4.mp h with ⟨j, hj, rfl⟩ | ⟨s, u, ⟨hs, hu⟩, rfl⟩
    · dsimp only
      constructor <;> omega
    · have := radix_lt_sq hs hu
      dsimp only
      constructor <;> omega
  · rcases mem_rel5.mp h with ⟨s, hs, rfl⟩ | ⟨s, u, ⟨hs, hu⟩, rfl⟩
    · dsimp only
      constructor <;> omega
    · have := radix_lt_sq hs hu
      dsimp only
      constructor <;> omega

lemma fan_lt : ∀ e ∈ (graph d).E, e.1 < hubM d ∧ e.2 < hubM d := by
  rintro ⟨a, b⟩ he
  have hb := raw_lt (Nat.mod_lt a (by norm_num)) (raw_mem (R := rel d) he)
  dsimp only at hb ⊢
  unfold hubM
  constructor <;> omega

/-- The hub fan read on `Fin (hubM d)`, its relations named in `ZMod 6`. -/
def fan (d : ℕ) : ChainGraph (Fin (hubM d)) (ZMod 6) 2 :=
  (graph d).restrict (hubM d) (fun n => (n : ZMod 6)) rel_inj_zmod

lemma fan_deg {n : ℕ} (h : n < hubM d) : (fan d).deg (vtx d n) = (graph d).deg n := by
  unfold fan
  rw [ChainGraph.restrict_deg fan_lt, vtx_val h]

lemma mem_fan_E {a b : ℕ} (ha : a < hubM d) (hb : b < hubM d) :
    (vtx d a, vtx d b) ∈ (fan d).E ↔ (a, b) ∈ (graph d).E := by
  unfold fan
  rw [ChainGraph.mem_restrict]
  dsimp only
  rw [vtx_val ha, vtx_val hb]

lemma fan_loopless : ∀ e ∈ (fan d).E, e.1 ≠ e.2 := by
  intro e he h
  unfold fan at he
  have hs := dom_step (R := rel d) (ChainGraph.mem_restrict.mp he)
  rw [h] at hs
  omega

/-- An edge out of the value `6 x + i` whose relation sends `x` only to `t` ends at
`6 t + (i + 1) % 6`. -/
lemma out_vtx {x i t : ℕ} (hi : i < 6) (ha : 6 * x + i < hubM d) {y : Fin (hubM d)}
    (h : (vtx d (6 * x + i), y) ∈ (fan d).E) (ht : ∀ b, (x, b) ∈ rel d i → b = t)
    (htM : 6 * t + (i + 1) % 6 < hubM d) : y = vtx d (6 * t + (i + 1) % 6) := by
  unfold fan at h
  have h' := ChainGraph.mem_restrict.mp h
  dsimp only at h'
  rw [vtx_val ha] at h'
  obtain ⟨hr, hd⟩ := decode (R := rel d) h'
  have e1 : (6 * x + i) % 6 = i := by omega
  have e2 : (6 * x + i) / 6 = x := by omega
  rw [e1, e2] at hr
  rw [e1] at hd
  have hb := ht _ hr
  apply Fin.ext
  rw [vtx_val htM]
  omega

lemma outdeg_raw (v : ℕ) :
    (graph d).outdeg v = ((rel d (v % 6)).filter (fun t => t.1 = v / 6)).card :=
  SixDomains.outdeg_eq v

lemma indeg_raw (v : ℕ) :
    (graph d).indeg v = ((rel d ((v % 6 + 5) % 6)).filter (fun t => t.2 = v / 6)).card :=
  SixDomains.indeg_eq v

/-- A degree bound from the tuples out of and into a value. -/
lemma deg_le {i j x k : ℕ} (hi : i < 6) (hj : j < 6) (hji : (j + 1) % 6 = i)
    (S T : Finset (ℕ × ℕ)) (hS : (rel d i).filter (fun t => t.1 = x) ⊆ S)
    (hT : (rel d j).filter (fun t => t.2 = x) ⊆ T) (hk : S.card + T.card ≤ k) :
    (graph d).deg (6 * x + i) ≤ k := by
  unfold ChainGraph.deg
  rw [outdeg_raw, indeg_raw]
  have e3 : ((6 * x + i) % 6 + 5) % 6 = j := by omega
  have e1 : (6 * x + i) % 6 = i := by omega
  have e2 : (6 * x + i) / 6 = x := by omega
  rw [e3, e1, e2]
  exact le_trans (Nat.add_le_add (Finset.card_le_card hS) (Finset.card_le_card hT)) hk

/-- An alpha has its two hub tuples and its `d` fan tuples each way: degree at least
`2 d + 2`. -/
lemma deg_alpha {s : ℕ} (hs : s < d) : 2 * d + 2 ≤ (graph d).deg (6 * s) := by
  unfold ChainGraph.deg
  rw [outdeg_raw, indeg_raw]
  have h0 : 6 * s % 6 = 0 := by omega
  have h1 : 6 * s / 6 = s := by omega
  rw [h0, h1, show (0 + 5) % 6 = 5 by norm_num]
  have hout : d + 1 ≤ ((rel d 0).filter (fun t => t.1 = s)).card := by
    have hsub : insert (s, 0) ((range d).image (fun u => (s, 1 + (s * d + u)))) ⊆
        (rel d 0).filter (fun t => t.1 = s) := by
      intro t ht
      rw [Finset.mem_insert, Finset.mem_image] at ht
      rw [Finset.mem_filter, mem_rel0]
      rcases ht with rfl | ⟨u, hu, rfl⟩
      · exact ⟨Or.inl ⟨s, hs, rfl⟩, rfl⟩
      · exact ⟨Or.inr ⟨s, u, ⟨hs, Finset.mem_range.mp hu⟩, rfl⟩, rfl⟩
    have hnot : (s, 0) ∉ (range d).image (fun u => (s, 1 + (s * d + u))) := by
      rw [Finset.mem_image]
      rintro ⟨u, -, h⟩
      simp only [Prod.mk.injEq] at h
      omega
    have hinj : Set.InjOn (fun u => (s, 1 + (s * d + u))) ((range d : Finset ℕ) : Set ℕ) := by
      intro u _ u' _ h
      simp only [Prod.mk.injEq] at h
      omega
    calc d + 1 = (insert (s, 0) ((range d).image (fun u => (s, 1 + (s * d + u))))).card := by
          rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn hinj,
            Finset.card_range]
      _ ≤ _ := Finset.card_le_card hsub
  have hin : d + 1 ≤ ((rel d 5).filter (fun t => t.2 = s)).card := by
    have hsub : insert (0, s) ((range d).image (fun u => (1 + (s * d + u), s))) ⊆
        (rel d 5).filter (fun t => t.2 = s) := by
      intro t ht
      rw [Finset.mem_insert, Finset.mem_image] at ht
      rw [Finset.mem_filter, mem_rel5]
      rcases ht with rfl | ⟨u, hu, rfl⟩
      · exact ⟨Or.inl ⟨s, hs, rfl⟩, rfl⟩
      · exact ⟨Or.inr ⟨s, u, ⟨hs, Finset.mem_range.mp hu⟩, rfl⟩, rfl⟩
    have hnot : (0, s) ∉ (range d).image (fun u => (1 + (s * d + u), s)) := by
      rw [Finset.mem_image]
      rintro ⟨u, -, h⟩
      simp only [Prod.mk.injEq] at h
      omega
    have hinj : Set.InjOn (fun u => (1 + (s * d + u), s)) ((range d : Finset ℕ) : Set ℕ) := by
      intro u _ u' _ h
      simp only [Prod.mk.injEq] at h
      omega
    calc d + 1 = (insert (0, s) ((range d).image (fun u => (1 + (s * d + u), s)))).card := by
          rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injOn hinj,
            Finset.card_range]
      _ ≤ _ := Finset.card_le_card hsub
  omega

/-- `X1`, value `0` of domain 1: degree at most `2 d`. -/
lemma deg_X1 : (graph d).deg (6 * 0 + 1) ≤ 2 * d := by
  refine deg_le (j := 0) (by norm_num) (by norm_num) (by norm_num)
    ((range d).image (fun j => (0, j))) ((range d).image (fun s => (s, 0))) ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_filter, mem_rel1] at ht
    obtain ⟨h, h1⟩ := ht
    rcases h with ⟨j, hj, rfl⟩ | ⟨s, u, -, rfl⟩
    · exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
    · dsimp only at h1
      omega
  · intro t ht
    rw [Finset.mem_filter, mem_rel0] at ht
    obtain ⟨h, h1⟩ := ht
    rcases h with ⟨s, hs, rfl⟩ | ⟨s, u, -, rfl⟩
    · exact Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs, rfl⟩
    · dsimp only at h1
      omega
  · have h1 := Finset.card_image_le (s := range d) (f := fun j => (0, j))
    have h2 := Finset.card_image_le (s := range d) (f := fun s => (s, 0))
    rw [Finset.card_range] at h1 h2
    omega

/-- `x2_j`, value `j < d` of domain 2: degree at most `d + 1`. -/
lemma deg_x2 {j : ℕ} (hj : j < d) : (graph d).deg (6 * j + 2) ≤ d + 1 := by
  refine deg_le (j := 1) (by norm_num) (by norm_num) (by norm_num)
    ((range d).image (fun u => (j, j * d + u))) {(0, j)} ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_filter, mem_rel2] at ht
    obtain ⟨h, h1⟩ := ht
    rcases h with ⟨j', u, ⟨-, hu⟩, rfl⟩ | ⟨s, u, -, rfl⟩
    · dsimp only at h1
      subst h1
      exact Finset.mem_image.mpr ⟨u, Finset.mem_range.mpr hu, rfl⟩
    · dsimp only at h1
      omega
  · intro t ht
    rw [Finset.mem_filter, mem_rel1] at ht
    obtain ⟨h, h1⟩ := ht
    rcases h with ⟨j', -, rfl⟩ | ⟨s, u, -, rfl⟩
    · dsimp only at h1
      subst h1
      exact Finset.mem_singleton_self _
    · dsimp only at h1
      omega
  · have h1 := Finset.card_image_le (s := range d) (f := fun u => (j, j * d + u))
    rw [Finset.card_range] at h1
    rw [Finset.card_singleton]
    omega

/-- A shared middle value: degree at most `2`. -/
lemma deg_z {j u : ℕ} (hj : j < d) (hu : u < d) : (graph d).deg (6 * (j * d + u) + 3) ≤ 2 := by
  have hlt := radix_lt_sq hj hu
  refine deg_le (j := 2) (by norm_num) (by norm_num) (by norm_num)
    {(j * d + u, j)} {(j, j * d + u)} ?_ ?_ (by simp)
  · intro t ht
    rw [Finset.mem_filter, mem_rel3] at ht
    obtain ⟨h, h1⟩ := ht
    rcases h with ⟨j', u', ⟨-, hu'⟩, rfl⟩ | ⟨s, -, rfl⟩
    · dsimp only at h1
      obtain ⟨rfl, rfl⟩ := radix_inj hu' hu h1
      exact Finset.mem_singleton_self _
    · dsimp only at h1
      omega
  · intro t ht
    rw [Finset.mem_filter, mem_rel2] at ht
    obtain ⟨h, h1⟩ := ht
    rcases h with ⟨j', u', ⟨-, hu'⟩, rfl⟩ | ⟨s, u', -, rfl⟩
    · dsimp only at h1
      obtain ⟨rfl, rfl⟩ := radix_inj hu' hu h1
      exact Finset.mem_singleton_self _
    · dsimp only at h1
      omega

/-- `x4_j`, value `j < d` of domain 4: degree at most `d + 1`. -/
lemma deg_x4 {j : ℕ} (hj : j < d) : (graph d).deg (6 * j + 4) ≤ d + 1 := by
  refine deg_le (j := 3) (by norm_num) (by norm_num) (by norm_num)
    {(j, 0)} ((range d).image (fun u => (j * d + u, j))) ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_filter, mem_rel4] at ht
    obtain ⟨h, h1⟩ := ht
    rcases h with ⟨j', -, rfl⟩ | ⟨s, u, -, rfl⟩
    · dsimp only at h1
      subst h1
      exact Finset.mem_singleton_self _
    · dsimp only at h1
      omega
  · intro t ht
    rw [Finset.mem_filter, mem_rel3] at ht
    obtain ⟨h, h1⟩ := ht
    rcases h with ⟨j', u, ⟨-, hu⟩, rfl⟩ | ⟨s, -, rfl⟩
    · dsimp only at h1
      subst h1
      exact Finset.mem_image.mpr ⟨u, Finset.mem_range.mpr hu, rfl⟩
    · dsimp only at h1
      omega
  · have h1 := Finset.card_image_le (s := range d) (f := fun u => (j * d + u, j))
    rw [Finset.card_range] at h1
    rw [Finset.card_singleton]
    omega

/-- `X5`, value `0` of domain 5: degree at most `2 d`. -/
lemma deg_X5 : (graph d).deg (6 * 0 + 5) ≤ 2 * d := by
  refine deg_le (j := 4) (by norm_num) (by norm_num) (by norm_num)
    ((range d).image (fun s => (0, s))) ((range d).image (fun j => (j, 0))) ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_filter, mem_rel5] at ht
    obtain ⟨h, h1⟩ := ht
    rcases h with ⟨s, hs, rfl⟩ | ⟨s, u, -, rfl⟩
    · exact Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs, rfl⟩
    · dsimp only at h1
      omega
  · intro t ht
    rw [Finset.mem_filter, mem_rel4] at ht
    obtain ⟨h, h1⟩ := ht
    rcases h with ⟨j, hj, rfl⟩ | ⟨s, u, -, rfl⟩
    · exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
    · dsimp only at h1
      omega
  · have h1 := Finset.card_image_le (s := range d) (f := fun s => (0, s))
    have h2 := Finset.card_image_le (s := range d) (f := fun j => (j, 0))
    rw [Finset.card_range] at h1 h2
    omega

/-- `x1_{s,a}`: degree at most `2`. -/
lemma deg_x1 {s a : ℕ} (hs : s < d) (ha : a < d) :
    (graph d).deg (6 * (1 + (s * d + a)) + 1) ≤ 2 := by
  refine deg_le (j := 0) (by norm_num) (by norm_num) (by norm_num)
    {(1 + (s * d + a), d + (s * d + a))} {(s, 1 + (s * d + a))} ?_ ?_ (by simp)
  · intro t ht
    rw [Finset.mem_filter, mem_rel1] at ht
    obtain ⟨h, h1⟩ := ht
    rcases h with ⟨j, -, rfl⟩ | ⟨s', a', ⟨-, ha'⟩, rfl⟩
    · dsimp only at h1
      omega
    · dsimp only at h1
      have e : s' * d + a' = s * d + a := by omega
      rw [e]
      exact Finset.mem_singleton_self _
  · intro t ht
    rw [Finset.mem_filter, mem_rel0] at ht
    obtain ⟨h, h1⟩ := ht
    rcases h with ⟨s', -, rfl⟩ | ⟨s', a', ⟨-, ha'⟩, rfl⟩
    · dsimp only at h1
      omega
    · dsimp only at h1
      obtain ⟨rfl, rfl⟩ := radix_inj ha' ha (by omega : s' * d + a' = s * d + a)
      exact Finset.mem_singleton_self _

/-- `x2_{s,a}`: degree at most `2`. -/
lemma deg_x2p {s a : ℕ} (hs : s < d) (ha : a < d) :
    (graph d).deg (6 * (d + (s * d + a)) + 2) ≤ 2 := by
  refine deg_le (j := 1) (by norm_num) (by norm_num) (by norm_num)
    {(d + (s * d + a), d * d + s)} {(1 + (s * d + a), d + (s * d + a))} ?_ ?_ (by simp)
  · intro t ht
    rw [Finset.mem_filter, mem_rel2] at ht
    obtain ⟨h, h1⟩ := ht
    rcases h with ⟨j, u, ⟨hj, -⟩, rfl⟩ | ⟨s', a', ⟨-, ha'⟩, rfl⟩
    · dsimp only at h1
      omega
    · dsimp only at h1
      obtain ⟨rfl, rfl⟩ := radix_inj ha' ha (by omega : s' * d + a' = s * d + a)
      exact Finset.mem_singleton_self _
  · intro t ht
    rw [Finset.mem_filter, mem_rel1] at ht
    obtain ⟨h, h1⟩ := ht
    rcases h with ⟨j, hj, rfl⟩ | ⟨s', a', ⟨-, ha'⟩, rfl⟩
    · dsimp only at h1
      omega
    · dsimp only at h1
      have e : s' * d + a' = s * d + a := by omega
      rw [e]
      exact Finset.mem_singleton_self _

/-- `z_s`: degree at most `d + 1`. -/
lemma deg_zs {s : ℕ} (hs : s < d) : (graph d).deg (6 * (d * d + s) + 3) ≤ d + 1 := by
  refine deg_le (j := 2) (by norm_num) (by norm_num) (by norm_num)
    {(d * d + s, d + s)} ((range d).image (fun a => (d + (s * d + a), d * d + s))) ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_filter, mem_rel3] at ht
    obtain ⟨h, h1⟩ := ht
    rcases h with ⟨j, u, ⟨hj, hu⟩, rfl⟩ | ⟨s', -, rfl⟩
    · dsimp only at h1
      have := radix_lt_sq hj hu
      omega
    · dsimp only at h1
      have e : s' = s := by omega
      rw [e]
      exact Finset.mem_singleton_self _
  · intro t ht
    rw [Finset.mem_filter, mem_rel2] at ht
    obtain ⟨h, h1⟩ := ht
    rcases h with ⟨j, u, ⟨hj, hu⟩, rfl⟩ | ⟨s', a, ⟨-, ha⟩, rfl⟩
    · dsimp only at h1
      have := radix_lt_sq hj hu
      omega
    · dsimp only at h1
      have e : s' = s := by omega
      subst e
      exact Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr ha, rfl⟩
  · have h1 := Finset.card_image_le (s := range d) (f := fun a => (d + (s * d + a), d * d + s))
    rw [Finset.card_range] at h1
    rw [Finset.card_singleton]
    omega

/-- `hub4_s`: degree at most `d + 1`. -/
lemma deg_hub4 {s : ℕ} (hs : s < d) : (graph d).deg (6 * (d + s) + 4) ≤ d + 1 := by
  refine deg_le (j := 3) (by norm_num) (by norm_num) (by norm_num)
    ((range d).image (fun b => (d + s, 1 + (s * d + b)))) {(d * d + s, d + s)} ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_filter, mem_rel4] at ht
    obtain ⟨h, h1⟩ := ht
    rcases h with ⟨j, hj, rfl⟩ | ⟨s', b, ⟨-, hb⟩, rfl⟩
    · dsimp only at h1
      omega
    · dsimp only at h1
      have e : s' = s := by omega
      subst e
      exact Finset.mem_image.mpr ⟨b, Finset.mem_range.mpr hb, rfl⟩
  · intro t ht
    rw [Finset.mem_filter, mem_rel3] at ht
    obtain ⟨h, h1⟩ := ht
    rcases h with ⟨j, u, ⟨hj, hu⟩, rfl⟩ | ⟨s', -, rfl⟩
    · dsimp only at h1
      omega
    · dsimp only at h1
      have e : s' = s := by omega
      rw [e]
      exact Finset.mem_singleton_self _
  · have h1 := Finset.card_image_le (s := range d) (f := fun b => (d + s, 1 + (s * d + b)))
    rw [Finset.card_range] at h1
    rw [Finset.card_singleton]
    omega

/-- `x5_{s,b}`: degree at most `2`. -/
lemma deg_x5 {s b : ℕ} (hs : s < d) (hb : b < d) :
    (graph d).deg (6 * (1 + (s * d + b)) + 5) ≤ 2 := by
  refine deg_le (j := 4) (by norm_num) (by norm_num) (by norm_num)
    {(1 + (s * d + b), s)} {(d + s, 1 + (s * d + b))} ?_ ?_ (by simp)
  · intro t ht
    rw [Finset.mem_filter, mem_rel5] at ht
    obtain ⟨h, h1⟩ := ht
    rcases h with ⟨s', -, rfl⟩ | ⟨s', b', ⟨-, hb'⟩, rfl⟩
    · dsimp only at h1
      omega
    · dsimp only at h1
      obtain ⟨rfl, rfl⟩ := radix_inj hb' hb (by omega : s' * d + b' = s * d + b)
      exact Finset.mem_singleton_self _
  · intro t ht
    rw [Finset.mem_filter, mem_rel4] at ht
    obtain ⟨h, h1⟩ := ht
    rcases h with ⟨j, -, rfl⟩ | ⟨s', b', ⟨-, hb'⟩, rfl⟩
    · dsimp only at h1
      omega
    · dsimp only at h1
      obtain ⟨rfl, rfl⟩ := radix_inj hb' hb (by omega : s' * d + b' = s * d + b)
      exact Finset.mem_singleton_self _

lemma e_alpha_X1 {s : ℕ} (hs : s < d) : (6 * s, 6 * 0 + 1) ∈ (graph d).E :=
  mem_E_of (R := rel d) (i := 0) (a := s) (b := 0) (by norm_num)
    (mem_rel0.mpr (Or.inl ⟨s, hs, rfl⟩))

lemma e_X1_x2 {j : ℕ} (hj : j < d) : (6 * 0 + 1, 6 * j + 2) ∈ (graph d).E :=
  mem_E_of (R := rel d) (i := 1) (a := 0) (b := j) (by norm_num)
    (mem_rel1.mpr (Or.inl ⟨j, hj, rfl⟩))

lemma e_x2_z {j u : ℕ} (hj : j < d) (hu : u < d) :
    (6 * j + 2, 6 * (j * d + u) + 3) ∈ (graph d).E :=
  mem_E_of (R := rel d) (i := 2) (a := j) (b := j * d + u) (by norm_num)
    (mem_rel2.mpr (Or.inl ⟨j, u, ⟨hj, hu⟩, rfl⟩))

lemma e_z_x4 {j u : ℕ} (hj : j < d) (hu : u < d) :
    (6 * (j * d + u) + 3, 6 * j + 4) ∈ (graph d).E :=
  mem_E_of (R := rel d) (i := 3) (a := j * d + u) (b := j) (by norm_num)
    (mem_rel3.mpr (Or.inl ⟨j, u, ⟨hj, hu⟩, rfl⟩))

lemma e_x4_X5 {j : ℕ} (hj : j < d) : (6 * j + 4, 6 * 0 + 5) ∈ (graph d).E :=
  mem_E_of (R := rel d) (i := 4) (a := j) (b := 0) (by norm_num)
    (mem_rel4.mpr (Or.inl ⟨j, hj, rfl⟩))

lemma e_X5_alpha {s : ℕ} (hs : s < d) : (6 * 0 + 5, 6 * s) ∈ (graph d).E :=
  mem_E_of (R := rel d) (i := 5) (a := 0) (b := s) (by norm_num)
    (mem_rel5.mpr (Or.inl ⟨s, hs, rfl⟩))

lemma e_alpha_x1 {s a : ℕ} (hs : s < d) (ha : a < d) :
    (6 * s, 6 * (1 + (s * d + a)) + 1) ∈ (graph d).E :=
  mem_E_of (R := rel d) (i := 0) (a := s) (b := 1 + (s * d + a)) (by norm_num)
    (mem_rel0.mpr (Or.inr ⟨s, a, ⟨hs, ha⟩, rfl⟩))

lemma e_x1_x2 {s a : ℕ} (hs : s < d) (ha : a < d) :
    (6 * (1 + (s * d + a)) + 1, 6 * (d + (s * d + a)) + 2) ∈ (graph d).E :=
  mem_E_of (R := rel d) (i := 1) (a := 1 + (s * d + a)) (b := d + (s * d + a)) (by norm_num)
    (mem_rel1.mpr (Or.inr ⟨s, a, ⟨hs, ha⟩, rfl⟩))

lemma e_x2_zs {s a : ℕ} (hs : s < d) (ha : a < d) :
    (6 * (d + (s * d + a)) + 2, 6 * (d * d + s) + 3) ∈ (graph d).E :=
  mem_E_of (R := rel d) (i := 2) (a := d + (s * d + a)) (b := d * d + s) (by norm_num)
    (mem_rel2.mpr (Or.inr ⟨s, a, ⟨hs, ha⟩, rfl⟩))

lemma e_zs_hub4 {s : ℕ} (hs : s < d) :
    (6 * (d * d + s) + 3, 6 * (d + s) + 4) ∈ (graph d).E :=
  mem_E_of (R := rel d) (i := 3) (a := d * d + s) (b := d + s) (by norm_num)
    (mem_rel3.mpr (Or.inr ⟨s, hs, rfl⟩))

lemma e_hub4_x5 {s b : ℕ} (hs : s < d) (hb : b < d) :
    (6 * (d + s) + 4, 6 * (1 + (s * d + b)) + 5) ∈ (graph d).E :=
  mem_E_of (R := rel d) (i := 4) (a := d + s) (b := 1 + (s * d + b)) (by norm_num)
    (mem_rel4.mpr (Or.inr ⟨s, b, ⟨hs, hb⟩, rfl⟩))

lemma e_x5_alpha {s b : ℕ} (hs : s < d) (hb : b < d) :
    (6 * (1 + (s * d + b)) + 5, 6 * s) ∈ (graph d).E :=
  mem_E_of (R := rel d) (i := 5) (a := 1 + (s * d + b)) (b := s) (by norm_num)
    (mem_rel5.mpr (Or.inr ⟨s, b, ⟨hs, hb⟩, rfl⟩))

/-- `x1_{s,a}` goes only to its own `x2`. -/
lemma out_x1 {s a y : ℕ} (h : (1 + (s * d + a), y) ∈ rel d 1) : y = d + (s * d + a) := by
  rcases mem_rel1.mp h with ⟨j, -, h'⟩ | ⟨s', a', ⟨-, ha'⟩, h'⟩
  · have := congrArg Prod.fst h'
    dsimp only at this
    omega
  · have e1 : 1 + (s' * d + a') = 1 + (s * d + a) := congrArg Prod.fst h'
    have e2 : d + (s' * d + a') = y := congrArg Prod.snd h'
    omega

/-- `x2_{s,a}` goes only to `z_s`. -/
lemma out_x2p {s a y : ℕ} (hs : s < d) (ha : a < d) (h : (d + (s * d + a), y) ∈ rel d 2) :
    y = d * d + s := by
  rcases mem_rel2.mp h with ⟨j, u, ⟨hj, -⟩, h'⟩ | ⟨s', a', ⟨-, ha'⟩, h'⟩
  · have := congrArg Prod.fst h'
    dsimp only at this
    omega
  · have e1 : d + (s' * d + a') = d + (s * d + a) := congrArg Prod.fst h'
    have e2 : d * d + s' = y := congrArg Prod.snd h'
    obtain ⟨rfl, -⟩ := radix_inj ha' ha (by omega : s' * d + a' = s * d + a)
    exact e2.symm

/-- `z_s` goes only to `hub4_s`. -/
lemma out_zs {s y : ℕ} (h : (d * d + s, y) ∈ rel d 3) : y = d + s := by
  rcases mem_rel3.mp h with ⟨j, u, ⟨hj, hu⟩, h'⟩ | ⟨s', -, h'⟩
  · have := congrArg Prod.fst h'
    dsimp only at this
    have := radix_lt_sq hj hu
    omega
  · have e1 : d * d + s' = d * d + s := congrArg Prod.fst h'
    have e2 : d + s' = y := congrArg Prod.snd h'
    omega

lemma code_lt {x i : ℕ} (hi : i < 6) (hx : x < rawB d) : 6 * x + i < hubM d := by
  unfold hubM
  omega

/-- The values an alpha reaches, as numbers, are below `hubM d`. -/
lemma raw_bounds {s a j u : ℕ} (hs : s < d) (ha : a < d) (hj : j < d) (hu : u < d) :
    0 < rawB d ∧ j < rawB d ∧ j * d + u < rawB d ∧ 1 + (s * d + a) < rawB d ∧
      d + (s * d + a) < rawB d ∧ d * d + s < rawB d ∧ d + s < rawB d ∧ s < rawB d := by
  have h1 := radix_lt_sq hj hu
  have h2 := radix_lt_sq hs ha
  have hdd := Nat.le_mul_self d
  unfold rawB
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

section Alpha

variable (pos : Fin (hubM d) → ℕ) (hdeg : ∀ u v, pos u < pos v → (fan d).deg v ≤ (fan d).deg u)

include hdeg in
/-- A value of degree at most `2 d + 1` is taken no earlier than an alpha. -/
lemma early {s : ℕ} (hs : s < d) {y : Fin (hubM d)} (hy : (fan d).deg y ≤ 2 * d + 1) :
    pos (vtx d (6 * s)) ≤ pos y := by
  have hv : 2 * d + 2 ≤ (fan d).deg (vtx d (6 * s)) := by
    rw [fan_deg (alpha_lt hs)]
    exact deg_alpha hs
  by_contra h
  have := hdeg y (vtx d (6 * s)) (by omega)
  omega

include hdeg in
/-- Each alpha meets every shared middle value. -/
lemma middle_mem_dwMeet {s j u : ℕ} (hs : s < d) (hj : j < d) (hu : u < d) :
    vtx d (6 * (j * d + u) + 3) ∈ (fan d).dwMeet pos (vtx d (6 * s)) := by
  obtain ⟨h0, hj', hz, -, -, -, -, -⟩ := raw_bounds hs hu hj hu
  have cv : 6 * s < hubM d := alpha_lt hs
  have cX1 : 6 * 0 + 1 < hubM d := code_lt (by norm_num) h0
  have cx2 : 6 * j + 2 < hubM d := code_lt (by norm_num) hj'
  have cz : 6 * (j * d + u) + 3 < hubM d := code_lt (by norm_num) hz
  have cx4 : 6 * j + 4 < hubM d := code_lt (by norm_num) hj'
  have cX5 : 6 * 0 + 5 < hubM d := code_lt (by norm_num) h0
  have pX1 := early pos hdeg hs (y := vtx d (6 * 0 + 1))
    (by rw [fan_deg cX1]; have := deg_X1 (d := d); omega)
  have px2 := early pos hdeg hs (y := vtx d (6 * j + 2))
    (by rw [fan_deg cx2]; have := deg_x2 hj; omega)
  have pz := early pos hdeg hs (y := vtx d (6 * (j * d + u) + 3))
    (by rw [fan_deg cz]; have := deg_z hj hu; omega)
  have px4 := early pos hdeg hs (y := vtx d (6 * j + 4))
    (by rw [fan_deg cx4]; have := deg_x4 hj; omega)
  have pX5 := early pos hdeg hs (y := vtx d (6 * 0 + 5))
    (by rw [fan_deg cX5]; have := deg_X5 (d := d); omega)
  have l1 : (vtx d (6 * s), vtx d (6 * 0 + 1)) ∈ (fan d).elimLive pos (vtx d (6 * s)) :=
    (fan d).mem_elimLive.mpr ⟨(mem_fan_E cv cX1).mpr (e_alpha_X1 hs), le_refl _, pX1⟩
  have l2 : (vtx d (6 * 0 + 1), vtx d (6 * j + 2)) ∈ (fan d).elimLive pos (vtx d (6 * s)) :=
    (fan d).mem_elimLive.mpr ⟨(mem_fan_E cX1 cx2).mpr (e_X1_x2 hj), pX1, px2⟩
  have l3 : (vtx d (6 * j + 2), vtx d (6 * (j * d + u) + 3)) ∈
      (fan d).elimLive pos (vtx d (6 * s)) :=
    (fan d).mem_elimLive.mpr ⟨(mem_fan_E cx2 cz).mpr (e_x2_z hj hu), px2, pz⟩
  have l4 : (vtx d (6 * (j * d + u) + 3), vtx d (6 * j + 4)) ∈
      (fan d).elimLive pos (vtx d (6 * s)) :=
    (fan d).mem_elimLive.mpr ⟨(mem_fan_E cz cx4).mpr (e_z_x4 hj hu), pz, px4⟩
  have l5 : (vtx d (6 * j + 4), vtx d (6 * 0 + 5)) ∈ (fan d).elimLive pos (vtx d (6 * s)) :=
    (fan d).mem_elimLive.mpr ⟨(mem_fan_E cx4 cX5).mpr (e_x4_X5 hj), px4, pX5⟩
  have l6 : (vtx d (6 * 0 + 5), vtx d (6 * s)) ∈ (fan d).elimLive pos (vtx d (6 * s)) :=
    (fan d).mem_elimLive.mpr ⟨(mem_fan_E cX5 cv).mpr (e_X5_alpha hs), pX5, le_refl _⟩
  refine Finset.mem_inter.mpr ⟨?_, ?_⟩
  · refine ChainGraph.mem_dwF3.mpr ⟨vtx d (6 * j + 2), ?_, l3⟩
    exact ChainGraph.mem_dwF2.mpr ⟨vtx d (6 * 0 + 1), ChainGraph.mem_dwF1.mpr l1, l2⟩
  · refine ChainGraph.mem_dwB3.mpr ⟨vtx d (6 * j + 4), ?_, l4⟩
    exact ChainGraph.mem_dwB2.mpr ⟨vtx d (6 * 0 + 5), ChainGraph.mem_dwB1.mpr l6, l5⟩

include hdeg in
/-- The opposite-value keying pays at least `d^2` at each alpha: one per shared middle value. -/
theorem costOpp_alpha {s : ℕ} (hs : s < d) :
    d * d ≤ (fan d).costOpp pos (vtx d (6 * s)) := by
  refine le_trans ?_ ((fan d).card_dwMeet_le_costOpp pos _)
  have hsub : (range d ×ˢ range d).image (fun p => vtx d (6 * (p.1 * d + p.2) + 3)) ⊆
      (fan d).dwMeet pos (vtx d (6 * s)) := by
    intro z hz
    obtain ⟨⟨j, u⟩, hp, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hj, hu⟩ := Finset.mem_product.mp hp
    exact middle_mem_dwMeet pos hdeg hs (Finset.mem_range.mp hj) (Finset.mem_range.mp hu)
  have hinj : Set.InjOn (fun p : ℕ × ℕ => vtx d (6 * (p.1 * d + p.2) + 3))
      ((range d ×ˢ range d : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    rintro ⟨j, u⟩ hp ⟨j', u'⟩ hp' h
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hp hp'
    have h1 := congrArg Fin.val h
    dsimp only at h1
    rw [vtx_val (code_lt (by norm_num) (raw_bounds hp.1 hp.2 hp.1 hp.2).2.2.1),
      vtx_val (code_lt (by norm_num) (raw_bounds hp'.1 hp'.2 hp'.1 hp'.2).2.2.1)] at h1
    obtain ⟨e1, e2⟩ := radix_inj (B := d) hp.2 hp'.2 (by omega : j * d + u = j' * d + u')
    exact Prod.ext e1 e2
  calc d * d = ((range d ×ˢ range d).image (fun p => vtx d (6 * (p.1 * d + p.2) + 3))).card := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range]
    _ ≤ _ := Finset.card_le_card hsub

/-- The content of the fan pair `(x1_{s,a}, x5_{s,b})`: `z_s` with `x2_{s,a}` and `hub4_s`, for
every `b`. -/
def fanContent (d s a : ℕ) :
    Finset (Fin (hubM d) × Finset (Fin (hubM d)) × Finset (Fin (hubM d))) :=
  {(vtx d (6 * (d * d + s) + 3), {vtx d (6 * (d + (s * d + a)) + 2)},
    {vtx d (6 * (d + s) + 4)})}

include hdeg in
/-- At alpha `s`'s turn, the pair `(x1_{s,a}, x5_{s,b})` has content `fanContent d s a`. -/
lemma fan_midContent {s a b : ℕ} (hs : s < d) (ha : a < d) (hb : b < d) :
    (fan d).midContent pos (vtx d (6 * s)) (vtx d (6 * (1 + (s * d + a)) + 1))
      (vtx d (6 * (1 + (s * d + b)) + 5)) = fanContent d s a := by
  obtain ⟨-, -, -, hx1, hx2, hzs, hh4, -⟩ := raw_bounds hs ha hs ha
  obtain ⟨-, -, -, hx5, -, -, -, -⟩ := raw_bounds hs hb hs hb
  have c1 : 6 * (1 + (s * d + a)) + 1 < hubM d := code_lt (by norm_num) hx1
  have c2 : 6 * (d + (s * d + a)) + 2 < hubM d := code_lt (by norm_num) hx2
  have c3 : 6 * (d * d + s) + 3 < hubM d := code_lt (by norm_num) hzs
  have c4 : 6 * (d + s) + 4 < hubM d := code_lt (by norm_num) hh4
  have c5 : 6 * (1 + (s * d + b)) + 5 < hubM d := code_lt (by norm_num) hx5
  have p1 := early pos hdeg hs (y := vtx d (6 * (1 + (s * d + a)) + 1))
    (by rw [fan_deg c1]; have := deg_x1 hs ha; omega)
  have p2 := early pos hdeg hs (y := vtx d (6 * (d + (s * d + a)) + 2))
    (by rw [fan_deg c2]; have := deg_x2p hs ha; omega)
  have p3 := early pos hdeg hs (y := vtx d (6 * (d * d + s) + 3))
    (by rw [fan_deg c3]; have := deg_zs hs; omega)
  have p4 := early pos hdeg hs (y := vtx d (6 * (d + s) + 4))
    (by rw [fan_deg c4]; have := deg_hub4 hs; omega)
  have p5 := early pos hdeg hs (y := vtx d (6 * (1 + (s * d + b)) + 5))
    (by rw [fan_deg c5]; have := deg_x5 hs hb; omega)
  have l12 : (vtx d (6 * (1 + (s * d + a)) + 1), vtx d (6 * (d + (s * d + a)) + 2)) ∈
      (fan d).elimLive pos (vtx d (6 * s)) :=
    (fan d).mem_elimLive.mpr ⟨(mem_fan_E c1 c2).mpr (e_x1_x2 hs ha), p1, p2⟩
  have l23 : (vtx d (6 * (d + (s * d + a)) + 2), vtx d (6 * (d * d + s) + 3)) ∈
      (fan d).elimLive pos (vtx d (6 * s)) :=
    (fan d).mem_elimLive.mpr ⟨(mem_fan_E c2 c3).mpr (e_x2_zs hs ha), p2, p3⟩
  have l34 : (vtx d (6 * (d * d + s) + 3), vtx d (6 * (d + s) + 4)) ∈
      (fan d).elimLive pos (vtx d (6 * s)) :=
    (fan d).mem_elimLive.mpr ⟨(mem_fan_E c3 c4).mpr (e_zs_hub4 hs), p3, p4⟩
  have l45 : (vtx d (6 * (d + s) + 4), vtx d (6 * (1 + (s * d + b)) + 5)) ∈
      (fan d).elimLive pos (vtx d (6 * s)) :=
    (fan d).mem_elimLive.mpr ⟨(mem_fan_E c4 c5).mpr (e_hub4_x5 hs hb), p4, p5⟩
  have o1 : ∀ y, (vtx d (6 * (1 + (s * d + a)) + 1), y) ∈ (fan d).E →
      y = vtx d (6 * (d + (s * d + a)) + 2) := fun y hy =>
    out_vtx (by norm_num) c1 hy (fun b' hb' => out_x1 hb') c2
  have o2 : ∀ y, (vtx d (6 * (d + (s * d + a)) + 2), y) ∈ (fan d).E →
      y = vtx d (6 * (d * d + s) + 3) := fun y hy =>
    out_vtx (by norm_num) c2 hy (fun b' hb' => out_x2p hs ha hb') c3
  have o3 : ∀ y, (vtx d (6 * (d * d + s) + 3), y) ∈ (fan d).E →
      y = vtx d (6 * (d + s) + 4) := fun y hy =>
    out_vtx (by norm_num) c3 hy (fun b' hb' => out_zs hb') c4
  have hL : (fan d).midL pos (vtx d (6 * s)) (vtx d (6 * (1 + (s * d + a)) + 1))
      (vtx d (6 * (d * d + s) + 3)) = {vtx d (6 * (d + (s * d + a)) + 2)} := by
    ext y
    rw [ChainGraph.mem_midL, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, -⟩
      exact o1 y ((fan d).mem_elimLive.mp h1).1
    · rintro rfl
      exact ⟨l12, l23⟩
  have hR : (fan d).midR pos (vtx d (6 * s)) (vtx d (6 * (d * d + s) + 3))
      (vtx d (6 * (1 + (s * d + b)) + 5)) = {vtx d (6 * (d + s) + 4)} := by
    ext y
    rw [ChainGraph.mem_midR, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, -⟩
      exact o3 y ((fan d).mem_elimLive.mp h1).1
    · rintro rfl
      exact ⟨l34, l45⟩
  unfold fanContent
  rw [← hL, ← hR]
  refine ChainGraph.midContent_eq (fun y => ⟨?_, ?_⟩)
  · rintro ⟨⟨x2, hx2⟩, -⟩
    obtain ⟨h1, h2⟩ := ChainGraph.mem_midL.mp hx2
    have e1 := o1 x2 ((fan d).mem_elimLive.mp h1).1
    rw [e1] at h2
    exact o2 y ((fan d).mem_elimLive.mp h2).1
  · rintro rfl
    rw [hL, hR]
    exact ⟨⟨_, Finset.mem_singleton_self _⟩, ⟨_, Finset.mem_singleton_self _⟩⟩

include hdeg in
/-- The middle-content keying pays at least `d^2` at each alpha: each of its `d` rows is its own
group, with all `d` partners. -/
theorem pairsCost_alpha {s : ℕ} (hs : s < d) :
    d * d ≤ (fan d).pairsCost pos (vtx d (6 * s)) := by
  have hrows : ∀ a < d, d ≤ (fan d).rect pos (vtx d (6 * s)) (fanContent d s a) := by
    intro a ha
    obtain ⟨-, -, -, hx1, -, -, -, -⟩ := raw_bounds hs ha hs ha
    have cv : 6 * s < hubM d := alpha_lt hs
    have c1 : 6 * (1 + (s * d + a)) + 1 < hubM d := code_lt (by norm_num) hx1
    have hF1 : vtx d (6 * (1 + (s * d + a)) + 1) ∈ (fan d).dwF1 pos (vtx d (6 * s)) := by
      refine ChainGraph.mem_dwF1.mpr ((fan d).mem_elimLive.mpr
        ⟨(mem_fan_E cv c1).mpr (e_alpha_x1 hs ha), le_refl _, ?_⟩)
      exact early pos hdeg hs (by rw [fan_deg c1]; have := deg_x1 hs ha; omega)
    have hB1 : ∀ b < d, vtx d (6 * (1 + (s * d + b)) + 5) ∈ (fan d).dwB1 pos (vtx d (6 * s)) := by
      intro b hb
      obtain ⟨-, -, -, hx5, -, -, -, -⟩ := raw_bounds hs hb hs hb
      have c5 : 6 * (1 + (s * d + b)) + 5 < hubM d := code_lt (by norm_num) hx5
      refine ChainGraph.mem_dwB1.mpr ((fan d).mem_elimLive.mpr
        ⟨(mem_fan_E c5 cv).mpr (e_x5_alpha hs hb), ?_, le_refl _⟩)
      exact early pos hdeg hs (by rw [fan_deg c5]; have := deg_x5 hs hb; omega)
    have hrow : vtx d (6 * (1 + (s * d + a)) + 1) ∈
        (fan d).rows pos (vtx d (6 * s)) (fanContent d s a) :=
      ChainGraph.mem_rows hF1 (hB1 0 (by omega)) (fan_midContent pos hdeg hs ha (by omega))
    have hsub : (range d).image (fun b => vtx d (6 * (1 + (s * d + b)) + 5)) ⊆
        (fan d).partners pos (vtx d (6 * s)) (fanContent d s a)
          (vtx d (6 * (1 + (s * d + a)) + 1)) := by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
      exact ChainGraph.mem_partners (hB1 b (Finset.mem_range.mp hb))
        (fan_midContent pos hdeg hs ha (Finset.mem_range.mp hb))
    have hinj : Set.InjOn (fun b => vtx d (6 * (1 + (s * d + b)) + 5))
        ((range d : Finset ℕ) : Set ℕ) := by
      intro b hb b' hb' h
      have hb1 := Finset.mem_range.mp hb
      have hb1' := Finset.mem_range.mp hb'
      have h1 := congrArg Fin.val h
      dsimp only at h1
      rw [vtx_val (code_lt (by norm_num) (raw_bounds hs hb1 hs hb1).2.2.2.1),
        vtx_val (code_lt (by norm_num) (raw_bounds hs hb1' hs hb1').2.2.2.1)] at h1
      omega
    calc d = ((range d).image (fun b => vtx d (6 * (1 + (s * d + b)) + 5))).card := by
          rw [Finset.card_image_of_injOn hinj, Finset.card_range]
      _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := (fan d).partners_le_rect pos _ hrow
  have hmem : ∀ a < d, fanContent d s a ∈ (fan d).midContents pos (vtx d (6 * s)) := by
    intro a ha
    obtain ⟨-, -, -, hx1, -, -, -, -⟩ := raw_bounds hs ha hs ha
    obtain ⟨-, -, -, hx5, -, -, -, -⟩ := raw_bounds hs (by omega : 0 < d) hs (by omega : 0 < d)
    have cv : 6 * s < hubM d := alpha_lt hs
    have c1 : 6 * (1 + (s * d + a)) + 1 < hubM d := code_lt (by norm_num) hx1
    have c5 : 6 * (1 + (s * d + 0)) + 5 < hubM d := code_lt (by norm_num) hx5
    have hF1 : vtx d (6 * (1 + (s * d + a)) + 1) ∈ (fan d).dwF1 pos (vtx d (6 * s)) := by
      refine ChainGraph.mem_dwF1.mpr ((fan d).mem_elimLive.mpr
        ⟨(mem_fan_E cv c1).mpr (e_alpha_x1 hs ha), le_refl _, ?_⟩)
      exact early pos hdeg hs (by rw [fan_deg c1]; have := deg_x1 hs ha; omega)
    have hB1 : vtx d (6 * (1 + (s * d + 0)) + 5) ∈ (fan d).dwB1 pos (vtx d (6 * s)) := by
      refine ChainGraph.mem_dwB1.mpr ((fan d).mem_elimLive.mpr
        ⟨(mem_fan_E c5 cv).mpr (e_x5_alpha hs (by omega)), ?_, le_refl _⟩)
      exact early pos hdeg hs (by rw [fan_deg c5]; have := deg_x5 hs (by omega : 0 < d); omega)
    have he := fan_midContent pos hdeg hs ha (by omega : 0 < d)
    rw [← he]
    exact ChainGraph.mem_midContents hF1 hB1 (by rw [he]; exact Finset.singleton_nonempty _)
  have hinjC : Set.InjOn (fanContent d s) ((range d : Finset ℕ) : Set ℕ) := by
    intro a ha a' ha' h
    have ha1 := Finset.mem_range.mp ha
    have ha1' := Finset.mem_range.mp ha'
    unfold fanContent at h
    rw [Finset.singleton_inj] at h
    have h2 := congrArg (fun q => q.2.1) h
    dsimp only at h2
    rw [Finset.singleton_inj] at h2
    have h3 := congrArg Fin.val h2
    rw [vtx_val (code_lt (by norm_num) (raw_bounds hs ha1 hs ha1).2.2.2.2.1),
      vtx_val (code_lt (by norm_num) (raw_bounds hs ha1' hs ha1').2.2.2.2.1)] at h3
    omega
  calc d * d = ∑ _a ∈ range d, d := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ ∑ a ∈ range d, (fan d).rect pos (vtx d (6 * s)) (fanContent d s a) :=
        Finset.sum_le_sum (fun a ha => hrows a (Finset.mem_range.mp ha))
    _ = ∑ g ∈ (range d).image (fanContent d s), (fan d).rect pos (vtx d (6 * s)) g :=
        (Finset.sum_image (f := fun g => (fan d).rect pos (vtx d (6 * s)) g) hinjC).symm
    _ ≤ _ := (fan d).rect_sum_le_pairsCost pos _ (fun g hg => by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hg
        exact hmem a (Finset.mem_range.mp ha))

include hdeg in
/-- The floor under the three keyings is at least `d^3`. -/
theorem keyFloor_ge : d * (d * d) ≤ (fan d).keyFloor pos := by
  have hA : Set.InjOn (fun s => vtx d (6 * s)) ((range d : Finset ℕ) : Set ℕ) := by
    intro s hs s' hs' h
    have hs1 := Finset.mem_range.mp hs
    have hs1' := Finset.mem_range.mp hs'
    have h1 := congrArg Fin.val h
    dsimp only at h1
    rw [vtx_val (alpha_lt hs1), vtx_val (alpha_lt hs1')] at h1
    omega
  have hterm : ∀ s < d, d * d ≤ (if ((fan d).dwMeet pos (vtx d (6 * s))).Nonempty then
      min ((fan d).costOpp pos (vtx d (6 * s))) ((fan d).pairsCost pos (vtx d (6 * s)))
      else 0) := by
    intro s hs
    split_ifs with hne
    · exact le_min (costOpp_alpha pos hdeg hs) (pairsCost_alpha pos hdeg hs)
    · exact absurd ⟨_, middle_mem_dwMeet pos hdeg hs hs hs⟩ hne
  unfold ChainGraph.keyFloor
  calc d * (d * d) = ∑ _s ∈ range d, d * d := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ ∑ s ∈ range d, (if ((fan d).dwMeet pos (vtx d (6 * s))).Nonempty then
          min ((fan d).costOpp pos (vtx d (6 * s))) ((fan d).pairsCost pos (vtx d (6 * s)))
          else 0) := Finset.sum_le_sum (fun s hs => hterm s (Finset.mem_range.mp hs))
    _ = ∑ v ∈ (range d).image (fun s => vtx d (6 * s)),
          (if ((fan d).dwMeet pos v).Nonempty then
            min ((fan d).costOpp pos v) ((fan d).pairsCost pos v) else 0) :=
        (Finset.sum_image (f := fun v => if ((fan d).dwMeet pos v).Nonempty then
          min ((fan d).costOpp pos v) ((fan d).pairsCost pos v) else 0) hA).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

end Alpha

/-- The hub fan's size: `N = 7 d^2 + 5 d`. -/
theorem card_fan_E : (fan d).E.card = 7 * (d * d) + 5 * d := by
  unfold fan
  rw [ChainGraph.restrict_card fan_lt]
  change (SixDomains.E (rel d)).card = _
  rw [SixDomains.card_E]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  have c0 : (rel d 0).card = d + d * d := by
    refine (HubWedge.card_union_inj (range d) (range d ×ˢ range d) (fun s => (s, 0))
      (fun x => (x.1, 1 + (x.1 * d + x.2))) ?_ ?_ ?_).trans ?_
    · intro s _ s' _ h
      exact congrArg Prod.fst h
    · rintro ⟨s, u⟩ hp ⟨s', u'⟩ hp' h
      have h1 : s = s' := congrArg Prod.fst h
      have h2 : 1 + (s * d + u) = 1 + (s' * d + u') := congrArg Prod.snd h
      exact HubWedge.priv_inj hp hp' (by omega)
    · intro s _ x _ h
      have : 0 = 1 + (x.1 * d + x.2) := congrArg Prod.snd h
      omega
    · rw [Finset.card_range, Finset.card_product, Finset.card_range]
  have c1 : (rel d 1).card = d + d * d := by
    refine (HubWedge.card_union_inj (range d) (range d ×ˢ range d) (fun j => (0, j))
      (fun x => (1 + (x.1 * d + x.2), d + (x.1 * d + x.2))) ?_ ?_ ?_).trans ?_
    · intro j _ j' _ h
      exact congrArg Prod.snd h
    · rintro ⟨s, u⟩ hp ⟨s', u'⟩ hp' h
      have h1 : 1 + (s * d + u) = 1 + (s' * d + u') := congrArg Prod.fst h
      exact HubWedge.priv_inj hp hp' (by omega)
    · intro j _ x _ h
      have : 0 = 1 + (x.1 * d + x.2) := congrArg Prod.fst h
      omega
    · rw [Finset.card_range, Finset.card_product, Finset.card_range]
  have c2 : (rel d 2).card = d * d + d * d := by
    refine (HubWedge.card_union_inj (range d ×ˢ range d) (range d ×ˢ range d)
      (fun x => (x.1, x.1 * d + x.2)) (fun x => (d + (x.1 * d + x.2), d * d + x.1))
      ?_ ?_ ?_).trans ?_
    · rintro ⟨j, u⟩ hp ⟨j', u'⟩ hp' h
      have h2 : j * d + u = j' * d + u' := congrArg Prod.snd h
      exact HubWedge.priv_inj hp hp' h2
    · rintro ⟨s, u⟩ hp ⟨s', u'⟩ hp' h
      have h1 : d + (s * d + u) = d + (s' * d + u') := congrArg Prod.fst h
      exact HubWedge.priv_inj hp hp' (by omega)
    · rintro ⟨j, u⟩ hp x _ h
      have : j = d + (x.1 * d + x.2) := congrArg Prod.fst h
      simp only [Finset.mem_product, Finset.mem_range] at hp
      omega
    · rw [Finset.card_product, Finset.card_range]
  have c3 : (rel d 3).card = d * d + d := by
    refine (HubWedge.card_union_inj (range d ×ˢ range d) (range d)
      (fun x => (x.1 * d + x.2, x.1)) (fun s => (d * d + s, d + s)) ?_ ?_ ?_).trans ?_
    · rintro ⟨j, u⟩ hp ⟨j', u'⟩ hp' h
      have h1 : j * d + u = j' * d + u' := congrArg Prod.fst h
      exact HubWedge.priv_inj hp hp' h1
    · intro s _ s' _ h
      have : d + s = d + s' := congrArg Prod.snd h
      omega
    · rintro ⟨j, u⟩ hp s _ h
      have : j * d + u = d * d + s := congrArg Prod.fst h
      simp only [Finset.mem_product, Finset.mem_range] at hp
      have := radix_lt_sq hp.1 hp.2
      omega
    · rw [Finset.card_product, Finset.card_range]
  have c4 : (rel d 4).card = d + d * d := by
    refine (HubWedge.card_union_inj (range d) (range d ×ˢ range d) (fun j => (j, 0))
      (fun x => (d + x.1, 1 + (x.1 * d + x.2))) ?_ ?_ ?_).trans ?_
    · intro j _ j' _ h
      exact congrArg Prod.fst h
    · rintro ⟨s, u⟩ hp ⟨s', u'⟩ hp' h
      have h2 : 1 + (s * d + u) = 1 + (s' * d + u') := congrArg Prod.snd h
      exact HubWedge.priv_inj hp hp' (by omega)
    · intro j hj x _ h
      have : j = d + x.1 := congrArg Prod.fst h
      have hj' := Finset.mem_range.mp hj
      omega
    · rw [Finset.card_range, Finset.card_product, Finset.card_range]
  have c5 : (rel d 5).card = d + d * d := by
    refine (HubWedge.card_union_inj (range d) (range d ×ˢ range d) (fun s => (0, s))
      (fun x => (1 + (x.1 * d + x.2), x.1)) ?_ ?_ ?_).trans ?_
    · intro s _ s' _ h
      exact congrArg Prod.snd h
    · rintro ⟨s, u⟩ hp ⟨s', u'⟩ hp' h
      have h1 : 1 + (s * d + u) = 1 + (s' * d + u') := congrArg Prod.fst h
      exact HubWedge.priv_inj hp hp' (by omega)
    · intro s _ x _ h
      have : 0 = 1 + (x.1 * d + x.2) := congrArg Prod.fst h
      omega
    · rw [Finset.card_range, Finset.card_product, Finset.card_range]
  rw [c0, c1, c2, c3, c4, c5]
  ring

/-- Every fixed keying is superlinear on the hub fan: in every order non-increasing in degree the
opposite-value, middle-content and cheaper keyings each cost at least `d^3` against
`N = 7 d^2 + 5 d`, so `N^3 ≤ 1728 size^2`, whatever the middle-content side stores for its new
middles. -/
theorem fan_keyings (pos : Fin (hubM d) → ℕ)
    (hdeg : ∀ u v, pos u < pos v → (fan d).deg v ≤ (fan d).deg u) (mid : Fin (hubM d) → ℕ) :
    (fan d).E.card ^ 3 ≤ 1728 * (fan d).oppSize pos ^ 2 ∧
      (fan d).E.card ^ 3 ≤ 1728 * (fan d).nestedSize pos mid ^ 2 ∧
      (fan d).E.card ^ 3 ≤ 1728 * (fan d).cheaperSize pos mid ^ 2 := by
  have hk := keyFloor_ge pos hdeg
  have h1 := (fan d).keyFloor_le_opp pos
  have h2 := (fan d).keyFloor_le_nested pos mid
  have h3 := (fan d).keyFloor_le_cheaper pos mid
  have hN : (fan d).E.card ≤ 12 * (d * d) := by
    rw [card_fan_E]
    have := Nat.le_mul_self d
    omega
  have key : ∀ S : ℕ, d * (d * d) ≤ S → (fan d).E.card ^ 3 ≤ 1728 * S ^ 2 := by
    intro S hS
    calc (fan d).E.card ^ 3 ≤ (12 * (d * d)) ^ 3 := Nat.pow_le_pow_left hN 3
      _ = 1728 * (d * (d * d)) ^ 2 := by ring
      _ ≤ 1728 * S ^ 2 := by gcongr
  exact ⟨key _ (le_trans hk h1), key _ (le_trans hk h2), key _ (le_trans hk h3)⟩

lemma fan_hdom : ∀ e ∈ (fan d).E, ((e.2 : ℕ) : ZMod 6) = ((e.1 : ℕ) : ZMod 6) + 1 := by
  intro e he
  unfold fan at he
  have h := dom_step (R := rel d) (ChainGraph.mem_restrict.mp he)
  have e1 : ((e.2 : ℕ) : ZMod 6) = (((e.1 : ℕ) + 1 : ℕ) : ZMod 6) := by
    rw [ZMod.natCast_eq_natCast_iff']
    omega
  rw [e1, Nat.cast_add, Nat.cast_one]

lemma fan_hrel : ∀ e ∈ (fan d).E, ∀ e' ∈ (fan d).E,
    ((e.1 : ℕ) : ZMod 6) = ((e'.1 : ℕ) : ZMod 6) → (fan d).rel e = (fan d).rel e' := by
  intro e _ e' _ h
  change (((e.1 : ℕ) % 6 : ℕ) : ZMod 6) = (((e'.1 : ℕ) % 6 : ℕ) : ZMod 6)
  rw [ZMod.natCast_mod, ZMod.natCast_mod]
  exact h

/-- The hub fan's best value is linear: Theorem V's per-pair keyed value of the same graph is at
most `272 N`. -/
theorem fan_best_linear (pos : Fin (hubM d) → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → (fan d).deg v ≤ (fan d).deg u)
    (T : Fin (hubM d) → Fin (hubM d) → Finset ℕ) (hT : ∀ z x5, ∀ t ∈ T z x5, t ≤ pos x5) :
    (∑ v, ∑ y2 ∈ (fan d).FF2 pos v, (((fan d).live pos v).filter (fun e => e.1 = y2)).card)
    + (∑ v, ∑ x4 ∈ (fan d).BF2 pos v, (((fan d).live pos v).filter (fun e => e.2 = x4)).card)
    + (∑ v, ((fan d).F2 pos v).card)
    + (∑ v, ∑ e ∈ ((fan d).live pos v).filter (fun e => e.2 = v),
        (((fan d).live pos v).filter (fun e' => e'.2 = e.1)).card)
    + (∑ v, ∑ x4 ∈ (fan d).BF2 pos v, (fan d).rcount pos v ((fan d).meet pos v) x4)
    + (∑ v, ∑ x4 ∈ (fan d).nonRest pos v ((fan d).meet pos v),
        (fan d).rcount pos v ((fan d).meet pos v) x4)
    + (∑ v, ((fan d).meet pos v).card)
    + (∑ z, ∑ x5, (if ((fan d).Rbase z x5).Nonempty then
        2 * ((fan d).Rbase z x5).card +
          ((T z x5).image (fun t => (fan d).Rnode pos t z x5)).card else 0))
    + (∑ v, ∑ z ∈ (fan d).fwdMeet ((fan d).liveAt pos (pos v)) v,
        (((fan d).rset ((fan d).liveAt pos (pos v)) v z).filter
          (fun x5 => ¬ (fan d).Opp z x5)).card)
    + (∑ y2, ∑ x5, (fan d).fCells pos y2 x5) + (∑ y2, ∑ x5, (fan d).sCellCount pos y2 x5)
    + 5 * (∑ y2, ∑ x5, ((fan d).uses pos y2 x5).card)
    + 2 * (∑ z, ∑ x5, ((fan d).Rbase z x5).card)
    ≤ 272 * (fan d).E.card := by
  have h := (fan d).theoremV pos hpos hdeg fan_loopless (fun v => ((v : ℕ) : ZMod 6)) fan_hdom
    fan_hrel T hT
  calc _ ≤ 59 * 2 ^ 2 * (fan d).E.card + 18 * 2 * (fan d).E.card := h
    _ = 272 * (fan d).E.card := by ring

end HubFan

end BaseMonoidLattice
