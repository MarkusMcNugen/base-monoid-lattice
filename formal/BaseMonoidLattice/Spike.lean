/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.FatThin

/-!
# R2's spike

`docs/MULTI_BASE_LATTICE.md`, R2: heavy predecessors weighted by their
value's degree are not `O(w^2 N)`: the spike at width 1 has weighted sum
`d (2 d^2 + 3)` against `N = 8 d^2 + 2 d + 3`, which grows as `N^1.5`.
The instance is `spike_instance(d, private)` of
`tools/multi_base/multi_base_hexagon_tight.py`, with `private = d^2`: alpha
`0` has the fat run `{0, 1}`; value `0` feeds the forward hubs `j < d`;
hub `j` feeds the run `j d .. j d + d - 1`, which closes at backward hub
`j`; every backward hub feeds value `0`, which feeds alpha `0`; each
private hexagon adds one tuple to every relation.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

variable {V : Type*} [LinearOrder V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

/-- `v`'s meeting values when it is processed: the ends of live forward
three-step paths from `v` whose first tuple is fat at `v` that also start
live backward three-step paths to `v`. -/
noncomputable def meeting (pos : V → ℕ) (v : V) : Finset V := by
  classical
  exact ((G.live pos v).filter (fun e =>
    (∃ y1, (v, y1) ∈ G.live pos v ∧ G.FatOut (v, y1) ∧ (y1, e.1) ∈ G.live pos v) ∧
    ∃ x4 x5, (e.2, x4) ∈ G.live pos v ∧ (x4, x5) ∈ G.live pos v ∧
      (x5, v) ∈ G.live pos v)).image Prod.snd

lemma mem_meeting {pos : V → ℕ} {v z : V} :
    z ∈ G.meeting pos v ↔ ∃ y2, (y2, z) ∈ G.live pos v ∧
      (∃ y1, (v, y1) ∈ G.live pos v ∧ G.FatOut (v, y1) ∧ (y1, y2) ∈ G.live pos v) ∧
      ∃ x4 x5, (z, x4) ∈ G.live pos v ∧ (x4, x5) ∈ G.live pos v ∧
        (x5, v) ∈ G.live pos v := by
  classical
  unfold meeting
  rw [Finset.mem_image]
  constructor
  · rintro ⟨e, he, rfl⟩
    rw [Finset.mem_filter] at he
    exact ⟨e.1, he.1, he.2⟩
  · rintro ⟨y2, h, h'⟩
    exact ⟨(y2, z), Finset.mem_filter.mpr ⟨h, h'⟩, rfl⟩

/-- `v`'s backward two-step values when it is processed. -/
noncomputable def back2 (pos : V → ℕ) (v : V) : Finset V := by
  classical
  exact ((G.live pos v).filter (fun e => (e.2, v) ∈ G.live pos v)).image Prod.fst

lemma mem_back2 {pos : V → ℕ} {v x4 : V} :
    x4 ∈ G.back2 pos v ↔ ∃ x5, (x4, x5) ∈ G.live pos v ∧ (x5, v) ∈ G.live pos v := by
  classical
  unfold back2
  rw [Finset.mem_image]
  constructor
  · rintro ⟨e, he, rfl⟩
    rw [Finset.mem_filter] at he
    exact ⟨e.2, he.1, he.2⟩
  · rintro ⟨x5, h, h'⟩
    exact ⟨(x4, x5), Finset.mem_filter.mpr ⟨h, h'⟩, rfl⟩

/-- The meeting values of `v` that `x4` receives: those with a live tuple
to `x4`. -/
noncomputable def received (pos : V → ℕ) (v x4 : V) : ℕ := by
  classical
  exact ((G.meeting pos v).filter (fun z => (z, x4) ∈ G.live pos v)).card

/-- `v`'s heavy predecessors: the values of its backward two-step frontier
that receive more than `w` of its meeting values. -/
noncomputable def heavy (pos : V → ℕ) (v : V) : Finset V := by
  classical
  exact (G.back2 pos v).filter (fun x4 => w < G.received pos v x4)

lemma mem_heavy {pos : V → ℕ} {v x4 : V} :
    x4 ∈ G.heavy pos v ↔ x4 ∈ G.back2 pos v ∧ w < G.received pos v x4 := by
  classical
  unfold heavy
  rw [Finset.mem_filter]

/-- The values with a tuple. -/
def support : Finset V := G.E.image Prod.fst ∪ G.E.image Prod.snd

/-- Heavy predecessors weighted by their value's degree, over every value:
the statistic `weighted` of `multi_base_hexagon_tight.py`. -/
noncomputable def weightedHeavy (pos : V → ℕ) : ℕ :=
  ∑ v ∈ G.support, G.deg v * (G.heavy pos v).card

end ChainGraph

/-- Over the naturals every chain graph has an order non-increasing in
degree. -/
theorem exists_degree_order {ι : Type*} [DecidableEq ι] {w : ℕ} (G : ChainGraph ℕ ι w) :
    ∃ pos : ℕ → ℕ, Function.Injective pos ∧ ∀ u v, pos u < pos v → G.deg v ≤ G.deg u := by
  set B := G.support.sup id + 1 with hB
  set M := 2 * G.E.card with hM
  have hsupp : ∀ v, 0 < G.deg v → v < B := by
    intro v hv
    have hmem : v ∈ G.support := by
      unfold ChainGraph.deg ChainGraph.outdeg ChainGraph.indeg at hv
      rcases Nat.eq_zero_or_pos (G.E.filter (fun e => e.1 = v)).card with h0 | h0
      · rw [h0, zero_add] at hv
        obtain ⟨e, he⟩ := Finset.card_pos.mp hv
        rw [Finset.mem_filter] at he
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, he.1, he.2⟩)
      · obtain ⟨e, he⟩ := Finset.card_pos.mp h0
        rw [Finset.mem_filter] at he
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, he.1, he.2⟩)
    have : v ≤ G.support.sup id := Finset.le_sup (f := id) hmem
    omega
  have hdegM : ∀ v, G.deg v ≤ M := by
    intro v
    unfold ChainGraph.deg ChainGraph.outdeg ChainGraph.indeg
    have h1 := Finset.card_filter_le G.E (fun e => e.1 = v)
    have h2 := Finset.card_filter_le G.E (fun e => e.2 = v)
    omega
  have hzero : ∀ v, ¬ v < B → G.deg v = 0 := by
    intro v hv
    by_contra h
    exact hv (hsupp v (Nat.pos_of_ne_zero h))
  refine ⟨fun v => v + (M - G.deg v) * B, ?_, ?_⟩
  · intro u v huv
    simp only at huv
    by_cases hu : u < B <;> by_cases hv : v < B
    · have h := congrArg (· % B) huv
      simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at h
      exact h
    · rw [hzero v hv, Nat.sub_zero] at huv
      have : (M - G.deg u) * B ≤ M * B := Nat.mul_le_mul_right B (Nat.sub_le M _)
      omega
    · rw [hzero u hu, Nat.sub_zero] at huv
      have : (M - G.deg v) * B ≤ M * B := Nat.mul_le_mul_right B (Nat.sub_le M _)
      omega
    · rw [hzero u hu, hzero v hv] at huv
      omega
  · intro u v huv
    simp only at huv
    by_contra hlt0
    have hlt := not_le.mp hlt0
    have hvB := hsupp v (by omega)
    have h1 : (M - G.deg v + 1) * B ≤ (M - G.deg u) * B :=
      Nat.mul_le_mul_right B (by have := hdegM v; omega)
    rw [Nat.add_mul, one_mul] at h1
    omega

namespace Spike

/-- The offset of the private values, above every value of the spike. -/
def off (d : ℕ) : ℕ := d * d + 2

/-- Relation `i` of the spike with `p` private hexagons: the spike's own
tuples, then one tuple per private hexagon. -/
def rel (d p : ℕ) : ℕ → Finset (ℕ × ℕ)
  | 0 => {(0, 0), (0, 1)} ∪ (range p).image (fun t => (0, 2 + t))
  | 1 => (range d).image (fun j => (0, j)) ∪ (range p).image (fun t => (2 + t, off d + t))
  | 2 => (range d ×ˢ range d).image (fun js => (js.1, js.1 * d + js.2)) ∪
      (range p).image (fun t => (off d + t, off d + t))
  | 3 => (range d ×ˢ range d).image (fun js => (js.1 * d + js.2, js.1)) ∪
      (range p).image (fun t => (off d + t, off d + t))
  | 4 => (range d).image (fun j => (j, 0)) ∪ (range p).image (fun t => (off d + t, off d + t))
  | _ => {(0, 0)} ∪ (range p).image (fun t => (off d + t, 0))

lemma mem_rel0 {d p : ℕ} {t : ℕ × ℕ} :
    t ∈ rel d p 0 ↔ t = (0, 0) ∨ t = (0, 1) ∨ ∃ s < p, (0, 2 + s) = t := by
  simp only [rel, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_range, or_assoc]

lemma mem_rel1 {d p : ℕ} {t : ℕ × ℕ} :
    t ∈ rel d p 1 ↔ (∃ j < d, (0, j) = t) ∨ ∃ s < p, (2 + s, off d + s) = t := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_range]

lemma mem_rel2 {d p : ℕ} {t : ℕ × ℕ} :
    t ∈ rel d p 2 ↔
      (∃ j s, (j < d ∧ s < d) ∧ (j, j * d + s) = t) ∨ ∃ s < p, (off d + s, off d + s) = t := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_product,
    Prod.exists]

lemma mem_rel3 {d p : ℕ} {t : ℕ × ℕ} :
    t ∈ rel d p 3 ↔
      (∃ j s, (j < d ∧ s < d) ∧ (j * d + s, j) = t) ∨ ∃ s < p, (off d + s, off d + s) = t := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_product,
    Prod.exists]

lemma mem_rel4 {d p : ℕ} {t : ℕ × ℕ} :
    t ∈ rel d p 4 ↔ (∃ j < d, (j, 0) = t) ∨ ∃ s < p, (off d + s, off d + s) = t := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_range]

lemma mem_rel5 {d p : ℕ} {t : ℕ × ℕ} :
    t ∈ rel d p 5 ↔ t = (0, 0) ∨ ∃ s < p, (off d + s, 0) = t := by
  simp only [rel, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_range]

lemma blk_le {d j j' s s' : ℕ} (hs : s < d) (h : j < j') : j * d + s ≤ j' * d + s' := by
  have : (j + 1) * d ≤ j' * d := Nat.mul_le_mul_right d (by omega)
  rw [Nat.add_mul, one_mul] at this
  omega

lemma blk_lt {d j s : ℕ} (hj : j < d) (hs : s < d) : j * d + s < d * d := by
  have : (j + 1) * d ≤ d * d := Nat.mul_le_mul_right d (by omega)
  rw [Nat.add_mul, one_mul] at this
  omega

/-- Every relation of the spike is one chain. -/
lemma rel_chain (d p : ℕ) {i : ℕ} (hi : i < 6) : IsChain' (rel d p i) := by
  have hdd := Nat.le_mul_self d
  have hoff : off d = d * d + 2 := rfl
  intro a ha b hb
  unfold Comparable
  interval_cases i
  · rcases mem_rel0.mp ha with rfl | rfl | ⟨s, -, rfl⟩ <;>
      rcases mem_rel0.mp hb with rfl | rfl | ⟨s', -, rfl⟩ <;> dsimp only <;> omega
  · rcases mem_rel1.mp ha with ⟨j, hj, rfl⟩ | ⟨s, -, rfl⟩ <;>
      rcases mem_rel1.mp hb with ⟨j', hj', rfl⟩ | ⟨s', -, rfl⟩ <;> dsimp only <;> omega
  · rcases mem_rel2.mp ha with ⟨j, s, ⟨hj, hs⟩, rfl⟩ | ⟨s, -, rfl⟩ <;>
      rcases mem_rel2.mp hb with ⟨j', s', ⟨hj', hs'⟩, rfl⟩ | ⟨s', -, rfl⟩
    · dsimp only
      rcases lt_trichotomy j j' with h | rfl | h
      · exact Or.inl ⟨h.le, blk_le hs h⟩
      · omega
      · exact Or.inr ⟨h.le, blk_le hs' h⟩
    · have := blk_lt hj hs
      dsimp only
      omega
    · have := blk_lt hj' hs'
      dsimp only
      omega
    · dsimp only
      omega
  · rcases mem_rel3.mp ha with ⟨j, s, ⟨hj, hs⟩, rfl⟩ | ⟨s, -, rfl⟩ <;>
      rcases mem_rel3.mp hb with ⟨j', s', ⟨hj', hs'⟩, rfl⟩ | ⟨s', -, rfl⟩
    · dsimp only
      rcases lt_trichotomy j j' with h | rfl | h
      · exact Or.inl ⟨blk_le hs h, h.le⟩
      · omega
      · exact Or.inr ⟨blk_le hs' h, h.le⟩
    · have := blk_lt hj hs
      dsimp only
      omega
    · have := blk_lt hj' hs'
      dsimp only
      omega
    · dsimp only
      omega
  · rcases mem_rel4.mp ha with ⟨j, hj, rfl⟩ | ⟨s, -, rfl⟩ <;>
      rcases mem_rel4.mp hb with ⟨j', hj', rfl⟩ | ⟨s', -, rfl⟩ <;> dsimp only <;> omega
  · rcases mem_rel5.mp ha with rfl | ⟨s, -, rfl⟩ <;>
      rcases mem_rel5.mp hb with rfl | ⟨s', -, rfl⟩ <;> dsimp only <;> omega

lemma card_union_image {A : Finset (ℕ × ℕ)} {f : ℕ → ℕ × ℕ} (p : ℕ)
    (hf : Function.Injective f) (hdis : ∀ s < p, f s ∉ A) :
    (A ∪ (range p).image f).card = A.card + p := by
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ hf, Finset.card_range]
  rw [Finset.disjoint_left]
  intro a ha hb
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hb
  exact hdis s (Finset.mem_range.mp hs) ha

/-- The sizes of the six relations. -/
lemma card_rel (d p : ℕ) : (rel d p 0).card = 2 + p ∧ (rel d p 1).card = d + p ∧
    (rel d p 2).card = d * d + p ∧ (rel d p 3).card = d * d + p ∧
    (rel d p 4).card = d + p ∧ (rel d p 5).card = 1 + p := by
  have hdd := Nat.le_mul_self d
  have hoff : off d = d * d + 2 := rfl
  have hinj2 : Function.Injective (fun js : ℕ × ℕ => (js.1, js.1 * d + js.2)) := by
    intro a b h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [h1] at h2
    exact Prod.ext h1 (by omega)
  have hinj3 : Function.Injective (fun js : ℕ × ℕ => (js.1 * d + js.2, js.1)) := by
    intro a b h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [h2] at h1
    exact Prod.ext h2 (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [rel]
    rw [card_union_image p (fun a b h => by simp only [Prod.mk.injEq] at h; omega)]
    · simp
    · intro s _ h
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
      omega
  · simp only [rel]
    rw [card_union_image p (fun a b h => by simp only [Prod.mk.injEq] at h; omega),
      Finset.card_image_of_injective _ (fun a b h => by simp only [Prod.mk.injEq] at h; omega),
      Finset.card_range]
    intro s _ h
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    simp only [Prod.mk.injEq] at hj
    omega
  · simp only [rel]
    rw [card_union_image p (fun a b h => by simp only [Prod.mk.injEq] at h; omega),
      Finset.card_image_of_injective _ hinj2, Finset.card_product, Finset.card_range]
    intro s _ h
    obtain ⟨js, hjs, hj⟩ := Finset.mem_image.mp h
    simp only [Finset.mem_product, Finset.mem_range] at hjs
    simp only [Prod.mk.injEq] at hj
    omega
  · simp only [rel]
    rw [card_union_image p (fun a b h => by simp only [Prod.mk.injEq] at h; omega),
      Finset.card_image_of_injective _ hinj3, Finset.card_product, Finset.card_range]
    intro s _ h
    obtain ⟨js, hjs, hj⟩ := Finset.mem_image.mp h
    simp only [Finset.mem_product, Finset.mem_range] at hjs
    simp only [Prod.mk.injEq] at hj
    omega
  · simp only [rel]
    rw [card_union_image p (fun a b h => by simp only [Prod.mk.injEq] at h; omega),
      Finset.card_image_of_injective _ (fun a b h => by simp only [Prod.mk.injEq] at h; omega),
      Finset.card_range]
    intro s _ h
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    simp only [Prod.mk.injEq] at hj
    omega
  · simp only [rel]
    rw [card_union_image p (fun a b h => by simp only [Prod.mk.injEq] at h; omega)]
    · simp
    · intro s _ h
      simp only [Finset.mem_singleton, Prod.mk.injEq] at h
      omega

/-- Value `x` of domain `i` is `6 x + i`; a tuple of relation `i` runs from
domain `i` to domain `i + 1`. -/
def enc (i : ℕ) (t : ℕ × ℕ) : ℕ × ℕ := (6 * t.1 + i, 6 * t.2 + (i + 1) % 6)

lemma enc_injective (i : ℕ) : Function.Injective (enc i) := by
  intro a b h
  simp only [enc, Prod.mk.injEq] at h
  exact Prod.ext (by omega) (by omega)

/-- The tuples of all six relations. -/
def E (d p : ℕ) : Finset (ℕ × ℕ) := (range 6).biUnion (fun i => (rel d p i).image (enc i))

lemma mem_E {d p : ℕ} {e : ℕ × ℕ} : e ∈ E d p ↔ ∃ i < 6, ∃ t ∈ rel d p i, enc i t = e := by
  simp only [E, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]

lemma mem_E_of {d p i a b : ℕ} (hi : i < 6) (h : (a, b) ∈ rel d p i) :
    (6 * a + i, 6 * b + (i + 1) % 6) ∈ E d p :=
  mem_E.mpr ⟨i, hi, (a, b), h, rfl⟩

/-- A tuple of the spike read back: the raw tuple lies in the relation of
its first value's domain, and its second value lies one domain on. -/
lemma decode {d p a b : ℕ} (h : (a, b) ∈ E d p) :
    (a / 6, b / 6) ∈ rel d p (a % 6) ∧ b % 6 = (a % 6 + 1) % 6 := by
  obtain ⟨i, hi, t, ht, he⟩ := mem_E.mp h
  simp only [enc, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have h1 : (6 * t.1 + i) % 6 = i := by omega
  have h2 : (6 * t.1 + i) / 6 = t.1 := by omega
  have h3 : (6 * t.2 + (i + 1) % 6) / 6 = t.2 := by omega
  rw [h1, h2, h3]
  exact ⟨ht, by omega⟩

/-- `N`, the spike's tuples. -/
lemma card_E (d p : ℕ) : (E d p).card = 2 * (d * d) + 2 * d + 3 + 6 * p := by
  have hc : ∀ i, ((rel d p i).image (enc i)).card = (rel d p i).card :=
    fun i => Finset.card_image_of_injective _ (enc_injective i)
  unfold E
  rw [Finset.card_biUnion]
  · simp only [hc, Finset.sum_range_succ, Finset.sum_range_zero]
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := card_rel d p
    rw [h0, h1, h2, h3, h4, h5]
    ring
  · intro i hi j hj hij
    rw [Function.onFun, Finset.disjoint_left]
    intro e he he'
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨t', -, h⟩ := Finset.mem_image.mp he'
    simp only [enc, Prod.mk.injEq] at h
    have hi' := Finset.mem_range.mp (Finset.mem_coe.mp hi)
    have hj' := Finset.mem_range.mp (Finset.mem_coe.mp hj)
    omega

/-- The spike as a chain graph of width one, every tuple in the fat-thin
order's pass. -/
def graph (d p : ℕ) : ChainGraph ℕ ℕ 1 where
  E := E d p
  rel e := e.1 % 6
  chainOf _ := 0
  isChain := by
    intro r c a ha b hb
    rw [Finset.mem_filter] at ha hb
    obtain ⟨i, hi, t, ht, rfl⟩ := mem_E.mp ha.1
    obtain ⟨i', hi', t', ht', rfl⟩ := mem_E.mp hb.1
    have hr := ha.2.1
    have hr' := hb.2.1
    simp only [enc] at hr hr'
    have hii : i' = i := by omega
    subst hii
    have hc := rel_chain d p hi t ht t' ht'
    unfold Comparable at hc ⊢
    simp only [enc]
    omega
  rel_out := by
    intro e _ e' _ h
    rw [h]
  rel_in := by
    intro e he e' he' h
    have h1 := (decode (a := e.1) (b := e.2) he).2
    have h2 := (decode (a := e'.1) (b := e'.2) he').2
    rw [h] at h1
    omega
  pass := E d p
  pass_subset := Finset.Subset.refl _

lemma out_filter (d p v : ℕ) :
    (E d p).filter (fun e => e.1 = v) =
      ((rel d p (v % 6)).filter (fun t => t.1 = v / 6)).image (enc (v % 6)) := by
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨h, rfl⟩
    refine ⟨(a / 6, b / 6), ⟨(decode h).1, rfl⟩, ?_⟩
    have := (decode h).2
    simp only [enc, Prod.mk.injEq]
    omega
  · rintro ⟨t, ⟨ht, h1⟩, h⟩
    simp only [enc, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨mem_E_of (a := t.1) (b := t.2) (Nat.mod_lt v (by norm_num)) ht, by omega⟩

lemma in_filter (d p v : ℕ) :
    (E d p).filter (fun e => e.2 = v) =
      ((rel d p ((v % 6 + 5) % 6)).filter (fun t => t.2 = v / 6)).image
        (enc ((v % 6 + 5) % 6)) := by
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨h, rfl⟩
    have h2 := (decode h).2
    have hi : (b % 6 + 5) % 6 = a % 6 := by omega
    rw [hi]
    refine ⟨(a / 6, b / 6), ⟨(decode h).1, rfl⟩, ?_⟩
    simp only [enc, Prod.mk.injEq]
    omega
  · rintro ⟨t, ⟨ht, h1⟩, h⟩
    simp only [enc, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨mem_E_of (a := t.1) (b := t.2) (Nat.mod_lt _ (by norm_num)) ht, by omega⟩

lemma outdeg_eq (d p v : ℕ) :
    (graph d p).outdeg v = ((rel d p (v % 6)).filter (fun t => t.1 = v / 6)).card := by
  change ((E d p).filter (fun e => e.1 = v)).card = _
  rw [out_filter, Finset.card_image_of_injective _ (enc_injective _)]

lemma indeg_eq (d p v : ℕ) :
    (graph d p).indeg v = ((rel d p ((v % 6 + 5) % 6)).filter (fun t => t.2 = v / 6)).card := by
  change ((E d p).filter (fun e => e.2 = v)).card = _
  rw [in_filter, Finset.card_image_of_injective _ (enc_injective _)]

lemma card_le_parts {S A B : Finset (ℕ × ℕ)} (h : S ⊆ A ∪ B) {a b : ℕ} (ha : A.card ≤ a)
    (hb : B.card ≤ b) : S.card ≤ a + b :=
  ((Finset.card_le_card h).trans (Finset.card_union_le A B)).trans (Nat.add_le_add ha hb)

lemma card_image_range_le (d : ℕ) (f : ℕ → ℕ × ℕ) : ((range d).image f).card ≤ d :=
  Finset.card_image_le.trans (Finset.card_range d).le

/-- Outside alpha `0`, a value has at most `d + 1` out-tuples. -/
lemma out_le {d p i x : ℕ} (hd : 2 ≤ d) (hi : i < 6) (h0 : i = 0 → x ≠ 0) :
    ((rel d p i).filter (fun t => t.1 = x)).card ≤ d + 1 := by
  interval_cases i
  · have : (rel d p 0).filter (fun t => t.1 = x) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro t ht htx
      rcases mem_rel0.mp ht with rfl | rfl | ⟨s, _, rfl⟩ <;> exact h0 rfl htx.symm
    rw [this, Finset.card_empty]
    omega
  · refine card_le_parts (A := (range d).image (fun j => (0, j))) (B := {(x, off d + x - 2)}) ?_
      (card_image_range_le d _) (Finset.card_singleton _).le
    intro t ht
    obtain ⟨ht, htx⟩ := Finset.mem_filter.mp ht
    rcases mem_rel1.mp ht with ⟨j, hj, rfl⟩ | ⟨s, _, rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)
    · refine Finset.mem_union_right _ (Finset.mem_singleton.mpr ?_)
      dsimp only at htx
      exact Prod.ext htx (by dsimp only; omega)
  · refine card_le_parts (A := (range d).image (fun s => (x, x * d + s))) (B := {(x, x)}) ?_
      (card_image_range_le d _) (Finset.card_singleton _).le
    intro t ht
    obtain ⟨ht, htx⟩ := Finset.mem_filter.mp ht
    rcases mem_rel2.mp ht with ⟨j, s, ⟨_, hs⟩, rfl⟩ | ⟨s, _, rfl⟩
    · dsimp only at htx
      subst htx
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs, rfl⟩)
    · dsimp only at htx
      subst htx
      exact Finset.mem_union_right _ (Finset.mem_singleton.mpr rfl)
  · refine card_le_parts (A := (range d).image (fun j => (x, j))) (B := {(x, x)}) ?_
      (card_image_range_le d _) (Finset.card_singleton _).le
    intro t ht
    obtain ⟨ht, htx⟩ := Finset.mem_filter.mp ht
    rcases mem_rel3.mp ht with ⟨j, s, ⟨hj, _⟩, rfl⟩ | ⟨s, _, rfl⟩
    · dsimp only at htx
      subst htx
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)
    · dsimp only at htx
      subst htx
      exact Finset.mem_union_right _ (Finset.mem_singleton.mpr rfl)
  · refine card_le_parts (A := {(x, 0)}) (B := {(x, x)}) (a := d) ?_
      (by rw [Finset.card_singleton]; omega) (Finset.card_singleton _).le
    intro t ht
    obtain ⟨ht, htx⟩ := Finset.mem_filter.mp ht
    rcases mem_rel4.mp ht with ⟨j, _, rfl⟩ | ⟨s, _, rfl⟩
    · dsimp only at htx
      subst htx
      exact Finset.mem_union_left _ (Finset.mem_singleton.mpr rfl)
    · dsimp only at htx
      subst htx
      exact Finset.mem_union_right _ (Finset.mem_singleton.mpr rfl)
  · refine card_le_parts (A := {(x, 0)}) (B := ∅) (a := d) (b := 1) ?_
      (by rw [Finset.card_singleton]; omega) (by simp)
    intro t ht
    obtain ⟨ht, htx⟩ := Finset.mem_filter.mp ht
    rcases mem_rel5.mp ht with rfl | ⟨s, _, rfl⟩
    · dsimp only at htx
      subst htx
      exact Finset.mem_union_left _ (Finset.mem_singleton.mpr rfl)
    · dsimp only at htx
      subst htx
      exact Finset.mem_union_left _ (Finset.mem_singleton.mpr rfl)

/-- Outside alpha `0`, a value has at most `d + 1` in-tuples. -/
lemma in_le {d p i x : ℕ} (hd : 2 ≤ d) (hi : i < 6) (h5 : i = 5 → x ≠ 0) :
    ((rel d p i).filter (fun t => t.2 = x)).card ≤ d + 1 := by
  interval_cases i
  · refine card_le_parts (A := {(0, x)}) (B := ∅) (a := d) (b := 1) ?_
      (by rw [Finset.card_singleton]; omega) (by simp)
    intro t ht
    obtain ⟨ht, htx⟩ := Finset.mem_filter.mp ht
    rcases mem_rel0.mp ht with rfl | rfl | ⟨s, _, rfl⟩ <;> dsimp only at htx <;> subst htx <;>
      exact Finset.mem_union_left _ (Finset.mem_singleton.mpr rfl)
  · refine card_le_parts (A := {(0, x)}) (B := {(x + 2 - off d, x)}) (a := d) (b := 1) ?_
      (by rw [Finset.card_singleton]; omega) (Finset.card_singleton _).le
    intro t ht
    obtain ⟨ht, htx⟩ := Finset.mem_filter.mp ht
    rcases mem_rel1.mp ht with ⟨j, _, rfl⟩ | ⟨s, _, rfl⟩
    · dsimp only at htx
      subst htx
      exact Finset.mem_union_left _ (Finset.mem_singleton.mpr rfl)
    · refine Finset.mem_union_right _ (Finset.mem_singleton.mpr ?_)
      dsimp only at htx
      exact Prod.ext (by dsimp only; omega) htx
  · refine card_le_parts (A := (range d).image (fun j => (j, x))) (B := {(x, x)}) ?_
      (card_image_range_le d _) (Finset.card_singleton _).le
    intro t ht
    obtain ⟨ht, htx⟩ := Finset.mem_filter.mp ht
    rcases mem_rel2.mp ht with ⟨j, s, ⟨hj, _⟩, rfl⟩ | ⟨s, _, rfl⟩
    · dsimp only at htx
      subst htx
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)
    · dsimp only at htx
      subst htx
      exact Finset.mem_union_right _ (Finset.mem_singleton.mpr rfl)
  · refine card_le_parts (A := (range d).image (fun s => (x * d + s, x))) (B := {(x, x)}) ?_
      (card_image_range_le d _) (Finset.card_singleton _).le
    intro t ht
    obtain ⟨ht, htx⟩ := Finset.mem_filter.mp ht
    rcases mem_rel3.mp ht with ⟨j, s, ⟨_, hs⟩, rfl⟩ | ⟨s, _, rfl⟩
    · dsimp only at htx
      subst htx
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs, rfl⟩)
    · dsimp only at htx
      subst htx
      exact Finset.mem_union_right _ (Finset.mem_singleton.mpr rfl)
  · refine card_le_parts (A := (range d).image (fun j => (j, x))) (B := {(x, x)}) ?_
      (card_image_range_le d _) (Finset.card_singleton _).le
    intro t ht
    obtain ⟨ht, htx⟩ := Finset.mem_filter.mp ht
    rcases mem_rel4.mp ht with ⟨j, hj, rfl⟩ | ⟨s, _, rfl⟩
    · dsimp only at htx
      subst htx
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)
    · dsimp only at htx
      subst htx
      exact Finset.mem_union_right _ (Finset.mem_singleton.mpr rfl)
  · have : (rel d p 5).filter (fun t => t.2 = x) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro t ht htx
      rcases mem_rel5.mp ht with rfl | ⟨s, _, rfl⟩ <;> exact h5 rfl htx.symm
    rw [this, Finset.card_empty]
    omega

/-- Alpha `0` has degree `2 p + 3`: its run of `2 + p` first values and
its `1 + p` in-tuples. -/
lemma deg_zero (d p : ℕ) : (graph d p).deg 0 = 2 * p + 3 := by
  have h1 : (rel d p 0).filter (fun t => t.1 = 0) = rel d p 0 :=
    Finset.filter_true_of_mem (fun t ht => by
      rcases mem_rel0.mp ht with rfl | rfl | ⟨s, _, rfl⟩ <;> rfl)
  have h2 : (rel d p 5).filter (fun t => t.2 = 0) = rel d p 5 :=
    Finset.filter_true_of_mem (fun t ht => by
      rcases mem_rel5.mp ht with rfl | ⟨s, _, rfl⟩ <;> rfl)
  have ho : (graph d p).outdeg 0 = ((rel d p 0).filter (fun t => t.1 = 0)).card :=
    outdeg_eq d p 0
  have hi : (graph d p).indeg 0 = ((rel d p 5).filter (fun t => t.2 = 0)).card :=
    indeg_eq d p 0
  obtain ⟨c0, -, -, -, -, c5⟩ := card_rel d p
  unfold ChainGraph.deg
  rw [ho, hi, h1, h2, c0, c5]
  ring

/-- Every other value has degree below alpha `0`'s. -/
lemma deg_lt {d p : ℕ} (hd : 2 ≤ d) (hdp : d ≤ p) {v : ℕ} (hv : v ≠ 0) :
    (graph d p).deg v < (graph d p).deg 0 := by
  rw [deg_zero]
  unfold ChainGraph.deg
  rw [outdeg_eq, indeg_eq]
  have h1 := out_le (p := p) (i := v % 6) (x := v / 6) hd (Nat.mod_lt v (by norm_num))
    (fun _ => by omega)
  have h2 := in_le (p := p) (i := (v % 6 + 5) % 6) (x := v / 6) hd
    (Nat.mod_lt _ (by norm_num)) (fun _ => by omega)
  omega

lemma raw_mem {d p a b : ℕ} (h : (a, b) ∈ E d p) : (a / 6, b / 6) ∈ rel d p (a % 6) :=
  (decode h).1

lemma dom_step {d p a b : ℕ} (h : (a, b) ∈ E d p) : b % 6 = (a % 6 + 1) % 6 :=
  (decode h).2

/-- `pos` is a fat-thin order of the spike: injective and non-increasing in
degree. -/
def IsOrder (d p : ℕ) (pos : ℕ → ℕ) : Prop :=
  Function.Injective pos ∧ ∀ u v, pos u < pos v → (graph d p).deg v ≤ (graph d p).deg u

/-- The spike has a fat-thin order. -/
lemma exists_order (d p : ℕ) : ∃ pos, IsOrder d p pos := exists_degree_order (graph d p)

/-- Alpha `0` is processed first. -/
lemma first_zero {d p : ℕ} (hd : 2 ≤ d) (hdp : d ≤ p) {pos : ℕ → ℕ} (ho : IsOrder d p pos)
    {v : ℕ} (hv : v ≠ 0) : pos 0 < pos v := by
  rcases lt_trichotomy (pos 0) (pos v) with h | h | h
  · exact h
  · exact absurd (ho.1 h) (Ne.symm hv)
  · have h1 := ho.2 v 0 h
    have h2 := deg_lt hd hdp hv
    omega

/-- When alpha `0` is processed every tuple is live. -/
lemma live_zero {d p : ℕ} (hd : 2 ≤ d) (hdp : d ≤ p) {pos : ℕ → ℕ} (ho : IsOrder d p pos) :
    (graph d p).live pos 0 = E d p := by
  ext e
  rw [ChainGraph.mem_live]
  constructor
  · exact fun h => h.1
  · intro he
    refine ⟨he, fun u hu => absurd hu ?_⟩
    by_cases h0 : u = 0
    · subst h0
      exact lt_irrefl _
    · have := first_zero hd hdp ho h0
      omega

/-- Every tuple out of domain `0` leaves alpha `0` and is fat there. -/
lemma fat_zero {d p a b : ℕ} (h : (a, b) ∈ E d p) (ha : a % 6 = 0) :
    a = 0 ∧ (graph d p).FatOut (a, b) := by
  have hr := raw_mem h
  rw [ha] at hr
  have ha0 : a / 6 = 0 := by
    rcases mem_rel0.mp hr with h' | h' | ⟨s, _, h'⟩ <;> simp only [Prod.mk.injEq] at h' <;> omega
  have ha' : a = 0 := by omega
  refine ⟨ha', ?_⟩
  subst ha'
  by_cases hb : b = 1
  · subst hb
    exact ⟨(0, 7), mem_E_of (i := 0) (a := 0) (b := 1) (by norm_num)
      (mem_rel0.mpr (Or.inr (Or.inl rfl))), rfl, by decide, rfl⟩
  · exact ⟨(0, 1), mem_E_of (i := 0) (a := 0) (b := 0) (by norm_num)
      (mem_rel0.mpr (Or.inl rfl)), rfl, fun h' => hb h'.symm, rfl⟩

/-- After alpha `0`, no tuple out of domain `0` is live. -/
lemma not_live_dom_zero {d p : ℕ} (hd : 2 ≤ d) (hdp : d ≤ p) {pos : ℕ → ℕ}
    (ho : IsOrder d p pos) {v a b : ℕ} (hv : v ≠ 0) (ha : a % 6 = 0) :
    (a, b) ∉ (graph d p).live pos v := by
  intro h
  have hE : (a, b) ∈ E d p := (graph d p).live_subset pos v h
  obtain ⟨ha0, hfat⟩ := fat_zero hE ha
  exact (graph d p).not_fat_of_live h (first_zero hd hdp ho hv) (Or.inl ⟨ha0, hfat⟩)

lemma dom_live {d p : ℕ} {pos : ℕ → ℕ} {v a b : ℕ} (h : (a, b) ∈ (graph d p).live pos v) :
    b % 6 = (a % 6 + 1) % 6 :=
  dom_step ((graph d p).live_subset pos v h)

/-- After alpha `0` no value has a meeting value: a live closed walk
through the six domains would use a tuple out of domain `0`. -/
lemma meeting_empty {d p : ℕ} (hd : 2 ≤ d) (hdp : d ≤ p) {pos : ℕ → ℕ} (ho : IsOrder d p pos)
    {v : ℕ} (hv : v ≠ 0) : (graph d p).meeting pos v = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro z hz
  obtain ⟨y2, h3, ⟨y1, h1, -, h2⟩, x4, x5, h4, h5, h6⟩ := (graph d p).mem_meeting.mp hz
  have d1 := dom_live h1
  have d2 := dom_live h2
  have d3 := dom_live h3
  have d4 := dom_live h4
  have d5 := dom_live h5
  have d6 := dom_live h6
  rcases (by omega : v % 6 = 0 ∨ y1 % 6 = 0 ∨ y2 % 6 = 0 ∨ z % 6 = 0 ∨ x4 % 6 = 0 ∨
      x5 % 6 = 0) with h | h | h | h | h | h
  · exact not_live_dom_zero hd hdp ho hv h h1
  · exact not_live_dom_zero hd hdp ho hv h h2
  · exact not_live_dom_zero hd hdp ho hv h h3
  · exact not_live_dom_zero hd hdp ho hv h h4
  · exact not_live_dom_zero hd hdp ho hv h h5
  · exact not_live_dom_zero hd hdp ho hv h h6

/-- After alpha `0` no value has a heavy predecessor. -/
lemma heavy_empty {d p : ℕ} (hd : 2 ≤ d) (hdp : d ≤ p) {pos : ℕ → ℕ} (ho : IsOrder d p pos)
    {v : ℕ} (hv : v ≠ 0) : (graph d p).heavy pos v = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x4 hx4
  have h := ((graph d p).mem_heavy.mp hx4).2
  unfold ChainGraph.received at h
  rw [meeting_empty hd hdp ho hv, Finset.filter_empty, Finset.card_empty] at h
  omega

/-- Alpha `0`'s heavy predecessors are the `d` backward hubs: hub `j`
receives the `d` meeting values `j d + s`, a private value only its own. -/
lemma heavy_zero {d p : ℕ} (hd : 2 ≤ d) (hdp : d ≤ p) {pos : ℕ → ℕ} (ho : IsOrder d p pos) :
    (graph d p).heavy pos 0 = (range d).image (fun j => 6 * j + 4) := by
  have hlive := live_zero hd hdp ho
  have hL : ∀ e ∈ E d p, e ∈ (graph d p).live pos 0 := fun e he => by rw [hlive]; exact he
  have hdd := Nat.le_mul_self d
  have hoff : off d = d * d + 2 := rfl
  have m01 : ((0 : ℕ), (1 : ℕ)) ∈ E d p :=
    mem_E_of (i := 0) (a := 0) (b := 0) (by norm_num) (mem_rel0.mpr (Or.inl rfl))
  have f01 : (graph d p).FatOut (0, 1) := (fat_zero m01 rfl).2
  have m50 : ((5 : ℕ), (0 : ℕ)) ∈ E d p :=
    mem_E_of (i := 5) (a := 0) (b := 0) (by norm_num) (mem_rel5.mpr (Or.inl rfl))
  ext x4
  rw [(graph d p).mem_heavy, (graph d p).mem_back2, Finset.mem_image, hlive]
  constructor
  · rintro ⟨⟨x5, h45, h50⟩, hrec⟩
    have h5 : x5 % 6 = 5 := by have := dom_step h50; omega
    have h4 : x4 % 6 = 4 := by have := dom_step h45; omega
    have hr4 := raw_mem h45
    rw [h4] at hr4
    rcases mem_rel4.mp hr4 with ⟨j, hj, hj'⟩ | ⟨s, _, hs'⟩
    · simp only [Prod.mk.injEq] at hj'
      exact ⟨j, Finset.mem_range.mpr hj, by omega⟩
    · exfalso
      simp only [Prod.mk.injEq] at hs'
      have hle : (graph d p).received pos 0 x4 ≤ 1 := by
        unfold ChainGraph.received
        rw [Finset.card_le_one]
        intro a ha b hb
        rw [Finset.mem_filter, hlive] at ha hb
        have ka := dom_step ha.2
        have kb := dom_step hb.2
        have ra := raw_mem ha.2
        have rb := raw_mem hb.2
        have ha3 : a % 6 = 3 := by omega
        have hb3 : b % 6 = 3 := by omega
        rw [ha3] at ra
        rw [hb3] at rb
        rcases mem_rel3.mp ra with ⟨j, s', ⟨hj, _⟩, h⟩ | ⟨s', _, h⟩ <;>
          rcases mem_rel3.mp rb with ⟨j', s'', ⟨hj', _⟩, h'⟩ | ⟨s'', _, h'⟩ <;>
          simp only [Prod.mk.injEq] at h h' <;> omega
      omega
  · rintro ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    have m45 : (6 * j + 4, 5) ∈ E d p :=
      mem_E_of (i := 4) (a := j) (b := 0) (by norm_num) (mem_rel4.mpr (Or.inl ⟨j, hj, rfl⟩))
    refine ⟨⟨5, m45, m50⟩, ?_⟩
    have key : ∀ s < d, 6 * (j * d + s) + 3 ∈ (graph d p).meeting pos 0 ∧
        (6 * (j * d + s) + 3, 6 * j + 4) ∈ (graph d p).live pos 0 := by
      intro s hs
      have m12 : (1, 6 * j + 2) ∈ E d p :=
        mem_E_of (i := 1) (a := 0) (b := j) (by norm_num) (mem_rel1.mpr (Or.inl ⟨j, hj, rfl⟩))
      have m23 : (6 * j + 2, 6 * (j * d + s) + 3) ∈ E d p :=
        mem_E_of (i := 2) (a := j) (b := j * d + s) (by norm_num)
          (mem_rel2.mpr (Or.inl ⟨j, s, ⟨hj, hs⟩, rfl⟩))
      have m34 : (6 * (j * d + s) + 3, 6 * j + 4) ∈ E d p :=
        mem_E_of (i := 3) (a := j * d + s) (b := j) (by norm_num)
          (mem_rel3.mpr (Or.inl ⟨j, s, ⟨hj, hs⟩, rfl⟩))
      exact ⟨(graph d p).mem_meeting.mpr ⟨6 * j + 2, hL _ m23, ⟨1, hL _ m01, f01, hL _ m12⟩,
        6 * j + 4, 5, hL _ m34, hL _ m45, hL _ m50⟩, hL _ m34⟩
    unfold ChainGraph.received
    rw [Finset.one_lt_card]
    exact ⟨_, Finset.mem_filter.mpr (key 0 (by omega)), _,
      Finset.mem_filter.mpr (key 1 (by omega)), by omega⟩

/-- The weighted sum: alpha `0`'s degree times its `d` heavy predecessors. -/
theorem weighted_eq {d p : ℕ} (hd : 2 ≤ d) (hdp : d ≤ p) {pos : ℕ → ℕ} (ho : IsOrder d p pos) :
    (graph d p).weightedHeavy pos = (2 * p + 3) * d := by
  have m01 : ((0 : ℕ), (1 : ℕ)) ∈ E d p :=
    mem_E_of (i := 0) (a := 0) (b := 0) (by norm_num) (mem_rel0.mpr (Or.inl rfl))
  unfold ChainGraph.weightedHeavy
  rw [Finset.sum_eq_single 0]
  · rw [heavy_zero hd hdp ho, deg_zero,
      Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  · intro v _ hv
    rw [heavy_empty hd hdp ho hv, Finset.card_empty, mul_zero]
  · intro h
    exfalso
    apply h
    unfold ChainGraph.support
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(0, 1), m01, rfl⟩)

/-- R2 on the spike with `d^2` private hexagons: in every fat-thin order the
heavy predecessors weighted by their value's degree sum to `d (2 d^2 + 3)`,
against `N = 8 d^2 + 2 d + 3` tuples at width one. -/
theorem spike_R2 {d : ℕ} (hd : 2 ≤ d) {pos : ℕ → ℕ} (ho : IsOrder d (d * d) pos) :
    (graph d (d * d)).weightedHeavy pos = d * (2 * (d * d) + 3) ∧
      (graph d (d * d)).E.card = 8 * (d * d) + 2 * d + 3 := by
  refine ⟨?_, ?_⟩
  · rw [weighted_eq hd (Nat.le_mul_self d) ho]
    ring
  · change (E d (d * d)).card = _
    rw [card_E]
    ring

/-- The weighted sum grows as `N^1.5`: its square lies between `N^3 / 1000`
and `N^3`. -/
theorem spike_growth {d : ℕ} (hd : 1 ≤ d) :
    (d * (2 * (d * d) + 3)) ^ 2 ≤ (8 * (d * d) + 2 * d + 3) ^ 3 ∧
      (8 * (d * d) + 2 * d + 3) ^ 3 ≤ 1000 * (d * (2 * (d * d) + 3)) ^ 2 := by
  have hdD : d ≤ d * d := Nat.le_mul_self d
  constructor
  · have h1 : d * d ≤ 8 * (d * d) + 2 * d + 3 := by omega
    have h2 : 2 * (d * d) + 3 ≤ 8 * (d * d) + 2 * d + 3 := by omega
    calc (d * (2 * (d * d) + 3)) ^ 2
        = (d * d) * ((2 * (d * d) + 3) * (2 * (d * d) + 3)) := by ring
      _ ≤ (8 * (d * d) + 2 * d + 3) * ((8 * (d * d) + 2 * d + 3) * (8 * (d * d) + 2 * d + 3)) :=
          Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h2)
      _ = (8 * (d * d) + 2 * d + 3) ^ 3 := by ring
  · have hN : 8 * (d * d) + 2 * d + 3 ≤ 13 * (d * d) := by omega
    have hW : 2 * d * (d * d) ≤ d * (2 * (d * d) + 3) := by nlinarith
    calc (8 * (d * d) + 2 * d + 3) ^ 3 ≤ (13 * (d * d)) ^ 3 := Nat.pow_le_pow_left hN 3
      _ = 2197 * ((d * d) * (d * d) * (d * d)) := by ring
      _ ≤ 1000 * (4 * ((d * d) * (d * d) * (d * d))) := by omega
      _ = 1000 * (2 * d * (d * d)) ^ 2 := by ring
      _ ≤ 1000 * (d * (2 * (d * d) + 3)) ^ 2 :=
          Nat.mul_le_mul_left 1000 (Nat.pow_le_pow_left hW 2)

lemma not_linear_arith (C : ℕ) :
    C * (8 * ((8 * C + 8) * (8 * C + 8)) + 2 * (8 * C + 8) + 3) <
      (8 * C + 8) * (2 * ((8 * C + 8) * (8 * C + 8)) + 3) := by
  nlinarith [Nat.zero_le (C * C * C), Nat.zero_le (C * C)]

/-- R2 refuted: on the spike family, at width one and in any of its fat-thin
orders, no constant `C` bounds the weighted sum by `C w^2 N`. -/
theorem spike_not_linear : ¬ ∃ C : ℕ, ∀ d, 2 ≤ d → ∀ pos, IsOrder d (d * d) pos →
    (graph d (d * d)).weightedHeavy pos ≤ C * (1 * 1) * (graph d (d * d)).E.card := by
  rintro ⟨C, hC⟩
  obtain ⟨pos, ho⟩ := exists_order (8 * C + 8) ((8 * C + 8) * (8 * C + 8))
  have h := hC (8 * C + 8) (by omega) pos ho
  obtain ⟨hw, hn⟩ := spike_R2 (by omega : 2 ≤ 8 * C + 8) ho
  rw [hw, hn, Nat.mul_one] at h
  exact absurd h (not_le.mpr (not_linear_arith C))

end Spike

end BaseMonoidLattice
