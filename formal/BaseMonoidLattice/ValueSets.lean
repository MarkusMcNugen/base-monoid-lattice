/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.CountW2Total

/-!
# The x4-joined value stands for exactly the hexagons, each once

`docs/MULTI_BASE_LATTICE.md`, appendix, Corollary W1 (`x4_value` of
`tools/multi_base/multi_base_hexagon_w2count.py`). Each node of the value stands for a set of
partial paths, built from its children's sets by unions and products:
- `G(y2)` for the first steps `y1` of the paths `v, y1, y2` fat at `v` (`gSet`);
- `F(z)` for `y2` times `G(y2)` over the two-step values joined to `z` (`fSet`);
- `X(x4)` for `z` times `F(z)` over the in-tuples of `x4` a backward 2-path reads, only those thin
  at `x4` on a rest 2-path (`xSet`);
- the S cells of `(y2, x5)` for the pairs `(z, x4)` of its S paths (`sSet`), at each turn a
  suffix of one list ordered by death (`mem_sSet_liveAt_iff`);
- the root for `x5` times `x4` times `X(x4)` per backward 2-path and `x5` times `y2` times `G(y2)`
  times the S cells per rest start and two-step value (`rootSet`).

The root's set is the product's paths (`rootSet_eq`). Every union in the value is disjoint, its
entries told apart by the value each carries (`pairwiseDisjoint_of_key`, and the 2-path and S
entries by the tuple into `x4`, `disjoint_rootPath_rootS`), so each node's size is the number
the counter computes there (`card_gSet`, `card_fSet`, `card_xSet`, `card_sSet`,
`card_rootSet`): a path lies in exactly one entry at every node it passes. The all-thin
remainder's value meets forward and backward walks at `z` the same way (`remRoot_eq`,
`card_remRoot`).

Over every value, the roots of both products (the second on the relations read backward, its
entries read the other way round) and the remainder's roots, tagged, read as hexagons through
`ofTail`, are exactly the hexagons, each once (`roots_bijOn`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

/-- A family of sets whose members each carry their index is pairwise disjoint. -/
lemma pairwiseDisjoint_of_key {α γ : Type*} (s : Set α) (t : α → Finset γ) (key : γ → α)
    (h : ∀ a, ∀ c ∈ t a, key c = a) : s.PairwiseDisjoint t := by
  intro a _ a' _ hne
  change Disjoint (t a) (t a')
  rw [Finset.disjoint_left]
  intro c hc hc'
  exact hne ((h a c hc).symm.trans (h a' c hc'))

lemma mk_injective {α β : Type*} (a : α) : Function.Injective (fun b : β => (a, b)) :=
  fun _ _ h => congrArg Prod.snd h

lemma ofTail_tail5_of_eq {V : Type*} (x : ZMod 6 → V) (i : ZMod 6) {v : V} (h : x i = v) :
    ofTail v i (tail5 x i) = x := by
  rw [← h]
  exact ofTail_tail5 x i

lemma fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  revert k
  decide

/-- A root entry at `v` under a tag, read as a hexagon: `v` and its five values from `v`'s
domain on, read the other way round under tag 1. -/
def decode {V : Type*} (dom : V → ZMod 6) (r : Σ _ : V × Fin 3, V × V × V × V × V) :
    ZMod 6 → V :=
  if r.1.2 = 1 then ofTail r.1.1 (dom r.1.1) (rev5 r.2) else ofTail r.1.1 (dom r.1.1) r.2

section Value

variable {V : Type*} [LinearOrder V] [Fintype V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

/-! ### The x4-joined value -/

open Classical in
/-- `G(y2)`: the first steps `y1` of the paths `v, y1, y2` over `A` whose first tuple is fat at
`v`. -/
noncomputable def gSet (A : Finset (V × V)) (v y2 : V) : Finset V :=
  Finset.univ.filter (fun y1 => ((v, y1) ∈ A ∧ G.FatOut (v, y1)) ∧ (y1, y2) ∈ A)

open Classical in
/-- `F(z)`: over the two-step values `y2` joined to `z`, `y2` times `G(y2)`. -/
noncomputable def fSet (A : Finset (V × V)) (v z : V) : Finset (V × V) :=
  (Finset.univ.filter (fun y2 => (y2, z) ∈ A)).biUnion
    (fun y2 => (G.gSet A v y2).image (fun y1 => (y2, y1)))

open Classical in
/-- `X(x4)`: over the in-tuples `(z, x4)` a backward 2-path reads (only those thin at `x4` when
`R`), `z` times `F(z)`. -/
noncomputable def xSet (A : Finset (V × V)) (v x4 : V) (R : Prop) : Finset (V × V × V) :=
  (Finset.univ.filter (fun z => (z, x4) ∈ A ∧ (R → ¬ G.FatIn (z, x4)))).biUnion
    (fun z => (G.fSet A v z).image (fun q => (z, q)))

open Classical in
/-- The S cells of `(y2, x5)` over `A`: the pairs `(z, x4)` of its S paths, `(z, x4)` fat at
`x4` and `(x4, x5)` thin at `x4`. -/
noncomputable def sSet (A : Finset (V × V)) (y2 x5 : V) : Finset (V × V) :=
  Finset.univ.filter (fun q => (y2, q.1) ∈ A ∧ (q ∈ A ∧ G.FatIn q) ∧
    ((q.2, x5) ∈ A ∧ ¬ G.FatOut (q.2, x5)))

open Classical in
/-- The backward 2-paths `x4 -> x5 -> v` over `A`, as `(x5, x4)`, the start kept. -/
noncomputable def twoPaths (A : Finset (V × V)) (v : V) (keep : V → Prop) : Finset (V × V) :=
  Finset.univ.filter (fun p => (p.2, p.1) ∈ A ∧ ((p.1, v) ∈ A ∧ keep p.1))

/-- The root's 2-path entries: per backward 2-path `(x5, x4)`, `X(x4)` read thin only on a rest
2-path, as five values, last first. -/
noncomputable def rootPath (A : Finset (V × V)) (v : V) (keep : V → Prop) :
    Finset (V × V × V × V × V) :=
  (twoPaths A v keep).biUnion (fun p =>
    (G.xSet A v p.2 (G.RestStart A v keep p.1 ∧ ¬ G.FatOut (p.2, p.1))).image
      (fun q => (p.1, p.2, q)))

open Classical in
/-- The root's S entries: per rest start `x5` and two-step value `y2`, `G(y2)` times the S cells
of `(y2, x5)`, as five values, last first. -/
noncomputable def rootS (A : Finset (V × V)) (v : V) (keep : V → Prop) :
    Finset (V × V × V × V × V) :=
  (Finset.univ.filter (fun x5 => G.RestStart A v keep x5)).biUnion (fun x5 =>
    Finset.univ.biUnion (fun y2 => ((G.gSet A v y2) ×ˢ (G.sSet A y2 x5)).image
      (fun r => (x5, r.2.2, r.2.1, y2, r.1))))

/-- The root of the x4-joined value at `v`: its 2-path entries and its S entries. -/
noncomputable def rootSet (A : Finset (V × V)) (v : V) (keep : V → Prop) :
    Finset (V × V × V × V × V) :=
  G.rootPath A v keep ∪ G.rootS A v keep

lemma mem_gSet {A : Finset (V × V)} {v y2 y1 : V} :
    y1 ∈ G.gSet A v y2 ↔ ((v, y1) ∈ A ∧ G.FatOut (v, y1)) ∧ (y1, y2) ∈ A := by
  classical
  unfold gSet
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma mem_fSet {A : Finset (V × V)} {v z : V} {q : V × V} :
    q ∈ G.fSet A v z ↔ (q.1, z) ∈ A ∧ q.2 ∈ G.gSet A v q.1 := by
  classical
  unfold fSet
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨y2, hy2, hq⟩
    obtain ⟨y1, hy1, rfl⟩ := Finset.mem_image.mp hq
    exact ⟨(Finset.mem_filter.mp hy2).2, hy1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
      Finset.mem_image.mpr ⟨q.2, h2, rfl⟩⟩

lemma mem_xSet {A : Finset (V × V)} {v x4 : V} {R : Prop} {q : V × V × V} :
    q ∈ G.xSet A v x4 R ↔
      ((q.1, x4) ∈ A ∧ (R → ¬ G.FatIn (q.1, x4))) ∧ q.2 ∈ G.fSet A v q.1 := by
  classical
  unfold xSet
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨z, hz, hq⟩
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
    exact ⟨(Finset.mem_filter.mp hz).2, hr⟩
  · rintro ⟨h1, h2⟩
    exact ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
      Finset.mem_image.mpr ⟨q.2, h2, rfl⟩⟩

lemma mem_sSet {A : Finset (V × V)} {y2 x5 : V} {q : V × V} :
    q ∈ G.sSet A y2 x5 ↔ (y2, q.1) ∈ A ∧ (q ∈ A ∧ G.FatIn q) ∧
      ((q.2, x5) ∈ A ∧ ¬ G.FatOut (q.2, x5)) := by
  classical
  unfold sSet
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

omit [DecidableEq ι] in
lemma mem_twoPaths {A : Finset (V × V)} {v : V} {keep : V → Prop} {p : V × V} :
    p ∈ twoPaths A v keep ↔ (p.2, p.1) ∈ A ∧ ((p.1, v) ∈ A ∧ keep p.1) := by
  classical
  unfold twoPaths
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma mem_rootPath {A : Finset (V × V)} {v : V} {keep : V → Prop} {p : V × V × V × V × V} :
    p ∈ G.rootPath A v keep ↔ (p.1, p.2.1) ∈ twoPaths A v keep ∧
      p.2.2 ∈ G.xSet A v p.2.1 (G.RestStart A v keep p.1 ∧ ¬ G.FatOut (p.2.1, p.1)) := by
  unfold rootPath
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨q, hq, hp⟩
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨hq, hr⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(p.1, p.2.1), h1, Finset.mem_image.mpr ⟨p.2.2, h2, rfl⟩⟩

lemma mem_rootS {A : Finset (V × V)} {v : V} {keep : V → Prop} {p : V × V × V × V × V} :
    p ∈ G.rootS A v keep ↔ G.RestStart A v keep p.1 ∧ p.2.2.2.2 ∈ G.gSet A v p.2.2.2.1 ∧
      (p.2.2.1, p.2.1) ∈ G.sSet A p.2.2.2.1 p.1 := by
  classical
  unfold rootS
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨x5, hx5, hp⟩
    obtain ⟨y2, -, hp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hr
    exact ⟨(Finset.mem_filter.mp hx5).2, h1, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
      Finset.mem_biUnion.mpr ⟨p.2.2.2.1, Finset.mem_univ _, Finset.mem_image.mpr
        ⟨(p.2.2.2.2, (p.2.2.1, p.2.1)), Finset.mem_product.mpr ⟨h2, h3⟩, rfl⟩⟩⟩

/-- The x4-joined value's root stands for exactly the product's paths at `v`, over any tuples
`A` and backward starts kept by any `keep`. -/
theorem rootSet_eq (A : Finset (V × V)) (v : V) (keep : V → Prop) :
    G.rootSet A v keep = G.pathsFat A v keep := by
  ext p
  rw [rootSet, Finset.mem_union, G.mem_rootPath, G.mem_rootS, G.mem_pathsFat, mem_twoPaths,
    G.mem_xSet, G.mem_fSet, G.mem_sSet]
  simp only [G.mem_gSet]
  unfold RestStart
  tauto

/-- A 2-path entry and an S entry never hold the same path: on a rest 2-path the 2-path entry
reads only in-tuples of `x4` thin at `x4`, the S entry only those fat at `x4`. -/
theorem disjoint_rootPath_rootS (A : Finset (V × V)) (v : V) (keep : V → Prop) :
    Disjoint (G.rootPath A v keep) (G.rootS A v keep) := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  obtain ⟨-, hx⟩ := G.mem_rootPath.mp h1
  obtain ⟨hR, -, hs⟩ := G.mem_rootS.mp h2
  obtain ⟨⟨-, hthin⟩, -⟩ := G.mem_xSet.mp hx
  obtain ⟨-, ⟨-, hfat⟩, -, hto⟩ := G.mem_sSet.mp hs
  exact hthin ⟨hR, hto⟩ hfat

/-- `G(y2)`'s size is the counter's `g(y2)`. -/
theorem card_gSet (A : Finset (V × V)) (v y2 : V) : (G.gSet A v y2).card = G.gCount A v y2 := by
  unfold gSet gCount
  rw [Finset.card_filter]

/-- `F(z)` is a disjoint union, its entries told apart by `y2`, so its size is the counter's
`f(z)`. -/
theorem card_fSet (A : Finset (V × V)) (v z : V) : (G.fSet A v z).card = G.fCount A v z := by
  unfold fSet fCount
  rw [Finset.card_biUnion, Finset.sum_filter]
  · apply Finset.sum_congr rfl
    intro y2 _
    rw [Finset.card_image_of_injective _ (mk_injective y2), G.card_gSet]
  · exact pairwiseDisjoint_of_key _ _ Prod.fst (fun y2 q hq => by
      obtain ⟨y1, -, rfl⟩ := Finset.mem_image.mp hq
      rfl)

/-- `X(x4)` is a disjoint union, its entries told apart by `z`, so its size is the counter's
read at `x4`. -/
theorem card_xSet (A : Finset (V × V)) (v x4 : V) (R : Prop) :
    (G.xSet A v x4 R).card = G.readAt A v x4 R := by
  unfold xSet readAt
  rw [Finset.card_biUnion, Finset.sum_filter]
  · apply Finset.sum_congr rfl
    intro z _
    rw [Finset.card_image_of_injective _ (mk_injective z), G.card_fSet]
  · exact pairwiseDisjoint_of_key _ _ Prod.fst (fun z q hq => by
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hq
      rfl)

/-- The S cells of `(y2, x5)` number its S paths. -/
theorem card_sSet (A : Finset (V × V)) (y2 x5 : V) :
    (G.sSet A y2 x5).card = G.sigmaCount A y2 x5 := by
  unfold sSet sigmaCount
  rw [Finset.card_filter]
  simp only [Fintype.sum_prod_type]

/-- The root is a disjoint union, its 2-path entries told apart by `(x5, x4)`, its S entries by
`x5` and then `y2`, so its size is the counter's sum at `v`. -/
theorem card_rootSet (A : Finset (V × V)) (v : V) (keep : V → Prop) :
    (G.rootSet A v keep).card = G.counted A v keep := by
  unfold rootSet counted
  rw [Finset.card_union_of_disjoint (G.disjoint_rootPath_rootS A v keep)]
  congr 1
  · unfold rootPath twoPaths
    rw [Finset.card_biUnion, Finset.sum_filter, Fintype.sum_prod_type]
    · apply Finset.sum_congr rfl
      intro x5 _
      apply Finset.sum_congr rfl
      intro x4 _
      rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg (fun r => r.2.2) h),
        G.card_xSet]
    · exact pairwiseDisjoint_of_key _ _ (fun r => (r.1, r.2.1)) (fun q c hc => by
        obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hc
        rfl)
  · unfold rootS
    rw [Finset.card_biUnion, Finset.sum_filter]
    · apply Finset.sum_congr rfl
      intro x5 _
      rw [Finset.card_biUnion]
      · congr 1
        apply Finset.sum_congr rfl
        intro y2 _
        rw [Finset.card_image_of_injective _ (fun r r' h =>
            congrArg (fun p => (p.2.2.2.2, p.2.2.1, p.2.1)) h),
          Finset.card_product, G.card_gSet, G.card_sSet]
      · exact pairwiseDisjoint_of_key _ _ (fun r => r.2.2.2.1) (fun y2 c hc => by
          obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hc
          rfl)
    · exact pairwiseDisjoint_of_key _ _ Prod.fst (fun x5 c hc => by
        obtain ⟨y2, -, hc⟩ := Finset.mem_biUnion.mp hc
        obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hc
        rfl)

/-- The S cells as one list ordered by death: at a turn `t` no later than `x5`'s, the S paths of
`(y2, x5)` over the tuples live at `t` are its S incidences over the pass whose least bound is at
least `t`: `x4`'s turn, `y2`'s if `(y2, z)` is fat at `y2`, and `z`'s if either tuple through `z`
is fat at `z`. Each bound is a fixed position, so every version is a suffix of the incidences in
the order of their least bound. -/
theorem mem_sSet_liveAt_iff {pos : V → ℕ} {t : ℕ} {y2 x5 : V} {q : V × V} (ht : t ≤ pos x5) :
    q ∈ G.sSet (G.liveAt pos t) y2 x5 ↔ ((y2, q.1) ∈ G.pass ∧ q ∈ G.pass ∧ G.FatIn q ∧
      (q.2, x5) ∈ G.pass ∧ ¬ G.FatOut (q.2, x5)) ∧ t ≤ pos q.2 ∧
      (G.FatOut (y2, q.1) → t ≤ pos y2) ∧ (G.FatIn (y2, q.1) ∨ G.FatOut q → t ≤ pos q.1) := by
  obtain ⟨z, x4⟩ := q
  rw [G.mem_sSet, G.mem_liveAt, G.mem_liveAt, G.mem_liveAt]
  constructor
  · rintro ⟨⟨hp, h1, h2⟩, ⟨⟨hq, h3, h4⟩, hfat⟩, ⟨hr, -, -⟩, h7⟩
    refine ⟨⟨hp, hq, hfat, hr, h7⟩, not_lt.mp (fun h => h4 ⟨h, hfat⟩),
      fun hf => not_lt.mp (fun h => h1 ⟨h, hf⟩), ?_⟩
    rintro (hf | hf)
    · exact not_lt.mp (fun h => h2 ⟨h, hf⟩)
    · exact not_lt.mp (fun h => h3 ⟨h, hf⟩)
  · rintro ⟨⟨hp, hq, hfat, hr, h7⟩, hx4, hy, hzb⟩
    exact ⟨⟨hp, fun h => absurd (hy h.2) (not_le.mpr h.1),
      fun h => absurd (hzb (Or.inl h.2)) (not_le.mpr h.1)⟩,
      ⟨⟨hq, fun h => absurd (hzb (Or.inr h.2)) (not_le.mpr h.1),
        fun h => absurd hx4 (not_le.mpr h.1)⟩, hfat⟩,
      ⟨hr, fun h => h7 h.2, fun h => absurd ht (not_le.mpr h.1)⟩, h7⟩

omit [Fintype V] in
/-- A rest start of `v` over the tuples live at `v`'s turn comes no earlier than `v`, since it
holds a live tuple fat at itself: the S cells the root reads are those of the lemma above. -/
lemma pos_le_of_restStart {pos : V → ℕ} {v x5 : V} {keep : V → Prop}
    (h : G.RestStart (G.liveAt pos (pos v)) v keep x5) : pos v ≤ pos x5 := by
  obtain ⟨⟨hl, -⟩, -, hf⟩ := h
  exact not_lt.mp (fun hlt => (G.mem_liveAt.mp hl).2.1 ⟨hlt, hf⟩)

/-! ### The all-thin remainder's value -/

open Classical in
/-- The remainder's forward node at `b`: the first steps `a` of the paths `v, a, b` through `R`,
every value after `v` in `ord`. -/
noncomputable def remFwd2 (R : Finset (V × V)) (ord : V → ℕ) (v b : V) : Finset V :=
  Finset.univ.filter (fun a => ((v, a) ∈ R ∧ (a, b) ∈ R) ∧ (ord v < ord a ∧ ord v < ord b))

open Classical in
/-- The remainder's forward node at its meeting value `z`: over the values `b` joined to `z`,
`b` times its node. -/
noncomputable def remFwd3 (R : Finset (V × V)) (ord : V → ℕ) (v z : V) : Finset (V × V) :=
  (Finset.univ.filter (fun b => (b, z) ∈ R ∧ ord v < ord z)).biUnion
    (fun b => (remFwd2 R ord v b).image (fun a => (b, a)))

open Classical in
/-- The remainder's backward node at `d`: the values `c` of the paths `d, c, v` through `R`,
every value after `v` in `ord`. -/
noncomputable def remBwd2 (R : Finset (V × V)) (ord : V → ℕ) (v d : V) : Finset V :=
  Finset.univ.filter (fun c => ((d, c) ∈ R ∧ (c, v) ∈ R) ∧ (ord v < ord d ∧ ord v < ord c))

open Classical in
/-- The remainder's backward node at `z`: over the values `d` joined from `z`, `d` times its
node. -/
noncomputable def remBwd3 (R : Finset (V × V)) (ord : V → ℕ) (v z : V) : Finset (V × V) :=
  (Finset.univ.filter (fun d => (z, d) ∈ R)).biUnion
    (fun d => (remBwd2 R ord v d).image (fun c => (d, c)))

/-- The remainder's root at `v`: per meeting value `z`, its backward node times its forward
node, as five values, last first. -/
noncomputable def remRoot (R : Finset (V × V)) (ord : V → ℕ) (v : V) :
    Finset (V × V × V × V × V) :=
  Finset.univ.biUnion (fun z => ((remBwd3 R ord v z) ×ˢ (remFwd3 R ord v z)).image
    (fun r => (r.1.2, r.1.1, z, r.2.1, r.2.2)))

lemma mem_remFwd3 {R : Finset (V × V)} {ord : V → ℕ} {v z : V} {q : V × V} :
    q ∈ remFwd3 R ord v z ↔ ((q.1, z) ∈ R ∧ ord v < ord z) ∧
      (((v, q.2) ∈ R ∧ (q.2, q.1) ∈ R) ∧ (ord v < ord q.2 ∧ ord v < ord q.1)) := by
  classical
  unfold remFwd3 remFwd2
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨b, hb, hq⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hq
    exact ⟨(Finset.mem_filter.mp hb).2, (Finset.mem_filter.mp ha).2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
      Finset.mem_image.mpr ⟨q.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, rfl⟩⟩

lemma mem_remBwd3 {R : Finset (V × V)} {ord : V → ℕ} {v z : V} {q : V × V} :
    q ∈ remBwd3 R ord v z ↔ (z, q.1) ∈ R ∧
      (((q.1, q.2) ∈ R ∧ (q.2, v) ∈ R) ∧ (ord v < ord q.1 ∧ ord v < ord q.2)) := by
  classical
  unfold remBwd3 remBwd2
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨d, hd, hq⟩
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hq
    exact ⟨(Finset.mem_filter.mp hd).2, (Finset.mem_filter.mp hc).2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
      Finset.mem_image.mpr ⟨q.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, rfl⟩⟩

lemma mem_remRoot {R : Finset (V × V)} {ord : V → ℕ} {v : V} {p : V × V × V × V × V} :
    p ∈ remRoot R ord v ↔ (p.2.1, p.1) ∈ remBwd3 R ord v p.2.2.1 ∧
      (p.2.2.2.1, p.2.2.2.2) ∈ remFwd3 R ord v p.2.2.1 := by
  unfold remRoot
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨z, -, hp⟩
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mp hr
  · rintro ⟨h1, h2⟩
    exact ⟨p.2.2.1, Finset.mem_univ _, Finset.mem_image.mpr
      ⟨((p.2.1, p.1), (p.2.2.2.1, p.2.2.2.2)), Finset.mem_product.mpr ⟨h1, h2⟩, rfl⟩⟩

/-- The remainder's root at `v` stands for exactly its paths at `v`. -/
theorem remRoot_eq (R : Finset (V × V)) (ord : V → ℕ) (v : V) :
    remRoot R ord v = remPaths R ord v := by
  ext p
  rw [mem_remRoot, mem_remBwd3, mem_remFwd3, mem_remPaths]
  tauto

open Classical in
/-- The remainder's forward node at `z` is a disjoint union, its entries told apart by `b`: its
size is the forward count at `z`. -/
theorem card_remFwd3 (R : Finset (V × V)) (ord : V → ℕ) (v z : V) :
    (remFwd3 R ord v z).card = ∑ b, ∑ a, (if ((v, a) ∈ R ∧ (a, b) ∈ R ∧ (b, z) ∈ R) ∧
      (ord v < ord a ∧ ord v < ord b ∧ ord v < ord z) then 1 else 0) := by
  unfold remFwd3
  rw [Finset.card_biUnion, Finset.sum_filter]
  · apply Finset.sum_congr rfl
    intro b _
    rw [Finset.card_image_of_injective _ (mk_injective b)]
    unfold remFwd2
    rw [Finset.card_filter, ite_sum_zero]
    apply Finset.sum_congr rfl
    intro a _
    rw [ite_ite_zero]
    exact ite_congr_zero (by tauto) _
  · exact pairwiseDisjoint_of_key _ _ Prod.fst (fun b q hq => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hq
      rfl)

open Classical in
/-- The remainder's backward node at `z` is a disjoint union, its entries told apart by `d`: its
size is the backward count at `z`. -/
theorem card_remBwd3 (R : Finset (V × V)) (ord : V → ℕ) (v z : V) :
    (remBwd3 R ord v z).card = ∑ d, ∑ c, (if ((z, d) ∈ R ∧ (d, c) ∈ R ∧ (c, v) ∈ R) ∧
      (ord v < ord d ∧ ord v < ord c) then 1 else 0) := by
  unfold remBwd3
  rw [Finset.card_biUnion, Finset.sum_filter]
  · apply Finset.sum_congr rfl
    intro d _
    rw [Finset.card_image_of_injective _ (mk_injective d)]
    unfold remBwd2
    rw [Finset.card_filter, ite_sum_zero]
    apply Finset.sum_congr rfl
    intro c _
    rw [ite_ite_zero]
    exact ite_congr_zero (by tauto) _
  · exact pairwiseDisjoint_of_key _ _ Prod.fst (fun d q hq => by
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hq
      rfl)

/-- The remainder's root is a disjoint union over its meeting values, so its size is the
remainder's count at `v`. -/
theorem card_remRoot (R : Finset (V × V)) (ord : V → ℕ) (v : V) :
    (remRoot R ord v).card = remCount R ord v := by
  unfold remRoot remCount
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro z _
    rw [Finset.card_image_of_injective _ (fun r r' h =>
        congrArg (fun p => ((p.2.1, p.1), (p.2.2.2.1, p.2.2.2.2))) h),
      Finset.card_product, card_remBwd3, card_remFwd3, mul_comm]
  · exact pairwiseDisjoint_of_key _ _ (fun p => p.2.2.1) (fun z c hc => by
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hc
      rfl)

/-! ### The roots stand for the hexagons, each once -/

/-- The root at `v` under a tag: the fat-forward product's root over the tuples live at `v`'s
turn (tag 0), the thin-forward product's root on the relations read backward with the backward
starts thin at `v` (tag 1), and the all-thin remainder's root in its own order `ord` (tag 2). -/
noncomputable def rootAt (pos ord : V → ℕ) (vk : V × Fin 3) : Finset (V × V × V × V × V) :=
  if vk.2 = 0 then G.rootSet (G.liveAt pos (pos vk.1)) vk.1 (fun _ => True)
  else if vk.2 = 1 then G.reverse.rootSet (G.reverse.liveAt pos (pos vk.1)) vk.1
    (fun x5 => ¬ G.reverse.FatIn (x5, vk.1))
  else remRoot G.thinTuples ord vk.1

/-- The roots at every value and tag, as one disjoint union. -/
noncomputable def roots (pos ord : V → ℕ) : Finset (Σ _ : V × Fin 3, V × V × V × V × V) :=
  Finset.univ.sigma (G.rootAt pos ord)

lemma rootAt_zero (pos ord : V → ℕ) (v : V) :
    G.rootAt pos ord (v, 0) = G.rootSet (G.liveAt pos (pos v)) v (fun _ => True) := by
  simp only [rootAt, ↓reduceIte]

lemma rootAt_one (pos ord : V → ℕ) (v : V) :
    G.rootAt pos ord (v, 1) = G.reverse.rootSet (G.reverse.liveAt pos (pos v)) v
      (fun x5 => ¬ G.reverse.FatIn (x5, v)) := by
  have h0 : ((1 : Fin 3) = 0) = False := eq_false (by decide)
  simp only [rootAt, h0, ↓reduceIte]

lemma rootAt_two (pos ord : V → ℕ) (v : V) :
    G.rootAt pos ord (v, 2) = remRoot G.thinTuples ord v := by
  have h0 : ((2 : Fin 3) = 0) = False := eq_false (by decide)
  have h1 : ((2 : Fin 3) = 1) = False := eq_false (by decide)
  simp only [rootAt, h0, h1, ↓reduceIte]

lemma mem_roots {pos ord : V → ℕ} {r : Σ _ : V × Fin 3, V × V × V × V × V} :
    r ∈ G.roots pos ord ↔ r.2 ∈ G.rootAt pos ord r.1 := by
  unfold roots
  rw [Finset.mem_sigma]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- There are as many tagged root entries as hexagons: the root at each value holds as many
entries as the counter counts there (`card_rootSet`, `card_remRoot`), and those counts number
the hexagons (`card_hexagons_eq_w2count`). -/
theorem card_roots (pos : V → ℕ) (hpos : Function.Injective pos) (dom : V → ZMod 6)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (ord : V → ℕ) (hord : Function.Injective ord) :
    (G.roots pos ord).card = (G.hexagons dom).card := by
  rw [G.card_hexagons_eq_w2count pos hpos dom hdom ord hord, ← Finset.sum_add_distrib]
  unfold roots
  rw [Finset.card_sigma, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro v _
  rw [Fin.sum_univ_three, G.rootAt_zero, G.rootAt_one, G.rootAt_two, G.card_rootSet,
    G.reverse.card_rootSet, card_remRoot]

/-- The x4-joined values stand for exactly the hexagons, each once: read as hexagons through
`ofTail`, the entries of the roots at every value and tag, the two products' and the all-thin
remainder's, are the hexagons, and no two entries are the same hexagon. -/
theorem roots_bijOn (pos : V → ℕ) (hpos : Function.Injective pos) (dom : V → ZMod 6)
    (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1) (ord : V → ℕ) (hord : Function.Injective ord) :
    Set.BijOn (decode dom) (G.roots pos ord : Set (Σ _ : V × Fin 3, V × V × V × V × V))
      (G.hexagons dom : Set (ZMod 6 → V)) := by
  have h01 : ((0 : Fin 3) = 1) = False := eq_false (by decide)
  have h21 : ((2 : Fin 3) = 1) = False := eq_false (by decide)
  have hmaps : Set.MapsTo (decode dom)
      (G.roots pos ord : Set (Σ _ : V × Fin 3, V × V × V × V × V))
      (G.hexagons dom : Set (ZMod 6 → V)) := by
    rintro ⟨⟨v, k⟩, p⟩ hr
    rw [Finset.mem_coe, G.mem_roots] at hr
    rw [Finset.mem_coe]
    dsimp only at hr
    rcases fin3_cases k with rfl | rfl | rfl
    · rw [G.rootAt_zero, G.rootSet_eq] at hr
      have hd : decode dom ⟨(v, 0), p⟩ = ofTail v (dom v) p := by
        simp only [decode, h01, ↓reduceIte]
      rw [hd]
      exact (G.mem_takenFat.mp (G.ofTail_mem_takenFat pos dom hdom hr)).1
    · rw [G.rootAt_one, G.reverse.rootSet_eq] at hr
      have hd : decode dom ⟨(v, 1), p⟩ = ofTail v (dom v) (rev5 p) := by
        simp only [decode, ↓reduceIte]
      rw [hd]
      exact (G.mem_takenThin.mp (G.ofTail_rev5_mem_takenThin pos dom hdom hr)).1
    · rw [G.rootAt_two, remRoot_eq] at hr
      have hd : decode dom ⟨(v, 2), p⟩ = ofTail v (dom v) p := by
        simp only [decode, h21, ↓reduceIte]
      rw [hd]
      exact (G.mem_thinHexagons.mp (G.mem_thinFirst.mp
        (G.ofTail_mem_thinFirst dom hdom ord hr)).1).1
  have hsurj : Set.SurjOn (decode dom)
      (G.roots pos ord : Set (Σ _ : V × Fin 3, V × V × V × V × V))
      (G.hexagons dom : Set (ZMod 6 → V)) := by
    intro x hx
    rw [Finset.mem_coe] at hx
    obtain ⟨hp, h0⟩ := G.mem_hexagons.mp hx
    have hd := G.dom_hexagon dom hdom x hp h0
    by_cases hthin : ∀ i, ¬ G.FatVert x i
    · have hinj := G.hexagon_injective dom hdom x hp h0
      obtain ⟨j0, -, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (ZMod 6))
        (fun j => ord (x j)) Finset.univ_nonempty
      have hfirst : x ∈ G.thinFirst dom ord (x j0) := by
        refine G.mem_thinFirst.mpr ⟨G.mem_thinHexagons.mpr ⟨hx, hthin⟩, by rw [hd j0], ?_⟩
        intro j hj
        rw [hd j0] at hj
        exact lt_of_le_of_ne (hmin j (Finset.mem_univ _)) (fun h => hj (hinj (hord h)).symm)
      refine ⟨⟨(x j0, 2), tail5 x (dom (x j0))⟩, ?_, ?_⟩
      · rw [Finset.mem_coe, G.mem_roots]
        change tail5 x (dom (x j0)) ∈ G.rootAt pos ord (x j0, 2)
        rw [G.rootAt_two, remRoot_eq]
        exact G.tail5_mem_remPaths hfirst
      · simp only [decode, h21, ↓reduceIte]
        exact ofTail_tail5_of_eq x _ (by rw [hd j0])
    · have hfat : ∃ i, G.FatVert x i := by
        by_contra hno
        exact hthin (fun i hi => hno ⟨i, hi⟩)
      obtain ⟨i, hi, -⟩ := G.taken_once pos hpos dom hdom x hp h0 hfat
      rcases (G.taken_iff_products pos x i).mp hi with ⟨hf, hl⟩ | ⟨hf, hfi, hl⟩
      · have hx' : x ∈ G.takenFat pos dom (x i) := by
          refine G.mem_takenFat.mpr ⟨hx, by rw [hd i], ?_, hl⟩
          rw [hd i]
          exact hf
        refine ⟨⟨(x i, 0), tail5 x (dom (x i))⟩, ?_, ?_⟩
        · rw [Finset.mem_coe, G.mem_roots]
          change tail5 x (dom (x i)) ∈ G.rootAt pos ord (x i, 0)
          rw [G.rootAt_zero, G.rootSet_eq]
          exact G.tail5_mem_pathsFat hx'
        · simp only [decode, h01, ↓reduceIte]
          exact ofTail_tail5_of_eq x _ (by rw [hd i])
      · have hx' : x ∈ G.takenThin pos dom (x i) := by
          refine G.mem_takenThin.mpr ⟨hx, by rw [hd i], ?_, ?_, hl⟩
          · rw [hd i]
            exact hf
          · rw [hd i]
            exact hfi
        refine ⟨⟨(x i, 1), rev5 (tail5 x (dom (x i)))⟩, ?_, ?_⟩
        · rw [Finset.mem_coe, G.mem_roots]
          change rev5 (tail5 x (dom (x i))) ∈ G.rootAt pos ord (x i, 1)
          rw [G.rootAt_one, G.reverse.rootSet_eq]
          exact G.rev5_tail5_mem_pathsFat hx'
        · simp only [decode, ↓reduceIte, rev5_rev5]
          exact ofTail_tail5_of_eq x _ (by rw [hd i])
  exact ⟨hmaps, Finset.injOn_of_surjOn_of_card_le _ hmaps hsurj
    (le_of_eq (G.card_roots pos hpos dom hdom ord hord)), hsurj⟩

end Value

end ChainGraph

end BaseMonoidLattice
