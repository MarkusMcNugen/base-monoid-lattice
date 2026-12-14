/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.SquareWidth1

/-!
# The width-1 square: a shared DAG of size `O(N log N)`

`docs/MULTI_BASE_LATTICE.md`, the width-1 construction (`square_chain_dag` of
`tools/multi_base/multi_base_square_proof.py`). After the semijoin pass, root
the square at alpha. A gamma is full for alpha when every beta joined to it is
in alpha's run in `c1` and every delta joined from it is in alpha's in-run in
`c0`, so that every path through it closes a cycle through alpha. The full
gammas of one alpha sit at a contiguous run of positions in the sorted list of
gammas, which the Pyramid over the gamma blocks reads in at most
`2 ⌈log2 n⌉ + 1` nodes, each position once. At most four gammas carry a cycle
through alpha without being full, one straddling each end of alpha's two runs,
and the cycles through each are a contiguous run of its betas times a
contiguous run of its deltas, read by its own small Pyramids. Charged a node
per atom, union and product and an edge per child, as `Dag` counts them, the
DAG is then at most `1 + 70 N + 18 N ⌈log2 N⌉`.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace SquareWidth1

section Positions

variable {A : Type*} [LinearOrder A]

/-- The position of `x` in the sorted list of `s`: the members of `s` below
it. -/
def pos (s : Finset A) (x : A) : ℕ := (s.filter (· < x)).card

lemma pos_le_of_le (s : Finset A) {x y : A} (h : x ≤ y) : pos s x ≤ pos s y := by
  unfold pos
  apply Finset.card_le_card
  intro z hz
  have hz' := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨hz'.1, lt_of_lt_of_le hz'.2 h⟩

lemma pos_lt_of_lt {s : Finset A} {x y : A} (hx : x ∈ s) (h : x < y) :
    pos s x < pos s y := by
  unfold pos
  apply Finset.card_lt_card
  refine ⟨fun z hz => ?_, fun hsub => ?_⟩
  · have hz' := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨hz'.1, lt_trans hz'.2 h⟩
  · exact lt_irrefl x (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨hx, h⟩))).2

lemma pos_lt_card {s : Finset A} {x : A} (hx : x ∈ s) : pos s x < s.card := by
  unfold pos
  apply Finset.card_lt_card
  exact ⟨Finset.filter_subset _ _, fun hsub => lt_irrefl x (Finset.mem_filter.mp (hsub hx)).2⟩

/-- The members of `s` up to a member `M` number one more than its
position. -/
lemma card_filter_le_eq {s : Finset A} {M : A} (hM : M ∈ s) :
    (s.filter (· ≤ M)).card = pos s M + 1 := by
  unfold pos
  have h : s.filter (· ≤ M) = insert M (s.filter (· < M)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hy, hyM⟩
      rcases lt_or_eq_of_le hyM with h | h
      · exact Or.inr ⟨hy, h⟩
      · exact Or.inl h
    · rintro (rfl | ⟨hy, hyM⟩)
      · exact ⟨hM, le_refl _⟩
      · exact ⟨hy, le_of_lt hyM⟩
  have hnot : M ∉ s.filter (· < M) := fun h' => lt_irrefl M (Finset.mem_filter.mp h').2
  rw [h, Finset.card_insert_of_notMem hnot]

/-- The members of `s` from `m` to a member `M` number `pos M + 1 - pos m`. -/
lemma card_filter_between {s : Finset A} {m M : A} (hM : M ∈ s) (hmM : m ≤ M) :
    (s.filter (fun y => m ≤ y ∧ y ≤ M)).card = pos s M + 1 - pos s m := by
  have e1 := card_filter_le_eq hM
  have e2 : (s.filter (· ≤ M)).card =
      pos s m + (s.filter (fun y => m ≤ y ∧ y ≤ M)).card := by
    unfold pos
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext y
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hy, hyM⟩
        by_cases hym : y < m
        · exact Or.inl ⟨hy, hym⟩
        · exact Or.inr ⟨hy, not_lt.mp hym, hyM⟩
      · rintro (⟨hy, hym⟩ | ⟨hy, -, hyM⟩)
        · exact ⟨hy, le_trans (le_of_lt hym) hmM⟩
        · exact ⟨hy, hyM⟩
    · rw [Finset.disjoint_left]
      intro y hy hy'
      exact absurd (Finset.mem_filter.mp hy').2.1 (not_le.mpr (Finset.mem_filter.mp hy).2)
  omega

/-- The members of `s` with a property convex along `s` sit at a contiguous
run of positions. -/
theorem convex_positions (s : Finset A) (P : A → Prop) [DecidablePred P]
    (hP : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ≤ y → y ≤ z → P x → P z → P y) :
    ∃ l r, l ≤ r ∧ r ≤ s.card ∧ (s.filter P).image (pos s) = Finset.Ico l r := by
  by_cases hT : (s.filter P).Nonempty
  · obtain ⟨m, hm, hmin⟩ : ∃ m ∈ s.filter P, ∀ x ∈ s.filter P, m ≤ x :=
      ⟨_, Finset.min'_mem _ hT, fun x hx => Finset.min'_le _ x hx⟩
    obtain ⟨M, hM, hmax⟩ : ∃ M ∈ s.filter P, ∀ x ∈ s.filter P, x ≤ M :=
      ⟨_, Finset.max'_mem _ hT, fun x hx => Finset.le_max' _ x hx⟩
    obtain ⟨hm1, hm2⟩ := Finset.mem_filter.mp hm
    obtain ⟨hM1, hM2⟩ := Finset.mem_filter.mp hM
    have hmM : m ≤ M := hmin M hM
    have hle := pos_le_of_le s hmM
    have hlt := pos_lt_card hM1
    refine ⟨pos s m, pos s M + 1, by omega, by omega, ?_⟩
    have hsub : (s.filter P).image (pos s) ⊆ Finset.Ico (pos s m) (pos s M + 1) := by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      have h1 := pos_le_of_le s (hmin x hx)
      have h2 := pos_le_of_le s (hmax x hx)
      exact Finset.mem_Ico.mpr ⟨h1, by omega⟩
    apply Finset.eq_of_subset_of_card_le hsub
    have hT' : s.filter (fun y => m ≤ y ∧ y ≤ M) ⊆ s.filter P := by
      intro y hy
      obtain ⟨hy1, hy2, hy3⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hy1, hP m hm1 y hy1 M hM1 hy2 hy3 hm2 hM2⟩
    have hinj : Set.InjOn (pos s) (s.filter (fun y => m ≤ y ∧ y ≤ M) : Set A) := by
      intro x hx y hy hxy
      have hx1 := (Finset.mem_filter.mp hx).1
      have hy1 := (Finset.mem_filter.mp hy).1
      rcases lt_trichotomy x y with h | h | h
      · exact absurd hxy (pos_lt_of_lt hx1 h).ne
      · exact h
      · exact absurd hxy (pos_lt_of_lt hy1 h).ne'
    rw [Nat.card_Ico, ← card_filter_between hM1 hmM, ← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card (Finset.image_subset_image hT')
  · refine ⟨0, 0, le_refl _, Nat.zero_le _, ?_⟩
    rw [Finset.not_nonempty_iff_eq_empty.mp hT, Finset.image_empty, Finset.Ico_self]

end Positions

/-- Over `n` leaves every span is read by at most `2 ⌈log2 n⌉ + 1` Pyramid
nodes. -/
theorem read_span {n l r : ℕ} (hlr : l ≤ r) (hr : r ≤ n) :
    ∃ S : Finset (ℕ × ℕ), Pyramid.Reads S l r ∧ S.card ≤ 2 * Nat.clog 2 n + 1 := by
  by_cases hn : 2 ≤ n
  · obtain ⟨S, hS, hc⟩ := Pyramid.pyramid_span_log hn hlr hr
    exact ⟨S, hS, by omega⟩
  · by_cases hl : l = r
    · subst hl
      exact ⟨∅, Pyramid.reads_empty l, by simp⟩
    · have hl0 : l = 0 := by omega
      have hr1 : r = 1 := by omega
      subst hl0 hr1
      exact ⟨{(0, 0)}, by simpa using Pyramid.reads_single 0 0, by simp⟩

/-- A position in a span lies in exactly one of the nodes reading it. -/
theorem read_once {S : Finset (ℕ × ℕ)} {l r x : ℕ} (hS : Pyramid.Reads S l r)
    (hx : x ∈ Finset.Ico l r) : ∃! b, b ∈ S ∧ x ∈ Pyramid.block b := by
  rw [← hS.2] at hx
  obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.mp hx
  refine ⟨b, ⟨hb, hxb⟩, fun b' ⟨hb', hxb'⟩ => ?_⟩
  by_contra hne
  have hdis : Disjoint (Pyramid.block b') (Pyramid.block b) :=
    hS.1 (Finset.mem_coe.mpr hb') (Finset.mem_coe.mpr hb) hne
  exact Finset.disjoint_left.mp hdis hxb' hxb

/-- A Pyramid over `n ≥ 1` leaves has at most `2 n` leaf positions. -/
lemma pow_clog_le {n : ℕ} (hn : 1 ≤ n) : 2 ^ Nat.clog 2 n ≤ 2 * n := by
  rcases Nat.lt_or_ge 1 n with h | h
  · have h1 := Nat.pow_pred_clog_lt_self 2 h
    obtain ⟨j, hj⟩ : ∃ j, Nat.clog 2 n = j + 1 :=
      ⟨Nat.clog 2 n - 1, by have := Nat.clog_pos (b := 2) (by norm_num) (by omega : 2 ≤ n); omega⟩
    have h2 : 2 ^ j < n := by simpa [hj] using h1
    rw [hj, pow_succ]
    omega
  · have : n = 1 := by omega
    subst this
    simp

/-- A Pyramid over `n` leaves charges at most `6 n`: three per internal
position. -/
lemma pyr_build_le (n : ℕ) : 3 * (2 ^ Nat.clog 2 n - 1) ≤ 6 * n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    simp
  · have := pow_clog_le h
    omega

/-- In a chain, the values joined from a later value all lie at or above those
joined from an earlier one. -/
theorem chain_blocks_fst {A B : Type*} [LinearOrder A] [LinearOrder B] {C : Finset (A × B)}
    (hC : IsChain' C) {g g' : A} {d d' : B} (h : (g, d) ∈ C) (h' : (g', d') ∈ C)
    (hg : g < g') : d ≤ d' := by
  rcases hC _ h _ h' with ⟨-, h2⟩ | ⟨h1, -⟩
  · exact h2
  · exact absurd h1 (not_le.mpr hg)

section Square

variable {Al Be Ga De : Type*} [LinearOrder Al] [LinearOrder Be] [LinearOrder Ga]
  [LinearOrder De]

/-- The betas joined to `g`, `R2^-1[g]`. -/
def betasOf (c2 : Finset (Be × Ga)) (g : Ga) : Finset Be :=
  (c2.filter (fun e => e.2 = g)).image Prod.fst

/-- The deltas joined from `g`, `R3[g]`. -/
def deltasOf (c3 : Finset (Ga × De)) (g : Ga) : Finset De :=
  (c3.filter (fun e => e.1 = g)).image Prod.snd

/-- The gammas with a beta and a delta: the leaves of the gamma Pyramid. -/
def gammas (c2 : Finset (Be × Ga)) (c3 : Finset (Ga × De)) : Finset Ga :=
  c2.image Prod.snd ∩ c3.image Prod.fst

/-- The alphas with a beta and a delta: the roots. -/
def alphas (c1 : Finset (Al × Be)) (c0 : Finset (De × Al)) : Finset Al :=
  c1.image Prod.fst ∩ c0.image Prod.snd

lemma mem_betasOf {c2 : Finset (Be × Ga)} {g : Ga} {b : Be} :
    b ∈ betasOf c2 g ↔ (b, g) ∈ c2 := by
  unfold betasOf
  constructor
  · intro h
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨he1, he2⟩ := Finset.mem_filter.mp he
    rw [← he2]
    exact he1
  · intro h
    exact Finset.mem_image.mpr ⟨(b, g), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩

lemma mem_deltasOf {c3 : Finset (Ga × De)} {g : Ga} {d : De} :
    d ∈ deltasOf c3 g ↔ (g, d) ∈ c3 := by
  unfold deltasOf
  constructor
  · intro h
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨he1, he2⟩ := Finset.mem_filter.mp he
    rw [← he2]
    exact he1
  · intro h
    exact Finset.mem_image.mpr ⟨(g, d), Finset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩

omit [LinearOrder Be] [LinearOrder De] in
lemma mem_gammas {c2 : Finset (Be × Ga)} {c3 : Finset (Ga × De)} {g : Ga} :
    g ∈ gammas c2 c3 ↔ (∃ b, (b, g) ∈ c2) ∧ ∃ d, (g, d) ∈ c3 := by
  unfold gammas
  rw [Finset.mem_inter, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨⟨e, he, rfl⟩, ⟨e', he', hg⟩⟩
    refine ⟨⟨e.1, he⟩, ⟨e'.2, ?_⟩⟩
    rw [← hg]
    exact he'
  · rintro ⟨⟨b, hb⟩, ⟨d, hd⟩⟩
    exact ⟨⟨(b, g), hb, rfl⟩, ⟨(g, d), hd, rfl⟩⟩

/-- `g` is full for `a`: every beta joined to `g` is in `a`'s run in `c1` and
every delta joined from `g` is in `a`'s in-run in `c0`. -/
def Full (c1 : Finset (Al × Be)) (c2 : Finset (Be × Ga)) (c3 : Finset (Ga × De))
    (c0 : Finset (De × Al)) (a : Al) (g : Ga) : Prop :=
  (∀ b, (b, g) ∈ c2 → (a, b) ∈ c1) ∧ ∀ d, (g, d) ∈ c3 → (d, a) ∈ c0

/-- A cycle through `a` passes through `g`. -/
def HasCycle (c1 : Finset (Al × Be)) (c2 : Finset (Be × Ga)) (c3 : Finset (Ga × De))
    (c0 : Finset (De × Al)) (a : Al) (g : Ga) : Prop :=
  ∃ b d, (a, b) ∈ c1 ∧ (b, g) ∈ c2 ∧ (g, d) ∈ c3 ∧ (d, a) ∈ c0

open Classical in
/-- The edge gammas of `a`: those of `Γs` carrying a cycle through `a`
without being full for it. -/
noncomputable def edgeSet (c1 : Finset (Al × Be)) (c2 : Finset (Be × Ga))
    (c3 : Finset (Ga × De)) (c0 : Finset (De × Al)) (a : Al) (Γs : Finset Ga) :
    Finset Ga :=
  Γs.filter (fun g => HasCycle c1 c2 c3 c0 a g ∧ ¬ Full c1 c2 c3 c0 a g)

/-- `g` straddles the low end of `a`'s run: a beta of `g` lies below the run
and one lies in it. -/
def LowB (c1 : Finset (Al × Be)) (c2 : Finset (Be × Ga)) (a : Al) (g : Ga) : Prop :=
  ∃ b b0, (b, g) ∈ c2 ∧ (∀ b1, (a, b1) ∈ c1 → b < b1) ∧ (b0, g) ∈ c2 ∧ (a, b0) ∈ c1

/-- `g` straddles the high end of `a`'s run. -/
def HighB (c1 : Finset (Al × Be)) (c2 : Finset (Be × Ga)) (a : Al) (g : Ga) : Prop :=
  ∃ b b0, (b, g) ∈ c2 ∧ (∀ b1, (a, b1) ∈ c1 → b1 < b) ∧ (b0, g) ∈ c2 ∧ (a, b0) ∈ c1

/-- `g` straddles the low end of `a`'s in-run. -/
def LowD (c3 : Finset (Ga × De)) (c0 : Finset (De × Al)) (a : Al) (g : Ga) : Prop :=
  ∃ d d0, (g, d) ∈ c3 ∧ (∀ d1, (d1, a) ∈ c0 → d < d1) ∧ (g, d0) ∈ c3 ∧ (d0, a) ∈ c0

/-- `g` straddles the high end of `a`'s in-run. -/
def HighD (c3 : Finset (Ga × De)) (c0 : Finset (De × Al)) (a : Al) (g : Ga) : Prop :=
  ∃ d d0, (g, d) ∈ c3 ∧ (∀ d1, (d1, a) ∈ c0 → d1 < d) ∧ (g, d0) ∈ c3 ∧ (d0, a) ∈ c0

omit [LinearOrder Al] in
theorem lowB_unique {c1 : Finset (Al × Be)} {c2 : Finset (Be × Ga)} (h2 : IsChain' c2)
    {a : Al} {g g' : Ga} (hg : LowB c1 c2 a g) (hg' : LowB c1 c2 a g') : g = g' := by
  obtain ⟨b, b0, hb, hlow, hb0, hab0⟩ := hg
  obtain ⟨b', b0', hb', hlow', hb0', hab0'⟩ := hg'
  rcases lt_trichotomy g g' with h | h | h
  · exact absurd (hlow' b0 hab0) (not_lt.mpr (chain_blocks h2 hb0 hb' h))
  · exact h
  · exact absurd (hlow b0' hab0') (not_lt.mpr (chain_blocks h2 hb0' hb h))

omit [LinearOrder Al] in
theorem highB_unique {c1 : Finset (Al × Be)} {c2 : Finset (Be × Ga)} (h2 : IsChain' c2)
    {a : Al} {g g' : Ga} (hg : HighB c1 c2 a g) (hg' : HighB c1 c2 a g') : g = g' := by
  obtain ⟨b, b0, hb, hhigh, hb0, hab0⟩ := hg
  obtain ⟨b', b0', hb', hhigh', hb0', hab0'⟩ := hg'
  rcases lt_trichotomy g g' with h | h | h
  · exact absurd (hhigh b0' hab0') (not_lt.mpr (chain_blocks h2 hb hb0' h))
  · exact h
  · exact absurd (hhigh' b0 hab0) (not_lt.mpr (chain_blocks h2 hb' hb0 h))

omit [LinearOrder Al] in
theorem lowD_unique {c3 : Finset (Ga × De)} {c0 : Finset (De × Al)} (h3 : IsChain' c3)
    {a : Al} {g g' : Ga} (hg : LowD c3 c0 a g) (hg' : LowD c3 c0 a g') : g = g' := by
  obtain ⟨d, d0, hd, hlow, hd0, hd0a⟩ := hg
  obtain ⟨d', d0', hd', hlow', hd0', hd0a'⟩ := hg'
  rcases lt_trichotomy g g' with h | h | h
  · exact absurd (hlow' d0 hd0a) (not_lt.mpr (chain_blocks_fst h3 hd0 hd' h))
  · exact h
  · exact absurd (hlow d0' hd0a') (not_lt.mpr (chain_blocks_fst h3 hd0' hd h))

omit [LinearOrder Al] in
theorem highD_unique {c3 : Finset (Ga × De)} {c0 : Finset (De × Al)} (h3 : IsChain' c3)
    {a : Al} {g g' : Ga} (hg : HighD c3 c0 a g) (hg' : HighD c3 c0 a g') : g = g' := by
  obtain ⟨d, d0, hd, hhigh, hd0, hd0a⟩ := hg
  obtain ⟨d', d0', hd', hhigh', hd0', hd0a'⟩ := hg'
  rcases lt_trichotomy g g' with h | h | h
  · exact absurd (hhigh d0' hd0a') (not_lt.mpr (chain_blocks_fst h3 hd hd0' h))
  · exact h
  · exact absurd (hhigh' d0 hd0a) (not_lt.mpr (chain_blocks_fst h3 hd' hd0 h))

omit [LinearOrder Ga] in
/-- A gamma carrying a cycle through `a` without being full straddles one of
the four ends of `a`'s two runs. -/
theorem edge_cases {c1 : Finset (Al × Be)} {c2 : Finset (Be × Ga)} {c3 : Finset (Ga × De)}
    {c0 : Finset (De × Al)} (h1 : IsChain' c1) (h0 : IsChain' c0)
    (hsemi2 : ∀ b g, (b, g) ∈ c2 → ∃ a', (a', b) ∈ c1)
    (hsemi3 : ∀ g d, (g, d) ∈ c3 → ∃ a', (d, a') ∈ c0) {a : Al} {g : Ga}
    (hc : HasCycle c1 c2 c3 c0 a g) (hf : ¬ Full c1 c2 c3 c0 a g) :
    LowB c1 c2 a g ∨ HighB c1 c2 a g ∨ LowD c3 c0 a g ∨ HighD c3 c0 a g := by
  obtain ⟨b0, d0, hab0, hb0g, hgd0, hd0a⟩ := hc
  rcases not_and_or.mp hf with hf | hf
  · obtain ⟨b, hb⟩ := not_forall.mp hf
    obtain ⟨hbg, hab⟩ := not_imp.mp hb
    obtain ⟨a', ha'⟩ := hsemi2 b g hbg
    have hne : a' ≠ a := fun h => hab (h ▸ ha')
    rcases h1 _ ha' _ hab0 with ⟨ha1, -⟩ | ⟨ha1, -⟩
    · left
      refine ⟨b, b0, hbg, fun b1 hab1 => ?_, hb0g, hab0⟩
      rcases h1 _ ha' _ hab1 with ⟨-, hb1⟩ | ⟨ha2, -⟩
      · exact lt_of_le_of_ne hb1 (fun h => hab (h ▸ hab1))
      · exact absurd (le_antisymm ha1 ha2) hne
    · right; left
      refine ⟨b, b0, hbg, fun b1 hab1 => ?_, hb0g, hab0⟩
      rcases h1 _ ha' _ hab1 with ⟨ha2, -⟩ | ⟨-, hb1⟩
      · exact absurd (le_antisymm ha2 ha1) hne
      · exact lt_of_le_of_ne hb1 (fun h => hab (h ▸ hab1))
  · obtain ⟨d, hd⟩ := not_forall.mp hf
    obtain ⟨hgd, hda⟩ := not_imp.mp hd
    obtain ⟨a', ha'⟩ := hsemi3 g d hgd
    have hne : a' ≠ a := fun h => hda (h ▸ ha')
    rcases h0 _ ha' _ hd0a with ⟨-, ha1⟩ | ⟨-, ha1⟩
    · right; right; left
      refine ⟨d, d0, hgd, fun d1 hd1a => ?_, hgd0, hd0a⟩
      rcases h0 _ ha' _ hd1a with ⟨hdd1, -⟩ | ⟨-, ha2⟩
      · exact lt_of_le_of_ne hdd1 (fun h => hda (h ▸ hd1a))
      · exact absurd (le_antisymm ha1 ha2) hne
    · right; right; right
      refine ⟨d, d0, hgd, fun d1 hd1a => ?_, hgd0, hd0a⟩
      rcases h0 _ ha' _ hd1a with ⟨-, ha2⟩ | ⟨hd1d, -⟩
      · exact absurd (le_antisymm ha2 ha1) hne
      · exact lt_of_le_of_ne hd1d (fun h => hda (h ▸ hd1a))

/-- At most four gammas carry a cycle through `a` without being full for
it. -/
theorem edge_card_le_four {c1 : Finset (Al × Be)} {c2 : Finset (Be × Ga)}
    {c3 : Finset (Ga × De)} {c0 : Finset (De × Al)} (h1 : IsChain' c1) (h2 : IsChain' c2)
    (h3 : IsChain' c3) (h0 : IsChain' c0) (hsemi2 : ∀ b g, (b, g) ∈ c2 → ∃ a', (a', b) ∈ c1)
    (hsemi3 : ∀ g d, (g, d) ∈ c3 → ∃ a', (d, a') ∈ c0) (a : Al) (Γs : Finset Ga) :
    (edgeSet c1 c2 c3 c0 a Γs).card ≤ 4 := by
  classical
  have hsub : edgeSet c1 c2 c3 c0 a Γs ⊆ ((Γs.filter (LowB c1 c2 a) ∪
      Γs.filter (HighB c1 c2 a)) ∪ Γs.filter (LowD c3 c0 a)) ∪ Γs.filter (HighD c3 c0 a) := by
    intro g hg
    unfold edgeSet at hg
    obtain ⟨hgΓ, hc, hf⟩ := Finset.mem_filter.mp hg
    simp only [Finset.mem_union, Finset.mem_filter]
    rcases edge_cases h1 h0 hsemi2 hsemi3 hc hf with h | h | h | h
    · exact Or.inl (Or.inl (Or.inl ⟨hgΓ, h⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨hgΓ, h⟩))
    · exact Or.inl (Or.inr ⟨hgΓ, h⟩)
    · exact Or.inr ⟨hgΓ, h⟩
  have e1 : (Γs.filter (LowB c1 c2 a)).card ≤ 1 := Finset.card_le_one.mpr
    (fun x hx y hy => lowB_unique h2 (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
  have e2 : (Γs.filter (HighB c1 c2 a)).card ≤ 1 := Finset.card_le_one.mpr
    (fun x hx y hy => highB_unique h2 (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
  have e3 : (Γs.filter (LowD c3 c0 a)).card ≤ 1 := Finset.card_le_one.mpr
    (fun x hx y hy => lowD_unique h3 (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
  have e4 : (Γs.filter (HighD c3 c0 a)).card ≤ 1 := Finset.card_le_one.mpr
    (fun x hx y hy => highD_unique h3 (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
  have u1 := Finset.card_union_le (Γs.filter (LowB c1 c2 a)) (Γs.filter (HighB c1 c2 a))
  have u2 := Finset.card_union_le (Γs.filter (LowB c1 c2 a) ∪ Γs.filter (HighB c1 c2 a))
    (Γs.filter (LowD c3 c0 a))
  have u3 := Finset.card_union_le ((Γs.filter (LowB c1 c2 a) ∪ Γs.filter (HighB c1 c2 a)) ∪
    Γs.filter (LowD c3 c0 a)) (Γs.filter (HighD c3 c0 a))
  have := Finset.card_le_card hsub
  omega

/-- Full gammas are convex: a gamma between two full ones is full. -/
theorem full_convex {c1 : Finset (Al × Be)} {c2 : Finset (Be × Ga)} {c3 : Finset (Ga × De)}
    {c0 : Finset (De × Al)} (h1 : IsChain' c1) (h2 : IsChain' c2) (h3 : IsChain' c3)
    (h0 : IsChain' c0) (hsemi2 : ∀ b g, (b, g) ∈ c2 → ∃ a', (a', b) ∈ c1)
    (hsemi3 : ∀ g d, (g, d) ∈ c3 → ∃ a', (d, a') ∈ c0) {a : Al} {g g' g'' : Ga}
    (hb : ∃ b, (b, g) ∈ c2) (hd : ∃ d, (g, d) ∈ c3) (hb'' : ∃ b, (b, g'') ∈ c2)
    (hd'' : ∃ d, (g'', d) ∈ c3) (hgg' : g < g') (hg'g'' : g' < g'')
    (hf : Full c1 c2 c3 c0 a g) (hf'' : Full c1 c2 c3 c0 a g'') : Full c1 c2 c3 c0 a g' := by
  obtain ⟨b, hb⟩ := hb
  obtain ⟨d, hd⟩ := hd
  obtain ⟨b'', hb''⟩ := hb''
  obtain ⟨d'', hd''⟩ := hd''
  refine ⟨fun b' hb' => ?_, fun d' hd' => ?_⟩
  · obtain ⟨a', ha'⟩ := hsemi2 b' g' hb'
    exact chain_run_interval h1 (hf.1 b hb) (hf''.1 b'' hb'') (chain_blocks h2 hb hb' hgg')
      (chain_blocks h2 hb' hb'' hg'g'') ha'
  · obtain ⟨a', ha'⟩ := hsemi3 g' d' hd'
    exact chain_inrun_interval h0 (hf.2 d hd) (hf''.2 d'' hd'') (chain_blocks_fst h3 hd hd' hgg')
      (chain_blocks_fst h3 hd' hd'' hg'g'') ha'

open Classical in
/-- The full gammas of `a` sit at a contiguous run of positions in the gamma
list. -/
theorem full_run {c1 : Finset (Al × Be)} {c2 : Finset (Be × Ga)} {c3 : Finset (Ga × De)}
    {c0 : Finset (De × Al)} (h1 : IsChain' c1) (h2 : IsChain' c2) (h3 : IsChain' c3)
    (h0 : IsChain' c0) (hsemi2 : ∀ b g, (b, g) ∈ c2 → ∃ a', (a', b) ∈ c1)
    (hsemi3 : ∀ g d, (g, d) ∈ c3 → ∃ a', (d, a') ∈ c0) (a : Al) (Γs : Finset Ga)
    (hΓ : ∀ g ∈ Γs, (∃ b, (b, g) ∈ c2) ∧ ∃ d, (g, d) ∈ c3) :
    ∃ l r, l ≤ r ∧ r ≤ Γs.card ∧
      (Γs.filter (Full c1 c2 c3 c0 a)).image (pos Γs) = Finset.Ico l r := by
  apply convex_positions
  intro x hx y _ z hz hxy hyz hPx hPz
  rcases lt_or_eq_of_le hxy with hxy' | rfl
  · rcases lt_or_eq_of_le hyz with hyz' | rfl
    · exact full_convex h1 h2 h3 h0 hsemi2 hsemi3 (hΓ x hx).1 (hΓ x hx).2 (hΓ z hz).1
        (hΓ z hz).2 hxy' hyz' hPx hPz
    · exact hPz
  · exact hPx

/-- An edge gamma's betas in `a`'s run sit at a contiguous run of positions in
its beta list. -/
theorem beta_run {c1 : Finset (Al × Be)} {c2 : Finset (Be × Ga)} (h1 : IsChain' c1)
    (hsemi2 : ∀ b g, (b, g) ∈ c2 → ∃ a', (a', b) ∈ c1) (a : Al) (g : Ga) :
    ∃ l r, l ≤ r ∧ r ≤ (betasOf c2 g).card ∧
      ((betasOf c2 g).filter (fun b => (a, b) ∈ c1)).image (pos (betasOf c2 g)) =
        Finset.Ico l r := by
  apply convex_positions
  intro x _ y hy z _ hxy hyz hPx hPz
  obtain ⟨a', ha'⟩ := hsemi2 y g (mem_betasOf.mp hy)
  exact chain_run_interval h1 hPx hPz hxy hyz ha'

/-- An edge gamma's deltas in `a`'s in-run sit at a contiguous run of
positions in its delta list. -/
theorem delta_run {c3 : Finset (Ga × De)} {c0 : Finset (De × Al)} (h0 : IsChain' c0)
    (hsemi3 : ∀ g d, (g, d) ∈ c3 → ∃ a', (d, a') ∈ c0) (a : Al) (g : Ga) :
    ∃ l r, l ≤ r ∧ r ≤ (deltasOf c3 g).card ∧
      ((deltasOf c3 g).filter (fun d => (d, a) ∈ c0)).image (pos (deltasOf c3 g)) =
        Finset.Ico l r := by
  apply convex_positions
  intro x _ y hy z _ hxy hyz hPx hPz
  obtain ⟨a', ha'⟩ := hsemi3 g y (mem_deltasOf.mp hy)
  exact chain_inrun_interval h0 hPx hPz hxy hyz ha'

/-- The cycles through `a` and `g` are the betas of `g` in `a`'s run times
the deltas of `g` in `a`'s in-run, and for a full gamma its whole block. -/
theorem cycles_at {c1 : Finset (Al × Be)} {c2 : Finset (Be × Ga)} {c3 : Finset (Ga × De)}
    {c0 : Finset (De × Al)} (a : Al) (g : Ga) (b : Be) (d : De) :
    ((a, b) ∈ c1 ∧ (b, g) ∈ c2 ∧ (g, d) ∈ c3 ∧ (d, a) ∈ c0) ↔
      (b ∈ (betasOf c2 g).filter (fun b => (a, b) ∈ c1) ∧
        d ∈ (deltasOf c3 g).filter (fun d => (d, a) ∈ c0)) := by
  rw [Finset.mem_filter, Finset.mem_filter, mem_betasOf, mem_deltasOf]
  tauto

omit [LinearOrder Al] [LinearOrder Be] [LinearOrder Ga] [LinearOrder De] in
/-- Every path through a full gamma closes a cycle through `a`. -/
theorem full_block {c1 : Finset (Al × Be)} {c2 : Finset (Be × Ga)} {c3 : Finset (Ga × De)}
    {c0 : Finset (De × Al)} {a : Al} {g : Ga} (hf : Full c1 c2 c3 c0 a g) {b : Be} {d : De}
    (hbg : (b, g) ∈ c2) (hgd : (g, d) ∈ c3) :
    (a, b) ∈ c1 ∧ (b, g) ∈ c2 ∧ (g, d) ∈ c3 ∧ (d, a) ∈ c0 :=
  ⟨hf.1 b hbg, hbg, hgd, hf.2 d hgd⟩

lemma card_betasOf_le (c2 : Finset (Be × Ga)) (g : Ga) : (betasOf c2 g).card ≤ c2.card :=
  le_trans Finset.card_image_le (Finset.card_filter_le _ _)

lemma card_deltasOf_le (c3 : Finset (Ga × De)) (g : Ga) : (deltasOf c3 g).card ≤ c3.card :=
  le_trans Finset.card_image_le (Finset.card_filter_le _ _)

omit [LinearOrder Be] [LinearOrder De] in
lemma card_gammas_le (c2 : Finset (Be × Ga)) (c3 : Finset (Ga × De)) :
    (gammas c2 c3).card ≤ c2.card :=
  le_trans (Finset.card_le_card Finset.inter_subset_left) Finset.card_image_le

omit [LinearOrder Be] [LinearOrder De] in
lemma card_alphas_le (c1 : Finset (Al × Be)) (c0 : Finset (De × Al)) :
    (alphas c1 c0).card ≤ c1.card :=
  le_trans (Finset.card_le_card Finset.inter_subset_left) Finset.card_image_le

/-- The betas of distinct gammas are disjoint, so they number at most
`|c2|`. -/
lemma sum_betas_le (c2 : Finset (Be × Ga)) (Γs : Finset Ga) :
    ∑ g ∈ Γs, (betasOf c2 g).card ≤ c2.card := by
  calc ∑ g ∈ Γs, (betasOf c2 g).card ≤ ∑ g ∈ Γs, (c2.filter (fun e => e.2 = g)).card :=
        Finset.sum_le_sum (fun g _ => Finset.card_image_le)
    _ = (Γs.biUnion (fun g => c2.filter (fun e => e.2 = g))).card := by
        rw [Finset.card_biUnion]
        intro g _ g' _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro e he he'
        exact hne ((Finset.mem_filter.mp he).2.symm.trans (Finset.mem_filter.mp he').2)
    _ ≤ c2.card := Finset.card_le_card
        (Finset.biUnion_subset.mpr (fun g _ => Finset.filter_subset _ _))

/-- The deltas of distinct gammas are disjoint, so they number at most
`|c3|`. -/
lemma sum_deltas_le (c3 : Finset (Ga × De)) (Γs : Finset Ga) :
    ∑ g ∈ Γs, (deltasOf c3 g).card ≤ c3.card := by
  calc ∑ g ∈ Γs, (deltasOf c3 g).card ≤ ∑ g ∈ Γs, (c3.filter (fun e => e.1 = g)).card :=
        Finset.sum_le_sum (fun g _ => Finset.card_image_le)
    _ = (Γs.biUnion (fun g => c3.filter (fun e => e.1 = g))).card := by
        rw [Finset.card_biUnion]
        intro g _ g' _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro e he he'
        exact hne ((Finset.mem_filter.mp he).2.symm.trans (Finset.mem_filter.mp he').2)
    _ ≤ c3.card := Finset.card_le_card
        (Finset.biUnion_subset.mpr (fun g _ => Finset.filter_subset _ _))

/-- The DAG's size as `Dag` counts it in `square_chain_dag`, a node per atom,
union and product and an edge per child, given the Pyramid nodes `S a` that
read alpha `a`'s full gammas and `Sb a g`, `Sd a g` that read gamma `g`'s
betas in `a`'s run and deltas in `a`'s in-run: the atoms of the betas, deltas
and gammas; three per internal position of each gamma's two Pyramids and of
the gamma Pyramid, and four per gamma for its block's product; per alpha one
union over its span's nodes, per edge gamma a product of its two read unions
and its atom, the union of the parts, the alpha's atom and its product; and
the union over the alphas. Each union is charged one plus its children, at
least what `Dag` counts. -/
noncomputable def dagCharge (c1 : Finset (Al × Be)) (c2 : Finset (Be × Ga))
    (c3 : Finset (Ga × De)) (c0 : Finset (De × Al)) (S : Al → Finset (ℕ × ℕ))
    (Sb Sd : Al → Ga → Finset (ℕ × ℕ)) : ℕ :=
  (∑ g ∈ gammas c2 c3, ((betasOf c2 g).card + (deltasOf c3 g).card + 1)) +
  (∑ g ∈ gammas c2 c3, (3 * (2 ^ Nat.clog 2 (betasOf c2 g).card - 1) +
      3 * (2 ^ Nat.clog 2 (deltasOf c3 g).card - 1))) +
  (4 * (gammas c2 c3).card + 3 * (2 ^ Nat.clog 2 (gammas c2 c3).card - 1)) +
  (∑ a ∈ alphas c1 c0, ((1 + (S a).card) +
      (∑ g ∈ edgeSet c1 c2 c3 c0 a (gammas c2 c3),
        ((1 + (Sb a g).card) + (1 + (Sd a g).card) + 4)) +
      (2 + (edgeSet c1 c2 c3 c0 a (gammas c2 c3)).card) + 4)) +
  (1 + (alphas c1 c0).card)

/-- With every span read in at most `2 ⌈log2 n⌉ + 1` nodes, the DAG is at
most `1 + 70 N + 18 N ⌈log2 N⌉`. -/
theorem dag_charge_le {c1 : Finset (Al × Be)} {c2 : Finset (Be × Ga)}
    {c3 : Finset (Ga × De)} {c0 : Finset (De × Al)} (h1 : IsChain' c1) (h2 : IsChain' c2)
    (h3 : IsChain' c3) (h0 : IsChain' c0) (hsemi2 : ∀ b g, (b, g) ∈ c2 → ∃ a', (a', b) ∈ c1)
    (hsemi3 : ∀ g d, (g, d) ∈ c3 → ∃ a', (d, a') ∈ c0) (S : Al → Finset (ℕ × ℕ))
    (Sb Sd : Al → Ga → Finset (ℕ × ℕ))
    (hS : ∀ a, (S a).card ≤ 2 * Nat.clog 2 (gammas c2 c3).card + 1)
    (hSb : ∀ a g, (Sb a g).card ≤ 2 * Nat.clog 2 (betasOf c2 g).card + 1)
    (hSd : ∀ a g, (Sd a g).card ≤ 2 * Nat.clog 2 (deltasOf c3 g).card + 1)
    (N : ℕ) (hN1 : c1.card ≤ N) (hN2 : c2.card ≤ N) (hN3 : c3.card ≤ N) :
    dagCharge c1 c2 c3 c0 S Sb Sd ≤ 1 + 70 * N + 18 * (N * Nat.clog 2 N) := by
  have sb := sum_betas_le c2 (gammas c2 c3)
  have sd := sum_deltas_le c3 (gammas c2 c3)
  have sg := card_gammas_le c2 c3
  have sa := card_alphas_le c1 c0
  have p1 : ∑ g ∈ gammas c2 c3, (3 * (2 ^ Nat.clog 2 (betasOf c2 g).card - 1) +
      3 * (2 ^ Nat.clog 2 (deltasOf c3 g).card - 1)) ≤
      6 * ∑ g ∈ gammas c2 c3, (betasOf c2 g).card +
        6 * ∑ g ∈ gammas c2 c3, (deltasOf c3 g).card := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun g _ => by
      have := pyr_build_le (betasOf c2 g).card
      have := pyr_build_le (deltasOf c3 g).card
      omega)
  have p0 : ∑ g ∈ gammas c2 c3, ((betasOf c2 g).card + (deltasOf c3 g).card + 1) =
      ∑ g ∈ gammas c2 c3, (betasOf c2 g).card + ∑ g ∈ gammas c2 c3, (deltasOf c3 g).card +
        (gammas c2 c3).card := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.card_eq_sum_ones]
  have pg := pyr_build_le (gammas c2 c3).card
  have hlog : ∀ n, n ≤ N → Nat.clog 2 n ≤ Nat.clog 2 N := fun n hn => Nat.clog_mono_right 2 hn
  have pa : ∀ a ∈ alphas c1 c0, ((1 + (S a).card) +
      (∑ g ∈ edgeSet c1 c2 c3 c0 a (gammas c2 c3),
        ((1 + (Sb a g).card) + (1 + (Sd a g).card) + 4)) +
      (2 + (edgeSet c1 c2 c3 c0 a (gammas c2 c3)).card) + 4) ≤ 44 + 18 * Nat.clog 2 N := by
    intro a _
    have hE := edge_card_le_four h1 h2 h3 h0 hsemi2 hsemi3 a (gammas c2 c3)
    have hSa : (S a).card ≤ 2 * Nat.clog 2 N + 1 := by
      have := hS a
      have := hlog _ (le_trans sg hN2)
      omega
    have hsum := Finset.sum_le_card_nsmul (edgeSet c1 c2 c3 c0 a (gammas c2 c3))
      (fun g => (1 + (Sb a g).card) + (1 + (Sd a g).card) + 4) (8 + 4 * Nat.clog 2 N)
      (fun g _ => by
        have hb := hSb a g
        have hd := hSd a g
        have := hlog _ (le_trans (card_betasOf_le c2 g) hN2)
        have := hlog _ (le_trans (card_deltasOf_le c3 g) hN3)
        omega)
    rw [smul_eq_mul] at hsum
    have hEL : (edgeSet c1 c2 c3 c0 a (gammas c2 c3)).card * (8 + 4 * Nat.clog 2 N) ≤
        4 * (8 + 4 * Nat.clog 2 N) := Nat.mul_le_mul_right _ hE
    omega
  have hA := Finset.sum_le_card_nsmul (alphas c1 c0) _ (44 + 18 * Nat.clog 2 N) pa
  rw [smul_eq_mul] at hA
  have hAN : (alphas c1 c0).card * (44 + 18 * Nat.clog 2 N) ≤ N * (44 + 18 * Nat.clog 2 N) :=
    Nat.mul_le_mul_right _ (le_trans sa hN1)
  have e1 : N * (44 + 18 * Nat.clog 2 N) = 44 * N + 18 * (N * Nat.clog 2 N) := by ring
  unfold dagCharge
  rw [p0]
  omega

open Classical in
/-- The width-1 square's shared DAG: after the semijoin, each alpha's full
gammas sit at one contiguous run of positions in the gamma list, read once by
at most `2 ⌈log2 n⌉ + 1` Pyramid nodes, and each gamma's betas in the alpha's
run and deltas in its in-run at contiguous runs of its lists, read the same
way; at most four gammas are read through their lists (`edge_card_le_four`),
and the DAG so built is at most `1 + 70 N + 18 N ⌈log2 N⌉`. -/
theorem square_dag_size {c1 : Finset (Al × Be)} {c2 : Finset (Be × Ga)}
    {c3 : Finset (Ga × De)} {c0 : Finset (De × Al)} (h1 : IsChain' c1) (h2 : IsChain' c2)
    (h3 : IsChain' c3) (h0 : IsChain' c0) (hsemi2 : ∀ b g, (b, g) ∈ c2 → ∃ a', (a', b) ∈ c1)
    (hsemi3 : ∀ g d, (g, d) ∈ c3 → ∃ a', (d, a') ∈ c0) (N : ℕ) (hN1 : c1.card ≤ N)
    (hN2 : c2.card ≤ N) (hN3 : c3.card ≤ N) :
    ∃ (S : Al → Finset (ℕ × ℕ)) (Sb Sd : Al → Ga → Finset (ℕ × ℕ)),
      (∀ a, ∃ l r, Pyramid.Reads (S a) l r ∧
        ((gammas c2 c3).filter (Full c1 c2 c3 c0 a)).image (pos (gammas c2 c3)) =
          Finset.Ico l r) ∧
      (∀ a g, ∃ l r, Pyramid.Reads (Sb a g) l r ∧
        ((betasOf c2 g).filter (fun b => (a, b) ∈ c1)).image (pos (betasOf c2 g)) =
          Finset.Ico l r) ∧
      (∀ a g, ∃ l r, Pyramid.Reads (Sd a g) l r ∧
        ((deltasOf c3 g).filter (fun d => (d, a) ∈ c0)).image (pos (deltasOf c3 g)) =
          Finset.Ico l r) ∧
      dagCharge c1 c2 c3 c0 S Sb Sd ≤ 1 + 70 * N + 18 * (N * Nat.clog 2 N) := by
  have hS : ∀ a, ∃ T : Finset (ℕ × ℕ), (∃ l r, Pyramid.Reads T l r ∧
      ((gammas c2 c3).filter (Full c1 c2 c3 c0 a)).image (pos (gammas c2 c3)) =
        Finset.Ico l r) ∧ T.card ≤ 2 * Nat.clog 2 (gammas c2 c3).card + 1 := by
    intro a
    obtain ⟨l, r, hlr, hr, heq⟩ := full_run h1 h2 h3 h0 hsemi2 hsemi3 a (gammas c2 c3)
      (fun g hg => mem_gammas.mp hg)
    obtain ⟨T, hT, hc⟩ := read_span hlr hr
    exact ⟨T, ⟨l, r, hT, heq⟩, hc⟩
  have hSb : ∀ a g, ∃ T : Finset (ℕ × ℕ), (∃ l r, Pyramid.Reads T l r ∧
      ((betasOf c2 g).filter (fun b => (a, b) ∈ c1)).image (pos (betasOf c2 g)) =
        Finset.Ico l r) ∧ T.card ≤ 2 * Nat.clog 2 (betasOf c2 g).card + 1 := by
    intro a g
    obtain ⟨l, r, hlr, hr, heq⟩ := beta_run h1 hsemi2 a g
    obtain ⟨T, hT, hc⟩ := read_span hlr hr
    exact ⟨T, ⟨l, r, hT, heq⟩, hc⟩
  have hSd : ∀ a g, ∃ T : Finset (ℕ × ℕ), (∃ l r, Pyramid.Reads T l r ∧
      ((deltasOf c3 g).filter (fun d => (d, a) ∈ c0)).image (pos (deltasOf c3 g)) =
        Finset.Ico l r) ∧ T.card ≤ 2 * Nat.clog 2 (deltasOf c3 g).card + 1 := by
    intro a g
    obtain ⟨l, r, hlr, hr, heq⟩ := delta_run h0 hsemi3 a g
    obtain ⟨T, hT, hc⟩ := read_span hlr hr
    exact ⟨T, ⟨l, r, hT, heq⟩, hc⟩
  choose S hS1 hS2 using hS
  choose Sb hSb1 hSb2 using hSb
  choose Sd hSd1 hSd2 using hSd
  exact ⟨S, Sb, Sd, hS1, hSb1, hSd1,
    dag_charge_le h1 h2 h3 h0 hsemi2 hsemi3 S Sb Sd hS2 hSb2 hSd2 N hN1 hN2 hN3⟩

end Square

end SquareWidth1

end BaseMonoidLattice
