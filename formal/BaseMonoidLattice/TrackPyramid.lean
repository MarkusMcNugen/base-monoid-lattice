/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.EdgeExtension
public import BaseMonoidLattice.QueryRoute

/-!
# The k-track Pyramid: `O(log n)` joins on the spine plus the edge queries

`docs/MULTI_BASE_LATTICE.md`, "Keeping and routing across tracks": a k-track Pyramid keeps, for
each face that carries joint readings, a spine of joint values over the cuts aligned on that face
and each track's own Pyramid for the edge data, and a span costs `O(log n)` joins on the spine
plus the edge queries.

The face's shared letters `S` give its aligned cuts, each just after a shared letter. The spine
cuts the input at `n` of them: piece `seg j` ends at a shared letter (`Spine`), and the input
between aligned cuts `a ≤ b` is `segs seg a b`. The joint reading (`EdgeExtension.joint`) holds at
every aligned cut, so on the spine it is `1` on an empty span (`spine_one`) and obeys the Cut law
(`spine_cut`). The Pyramid keeps its values on the dyadic spans of the spine, and by `QueryRoute`
every span between aligned cuts is the join of at most `2 ⌈log2 n⌉` of them (`spine_route`). A
span that starts and ends inside intervals adds the open interval at each edge (`span_ext`): its
extended value is `span l (ψ s * v) r`, with `v` the spine value, `s` the shared letter closing
the left partial interval, and `l` and `r` the contents of the two partial intervals. Read through
each track's own reading, `l` and `r` are the single tracks' readings of their parts of the
partial intervals (`span_cost`), each a span of one track, which that track's own Pyramid reads in
at most `2 ⌈log2 n⌉` pieces (`QueryRoute.dyadic_route`).
-/

@[expose] public section

namespace BaseMonoidLattice

namespace TrackPyramid

open EdgeExtension EdgeExtension.Ext

/-- The input between aligned cuts `a` and `b`: the spine's pieces `a` to `b - 1`, in order. -/
def segs {α : Type*} (seg : ℕ → List α) (a b : ℕ) : List α :=
  ((List.range' a (b - a)).map seg).flatten

/-- Every piece of the spine ends at a shared letter. -/
def Spine {α : Type*} (S : Finset α) (seg : ℕ → List α) : Prop :=
  ∀ j, ∃ w s, s ∈ S ∧ seg j = w ++ [s]

theorem segs_self {α : Type*} (seg : ℕ → List α) (a : ℕ) : segs seg a a = [] := by
  simp [segs]

theorem segs_append {α : Type*} (seg : ℕ → List α) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    segs seg a c = segs seg a b ++ segs seg b c := by
  have e : List.range' a (c - a) = List.range' a (b - a) ++ List.range' (a + (b - a)) (c - b) := by
    rw [List.range'_append_1]
    congr 1
    omega
  unfold segs
  rw [e, show a + (b - a) = b by omega, List.map_append, List.flatten_append]

theorem segs_ends {α : Type*} {S : Finset α} {seg : ℕ → List α} (hsp : Spine S seg) {a b : ℕ}
    (hab : a < b) : ∃ w s, s ∈ S ∧ segs seg a b = w ++ [s] := by
  obtain ⟨w, s, hs, hw⟩ := hsp (b - 1)
  refine ⟨segs seg a (b - 1) ++ w, s, hs, ?_⟩
  rw [segs_append seg (show a ≤ b - 1 by omega) (show b - 1 ≤ b by omega)]
  have h1 : segs seg (b - 1) b = seg (b - 1) := by
    simp [segs, show b - (b - 1) = 1 by omega]
  rw [h1, hw, List.append_assoc]

variable {α B M : Type*} [DecidableEq α] [Monoid B] [Monoid M]
variable (S : Finset α) (β : α → B) (φ : B → M) (ψ : α → M)

/-- On the spine the joint reading is `1` on an empty span ... -/
theorem spine_one (hφ : φ 1 = 1) (seg : ℕ → List α) (a : ℕ) :
    joint S β φ ψ (segs seg a a) = 1 := by
  rw [segs_self]
  exact hφ

/-- ... and obeys the Cut law. -/
theorem spine_cut (hφ : φ 1 = 1) {seg : ℕ → List α} (hsp : Spine S seg) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    joint S β φ ψ (segs seg a c) =
      joint S β φ ψ (segs seg a b) * joint S β φ ψ (segs seg b c) := by
  rw [segs_append seg hab hbc]
  rcases Nat.eq_or_lt_of_le hab with rfl | hlt
  · rw [segs_self, List.nil_append, show joint S β φ ψ [] = 1 from hφ, one_mul]
  · obtain ⟨w, s, hs, hw⟩ := segs_ends hsp hlt
    rw [hw]
    exact joint_append_singleton S β φ ψ hφ hs w (segs seg b c)

/-- A span between aligned cuts is the join of at most `2 ⌈log2 n⌉` values the Pyramid keeps on
the spine: a route through Pyramid nodes alone. -/
theorem spine_route (hφ : φ 1 = 1) {seg : ℕ → List α} (hsp : Spine S seg) {n a b : ℕ}
    (hn : 2 ≤ n) (hab : a ≤ b) (hb : b ≤ n) :
    ∃ ps : List ℕ, QueryRoute.IsRoute ∅ a ps b ∧ ps.length ≤ 2 * Nat.clog 2 n ∧
      QueryRoute.routeVal (fun p q => joint S β φ ψ (segs seg p q)) a ps =
        joint S β φ ψ (segs seg a b) := by
  obtain ⟨ps, hps, hlen⟩ := QueryRoute.dyadic_route hn hab hb
  refine ⟨ps, hps, hlen, ?_⟩
  exact (QueryRoute.routeVal_eq (fun p q => joint S β φ ψ (segs seg p q))
    (fun p => spine_one S β φ ψ hφ seg p)
    (fun p q r hpq hqr => spine_cut S β φ ψ hφ hsp hpq hqr) (by simp) ps a b hps).1

/-- After a shared letter, a span that ends at an aligned cut closes into its joint value. -/
theorem ext_shared_aligned (hφ : φ 1 = 1) {s : α} (hs : s ∈ S) {W : List α}
    (hW : W = [] ∨ ∃ w s', s' ∈ S ∧ W = w ++ [s']) :
    ext S β φ ψ (s :: W) = span 1 (ψ s * joint S β φ ψ W) 1 := by
  rw [ext_cons]
  simp only [letter, hs, ↓reduceIte]
  rcases hW with rfl | ⟨w, s', hs', rfl⟩
  · rw [ext_nil, mul_one, show joint S β φ ψ [] = 1 from hφ, mul_one]
  · obtain ⟨l, x, h⟩ := ext_append_shared S β φ ψ hs' w
    rw [← read_ext, h, span_mul_span]
    change span 1 (ψ s * φ (1 * l) * x) 1 = span 1 (ψ s * (φ l * x * φ 1)) 1
    rw [one_mul, hφ, mul_one, mul_assoc]

/-- A span that starts and ends inside intervals: the open interval at each edge and, between
them, the shared letter closing the left one and the spine value. -/
theorem span_ext (hφ : φ 1 = 1) {seg : ℕ → List α} (hsp : Spine S seg) (L R : List α) {s : α}
    (hs : s ∈ S) (hL : ∀ x ∈ L, x ∉ S) (hR : ∀ x ∈ R, x ∉ S) (a b : ℕ) :
    ext S β φ ψ (L ++ s :: segs seg a b ++ R) =
      span (L.map β).prod (ψ s * joint S β φ ψ (segs seg a b)) (R.map β).prod := by
  have hW : segs seg a b = [] ∨ ∃ w s', s' ∈ S ∧ segs seg a b = w ++ [s'] := by
    rcases Nat.lt_or_ge a b with hlt | hge
    · exact Or.inr (segs_ends hsp hlt)
    · left
      simp [segs, show b - a = 0 by omega]
  rw [ext_append, ext_append, ext_edge S β φ ψ L hL, ext_edge S β φ ψ R hR,
    ext_shared_aligned S β φ ψ hφ hs hW, edge_mul_span, mul_one, span_mul_edge, one_mul]

/-- The k-track span: the join of at most `2 ⌈log2 n⌉` kept spine values along a route, and at
each edge the single tracks' readings of their parts of the partial interval. -/
theorem span_cost {ι : Type*} {N : ι → Type*} [∀ i, Monoid (N i)] (A : ι → Finset α)
    (σ : ∀ i, α → N i) (φ' : (∀ i, N i) → M) (hφ : φ' 1 = 1) {seg : ℕ → List α}
    (hsp : Spine S seg) (L R : List α) {s : α} (hs : s ∈ S) (hL : ∀ x ∈ L, x ∉ S)
    (hR : ∀ x ∈ R, x ∉ S) {n a b : ℕ} (hn : 2 ≤ n) (hab : a ≤ b) (hb : b ≤ n) :
    ∃ ps : List ℕ, QueryRoute.IsRoute ∅ a ps b ∧ ps.length ≤ 2 * Nat.clog 2 n ∧
      ext S (trackContent A σ) φ' ψ (L ++ s :: segs seg a b ++ R) =
        span (fun i => ((ProjectionLemma.proj A i L).map (σ i)).prod)
          (ψ s * QueryRoute.routeVal
            (fun p q => joint S (trackContent A σ) φ' ψ (segs seg p q)) a ps)
          (fun i => ((ProjectionLemma.proj A i R).map (σ i)).prod) := by
  obtain ⟨ps, hps, hlen, hval⟩ := spine_route S (trackContent A σ) φ' ψ hφ hsp hn hab hb
  refine ⟨ps, hps, hlen, ?_⟩
  rw [span_ext S (trackContent A σ) φ' ψ hφ hsp L R hs hL hR a b, hval, trackContent_prod,
    trackContent_prod]

end TrackPyramid

end BaseMonoidLattice
