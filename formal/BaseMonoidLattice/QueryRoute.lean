/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.Pyramid

/-!
# Routing a query through kept pieces

`docs/MULTI_BASE_LATTICE.md`, "Keeping and routing across tracks": every tiling of a span gives
the same value, so a kept span is a reusable piece whatever its extent, and planning a query is a
shortest path through the kept pieces; the one-base Pyramid query is the case with only
power-of-two pieces. A route from `l` to `r` lists its cut points after `l`, each step a piece:
a Pyramid node `[m 2^k, (m + 1) 2^k)` or a kept span (`Piece`, `IsRoute`), as `plan_route` in
`tools/multi_base/multi_base_pyramid.py` searches them.

Under the Cut law every route reads the span's value (`routeVal_eq`). A route through unit nodes
always exists (`exists_route`), so the shortest route is defined (`shortest`, `exists_shortest`)
and is never longer than any route (`shortest_le`): in particular than the Pyramid's dyadic
route, which a tiling by Pyramid nodes gives with one piece per node (`route_of_reads`), at most
`2 ⌈log2 n⌉` pieces over `n` leaves (`dyadic_route`, `shortest_le_log`). Keeping more spans never
lengthens it (`shortest_mono`), and a kept span is one piece (`shortest_kept`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace QueryRoute

/-- A piece from `p` to `q`: a Pyramid node `[m 2^k, (m + 1) 2^k)` or a kept span. -/
def Piece (K : Finset (ℕ × ℕ)) (p q : ℕ) : Prop :=
  (∃ k m, p = m * 2 ^ k ∧ q = (m + 1) * 2 ^ k) ∨ (p, q) ∈ K

/-- A route from `l` to `r`: its cut points after `l`, each step a piece. -/
def IsRoute (K : Finset (ℕ × ℕ)) : ℕ → List ℕ → ℕ → Prop
  | l, [], r => l = r
  | l, p :: ps, r => Piece K l p ∧ IsRoute K p ps r

/-- The value a route reads: its pieces' values joined in order. -/
def routeVal {M : Type*} [Monoid M] (val : ℕ → ℕ → M) : ℕ → List ℕ → M
  | _, [] => 1
  | l, p :: ps => val l p * routeVal val p ps

/-- A piece runs forward when every kept span does. -/
lemma piece_le {K : Finset (ℕ × ℕ)} (hK : ∀ s ∈ K, s.1 ≤ s.2) {p q : ℕ} (h : Piece K p q) :
    p ≤ q := by
  rcases h with ⟨k, m, rfl, rfl⟩ | h
  · exact Nat.mul_le_mul_right _ (Nat.le_succ m)
  · exact hK _ h

/-- Under the Cut law every route reads the span's value. -/
theorem routeVal_eq {M : Type*} [Monoid M] (val : ℕ → ℕ → M) (hid : ∀ a, val a a = 1)
    (hcut : ∀ a b c, a ≤ b → b ≤ c → val a c = val a b * val b c)
    {K : Finset (ℕ × ℕ)} (hK : ∀ s ∈ K, s.1 ≤ s.2) :
    ∀ (ps : List ℕ) (l r : ℕ), IsRoute K l ps r → routeVal val l ps = val l r ∧ l ≤ r := by
  intro ps
  induction ps with
  | nil =>
    intro l r h
    have h' : l = r := h
    subst h'
    exact ⟨(hid l).symm, le_rfl⟩
  | cons p ps ih =>
    intro l r h
    obtain ⟨hp, hr⟩ := h
    obtain ⟨hv, hpr⟩ := ih p r hr
    have hlp := piece_le hK hp
    refine ⟨?_, le_trans hlp hpr⟩
    change val l p * routeVal val p ps = val l r
    rw [hv, hcut l p r hlp hpr]

/-- Unit nodes give a route from `l` to every `r ≥ l`. -/
theorem exists_route (K : Finset (ℕ × ℕ)) {l r : ℕ} (hlr : l ≤ r) :
    ∃ ps : List ℕ, IsRoute K l ps r := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlr
  clear hlr
  induction d generalizing l with
  | zero => exact ⟨[], (Nat.add_zero l).symm⟩
  | succ d ih =>
    obtain ⟨ps, hps⟩ := ih (l := l + 1)
    have e : l + 1 + d = l + (d + 1) := by ring
    rw [e] at hps
    exact ⟨(l + 1) :: ps, Or.inl ⟨0, l, by ring, by ring⟩, hps⟩

/-- The fewest pieces in a route from `l` to `r`. -/
noncomputable def shortest (K : Finset (ℕ × ℕ)) (l r : ℕ) : ℕ :=
  sInf {n | ∃ ps : List ℕ, IsRoute K l ps r ∧ ps.length = n}

/-- The shortest route is never longer than any route. -/
theorem shortest_le {K : Finset (ℕ × ℕ)} {l r : ℕ} {ps : List ℕ} (h : IsRoute K l ps r) :
    shortest K l r ≤ ps.length :=
  Nat.sInf_le ⟨ps, h, rfl⟩

theorem exists_shortest (K : Finset (ℕ × ℕ)) {l r : ℕ} (hlr : l ≤ r) :
    ∃ ps : List ℕ, IsRoute K l ps r ∧ ps.length = shortest K l r := by
  obtain ⟨ps, hps⟩ := exists_route K hlr
  exact Nat.sInf_mem (s := {n | ∃ ps : List ℕ, IsRoute K l ps r ∧ ps.length = n})
    ⟨ps.length, ps, hps, rfl⟩

/-- A kept span is one piece. -/
theorem shortest_kept {K : Finset (ℕ × ℕ)} {l r : ℕ} (h : (l, r) ∈ K) (hlr : l < r) :
    shortest K l r = 1 := by
  apply le_antisymm
  · exact shortest_le (ps := [r]) ⟨Or.inr h, rfl⟩
  · obtain ⟨ps, hps, hlen⟩ := exists_shortest K hlr.le
    rw [← hlen]
    cases ps with
    | nil =>
      have : l = r := hps
      omega
    | cons p ps => simp

lemma piece_mono {K K' : Finset (ℕ × ℕ)} (hK : K ⊆ K') {p q : ℕ} (h : Piece K p q) :
    Piece K' p q :=
  h.imp id (fun h => hK h)

lemma isRoute_mono {K K' : Finset (ℕ × ℕ)} (hK : K ⊆ K') :
    ∀ (ps : List ℕ) (l r : ℕ), IsRoute K l ps r → IsRoute K' l ps r := by
  intro ps
  induction ps with
  | nil =>
    intro l r h
    exact h
  | cons p ps ih =>
    intro l r h
    exact ⟨piece_mono hK h.1, ih p r h.2⟩

/-- Keeping more spans never lengthens the shortest route. -/
theorem shortest_mono {K K' : Finset (ℕ × ℕ)} (hK : K ⊆ K') {l r : ℕ} (hlr : l ≤ r) :
    shortest K' l r ≤ shortest K l r := by
  obtain ⟨ps, hps, hlen⟩ := exists_shortest K hlr
  rw [← hlen]
  exact shortest_le (isRoute_mono hK ps l r hps)

/-- A tiling of `[l, r)` by Pyramid nodes is a route with one piece per node: the node holding
`l` starts there, and the rest tile the span after it. -/
theorem route_of_reads (K : Finset (ℕ × ℕ)) :
    ∀ (n : ℕ) (S : Finset (ℕ × ℕ)) (l r : ℕ), S.card = n → l ≤ r → Pyramid.Reads S l r →
      ∃ ps : List ℕ, IsRoute K l ps r ∧ ps.length = n := by
  intro n
  induction n with
  | zero =>
    intro S l r hS hlr hR
    have h := hR.2
    rw [Finset.card_eq_zero.mp hS, Finset.biUnion_empty] at h
    refine ⟨[], ?_, rfl⟩
    change l = r
    by_contra hne
    have hl : l ∈ Finset.Ico l r := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    rw [← h] at hl
    exact Finset.notMem_empty _ hl
  | succ n ih =>
    intro S l r hS hlr hR
    obtain ⟨b0, hb0⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
    have hP0 : 0 < 2 ^ b0.1 := Nat.two_pow_pos _
    have hlt : l < r := by
      have hx : b0.2 * 2 ^ b0.1 ∈ Pyramid.block b0 := by
        unfold Pyramid.block
        refine Finset.mem_Ico.mpr ⟨le_rfl, ?_⟩
        rw [Nat.add_mul, one_mul]
        omega
      have := Finset.mem_Ico.mp (Pyramid.subset_of_reads hR hb0 hx)
      omega
    have hl : l ∈ S.biUnion Pyramid.block := by
      rw [hR.2]
      exact Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩
    obtain ⟨b, hb, hlb⟩ := Finset.mem_biUnion.mp hl
    have hP : 0 < 2 ^ b.1 := Nat.two_pow_pos _
    have hsub := Pyramid.subset_of_reads hR hb
    have he : (b.2 + 1) * 2 ^ b.1 = b.2 * 2 ^ b.1 + 2 ^ b.1 := by ring
    have hlb' : b.2 * 2 ^ b.1 ≤ l ∧ l < b.2 * 2 ^ b.1 + 2 ^ b.1 := by
      unfold Pyramid.block at hlb
      rw [he] at hlb
      exact Finset.mem_Ico.mp hlb
    have hs : l ≤ b.2 * 2 ^ b.1 := by
      have hx : b.2 * 2 ^ b.1 ∈ Pyramid.block b := by
        unfold Pyramid.block
        rw [he]
        exact Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
      exact (Finset.mem_Ico.mp (hsub hx)).1
    have hq : b.2 * 2 ^ b.1 + 2 ^ b.1 ≤ r := by
      have hx : b.2 * 2 ^ b.1 + 2 ^ b.1 - 1 ∈ Pyramid.block b := by
        unfold Pyramid.block
        rw [he]
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have := (Finset.mem_Ico.mp (hsub hx)).2
      omega
    have hR' : Pyramid.Reads (S.erase b) (b.2 * 2 ^ b.1 + 2 ^ b.1) r := by
      refine ⟨hR.1.subset (Finset.coe_subset.mpr (Finset.erase_subset b S)), ?_⟩
      ext x
      rw [Finset.mem_biUnion, Finset.mem_Ico]
      constructor
      · rintro ⟨b', hb', hx⟩
        obtain ⟨hne, hb'S⟩ := Finset.mem_erase.mp hb'
        have hxr := Finset.mem_Ico.mp (Pyramid.subset_of_reads hR hb'S hx)
        have hdisj := hR.1 (Finset.mem_coe.mpr hb'S) (Finset.mem_coe.mpr hb) hne
        rw [Function.onFun, Finset.disjoint_left] at hdisj
        have hxb := hdisj hx
        unfold Pyramid.block at hxb
        rw [he, Finset.mem_Ico] at hxb
        omega
      · intro hx
        have hx' : x ∈ Finset.Ico l r := Finset.mem_Ico.mpr ⟨by omega, hx.2⟩
        rw [← hR.2] at hx'
        obtain ⟨b', hb'S, hxb'⟩ := Finset.mem_biUnion.mp hx'
        refine ⟨b', Finset.mem_erase.mpr ⟨?_, hb'S⟩, hxb'⟩
        rintro rfl
        unfold Pyramid.block at hxb'
        rw [he, Finset.mem_Ico] at hxb'
        omega
    obtain ⟨ps, hps, hlen⟩ := ih (S.erase b) (b.2 * 2 ^ b.1 + 2 ^ b.1) r
      (by rw [Finset.card_erase_of_mem hb]; omega) hq hR'
    have hstart : b.2 * 2 ^ b.1 = l := by omega
    refine ⟨(b.2 * 2 ^ b.1 + 2 ^ b.1) :: ps,
      ⟨Or.inl ⟨b.1, b.2, hstart.symm, he.symm⟩, hps⟩, ?_⟩
    simp [hlen]

/-- The Pyramid's dyadic route: over `n ≥ 2` leaves, a route through Pyramid nodes alone of at
most `2 ⌈log2 n⌉` pieces. -/
theorem dyadic_route {n l r : ℕ} (hn : 2 ≤ n) (hlr : l ≤ r) (hr : r ≤ n) :
    ∃ ps : List ℕ, IsRoute ∅ l ps r ∧ ps.length ≤ 2 * Nat.clog 2 n := by
  obtain ⟨S, hS, hc⟩ := Pyramid.pyramid_span_log hn hlr hr
  obtain ⟨ps, hps, hlen⟩ := route_of_reads ∅ S.card S l r rfl hlr hS
  refine ⟨ps, hps, ?_⟩
  rw [hlen]
  exact hc

/-- The shortest route through kept pieces is never longer than the dyadic route. -/
theorem shortest_le_log (K : Finset (ℕ × ℕ)) {n l r : ℕ} (hn : 2 ≤ n) (hlr : l ≤ r)
    (hr : r ≤ n) : shortest K l r ≤ 2 * Nat.clog 2 n := by
  obtain ⟨ps, hps, hlen⟩ := dyadic_route hn hlr hr
  exact le_trans (shortest_le (isRoute_mono (Finset.empty_subset K) ps l r hps)) hlen

end QueryRoute

end BaseMonoidLattice
