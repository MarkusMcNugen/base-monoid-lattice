/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.FatThin

/-!
# Lemma E (fat forward starts)

`docs/MULTI_BASE_LATTICE.md`, appendix. The six domains are the values of
`dom : V → ZMod 6`; a tuple leads from domain `i` to domain `i + 1`, and
tuples whose first values share a domain share a relation index. `FF2 v`
holds the values
reached by live paths `v, y1, y2` whose first tuple is fat at `v`. Lemma E:
the sum over `v` and over `y2 ∈ FF2 v` of `y2`'s live out-degree is at
most `4 w^2 N`.

The proof is the document's charging. Witness each pair `(v, y2)` by the
chain `c` of `(v, y1)` and the chain `c'` of `(y1, y2)`, and let `M` be the
values whose fat out-run in `c` reaches `y2` through `c'`. When `v` is the
least or the greatest value of `M`, the pair is charged `y2`'s out-degree:
at most two values per `(y2, c, c')`, `2 w^2 N` in all. Otherwise values
of `M` lie below and above `v`; their runs bracket `v`'s run of two or more
values, so `y2`'s in-run in `c'` has two distinct values and the tuple
`(y1, y2)` is fat at `y2`. Being live, it shows `y2` unprocessed, so `y2`'s
out-degree is at most `d(y2) ≤ d(v)`. Two values `y2 < y2'` cannot both
have `v` in the middle for the same `(c, c')`: a value of `M(y2)` above `v`
and one of `M(y2')` below `v` would pin `v`'s run to one value. So `v` is
charged `d(v)` at most once per `(c, c')`, `2 w^2 N` in all.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

lemma zmod6_add_two_ne : ∀ x : ZMod 6, x + 1 + 1 ≠ x := by decide

/-- In a chain, a tuple with the smaller first value has the smaller or
equal second value. -/
lemma snd_le_of_fst_lt {α β : Type*} [LinearOrder α] [LinearOrder β] {C : Finset (α × β)}
    (hC : IsChain' C) {p q : α × β} (hp : p ∈ C) (hq : q ∈ C) (h : p.1 < q.1) : p.2 ≤ q.2 := by
  rcases hC p hp q hq with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact h2
  · exact absurd h1 (not_le.mpr h)

/-- In a chain, a tuple with the smaller second value has the smaller or
equal first value. -/
lemma fst_le_of_snd_lt {α β : Type*} [LinearOrder α] [LinearOrder β] {C : Finset (α × β)}
    (hC : IsChain' C) {p q : α × β} (hp : p ∈ C) (hq : q ∈ C) (h : p.2 < q.2) : p.1 ≤ q.1 := by
  rcases hC p hp q hq with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact h1
  · exact absurd h2 (not_le.mpr h)

/-- At most two members of a finite set are its least or its greatest. -/
lemma card_least_or_greatest_le_two {V : Type*} [LinearOrder V] (M : Finset V)
    [DecidablePred (fun v => (∀ u ∈ M, v ≤ u) ∨ (∀ u ∈ M, u ≤ v))] :
    (M.filter (fun v => (∀ u ∈ M, v ≤ u) ∨ (∀ u ∈ M, u ≤ v))).card ≤ 2 := by
  classical
  calc (M.filter (fun v => (∀ u ∈ M, v ≤ u) ∨ (∀ u ∈ M, u ≤ v))).card
      ≤ (M.filter (fun v => ∀ u ∈ M, v ≤ u) ∪ M.filter (fun v => ∀ u ∈ M, u ≤ v)).card := by
        apply Finset.card_le_card
        intro v hv
        obtain ⟨hvM, h⟩ := Finset.mem_filter.mp hv
        rcases h with h | h
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvM, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvM, h⟩)
    _ ≤ (M.filter (fun v => ∀ u ∈ M, v ≤ u)).card + (M.filter (fun v => ∀ u ∈ M, u ≤ v)).card :=
        Finset.card_union_le _ _
    _ ≤ 1 + 1 := by
        apply Nat.add_le_add
        · apply Finset.card_le_one.mpr
          intro a ha b hb
          obtain ⟨haM, ha'⟩ := Finset.mem_filter.mp ha
          obtain ⟨hbM, hb'⟩ := Finset.mem_filter.mp hb
          exact le_antisymm (ha' b hbM) (hb' a haM)
        · apply Finset.card_le_one.mpr
          intro a ha b hb
          obtain ⟨haM, ha'⟩ := Finset.mem_filter.mp ha
          obtain ⟨hbM, hb'⟩ := Finset.mem_filter.mp hb
          exact le_antisymm (hb' a haM) (ha' b hbM)

/-- A set whose fibres under `κ` have at most `m` members has at most
`|γ| m` members. -/
lemma card_le_of_fibers {β γ : Type*} [Fintype γ] [DecidableEq γ] (s : Finset β) (κ : β → γ)
    (m : ℕ) (h : ∀ c, (s.filter (fun p => κ p = c)).card ≤ m) :
    s.card ≤ Fintype.card γ * m := by
  rw [Finset.card_eq_sum_card_fiberwise (f := κ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  calc ∑ c ∈ (Finset.univ : Finset γ), (s.filter (fun p => κ p = c)).card
      ≤ ∑ _c ∈ (Finset.univ : Finset γ), m := Finset.sum_le_sum (fun c _ => h c)
    _ = Fintype.card γ * m := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- A sum of `f (g p)` whose fibres under `g` have at most `k` members is at
most `k` times the sum of `f`. -/
lemma sum_comp_le_of_fibers {β α : Type*} [Fintype α] [DecidableEq α] (s : Finset β)
    (g : β → α) (f : α → ℕ) (k : ℕ) (hfib : ∀ a, (s.filter (fun p => g p = a)).card ≤ k) :
    ∑ p ∈ s, f (g p) ≤ k * ∑ a, f a := by
  calc ∑ p ∈ s, f (g p) = ∑ a, ∑ p ∈ s.filter (fun p => g p = a), f (g p) :=
        (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
    _ = ∑ a, ∑ _p ∈ s.filter (fun p => g p = a), f a := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro p hp
        rw [(Finset.mem_filter.mp hp).2]
    _ = ∑ a, (s.filter (fun p => g p = a)).card * f a := by
        simp only [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ a, k * f a := Finset.sum_le_sum (fun a _ => Nat.mul_le_mul_right _ (hfib a))
    _ = k * ∑ a, f a := by rw [Finset.mul_sum]

namespace ChainGraph

variable {V : Type*} [LinearOrder V] {w : ℕ}
variable (G : ChainGraph V (ZMod 6) w)

/-- `v` has a fat out-run in chain `c` that reaches `y2` through chain `c'`. -/
def Meets (y2 : V) (c c' : Fin w) (v : V) : Prop :=
  ∃ y1, (v, y1) ∈ G.E ∧ G.chainOf (v, y1) = c ∧ G.FatOut (v, y1) ∧
    (y1, y2) ∈ G.E ∧ G.chainOf (y1, y2) = c'

section Domains

variable {G} {dom : V → ZMod 6} (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
include hdom

lemma dom_succ {x y : V} (h : (x, y) ∈ G.E) : dom y = dom x + 1 := hdom _ h

lemma dom_tail_eq {a b y : V} (ha : (a, y) ∈ G.E) (hb : (b, y) ∈ G.E) : dom a = dom b :=
  add_right_cancel ((hdom _ ha).symm.trans (hdom _ hb))

lemma dom_head_eq {x a b : V} (ha : (x, a) ∈ G.E) (hb : (x, b) ∈ G.E) : dom a = dom b :=
  (hdom _ ha).trans (hdom _ hb).symm

end Domains

/-- Middle values: if values of `M(y2, c, c')` lie below and above `v ∈ M`,
every tuple into `y2` in chain `c'` is fat at `y2`. -/
lemma fatIn_of_middle (dom : V → ZMod 6) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (hrel : ∀ e ∈ G.E, ∀ e' ∈ G.E, dom e.1 = dom e'.1 → G.rel e = G.rel e')
    {y2 : V} {c c' : Fin w} {v1 v vk : V}
    (h1 : G.Meets y2 c c' v1) (h : G.Meets y2 c c' v) (hk : G.Meets y2 c c' vk)
    (hv1 : v1 < v) (hvk : v < vk) {y1 : V}
    (hc' : G.chainOf (y1, y2) = c') : G.FatIn (y1, y2) := by
  obtain ⟨a1, ha1E, ha1c, _, ha1y, ha1c'⟩ := h1
  obtain ⟨b, hbE, hbc, ⟨e', he'E, he'1, he'2, he'c⟩, hby, _⟩ := h
  obtain ⟨ak, hakE, hakc, _, haky, hakc'⟩ := hk
  have hd1 : dom v1 = dom v := add_right_cancel ((dom_succ hdom ha1E).symm.trans
    ((dom_tail_eq hdom ha1y hby).trans (dom_succ hdom hbE)))
  have hdk : dom vk = dom v := add_right_cancel ((dom_succ hdom hakE).symm.trans
    ((dom_tail_eq hdom haky hby).trans (dom_succ hdom hbE)))
  have he'v : e'.1 = v := he'1
  have hC := G.isChain (G.rel (v, b)) c
  have p1 : (v1, a1) ∈ G.cls (G.rel (v, b)) c :=
    G.mem_cls.mpr ⟨ha1E, hrel _ ha1E _ hbE hd1, ha1c⟩
  have pb : (v, b) ∈ G.cls (G.rel (v, b)) c := G.mem_cls.mpr ⟨hbE, rfl, hbc⟩
  have pe : e' ∈ G.cls (G.rel (v, b)) c :=
    G.mem_cls.mpr ⟨he'E, hrel _ he'E _ hbE (congrArg dom he'v), he'c.trans hbc⟩
  have pk : (vk, ak) ∈ G.cls (G.rel (v, b)) c :=
    G.mem_cls.mpr ⟨hakE, hrel _ hakE _ hbE hdk, hakc⟩
  have hab : a1 ≤ b := snd_le_of_fst_lt hC p1 pb hv1
  have hae : a1 ≤ e'.2 := snd_le_of_fst_lt hC p1 pe (by rw [he'v]; exact hv1)
  have hbk : b ≤ ak := snd_le_of_fst_lt hC pb pk hvk
  have hek : e'.2 ≤ ak := snd_le_of_fst_lt hC pe pk (by rw [he'v]; exact hvk)
  have hne : e'.2 ≠ b := he'2
  have hlt : a1 < ak := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact lt_of_le_of_lt hae (lt_of_lt_of_le h hbk)
    · exact lt_of_le_of_lt hab (lt_of_lt_of_le h hek)
  by_cases hay : a1 = y1
  · refine ⟨(ak, y2), haky, rfl, ?_, hakc'.trans hc'.symm⟩
    intro heq
    have : ak = y1 := heq
    rw [this, ← hay] at hlt
    exact lt_irrefl _ hlt
  · exact ⟨(a1, y2), ha1y, rfl, hay, ha1c'.trans hc'.symm⟩

/-- Two values `y2 < y2'` never both have `v` in the middle for the same
chains: a value of `M(y2)` above `v` and one of `M(y2')` below `v` would
pin `v`'s fat run to one value. -/
lemma middle_unique (dom : V → ZMod 6) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (hrel : ∀ e ∈ G.E, ∀ e' ∈ G.E, dom e.1 = dom e'.1 → G.rel e = G.rel e')
    {v : V} {c c' : Fin w} {y2 y2' : V}
    (h : G.Meets y2 c c' v) (h' : G.Meets y2' c c' v) {vk : V} (hvk : v < vk)
    (hk : G.Meets y2 c c' vk) {v1 : V} (hv1 : v1 < v) (h1 : G.Meets y2' c c' v1)
    (hlt : y2 < y2') : False := by
  obtain ⟨b, hbE, hbc, ⟨e', he'E, he'1, he'2, he'c⟩, hby, _⟩ := h
  obtain ⟨b2, hb2E, _, _, hb2y, _⟩ := h'
  obtain ⟨ak, hakE, hakc, _, haky, hakc'⟩ := hk
  obtain ⟨d, hdE, hdc, _, hdy, hdc'⟩ := h1
  have hbb2 : dom b = dom b2 := dom_head_eq hdom hbE hb2E
  have hy : dom y2 = dom y2' :=
    (dom_succ hdom hby).trans ((congrArg (· + 1) hbb2).trans (dom_succ hdom hb2y).symm)
  have hakd : dom ak = dom d :=
    add_right_cancel ((dom_succ hdom haky).symm.trans (hy.trans (dom_succ hdom hdy)))
  have hdk : dom vk = dom v := add_right_cancel ((dom_succ hdom hakE).symm.trans
    ((dom_tail_eq hdom haky hby).trans (dom_succ hdom hbE)))
  have hd1 : dom v1 = dom v := add_right_cancel ((dom_succ hdom hdE).symm.trans
    ((dom_tail_eq hdom hdy hb2y).trans (dom_succ hdom hb2E)))
  have he'v : e'.1 = v := he'1
  have hC := G.isChain (G.rel (v, b)) c
  have p1 : (v1, d) ∈ G.cls (G.rel (v, b)) c := G.mem_cls.mpr ⟨hdE, hrel _ hdE _ hbE hd1, hdc⟩
  have pb : (v, b) ∈ G.cls (G.rel (v, b)) c := G.mem_cls.mpr ⟨hbE, rfl, hbc⟩
  have pe : e' ∈ G.cls (G.rel (v, b)) c :=
    G.mem_cls.mpr ⟨he'E, hrel _ he'E _ hbE (congrArg dom he'v), he'c.trans hbc⟩
  have pk : (vk, ak) ∈ G.cls (G.rel (v, b)) c :=
    G.mem_cls.mpr ⟨hakE, hrel _ hakE _ hbE hdk, hakc⟩
  have hdb : d ≤ b := snd_le_of_fst_lt hC p1 pb hv1
  have hde : d ≤ e'.2 := snd_le_of_fst_lt hC p1 pe (by rw [he'v]; exact hv1)
  have hbk : b ≤ ak := snd_le_of_fst_lt hC pb pk hvk
  have hek : e'.2 ≤ ak := snd_le_of_fst_lt hC pe pk (by rw [he'v]; exact hvk)
  have hC' := G.isChain (G.rel (ak, y2)) c'
  have q1 : (ak, y2) ∈ G.cls (G.rel (ak, y2)) c' := G.mem_cls.mpr ⟨haky, rfl, hakc'⟩
  have q2 : (d, y2') ∈ G.cls (G.rel (ak, y2)) c' :=
    G.mem_cls.mpr ⟨hdy, hrel _ hdy _ haky hakd.symm, hdc'⟩
  have hkd : ak ≤ d := fst_le_of_snd_lt hC' q1 q2 hlt
  have hne : e'.2 ≠ b := he'2
  exact hne (le_antisymm (le_trans hek (le_trans hkd hdb)) (le_trans hbk (le_trans hkd hde)))

variable [Fintype V]

/-- `FF2 v`: the values reached by live paths `v, y1, y2` whose first tuple
is fat at `v`. -/
noncomputable def FF2 (pos : V → ℕ) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter
    (fun y2 => ∃ y1, (v, y1) ∈ G.live pos v ∧ G.FatOut (v, y1) ∧ (y1, y2) ∈ G.live pos v)

lemma mem_FF2 {pos : V → ℕ} {v y2 : V} :
    y2 ∈ G.FF2 pos v ↔
      ∃ y1, (v, y1) ∈ G.live pos v ∧ G.FatOut (v, y1) ∧ (y1, y2) ∈ G.live pos v := by
  classical
  unfold FF2
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

set_option maxHeartbeats 2000000 in
-- elaborating this proof takes more than the default 200000 heartbeats
/-- Lemma E: over a processing order non-increasing in degree, the live
out-degrees of the fat forward two-step values sum to at most `4 w^2 N`. -/
theorem lemmaE (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u)
    (dom : V → ZMod 6) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (hrel : ∀ e ∈ G.E, ∀ e' ∈ G.E, dom e.1 = dom e'.1 → G.rel e = G.rel e') :
    ∑ v, ∑ y2 ∈ G.FF2 pos v, ((G.live pos v).filter (fun e => e.1 = y2)).card
      ≤ 4 * w ^ 2 * G.E.card := by
  classical
  have hW' : ∀ v y2, ∃ y1, y2 ∈ G.FF2 pos v →
      (v, y1) ∈ G.live pos v ∧ G.FatOut (v, y1) ∧ (y1, y2) ∈ G.live pos v := by
    intro v y2
    by_cases h : y2 ∈ G.FF2 pos v
    · obtain ⟨y1, hy1⟩ := G.mem_FF2.mp h
      exact ⟨y1, fun _ => hy1⟩
    · exact ⟨v, fun h' => absurd h' h⟩
  choose W hW using hW'
  obtain ⟨κ, hκ⟩ : ∃ κ : V → V → Fin w × Fin w,
      ∀ v y2, κ v y2 = (G.chainOf (v, W v y2), G.chainOf (W v y2, y2)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : V → Fin w × Fin w → Finset V,
      ∀ y2 cc u, u ∈ M y2 cc ↔ G.Meets y2 cc.1 cc.2 u :=
    ⟨fun y2 cc => Finset.univ.filter (fun u => G.Meets y2 cc.1 cc.2 u), fun y2 cc u => by simp⟩
  have hvM : ∀ v y2, y2 ∈ G.FF2 pos v → v ∈ M y2 (κ v y2) := by
    intro v y2 h
    obtain ⟨h1, h2, h3⟩ := hW v y2 h
    rw [hM, hκ]
    exact ⟨W v y2, G.live_subset pos v h1, rfl, h2, G.live_subset pos v h3, rfl⟩
  obtain ⟨End, hEnd⟩ : ∃ End : V → V → Prop, ∀ v y2,
      End v y2 ↔ ((∀ u ∈ M y2 (κ v y2), v ≤ u) ∨ (∀ u ∈ M y2 (κ v y2), u ≤ v)) :=
    ⟨_, fun _ _ => Iff.rfl⟩
  have hmid : ∀ v y2, ¬ End v y2 →
      (∃ u ∈ M y2 (κ v y2), u < v) ∧ (∃ u ∈ M y2 (κ v y2), v < u) := by
    intro v y2 hE
    rw [hEnd] at hE
    constructor
    · by_contra hno
      apply hE
      left
      intro u hu
      by_contra hlt
      exact hno ⟨u, hu, not_le.mp hlt⟩
    · by_contra hno
      apply hE
      right
      intro u hu
      by_contra hlt
      exact hno ⟨u, hu, not_le.mp hlt⟩
  -- the pairs `(v, y2)` with `y2 ∈ FF2 v`
  set S : Finset (V × V) := Finset.univ.filter (fun p : V × V => p.2 ∈ G.FF2 pos p.1) with hS
  have hpt : ∀ p ∈ S, ((G.live pos p.1).filter (fun e => e.1 = p.2)).card
      ≤ if End p.1 p.2 then G.outdeg p.2 else G.deg p.1 := by
    intro p hp
    have hFF : p.2 ∈ G.FF2 pos p.1 := (Finset.mem_filter.mp hp).2
    have hlo : ((G.live pos p.1).filter (fun e => e.1 = p.2)).card ≤ G.outdeg p.2 :=
      Finset.card_le_card (Finset.filter_subset_filter _ (G.live_subset pos p.1))
    by_cases hE : End p.1 p.2
    · simp only [hE, ↓reduceIte]
      exact hlo
    · simp only [hE, ↓reduceIte]
      obtain ⟨⟨u1, hu1, hu1v⟩, ⟨uk, huk, hvuk⟩⟩ := hmid p.1 p.2 hE
      obtain ⟨hl1, _, hl2⟩ := hW p.1 p.2 hFF
      have hmv := hvM p.1 p.2 hFF
      have hc' : G.chainOf (W p.1 p.2, p.2) = (κ p.1 p.2).2 := by rw [hκ]
      have hfin : G.FatIn (W p.1 p.2, p.2) :=
        G.fatIn_of_middle dom hdom hrel ((hM _ _ _).mp hu1) ((hM _ _ _).mp hmv)
          ((hM _ _ _).mp huk) hu1v hvuk hc'
      have hnotproc : ¬ pos p.2 < pos p.1 :=
        fun hlt => G.not_fat_of_live hl2 hlt (Or.inr ⟨rfl, hfin⟩)
      have hne : p.2 ≠ p.1 := by
        intro heq
        have e1 := dom_succ hdom (G.live_subset pos p.1 hl1)
        have e2 := dom_succ hdom (G.live_subset pos p.1 hl2)
        have h3 : dom p.2 = dom p.1 + 1 + 1 := e2.trans (congrArg (· + 1) e1)
        rw [heq] at h3
        exact zmod6_add_two_ne (dom p.1) h3.symm
      have hlt : pos p.1 < pos p.2 :=
        lt_of_le_of_ne (not_lt.mp hnotproc) (fun h => hne (hpos h).symm)
      have hdy : G.deg p.2 ≤ G.deg p.1 := hdeg p.1 p.2 hlt
      have hod : G.outdeg p.2 ≤ G.deg p.2 := Nat.le_add_right _ _
      omega
  -- end pairs: at most two per (y2, c, c')
  have hAfib : ∀ y2, ((S.filter (fun p => End p.1 p.2)).filter (fun p => p.2 = y2)).card
      ≤ 2 * (w * w) := by
    intro y2
    have := card_le_of_fibers ((S.filter (fun p => End p.1 p.2)).filter (fun p => p.2 = y2))
      (fun p => κ p.1 p.2) 2 (by
        intro cc
        refine le_trans ?_ (card_least_or_greatest_le_two (M y2 cc))
        apply Finset.card_le_card_of_injOn (fun p : V × V => p.1)
        · intro p hp
          have hp' := Finset.mem_coe.mp hp
          obtain ⟨hp1, hpc⟩ := Finset.mem_filter.mp hp'
          obtain ⟨hp2, hpy⟩ := Finset.mem_filter.mp hp1
          obtain ⟨hpS, hpE⟩ := Finset.mem_filter.mp hp2
          have hFF : p.2 ∈ G.FF2 pos p.1 := (Finset.mem_filter.mp hpS).2
          have hmem := hvM p.1 p.2 hFF
          have hE := (hEnd p.1 p.2).mp hpE
          rw [hpc, hpy] at hmem hE
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hmem, hE⟩)
        · intro p hp q hq hpq
          have hp' := Finset.mem_coe.mp hp
          have hq' := Finset.mem_coe.mp hq
          have hpy := (Finset.mem_filter.mp (Finset.mem_filter.mp hp').1).2
          have hqy := (Finset.mem_filter.mp (Finset.mem_filter.mp hq').1).2
          exact Prod.ext hpq (hpy.trans hqy.symm))
    rw [Fintype.card_prod, Fintype.card_fin] at this
    linarith
  -- middle pairs: at most one per (v, c, c')
  have hBfib : ∀ v, ((S.filter (fun p => ¬ End p.1 p.2)).filter (fun p => p.1 = v)).card
      ≤ 1 * (w * w) := by
    intro v
    have := card_le_of_fibers ((S.filter (fun p => ¬ End p.1 p.2)).filter (fun p => p.1 = v))
      (fun p => κ p.1 p.2) 1 (by
        intro cc
        apply Finset.card_le_one.mpr
        intro p hp q hq
        obtain ⟨hp1, hpc⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp2, hpv⟩ := Finset.mem_filter.mp hp1
        obtain ⟨hpS, hpE⟩ := Finset.mem_filter.mp hp2
        obtain ⟨hq1, hqc⟩ := Finset.mem_filter.mp hq
        obtain ⟨hq2, hqv⟩ := Finset.mem_filter.mp hq1
        obtain ⟨hqS, hqE⟩ := Finset.mem_filter.mp hq2
        have hpF : p.2 ∈ G.FF2 pos p.1 := (Finset.mem_filter.mp hpS).2
        have hqF : q.2 ∈ G.FF2 pos q.1 := (Finset.mem_filter.mp hqS).2
        have hpm := (hM _ _ _).mp (hvM p.1 p.2 hpF)
        have hqm := (hM _ _ _).mp (hvM q.1 q.2 hqF)
        obtain ⟨⟨pu1, hpu1, hpu1v⟩, ⟨puk, hpuk, hpvuk⟩⟩ := hmid p.1 p.2 hpE
        obtain ⟨⟨qu1, hqu1, hqu1v⟩, ⟨quk, hquk, hqvuk⟩⟩ := hmid q.1 q.2 hqE
        have hpc' : κ p.1 p.2 = cc := hpc
        have hqc' : κ q.1 q.2 = cc := hqc
        rw [hpc'] at hpm hpu1 hpuk
        rw [hqc'] at hqm hqu1 hquk
        rw [hpv] at hpm hpu1v hpvuk
        rw [hqv] at hqm hqu1v hqvuk
        have hpuk' := (hM _ _ _).mp hpuk
        have hpu1' := (hM _ _ _).mp hpu1
        have hquk' := (hM _ _ _).mp hquk
        have hqu1' := (hM _ _ _).mp hqu1
        rcases lt_trichotomy p.2 q.2 with hlt | heq | hgt
        · exact absurd (G.middle_unique dom hdom hrel hpm hqm hpvuk hpuk' hqu1v hqu1' hlt)
            not_false
        · exact Prod.ext (hpv.trans hqv.symm) heq
        · exact absurd (G.middle_unique dom hdom hrel hqm hpm hqvuk hquk' hpu1v hpu1' hgt)
            not_false)
    rw [Fintype.card_prod, Fintype.card_fin] at this
    linarith
  calc ∑ v, ∑ y2 ∈ G.FF2 pos v, ((G.live pos v).filter (fun e => e.1 = y2)).card
      = ∑ p ∈ S, ((G.live pos p.1).filter (fun e => e.1 = p.2)).card :=
        (Finset.sum_finset_product S Finset.univ (fun v => G.FF2 pos v)
          (fun p => by simp [hS])
          (f := fun p => ((G.live pos p.1).filter (fun e => e.1 = p.2)).card)).symm
    _ ≤ ∑ p ∈ S, (if End p.1 p.2 then G.outdeg p.2 else G.deg p.1) := Finset.sum_le_sum hpt
    _ = ∑ p ∈ S.filter (fun p => End p.1 p.2), G.outdeg p.2
          + ∑ p ∈ S.filter (fun p => ¬ End p.1 p.2), G.deg p.1 := Finset.sum_ite _ _
    _ ≤ 2 * (w * w) * ∑ y, G.outdeg y + 1 * (w * w) * ∑ x, G.deg x :=
        Nat.add_le_add
          (sum_comp_le_of_fibers _ Prod.snd G.outdeg _ hAfib)
          (sum_comp_le_of_fibers _ Prod.fst G.deg _ hBfib)
    _ = 4 * w ^ 2 * G.E.card := by
        rw [G.sum_outdeg, G.sum_deg]
        ring

end ChainGraph

end BaseMonoidLattice
