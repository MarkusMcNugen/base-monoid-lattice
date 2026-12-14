/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.LemmaE

/-!
# Lemma E for cycles of every length

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^⌈(k-2)/2⌉`. `LemmaE.lean` proves Lemma E for the hexagon's six domains; the frontier edges at
the end of a half of three tuples are exactly the sum it bounds. This file proves it over `k ≥ 3`
domains `ZMod k` and any relation names.

`FF2K v` holds the values reached by live paths `v, y1, y2` whose first tuple is fat at `v`. Lemma E
(`lemmaEK`): over a processing order non-increasing in degree, the sum over `v` and over
`y2 ∈ FF2K v` of `y2`'s live out-degree is at most `4 w^2 N`. The charging is `LemmaE.lean`'s: a
pair whose `v` is least or greatest among the values reaching `y2` through the same two chains is
charged `y2`'s out-degree, at most two per `(y2, c, c')`; otherwise the tuple into `y2` is fat at
`y2` (`fatIn_of_middleK`), so `y2` is unprocessed and charged `d(v)`, at most once per
`(v, c, c')` (`middle_uniqueK`). The one place the domains enter beyond naming relations is that
`y2`, two steps along, differs from `v`, which `k ≥ 3` gives (`zmodK_add_two_ne`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

/-- Two steps along `k ≥ 3` domains never return. -/
lemma zmodK_add_two_ne {k : ℕ} (hk : 3 ≤ k) (x : ZMod k) : x + 1 + 1 ≠ x := by
  intro h
  have h2 : ((2 : ℕ) : ZMod k) = 0 := by
    push_cast
    linear_combination h
  have hv := congrArg ZMod.val h2
  rw [ZMod.val_natCast, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
  omega

namespace ChainGraph

variable {V : Type*} [LinearOrder V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

/-- `v` has a fat out-run in chain `c` that reaches `y2` through chain `c'`. -/
def MeetsK (y2 : V) (c c' : Fin w) (v : V) : Prop :=
  ∃ y1, (v, y1) ∈ G.E ∧ G.chainOf (v, y1) = c ∧ G.FatOut (v, y1) ∧
    (y1, y2) ∈ G.E ∧ G.chainOf (y1, y2) = c'

section Domains

variable {G} {k : ℕ} {dom : V → ZMod k} (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
include hdom

lemma dom_succK {x y : V} (h : (x, y) ∈ G.E) : dom y = dom x + 1 := hdom _ h

lemma dom_tail_eqK {a b y : V} (ha : (a, y) ∈ G.E) (hb : (b, y) ∈ G.E) : dom a = dom b :=
  add_right_cancel ((hdom _ ha).symm.trans (hdom _ hb))

lemma dom_head_eqK {x a b : V} (ha : (x, a) ∈ G.E) (hb : (x, b) ∈ G.E) : dom a = dom b :=
  (hdom _ ha).trans (hdom _ hb).symm

end Domains

/-- Middle values: if values of `M(y2, c, c')` lie below and above `v ∈ M`, every tuple into `y2`
in chain `c'` is fat at `y2`. -/
lemma fatIn_of_middleK {k : ℕ} (dom : V → ZMod k) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (hrel : ∀ e ∈ G.E, ∀ e' ∈ G.E, dom e.1 = dom e'.1 → G.rel e = G.rel e')
    {y2 : V} {c c' : Fin w} {v1 v vk : V}
    (h1 : G.MeetsK y2 c c' v1) (h : G.MeetsK y2 c c' v) (hk : G.MeetsK y2 c c' vk)
    (hv1 : v1 < v) (hvk : v < vk) {y1 : V}
    (hc' : G.chainOf (y1, y2) = c') : G.FatIn (y1, y2) := by
  obtain ⟨a1, ha1E, ha1c, _, ha1y, ha1c'⟩ := h1
  obtain ⟨b, hbE, hbc, ⟨e', he'E, he'1, he'2, he'c⟩, hby, _⟩ := h
  obtain ⟨ak, hakE, hakc, _, haky, hakc'⟩ := hk
  have hd1 : dom v1 = dom v := add_right_cancel ((dom_succK hdom ha1E).symm.trans
    ((dom_tail_eqK hdom ha1y hby).trans (dom_succK hdom hbE)))
  have hdk : dom vk = dom v := add_right_cancel ((dom_succK hdom hakE).symm.trans
    ((dom_tail_eqK hdom haky hby).trans (dom_succK hdom hbE)))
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

/-- Two values `y2 < y2'` never both have `v` in the middle for the same chains: a value of
`M(y2)` above `v` and one of `M(y2')` below `v` would pin `v`'s fat run to one value. -/
lemma middle_uniqueK {k : ℕ} (dom : V → ZMod k) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (hrel : ∀ e ∈ G.E, ∀ e' ∈ G.E, dom e.1 = dom e'.1 → G.rel e = G.rel e')
    {v : V} {c c' : Fin w} {y2 y2' : V}
    (h : G.MeetsK y2 c c' v) (h' : G.MeetsK y2' c c' v) {vk : V} (hvk : v < vk)
    (hk : G.MeetsK y2 c c' vk) {v1 : V} (hv1 : v1 < v) (h1 : G.MeetsK y2' c c' v1)
    (hlt : y2 < y2') : False := by
  obtain ⟨b, hbE, hbc, ⟨e', he'E, he'1, he'2, he'c⟩, hby, _⟩ := h
  obtain ⟨b2, hb2E, _, _, hb2y, _⟩ := h'
  obtain ⟨ak, hakE, hakc, _, haky, hakc'⟩ := hk
  obtain ⟨d, hdE, hdc, _, hdy, hdc'⟩ := h1
  have hbb2 : dom b = dom b2 := dom_head_eqK hdom hbE hb2E
  have hy : dom y2 = dom y2' :=
    (dom_succK hdom hby).trans ((congrArg (· + 1) hbb2).trans (dom_succK hdom hb2y).symm)
  have hakd : dom ak = dom d :=
    add_right_cancel ((dom_succK hdom haky).symm.trans (hy.trans (dom_succK hdom hdy)))
  have hdk : dom vk = dom v := add_right_cancel ((dom_succK hdom hakE).symm.trans
    ((dom_tail_eqK hdom haky hby).trans (dom_succK hdom hbE)))
  have hd1 : dom v1 = dom v := add_right_cancel ((dom_succK hdom hdE).symm.trans
    ((dom_tail_eqK hdom hdy hb2y).trans (dom_succK hdom hb2E)))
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

/-- `FF2K v`: the values reached by live paths `v, y1, y2` whose first tuple is fat at `v`. -/
noncomputable def FF2K (pos : V → ℕ) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter
    (fun y2 => ∃ y1, (v, y1) ∈ G.live pos v ∧ G.FatOut (v, y1) ∧ (y1, y2) ∈ G.live pos v)

lemma mem_FF2K {pos : V → ℕ} {v y2 : V} :
    y2 ∈ G.FF2K pos v ↔
      ∃ y1, (v, y1) ∈ G.live pos v ∧ G.FatOut (v, y1) ∧ (y1, y2) ∈ G.live pos v := by
  classical
  unfold FF2K
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

set_option maxHeartbeats 2000000 in
-- elaborating this proof takes more than the default 200000 heartbeats
/-- Lemma E over `k ≥ 3` domains: over a processing order non-increasing in degree, the live
out-degrees of the fat forward two-step values sum to at most `4 w^2 N`. -/
theorem lemmaEK (pos : V → ℕ) (hpos : Function.Injective pos)
    (hdeg : ∀ u v, pos u < pos v → G.deg v ≤ G.deg u) {k : ℕ} (hk : 3 ≤ k)
    (dom : V → ZMod k) (hdom : ∀ e ∈ G.E, dom e.2 = dom e.1 + 1)
    (hrel : ∀ e ∈ G.E, ∀ e' ∈ G.E, dom e.1 = dom e'.1 → G.rel e = G.rel e') :
    ∑ v, ∑ y2 ∈ G.FF2K pos v, ((G.live pos v).filter (fun e => e.1 = y2)).card
      ≤ 4 * w ^ 2 * G.E.card := by
  classical
  have hW' : ∀ v y2, ∃ y1, y2 ∈ G.FF2K pos v →
      (v, y1) ∈ G.live pos v ∧ G.FatOut (v, y1) ∧ (y1, y2) ∈ G.live pos v := by
    intro v y2
    by_cases h : y2 ∈ G.FF2K pos v
    · obtain ⟨y1, hy1⟩ := G.mem_FF2K.mp h
      exact ⟨y1, fun _ => hy1⟩
    · exact ⟨v, fun h' => absurd h' h⟩
  choose W hW using hW'
  obtain ⟨κ, hκ⟩ : ∃ κ : V → V → Fin w × Fin w,
      ∀ v y2, κ v y2 = (G.chainOf (v, W v y2), G.chainOf (W v y2, y2)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : V → Fin w × Fin w → Finset V,
      ∀ y2 cc u, u ∈ M y2 cc ↔ G.MeetsK y2 cc.1 cc.2 u :=
    ⟨fun y2 cc => Finset.univ.filter (fun u => G.MeetsK y2 cc.1 cc.2 u), fun y2 cc u => by simp⟩
  have hvM : ∀ v y2, y2 ∈ G.FF2K pos v → v ∈ M y2 (κ v y2) := by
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
  set S : Finset (V × V) := Finset.univ.filter (fun p : V × V => p.2 ∈ G.FF2K pos p.1) with hS
  have hpt : ∀ p ∈ S, ((G.live pos p.1).filter (fun e => e.1 = p.2)).card
      ≤ if End p.1 p.2 then G.outdeg p.2 else G.deg p.1 := by
    intro p hp
    have hFF : p.2 ∈ G.FF2K pos p.1 := (Finset.mem_filter.mp hp).2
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
        G.fatIn_of_middleK dom hdom hrel ((hM _ _ _).mp hu1) ((hM _ _ _).mp hmv)
          ((hM _ _ _).mp huk) hu1v hvuk hc'
      have hnotproc : ¬ pos p.2 < pos p.1 :=
        fun hlt => G.not_fat_of_live hl2 hlt (Or.inr ⟨rfl, hfin⟩)
      have hne : p.2 ≠ p.1 := by
        intro heq
        have e1 := dom_succK hdom (G.live_subset pos p.1 hl1)
        have e2 := dom_succK hdom (G.live_subset pos p.1 hl2)
        have h3 : dom p.2 = dom p.1 + 1 + 1 := e2.trans (congrArg (· + 1) e1)
        rw [heq] at h3
        exact zmodK_add_two_ne hk (dom p.1) h3.symm
      have hlt : pos p.1 < pos p.2 :=
        lt_of_le_of_ne (not_lt.mp hnotproc) (fun h => hne (hpos h).symm)
      have hdy : G.deg p.2 ≤ G.deg p.1 := hdeg p.1 p.2 hlt
      have hod : G.outdeg p.2 ≤ G.deg p.2 := Nat.le_add_right _ _
      omega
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
          have hFF : p.2 ∈ G.FF2K pos p.1 := (Finset.mem_filter.mp hpS).2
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
        have hpF : p.2 ∈ G.FF2K pos p.1 := (Finset.mem_filter.mp hpS).2
        have hqF : q.2 ∈ G.FF2K pos q.1 := (Finset.mem_filter.mp hqS).2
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
        · exact absurd (G.middle_uniqueK dom hdom hrel hpm hqm hpvuk hpuk' hqu1v hqu1' hlt)
            not_false
        · exact Prod.ext (hpv.trans hqv.symm) heq
        · exact absurd (G.middle_uniqueK dom hdom hrel hqm hpm hqvuk hquk' hpu1v hpu1' hgt)
            not_false)
    rw [Fintype.card_prod, Fintype.card_fin] at this
    linarith
  calc ∑ v, ∑ y2 ∈ G.FF2K pos v, ((G.live pos v).filter (fun e => e.1 = y2)).card
      = ∑ p ∈ S, ((G.live pos p.1).filter (fun e => e.1 = p.2)).card :=
        (Finset.sum_finset_product S Finset.univ (fun v => G.FF2K pos v)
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
