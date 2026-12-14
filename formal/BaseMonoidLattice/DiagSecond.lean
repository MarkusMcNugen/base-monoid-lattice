/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.DiagAlone

/-!
# The diagonal value charged through its far pairs

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`. Keep, of the center pairs from position `1`, those whose first value ranks
below their second (`below12`), or of those from position `2`, those whose second value ranks
below their first (`below32`); the center cycles kept are those whose value at `1` ranks below
their value at `2` (`cycles_below12`), or whose value at `3` ranks below their value at `2`
(`cycles_below32`). Fewer pairs give fewer two-step paths (`mono_pathsFrom`).

The diagonal value's two-step paths from position `0` can then be grouped by their second pair
`(x, z)`, kept only when `x` ranks below `z`: each group is at most `T^(len 0 - 1)` times `x`'s
degree when the first window's positions before its last have at most `T` tuples into each value,
and Lemma A over the second window bounds them by `T^(len 0 - 1) (16 w)^(len 1)` times four per
tuple (`card_pathsFrom_zero_le_by_second`). Mirrored, those from position `2` grouped by their
first pair `(z, y)`, kept only when `y` ranks below `z`, are at most `T^(len 3 - 1) (16 w)^(len 2)`
times four per tuple (`card_pathsFrom_two_le_by_first`). For any kept set of center pairs whose
center cycles are those a predicate keeps, the diagonal value of the kept pairs gives a value of the
cycles whose cut values the predicate and a diagonal filter keep (`exists_diagCut_value`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

section Filters

variable {V : Type*} [LinearOrder V] {E : Finset (V × V)} {κ : V → ZMod 4} {deg : V → ℕ}

/-- Of the pairs from position `1`, those whose first value ranks below their second. -/
def below12 (E : Finset (V × V)) (κ : V → ZMod 4) (deg : V → ℕ) : Finset (V × V) :=
  E.filter (fun p => κ p.1 = 1 → Below deg p.1 p.2)

/-- Of the pairs from position `2`, those whose second value ranks below their first. -/
def below32 (E : Finset (V × V)) (κ : V → ZMod 4) (deg : V → ℕ) : Finset (V × V) :=
  E.filter (fun p => κ p.1 = 2 → Below deg p.2 p.1)

lemma below12_subset : below12 E κ deg ⊆ E := Finset.filter_subset _ _

lemma below32_subset : below32 E κ deg ⊆ E := Finset.filter_subset _ _

/-- The center cycles of the pairs kept by `below12` are those whose value at `1` ranks below their
value at `2`. -/
lemma cycles_below12 [Fintype V] (hE : ∀ b ∈ E, κ b.2 = κ b.1 + 1) :
    cycles κ (below12 E κ deg) = (cycles κ E).filter (fun c => Below deg (c 1) (c 2)) := by
  have h12 : (1 : ZMod 4) + 1 = 2 := by decide
  ext c
  rw [Finset.mem_filter]
  constructor
  · intro hc
    obtain ⟨_, h0, hall⟩ := Finset.mem_filter.mp hc
    have hcE : c ∈ cycles κ E :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, fun i => below12_subset (hall i)⟩
    have hd := dom_of_mem_cycles hE hcE
    refine ⟨hcE, ?_⟩
    have h := (Finset.mem_filter.mp (hall 1)).2 (hd 1)
    rw [h12] at h
    exact h
  · rintro ⟨hcE, hb⟩
    obtain ⟨_, h0, hall⟩ := Finset.mem_filter.mp hcE
    have hd := dom_of_mem_cycles hE hcE
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, fun i =>
      Finset.mem_filter.mpr ⟨hall i, fun hi => ?_⟩⟩
    have hi1 : i = 1 := (hd i).symm.trans hi
    subst hi1
    rw [h12]
    exact hb

/-- The center cycles of the pairs kept by `below32` are those whose value at `3` ranks below their
value at `2`. -/
lemma cycles_below32 [Fintype V] (hE : ∀ b ∈ E, κ b.2 = κ b.1 + 1) :
    cycles κ (below32 E κ deg) = (cycles κ E).filter (fun c => Below deg (c 3) (c 2)) := by
  have h23 : (2 : ZMod 4) + 1 = 3 := by decide
  ext c
  rw [Finset.mem_filter]
  constructor
  · intro hc
    obtain ⟨_, h0, hall⟩ := Finset.mem_filter.mp hc
    have hcE : c ∈ cycles κ E :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, fun i => below32_subset (hall i)⟩
    have hd := dom_of_mem_cycles hE hcE
    refine ⟨hcE, ?_⟩
    have h := (Finset.mem_filter.mp (hall 2)).2 (hd 2)
    rw [h23] at h
    exact h
  · rintro ⟨hcE, hb⟩
    obtain ⟨_, h0, hall⟩ := Finset.mem_filter.mp hcE
    have hd := dom_of_mem_cycles hE hcE
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, fun i =>
      Finset.mem_filter.mpr ⟨hall i, fun hi => ?_⟩⟩
    have hi2 : i = 2 := (hd i).symm.trans hi
    subst hi2
    rw [h23]
    exact hb

omit [LinearOrder V] in
/-- Fewer pairs give fewer two-step paths. -/
lemma mono_pathsFrom [DecidableEq V] {E' : Finset (V × V)} (h : E' ⊆ E) (j : ZMod 4) :
    pathsFrom E' κ j ⊆ pathsFrom E κ j := by
  intro qr hqr
  obtain ⟨hmem, h12, hj⟩ := Finset.mem_filter.mp hqr
  obtain ⟨hq, hr⟩ := Finset.mem_product.mp hmem
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h hq, h hr⟩, h12, hj⟩

end Filters

variable {V : Type*} [LinearOrder V] [Fintype V] {k w : ℕ} [NeZero k]

/-- Two-step paths from position `0` grouped by their second pair `(x, z)`, kept only when `x` ranks
below `z`: each group is at most `T^(len 0 - 1)` times `x`'s degree, and Lemma A over the second
window bounds the smaller degrees. -/
theorem card_pathsFrom_zero_le_by_second {G : ChainGraph V (ZMod k) w} {dom : V → ZMod k}
    (P : CutPlan k 4) {A : Finset (V × V)} (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) (hAE : A ⊆ G.E)
    (hrel : ∀ e ∈ G.E, G.rel e = dom e.1) {T : ℕ} (hlen0 : P.len 0 ≤ k)
    (hT : ∀ j : ℕ, j + 1 < P.len 0 → ∀ v,
      (A.filter (fun e => dom e.1 = P.c 0 + (j : ZMod k) ∧ e.2 = v)).card ≤ T)
    {s : ℕ} (hs : s < P.len 1)
    (hin : ∀ e ∈ A, ∀ r : ℕ, r < s → dom e.1 = P.c 1 + (r : ZMod k) →
      ¬ (G.FatIn e ∧ ¬ G.FatOut e))
    (hout : ∀ e ∈ A, ∀ r : ℕ, s < r → r < P.len 1 → dom e.1 = P.c 1 + (r : ZMod k) →
      ¬ (G.FatOut e ∧ ¬ G.FatIn e))
    (E' : Finset (V × V)) (hE' : E' ⊆ centerE dom P A)
    (hb : ∀ p ∈ E', cdom dom P p.1 = 1 → Below G.deg p.1 p.2) :
    (pathsFrom E' (cdom dom P) 0).card ≤
      T ^ (P.len 0 - 1) * ((16 * w) ^ P.len 1 * (4 * G.E.card)) := by
  classical
  set C := E'.filter (fun p => cdom dom P p.1 = 1) with hCdef
  set X : V × V → Finset (V × V) :=
    fun p => (centerE dom P A).filter (fun q => cdom dom P q.1 = 0 ∧ q.2 = p.1) with hXdef
  have hgroup : (pathsFrom E' (cdom dom P) 0).card ≤ ∑ p ∈ C, (X p).card := by
    rw [← Finset.card_sigma]
    apply Finset.card_le_card_of_injOn (fun qr => (⟨qr.2, qr.1⟩ : Σ _ : V × V, V × V))
    · intro qr hqr
      obtain ⟨hmem, h12, h0⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hqr)
      obtain ⟨hq, hr⟩ := Finset.mem_product.mp hmem
      refine Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hr, ?_⟩,
        Finset.mem_filter.mpr ⟨hE' hq, h0, h12⟩⟩)
      rw [← h12, cdom_centerE hA (hE' hq), h0]
      rfl
    · intro qr _ qr' _ h
      have h1 : qr.2 = qr'.2 := congrArg Sigma.fst h
      have h2 : qr.1 = qr'.1 := eq_of_heq (Sigma.mk.inj h).2
      exact Prod.ext h2 h1
  have hC : ∀ b ∈ C, (arcSets dom P A 1 b.1 b.2).Nonempty := by
    intro b hb'
    obtain ⟨hbE, hb1⟩ := Finset.mem_filter.mp hb'
    obtain ⟨t', Y, hY⟩ := mem_centerE.mp (hE' hbE)
    have ht : cdom dom P b.1 = t' := cdom_eq (dom_of_isArcFrom hA (mem_arcSets.mp hY)).1.symm
    exact ⟨Y, (ht.symm.trans hb1) ▸ hY⟩
  have hterm : ∀ p ∈ C, (X p).card ≤ T ^ (P.len 0 - 1) * min (G.deg p.1) (G.deg p.2) := by
    intro p hp
    obtain ⟨hpE, hp1⟩ := Finset.mem_filter.mp hp
    have hbelow := hb p hpE hp1
    have hdeg : G.deg p.1 ≤ G.deg p.2 := by
      rcases hbelow with h | ⟨h, _⟩
      · exact h.le
      · exact h.le
    have hcnt := card_inTo_centerE_le P hA 0 p.1 hlen0 hT
    have hin1 : (A.filter (fun e => dom e.1 = P.c 0 + ((P.len 0 - 1 : ℕ) : ZMod k) ∧
        e.2 = p.1)).card ≤ G.deg p.1 := by
      calc (A.filter (fun e => dom e.1 = P.c 0 + ((P.len 0 - 1 : ℕ) : ZMod k) ∧
            e.2 = p.1)).card ≤ (G.E.filter (fun e => e.2 = p.1)).card :=
            Finset.card_le_card (fun e he => Finset.mem_filter.mpr
              ⟨hAE (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2.2⟩)
        _ ≤ G.deg p.1 := Nat.le_add_left _ _
    calc (X p).card ≤ T ^ (P.len 0 - 1) * (A.filter (fun e =>
          dom e.1 = P.c 0 + ((P.len 0 - 1 : ℕ) : ZMod k) ∧ e.2 = p.1)).card := hcnt
      _ ≤ T ^ (P.len 0 - 1) * min (G.deg p.1) (G.deg p.2) :=
          Nat.mul_le_mul_left _ (le_min hin1 (hin1.trans hdeg))
  have hmin := sum_min_le_of_peak hrel hAE hs hin hout C hC G.deg G.deg
  have himg1 : ∑ x ∈ C.image Prod.fst, G.deg x ≤ 2 * G.E.card := by
    rw [← G.sum_deg]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have himg2 : ∑ y ∈ C.image Prod.snd, G.deg y ≤ 2 * G.E.card := by
    rw [← G.sum_deg]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  calc (pathsFrom E' (cdom dom P) 0).card
      ≤ ∑ p ∈ C, (X p).card := hgroup
    _ ≤ ∑ p ∈ C, T ^ (P.len 0 - 1) * min (G.deg p.1) (G.deg p.2) := Finset.sum_le_sum hterm
    _ = T ^ (P.len 0 - 1) * ∑ p ∈ C, min (G.deg p.1) (G.deg p.2) := by rw [Finset.mul_sum]
    _ ≤ T ^ (P.len 0 - 1) * ((16 * w) ^ P.len 1 * (4 * G.E.card)) :=
        Nat.mul_le_mul_left _ (hmin.trans (Nat.mul_le_mul_left _ (by omega)))

/-- Two-step paths from position `2` grouped by their first pair `(z, y)`, kept only when `y` ranks
below `z`: each group is at most `T^(len 3 - 1)` times `y`'s degree, and Lemma A over the third
window bounds the smaller degrees. -/
theorem card_pathsFrom_two_le_by_first {G : ChainGraph V (ZMod k) w} {dom : V → ZMod k}
    (P : CutPlan k 4) {A : Finset (V × V)} (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) (hAE : A ⊆ G.E)
    (hrel : ∀ e ∈ G.E, G.rel e = dom e.1) {T : ℕ} (hlen3 : P.len 3 ≤ k)
    (hT : ∀ j : ℕ, 1 ≤ j → j < P.len 3 → ∀ v,
      (A.filter (fun e => dom e.1 = P.c 3 + (j : ZMod k) ∧ e.1 = v)).card ≤ T)
    {s : ℕ} (hs : s < P.len 2)
    (hin : ∀ e ∈ A, ∀ r : ℕ, r < s → dom e.1 = P.c 2 + (r : ZMod k) →
      ¬ (G.FatIn e ∧ ¬ G.FatOut e))
    (hout : ∀ e ∈ A, ∀ r : ℕ, s < r → r < P.len 2 → dom e.1 = P.c 2 + (r : ZMod k) →
      ¬ (G.FatOut e ∧ ¬ G.FatIn e))
    (E' : Finset (V × V)) (hE' : E' ⊆ centerE dom P A)
    (hb : ∀ p ∈ E', cdom dom P p.1 = 2 → Below G.deg p.2 p.1) :
    (pathsFrom E' (cdom dom P) 2).card ≤
      T ^ (P.len 3 - 1) * ((16 * w) ^ P.len 2 * (4 * G.E.card)) := by
  classical
  set C := E'.filter (fun p => cdom dom P p.1 = 2) with hCdef
  set X : V × V → Finset (V × V) :=
    fun p => (centerE dom P A).filter (fun r => cdom dom P r.1 = 3 ∧ r.1 = p.2) with hXdef
  have hgroup : (pathsFrom E' (cdom dom P) 2).card ≤ ∑ p ∈ C, (X p).card := by
    rw [← Finset.card_sigma]
    apply Finset.card_le_card_of_injOn (fun qr => (⟨qr.1, qr.2⟩ : Σ _ : V × V, V × V))
    · intro qr hqr
      obtain ⟨hmem, h12, h2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hqr)
      obtain ⟨hq, hr⟩ := Finset.mem_product.mp hmem
      refine Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hq, h2⟩,
        Finset.mem_filter.mpr ⟨hE' hr, ?_, h12.symm⟩⟩)
      rw [← h12, cdom_centerE hA (hE' hq), h2]
      rfl
    · intro qr _ qr' _ h
      have h1 : qr.1 = qr'.1 := congrArg Sigma.fst h
      have h2 : qr.2 = qr'.2 := eq_of_heq (Sigma.mk.inj h).2
      exact Prod.ext h1 h2
  have hC : ∀ b ∈ C, (arcSets dom P A 2 b.1 b.2).Nonempty := by
    intro b hb'
    obtain ⟨hbE, hb2⟩ := Finset.mem_filter.mp hb'
    obtain ⟨t', Y, hY⟩ := mem_centerE.mp (hE' hbE)
    have ht : cdom dom P b.1 = t' := cdom_eq (dom_of_isArcFrom hA (mem_arcSets.mp hY)).1.symm
    exact ⟨Y, (ht.symm.trans hb2) ▸ hY⟩
  have hterm : ∀ p ∈ C, (X p).card ≤ T ^ (P.len 3 - 1) * min (G.deg p.1) (G.deg p.2) := by
    intro p hp
    obtain ⟨hpE, hp2⟩ := Finset.mem_filter.mp hp
    have hbelow := hb p hpE hp2
    have hdeg : G.deg p.2 ≤ G.deg p.1 := by
      rcases hbelow with h | ⟨h, _⟩
      · exact h.le
      · exact h.le
    have hcnt := card_outOf_centerE_le P hA 3 p.2 hlen3 hT
    have hout1 : (A.filter (fun e => dom e.1 = P.c 3 ∧ e.1 = p.2)).card ≤ G.deg p.2 := by
      calc (A.filter (fun e => dom e.1 = P.c 3 ∧ e.1 = p.2)).card
          ≤ (G.E.filter (fun e => e.1 = p.2)).card :=
            Finset.card_le_card (fun e he => Finset.mem_filter.mpr
              ⟨hAE (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2.2⟩)
        _ ≤ G.deg p.2 := Nat.le_add_right _ _
    calc (X p).card ≤ T ^ (P.len 3 - 1) *
          (A.filter (fun e => dom e.1 = P.c 3 ∧ e.1 = p.2)).card := hcnt
      _ ≤ T ^ (P.len 3 - 1) * min (G.deg p.1) (G.deg p.2) :=
          Nat.mul_le_mul_left _ (le_min (hout1.trans hdeg) hout1)
  have hmin := sum_min_le_of_peak hrel hAE hs hin hout C hC G.deg G.deg
  have himg1 : ∑ x ∈ C.image Prod.fst, G.deg x ≤ 2 * G.E.card := by
    rw [← G.sum_deg]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have himg2 : ∑ y ∈ C.image Prod.snd, G.deg y ≤ 2 * G.E.card := by
    rw [← G.sum_deg]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  calc (pathsFrom E' (cdom dom P) 2).card
      ≤ ∑ p ∈ C, (X p).card := hgroup
    _ ≤ ∑ p ∈ C, T ^ (P.len 3 - 1) * min (G.deg p.1) (G.deg p.2) := Finset.sum_le_sum hterm
    _ = T ^ (P.len 3 - 1) * ∑ p ∈ C, min (G.deg p.1) (G.deg p.2) := by rw [Finset.mul_sum]
    _ ≤ T ^ (P.len 3 - 1) * ((16 * w) ^ P.len 2 * (4 * G.E.card)) :=
        Nat.mul_le_mul_left _ (hmin.trans (Nat.mul_le_mul_left _ (by omega)))

/-- For kept center pairs whose center cycles are those a predicate keeps, the diagonal value of the
kept pairs, with the fibers substituted, values the cycles whose cut values the predicate and a
diagonal filter keep, at size at most twice the diagonal value's bound plus `2 k + 2` per arc set
over the windows. -/
theorem exists_diagCut_value {dom : V → ZMod k} (P : CutPlan k 4) {A : Finset (V × V)}
    (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) (E' : Finset (V × V))
    (hE' : E' ⊆ centerE dom P A) (Q : (ZMod 4 → V) → Prop) [DecidablePred Q]
    (hQ : cycles (cdom dom P) E' = (cycles (cdom dom P) (centerE dom P A)).filter Q)
    (F : V × V → Prop) [DecidablePred F] :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom A).filter (fun x => Q (fun s => x (P.c s)) ∧
        F (x (P.c 0), x (P.c 2)))).image tupleSet ∧
      t.size ≤ 2 * (E'.card + 1 + 4 * (diagPairs E' (cdom dom P)).card +
        2 * ((pathsFrom E' (cdom dom P) 0).card + (pathsFrom E' (cdom dom P) 2).card)) +
        (2 * k + 2) * ∑ s, (arcsOver dom P A s).card := by
  have hE : ∀ b ∈ E', cdom dom P b.2 = cdom dom P b.1 + 1 :=
    fun b hb => cdom_centerE hA (hE' hb)
  have hexp : (diagVal E' (cdom dom P) F).exp = ((cycles (cdom dom P) (centerE dom P A)).filter
      (fun c => Q c ∧ F (c 0, c 2))).image tupleSet := by
    rw [exp_diagVal, hQ, Finset.filter_filter]
  obtain ⟨t, hv, hex, hsz⟩ := exists_cut_value_filter P hA (valid_diagVal hE)
    (fun c => Q c ∧ F (c 0, c 2)) hexp
  refine ⟨t, hv, hex, hsz.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _)⟩
  have h1 := size_diagVal_le (F := F) hE
  have h2 := Finset.card_filter_le (diagPairs E' (cdom dom P)) F
  omega

end CutValue

end BaseMonoidLattice
