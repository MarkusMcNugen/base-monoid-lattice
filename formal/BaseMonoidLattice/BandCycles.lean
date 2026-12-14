/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.FlatCycles

/-!
# Flat cycle output on bands

`docs/MULTI_BASE_LATTICE.md`, results table: flat `k`-cycle output tracks `N w^(k - 2)` on bands.
The band on `m` values (`band m w`, `band(m, w)` of `tools/multi_base/multi_base_frontier.py`)
holds the pairs `(i, j)` with `|i - j| < w`. A relation's width (`width`) is the fewest chains
that cover it (`CoveredBy`, the covers of `LemmaA.lean`), and the band's is exactly `w`
(`width_band`): pairing its diagonals two by two gives `w` chains (`band_coveredBy`), and the
anti-diagonal `(t, w - 1 - t)` is an antichain of `w` pairs (`band_width_ge`). The band holds
between `(m - w) w` and `2 m w` pairs (`card_band_ge`, `card_band_le`). With the band as every
relation, a `k`-cycle is fixed by its first value and its `k - 1` steps, each one of `2 w`
offsets, so there are at most `m (2 w)^(k - 1)` (`card_bandCycles_le`); and every start below
`m - k w` with `k - 1` steps below `w / (k - 1)` closes one, so there are at least
`(m - k w) (w / (k - 1))^(k - 1)` (`card_bandCycles_ge`). With `N = k |band|`, the output lies
between `N w^(k - 2) / (4 k (2 (k - 1))^(k - 1))` and `2^k N w^(k - 2) / k` once `w ≥ k - 1` and
`m ≥ 2 k w` (`band_tracks`): it tracks `N w^(k - 2)` within factors of `k` alone.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace FlatCycles

/-- `R` is covered by `w` chains. -/
def CoveredBy (R : Finset (ℕ × ℕ)) (w : ℕ) : Prop :=
  ∃ chains : Fin w → Finset (ℕ × ℕ), R ⊆ Finset.univ.biUnion chains ∧ ∀ i, IsChain' (chains i)

/-- Every relation is covered by its singletons. -/
lemma coveredBy_card (R : Finset (ℕ × ℕ)) : CoveredBy R R.card := by
  refine ⟨fun i => {(R.equivFin.symm i).val}, fun p hp => ?_, fun i p hp q hq => ?_⟩
  · refine Finset.mem_biUnion.mpr ⟨R.equivFin ⟨p, hp⟩, Finset.mem_univ _, ?_⟩
    simp
  · rw [Finset.mem_singleton] at hp hq
    rw [hp, hq]
    exact Or.inl ⟨le_rfl, le_rfl⟩

/-- The width of `R`: the fewest chains covering it. -/
noncomputable def width (R : Finset (ℕ × ℕ)) : ℕ := sInf {w | CoveredBy R w}

lemma coveredBy_width (R : Finset (ℕ × ℕ)) : CoveredBy R (width R) :=
  Nat.sInf_mem (s := {w | CoveredBy R w}) ⟨R.card, coveredBy_card R⟩

lemma width_le {R : Finset (ℕ × ℕ)} {w : ℕ} (h : CoveredBy R w) : width R ≤ w :=
  Nat.sInf_le h

/-- The band on `m` values: the pairs `(i, j)` with `|i - j| < w`. -/
def band (m w : ℕ) : Finset (ℕ × ℕ) :=
  (range m ×ˢ range m).filter (fun p => p.1 < p.2 + w ∧ p.2 < p.1 + w)

lemma mem_band {m w i j : ℕ} :
    (i, j) ∈ band m w ↔ (i < m ∧ j < m) ∧ i < j + w ∧ j < i + w := by
  unfold band
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]

/-- Each value has fewer than `2 w` partners in the band. -/
lemma card_band_le (m w : ℕ) : (band m w).card ≤ m * (2 * w) := by
  have hsub : band m w ⊆ (range m ×ˢ range (2 * w)).image (fun p => (p.1, p.1 + p.2 - w)) := by
    rintro ⟨i, j⟩ h
    obtain ⟨⟨hi, -⟩, h1, h2⟩ := mem_band.mp h
    refine Finset.mem_image.mpr ⟨(i, j + w - i), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr (by omega)⟩, ?_⟩
    dsimp only
    exact Prod.ext rfl (by omega)
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range m ×ˢ range (2 * w)).card := Finset.card_image_le
    _ = m * (2 * w) := by rw [Finset.card_product, Finset.card_range, Finset.card_range]

/-- Every value below `m - w` has its `w` partners `i, …, i + w - 1` in the band. -/
lemma card_band_ge (m w : ℕ) : (m - w) * w ≤ (band m w).card := by
  have hsub : (range (m - w) ×ˢ range w).image (fun p => (p.1, p.1 + p.2)) ⊆ band m w := by
    intro q hq
    obtain ⟨⟨i, t⟩, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hi, ht⟩ := Finset.mem_product.mp hp
    rw [Finset.mem_range] at hi ht
    exact mem_band.mpr ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  have hinj : Set.InjOn (fun p : ℕ × ℕ => (p.1, p.1 + p.2))
      ((range (m - w) ×ˢ range w : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro p _ p' _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (by omega)
  calc (m - w) * w = (range (m - w) ×ˢ range w).card := by
        rw [Finset.card_product, Finset.card_range, Finset.card_range]
    _ = ((range (m - w) ×ˢ range w).image (fun p => (p.1, p.1 + p.2))).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ _ := Finset.card_le_card hsub

/-- The band's chain of a pair: its diagonal's offset `j + w - 1 - i`, diagonals taken two by
two. -/
def bandChain (w : ℕ) (p : ℕ × ℕ) : ℕ := (p.2 + w - 1 - p.1) / 2

/-- Pairing the band's diagonals two by two covers it with `w` chains. -/
lemma band_coveredBy (m w : ℕ) : CoveredBy (band m w) w := by
  refine ⟨fun i => (band m w).filter (fun p => bandChain w p = i.val), fun p hp => ?_,
    fun i p hp q hq => ?_⟩
  · have hlt : bandChain w p < w := by
      obtain ⟨i, j⟩ := p
      obtain ⟨-, h1, h2⟩ := mem_band.mp hp
      unfold bandChain
      dsimp only
      omega
    exact Finset.mem_biUnion.mpr ⟨⟨bandChain w p, hlt⟩, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
  · rw [Finset.mem_filter] at hp hq
    obtain ⟨hp, hpi⟩ := hp
    obtain ⟨hq, hqi⟩ := hq
    obtain ⟨i1, j1⟩ := p
    obtain ⟨i2, j2⟩ := q
    obtain ⟨-, h1, h2⟩ := mem_band.mp hp
    obtain ⟨-, h1', h2'⟩ := mem_band.mp hq
    unfold bandChain at hpi hqi
    dsimp only at hpi hqi
    unfold Comparable
    dsimp only
    rcases Nat.lt_trichotomy i1 i2 with hl | rfl | hl
    · exact Or.inl ⟨hl.le, by omega⟩
    · rcases le_total j1 j2 with hj | hj
      · exact Or.inl ⟨le_refl _, hj⟩
      · exact Or.inr ⟨le_refl _, hj⟩
    · exact Or.inr ⟨hl.le, by omega⟩

/-- The anti-diagonal `(t, w - 1 - t)` is an antichain of `w` pairs in the band, so every cover
of the band by chains has at least `w` of them. -/
lemma band_width_ge {m w n : ℕ} (hw : w ≤ m) (h : CoveredBy (band m w) n) : w ≤ n := by
  obtain ⟨chains, hcover, hchains⟩ := h
  have hex : ∀ t < w, ∃ i, (t, w - 1 - t) ∈ chains i := by
    intro t ht
    have hmem : (t, w - 1 - t) ∈ band m w :=
      mem_band.mpr ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp (hcover hmem)
    exact ⟨i, hi⟩
  let g : Fin w → Fin n := fun t => (hex t.val t.isLt).choose
  have hinj : Function.Injective g := by
    intro t t' hgt
    have hgt' : (hex t.val t.isLt).choose = (hex t'.val t'.isLt).choose := hgt
    have hs := (hex t.val t.isLt).choose_spec
    have hs' := (hex t'.val t'.isLt).choose_spec
    rw [hgt'] at hs
    have hc := hchains _ _ hs _ hs'
    unfold Comparable at hc
    dsimp only at hc
    have ht := t.isLt
    have ht' := t'.isLt
    exact Fin.ext (by omega)
  simpa using Fintype.card_le_of_injective g hinj

/-- The band's width is exactly `w`. -/
theorem width_band {m w : ℕ} (hw : w ≤ m) : width (band m w) = w :=
  le_antisymm (width_le (band_coveredBy m w)) (band_width_ge hw (coveredBy_width _))

/-- In a cycle through the band, consecutive values form a pair of the band. -/
lemma step_mem {k : ℕ} {hk : 0 < k} {m w : ℕ} {x : Fin k → ℕ}
    (hx : x ∈ cycles k hk (range m) (fun _ => band m w)) (n : ℕ) (hn : n + 1 < k) :
    (x ⟨n, by omega⟩, x ⟨n + 1, hn⟩) ∈ band m w := by
  unfold cycles at hx
  have h := (Finset.mem_filter.mp hx).2 ⟨n, by omega⟩
  have he : (⟨(n + 1) % k, Nat.mod_lt _ hk⟩ : Fin k) = ⟨n + 1, hn⟩ :=
    Fin.ext (Nat.mod_eq_of_lt hn)
  simp only at h
  rw [he] at h
  exact h

/-- A cycle through the band is fixed by its first value and its `k - 1` steps, each one of
`2 w` offsets: at most `m (2 w)^(k - 1)` cycles. -/
theorem card_bandCycles_le (k : ℕ) (hk : 0 < k) (m w : ℕ) :
    (cycles k hk (range m) (fun _ => band m w)).card ≤ m * (2 * w) ^ (k - 1) := by
  classical
  let f : (Fin k → ℕ) → ℕ × (Fin (k - 1) → ℕ) := fun x =>
    (x ⟨0, hk⟩, fun j => x ⟨j.val + 1, by omega⟩ + w - x ⟨j.val, by omega⟩)
  have hmaps : ∀ x ∈ cycles k hk (range m) (fun _ => band m w),
      f x ∈ range m ×ˢ Fintype.piFinset (fun _ : Fin (k - 1) => range (2 * w)) := by
    intro x hx
    refine Finset.mem_product.mpr ⟨?_, Fintype.mem_piFinset.mpr (fun j => ?_)⟩
    · unfold cycles at hx
      exact (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hx).1) ⟨0, hk⟩
    · have hb := step_mem hx j.val (by omega)
      obtain ⟨-, h1, h2⟩ := mem_band.mp hb
      exact Finset.mem_range.mpr (by simp only [f]; omega)
  have hinj : Set.InjOn f (cycles k hk (range m) (fun _ => band m w) : Set (Fin k → ℕ)) := by
    intro x hx y hy hxy
    have h0 : x ⟨0, hk⟩ = y ⟨0, hk⟩ := congrArg Prod.fst hxy
    have hd : ∀ j : Fin (k - 1), x ⟨j.val + 1, by omega⟩ + w - x ⟨j.val, by omega⟩ =
        y ⟨j.val + 1, by omega⟩ + w - y ⟨j.val, by omega⟩ :=
      fun j => congrFun (congrArg Prod.snd hxy) j
    have key : ∀ n (hn : n < k), x ⟨n, hn⟩ = y ⟨n, hn⟩ := by
      intro n
      induction n with
      | zero => exact fun _ => h0
      | succ n ih =>
        intro hn
        have e1 := ih (by omega)
        have e2 := hd ⟨n, by omega⟩
        obtain ⟨-, bx1, -⟩ := mem_band.mp (step_mem hx n hn)
        obtain ⟨-, by1, -⟩ := mem_band.mp (step_mem hy n hn)
        simp only at e2
        omega
    funext i
    exact key i.val i.isLt
  calc (cycles k hk (range m) (fun _ => band m w)).card
      = ((cycles k hk (range m) (fun _ => band m w)).image f).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (range m ×ˢ Fintype.piFinset (fun _ : Fin (k - 1) => range (2 * w))).card :=
        Finset.card_le_card (fun z hz => by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
          exact hmaps x hx)
    _ = m * (2 * w) ^ (k - 1) := by
        rw [Finset.card_product, Finset.card_range, Fintype.card_piFinset]
        simp

/-- The steps of a cycle as a function on `ℕ`: step `j < k - 1` from `d`, none past them. -/
def stepAt {k : ℕ} (d : Fin (k - 1) → ℕ) (j : ℕ) : ℕ := if h : j < k - 1 then d ⟨j, h⟩ else 0

/-- The cycle from start `x0` through the steps `d`: value `i` is `x0` plus the first `i`
steps. -/
def climb (k x0 : ℕ) (d : Fin (k - 1) → ℕ) : Fin k → ℕ :=
  fun i => x0 + ∑ j ∈ range i.val, stepAt d j

lemma sum_stepAt_le {k s : ℕ} {d : Fin (k - 1) → ℕ} (hd : ∀ j, d j < s) (i : ℕ) :
    ∑ j ∈ range i, stepAt d j ≤ i * (s - 1) := by
  calc ∑ j ∈ range i, stepAt d j ≤ ∑ _j ∈ range i, (s - 1) := by
        apply Finset.sum_le_sum
        intro j _
        unfold stepAt
        split_ifs with h
        · have := hd ⟨j, h⟩
          omega
        · exact Nat.zero_le _
    _ = i * (s - 1) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Every start below `m - k w` with `k - 1` steps below `w / (k - 1)` closes a cycle through the
band: at least `(m - k w) (w / (k - 1))^(k - 1)` cycles. -/
theorem card_bandCycles_ge (k : ℕ) (hk : 2 ≤ k) (m w : ℕ) :
    (m - k * w) * (w / (k - 1)) ^ (k - 1) ≤
      (cycles k (by omega) (range m) (fun _ => band m w)).card := by
  classical
  obtain ⟨s, hsk, hs⟩ : ∃ s, (k - 1) * s ≤ w ∧ w / (k - 1) = s :=
    ⟨w / (k - 1), (by rw [Nat.mul_comm]; exact Nat.div_mul_le_self w (k - 1)), rfl⟩
  rw [hs]
  have hsw : s ≤ w := le_trans (Nat.le_mul_of_pos_left s (by omega)) hsk
  have hkw : w ≤ k * w := Nat.le_mul_of_pos_left w (by omega)
  have hmaps : ∀ p ∈ range (m - k * w) ×ˢ Fintype.piFinset (fun _ : Fin (k - 1) => range s),
      climb k p.1 p.2 ∈ cycles k (by omega) (range m) (fun _ => band m w) := by
    rintro ⟨x0, d⟩ hp
    dsimp only
    obtain ⟨hx0, hd⟩ := Finset.mem_product.mp hp
    have hx0' := Finset.mem_range.mp hx0
    have hd' : ∀ j, d j < s := fun j => Finset.mem_range.mp (Fintype.mem_piFinset.mp hd j)
    have hsum : ∀ i ≤ k - 1, ∑ j ∈ range i, stepAt d j ≤ (k - 1) * (s - 1) := by
      intro i hi
      calc _ ≤ i * (s - 1) := sum_stepAt_le hd' i
        _ ≤ (k - 1) * (s - 1) := Nat.mul_le_mul_right _ hi
    have hs1 : (k - 1) * (s - 1) + (k - 1) ≤ w := by
      rcases Nat.eq_zero_or_pos s with h0 | h0
      · exact absurd (hd' ⟨0, by omega⟩) (by omega)
      · have : (k - 1) * (s - 1) + (k - 1) = (k - 1) * s := by
          rw [← Nat.mul_succ]
          congr 1
          omega
        omega
    unfold cycles
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := hsum i.val (by omega)
      exact Finset.mem_range.mpr (by unfold climb; omega)
    · have hi := i.isLt
      by_cases hlast : i.val + 1 < k
      · have hmod : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt hlast
        have hstep : climb k x0 d ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ =
            climb k x0 d i + stepAt d i.val := by
          unfold climb
          simp only [hmod, Finset.sum_range_succ]
          ring
        rw [hstep]
        have h1 := hsum i.val (by omega)
        have h2 : stepAt d i.val < s := by
          unfold stepAt
          split_ifs with h
          · exact hd' _
          · omega
        have h3 : climb k x0 d i = x0 + ∑ j ∈ range i.val, stepAt d j := rfl
        refine mem_band.mpr ⟨⟨?_, ?_⟩, by omega, by omega⟩
        · rw [h3]
          omega
        · rw [h3]
          have h4 := hsum (i.val + 1) (by omega)
          rw [Finset.sum_range_succ] at h4
          omega
      · have hk1 : i.val = k - 1 := by omega
        have hmod : (i.val + 1) % k = 0 := by
          rw [show i.val + 1 = k by omega, Nat.mod_self]
        have hzero : climb k x0 d ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = x0 := by
          unfold climb
          simp only [hmod, Finset.range_zero, Finset.sum_empty, Nat.add_zero]
        rw [hzero]
        have h1 := hsum i.val (by omega)
        have h3 : climb k x0 d i = x0 + ∑ j ∈ range i.val, stepAt d j := rfl
        rw [h3]
        exact mem_band.mpr ⟨⟨by omega, by omega⟩, by omega, by omega⟩
  have hinj : Set.InjOn (fun p : ℕ × (Fin (k - 1) → ℕ) => climb k p.1 p.2)
      ((range (m - k * w) ×ˢ Fintype.piFinset (fun _ : Fin (k - 1) => range s) :
        Finset (ℕ × (Fin (k - 1) → ℕ))) : Set (ℕ × (Fin (k - 1) → ℕ))) := by
    rintro ⟨x0, d⟩ _ ⟨y0, e⟩ _ h
    have h0 := congrFun h ⟨0, by omega⟩
    simp only [climb, Finset.range_zero, Finset.sum_empty, Nat.add_zero] at h0
    subst h0
    have hde : ∀ j : Fin (k - 1), d j = e j := by
      intro j
      have h1 := congrFun h ⟨j.val + 1, by omega⟩
      have h2 := congrFun h ⟨j.val, by omega⟩
      simp only [climb, Finset.sum_range_succ] at h1 h2
      have hdj : stepAt d j.val = d j := by
        unfold stepAt
        split_ifs with hj
        · rfl
        · exact absurd j.isLt hj
      have hej : stepAt e j.val = e j := by
        unfold stepAt
        split_ifs with hj
        · rfl
        · exact absurd j.isLt hj
      omega
    exact Prod.ext rfl (funext hde)
  calc (m - k * w) * s ^ (k - 1)
      = (range (m - k * w) ×ˢ Fintype.piFinset (fun _ : Fin (k - 1) => range s)).card := by
        rw [Finset.card_product, Finset.card_range, Fintype.card_piFinset]
        simp
    _ = ((range (m - k * w) ×ˢ Fintype.piFinset (fun _ : Fin (k - 1) => range s)).image
          (fun p => climb k p.1 p.2)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ _ := Finset.card_le_card (fun z hz => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
          exact hmaps p hp)

/-- Flat `k`-cycle output on the band tracks `N w^(k - 2)`, with `N = k |band|` the relations'
total size and `w` the band's width (`width_band`): once `w ≥ k - 1` and `m ≥ 2 k w`, the
output is at most `2^k N w^(k - 2) / k` and at least `N w^(k - 2) / (4 k (2 (k - 1))^(k - 1))`.
-/
theorem band_tracks (k : ℕ) (hk : 2 ≤ k) (m w : ℕ) (hw : k - 1 ≤ w) (hm : 2 * k * w ≤ m) :
    k * (cycles k (by omega) (range m) (fun _ => band m w)).card ≤
        2 ^ k * (k * (band m w).card) * w ^ (k - 2) ∧
      k * (band m w).card * w ^ (k - 2) ≤
        4 * k * (2 * (k - 1)) ^ (k - 1) *
          (cycles k (by omega) (range m) (fun _ => band m w)).card := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have hup := card_bandCycles_le (j + 2) (by omega) m w
  have hlo := card_bandCycles_ge (j + 2) (by omega) m w
  have hb1 := card_band_le m w
  have hb2 := card_band_ge m w
  rw [show j + 2 - 1 = j + 1 by omega] at hup hlo hw ⊢
  rw [show j + 2 - 2 = j by omega]
  generalize (cycles (j + 2) (by omega) (range m) fun _ => band m w).card = C at hup hlo ⊢
  generalize (band m w).card = B at hb1 hb2 ⊢
  constructor
  · have h4 : 4 * w ≤ m := le_trans (Nat.mul_le_mul_right w (by omega : 4 ≤ 2 * (j + 2))) hm
    have hmw : m * w ≤ 2 * B := by
      calc m * w ≤ 2 * (m - w) * w := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * ((m - w) * w) := by ring
        _ ≤ 2 * B := Nat.mul_le_mul_left _ hb2
    calc (j + 2) * C ≤ (j + 2) * (m * (2 * w) ^ (j + 1)) := Nat.mul_le_mul_left _ hup
      _ = (j + 2) * 2 ^ (j + 1) * (m * w) * w ^ j := by ring
      _ ≤ (j + 2) * 2 ^ (j + 1) * (2 * B) * w ^ j := by gcongr
      _ = 2 ^ (j + 2) * ((j + 2) * B) * w ^ j := by ring
  · obtain ⟨s, hs⟩ : ∃ s, w / (j + 1) = s := ⟨_, rfl⟩
    rw [hs] at hlo
    have hws : w ≤ 2 * (j + 1) * s := by
      have h1 := Nat.div_add_mod w (j + 1)
      have h2 := Nat.mod_lt w (by omega : 0 < j + 1)
      have h3 : 1 ≤ s := by
        rw [← hs]
        exact Nat.div_pos (by omega) (by omega)
      rw [hs] at h1
      have h4 : (j + 1) * 1 ≤ (j + 1) * s := Nat.mul_le_mul_left _ h3
      rw [Nat.mul_assoc]
      generalize (j + 1) * s = Q at h1 h4 ⊢
      omega
    have hm2 : m ≤ 2 * (m - (j + 2) * w) := by
      have hm' : 2 * ((j + 2) * w) ≤ m := by
        rw [← Nat.mul_assoc]
        exact hm
      generalize (j + 2) * w = P at hm' ⊢
      omega
    calc (j + 2) * B * w ^ j ≤ (j + 2) * (m * (2 * w)) * w ^ j := by gcongr
      _ = 2 * (j + 2) * m * w ^ (j + 1) := by ring
      _ ≤ 2 * (j + 2) * m * (2 * (j + 1) * s) ^ (j + 1) := by gcongr
      _ = 2 * (j + 2) * (2 * (j + 1)) ^ (j + 1) * (m * s ^ (j + 1)) := by
          rw [mul_pow (2 * (j + 1)) s (j + 1)]
          ring
      _ ≤ 2 * (j + 2) * (2 * (j + 1)) ^ (j + 1) * (2 * (m - (j + 2) * w) * s ^ (j + 1)) := by
          gcongr
      _ = 4 * (j + 2) * (2 * (j + 1)) ^ (j + 1) * ((m - (j + 2) * w) * s ^ (j + 1)) := by ring
      _ ≤ 4 * (j + 2) * (2 * (j + 1)) ^ (j + 1) * C := Nat.mul_le_mul_left _ hlo

end FlatCycles

end BaseMonoidLattice
