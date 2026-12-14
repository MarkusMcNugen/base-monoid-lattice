/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.CutValue

/-!
# Counting arc sets from their last tuple

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values. The arc sets
over the `L` positions from `i` (`arcsFrom`) are counted from their end: removing the first tuple
leaves an arc set over the `L - 1` positions from `i + 1`, and the removed tuple enters the start
of the rest. So when every tuple of `A` before the last position has at most `T` tuples into each
value at its position, the arc sets number at most `T^(L-1) |A|` (`card_arcsFrom_le`); counted from
their start by removing the last tuple, the same holds when every tuple after the first position
has at most `T` tuples out of each value (`card_arcsFrom_le_fwd`). A window of a cut plan is such a
run of positions (`window_eq`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

variable {V : Type*} {k : ℕ} (dom : V → ZMod k)

/-- The `L` positions from `i`. -/
def run (i : ZMod k) (L : ℕ) : Finset (ZMod k) :=
  (Finset.range L).image (fun r : ℕ => i + (r : ZMod k))

open Classical in
/-- The arc sets over the `L` positions from `i`. -/
noncomputable def arcsFrom (A : Finset (V × V)) (i : ZMod k) (L : ℕ) : Finset (Finset (V × V)) :=
  A.powerset.filter (fun X => IsArcSet dom A (run i L) X)

variable {dom}

lemma mem_run {i j : ZMod k} {L : ℕ} : j ∈ run i L ↔ ∃ r < L, i + (r : ZMod k) = j := by
  unfold run
  simp only [Finset.mem_image, Finset.mem_range]

lemma mem_arcsFrom {A X : Finset (V × V)} {i : ZMod k} {L : ℕ} :
    X ∈ arcsFrom dom A i L ↔ IsArcSet dom A (run i L) X := by
  classical
  unfold arcsFrom
  rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

/-- A window of a cut plan is the run of its length from its cut. -/
lemma window_eq {m : ℕ} (P : CutPlan k m) (t : ZMod m) : P.window t = run (P.c t) (P.len t) := rfl

/-- The positions after `i` in a run of `L + 1` from `i`, with `L + 1 ≤ k`, are the run of `L`
from `i + 1`, and `i` is not among them. -/
lemma run_succ [NeZero k] {i : ZMod k} {L : ℕ} (hL : L + 1 ≤ k) :
    run (i + 1) L = (run i (L + 1)).erase i := by
  ext j
  rw [Finset.mem_erase, mem_run, mem_run]
  constructor
  · rintro ⟨r, hr, rfl⟩
    refine ⟨?_, r + 1, by omega, by rw [Nat.cast_succ]; ring⟩
    intro h
    have h0 : ((r + 1 : ℕ) : ZMod k) = 0 := by
      rw [Nat.cast_succ]
      have := congrArg (fun z => z - i) h
      simp only [sub_self] at this
      rw [← this]
      ring
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact absurd (Nat.le_of_dvd (by omega) h0) (by omega)
  · rintro ⟨hne, r, hr, rfl⟩
    rcases Nat.eq_zero_or_pos r with h0 | hpos
    · subst h0
      simp at hne
    · refine ⟨r - 1, by omega, ?_⟩
      have : ((r - 1 : ℕ) : ZMod k) = (r : ZMod k) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [this]
      ring

/-- An arc set over a run of one position is a single tuple of `A`. -/
lemma card_arcsFrom_one_le (A : Finset (V × V)) (i : ZMod k) :
    (arcsFrom dom A i 1).card ≤ A.card := by
  classical
  have hsub : arcsFrom dom A i 1 ⊆ A.image (fun e => ({e} : Finset (V × V))) := by
    intro X hX
    have hXa := mem_arcsFrom.mp hX
    have hi : i ∈ run i 1 := mem_run.mpr ⟨0, by omega, by simp⟩
    obtain ⟨e, ⟨he, hei⟩, heu⟩ := hXa.2.1 i hi
    refine Finset.mem_image.mpr ⟨e, hXa.1 he, ?_⟩
    ext f
    rw [Finset.mem_singleton]
    constructor
    · rintro rfl
      exact he
    · intro hf
      have hfr := hXa.2.2.1 f hf
      obtain ⟨r, hr, hri⟩ := mem_run.mp hfr
      have hr0 : r = 0 := by omega
      subst hr0
      exact heu f ⟨hf, by rw [← hri]; simp⟩
  calc (arcsFrom dom A i 1).card ≤ (A.image (fun e => ({e} : Finset (V × V)))).card :=
        Finset.card_le_card hsub
    _ ≤ A.card := Finset.card_image_le

/-- Arc sets over a run of `L + 1` positions number at most `T` times those over the run of `L`
from the next position, when the tuples at the first position have at most `T` into each value. -/
lemma card_arcsFrom_succ_le [DecidableEq V] [NeZero k] (A : Finset (V × V)) (i : ZMod k) {L : ℕ}
    (hL1 : 1 ≤ L) (hL : L + 1 ≤ k) {T : ℕ}
    (hT : ∀ v, (A.filter (fun e => dom e.1 = i ∧ e.2 = v)).card ≤ T) :
    (arcsFrom dom A i (L + 1)).card ≤ T * (arcsFrom dom A (i + 1) L).card := by
  classical
  have hrun := run_succ (i := i) hL
  have hi : i ∈ run i (L + 1) := mem_run.mpr ⟨0, by omega, by simp⟩
  have himg : (arcsFrom dom A i (L + 1)).image (fun X => X.filter (fun e => dom e.1 ≠ i)) ⊆
      arcsFrom dom A (i + 1) L := by
    intro Y hY
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hY
    have hXa := mem_arcsFrom.mp hX
    refine mem_arcsFrom.mpr ⟨(Finset.filter_subset _ _).trans hXa.1, ?_, ?_, ?_⟩
    · intro j hj
      rw [hrun, Finset.mem_erase] at hj
      obtain ⟨e, ⟨he, hej⟩, heu⟩ := hXa.2.1 j hj.2
      refine ⟨e, ⟨Finset.mem_filter.mpr ⟨he, hej ▸ hj.1⟩, hej⟩, ?_⟩
      rintro f ⟨hf, hfj⟩
      exact heu f ⟨(Finset.mem_filter.mp hf).1, hfj⟩
    · intro e he
      have he' := Finset.mem_filter.mp he
      rw [hrun, Finset.mem_erase]
      exact ⟨he'.2, hXa.2.2.1 e he'.1⟩
    · intro e he f hf h
      exact hXa.2.2.2 e (Finset.mem_filter.mp he).1 f (Finset.mem_filter.mp hf).1 h
  calc (arcsFrom dom A i (L + 1)).card
      ≤ T * ((arcsFrom dom A i (L + 1)).image
          (fun X => X.filter (fun e => dom e.1 ≠ i))).card := by
        apply Finset.card_le_mul_card_image
        intro Y hY
        obtain ⟨X₀, hX₀, rfl⟩ := Finset.mem_image.mp hY
        have hYa := mem_arcsFrom.mp (himg hY)
        have hi1 : i + 1 ∈ run (i + 1) L := mem_run.mpr ⟨0, by omega, by simp⟩
        obtain ⟨f₀, ⟨hf₀, hf₀d⟩, _⟩ := hYa.2.1 (i + 1) hi1
        calc ((arcsFrom dom A i (L + 1)).filter
              (fun X => X.filter (fun e => dom e.1 ≠ i) =
                X₀.filter (fun e => dom e.1 ≠ i))).card
            ≤ (A.filter (fun e => dom e.1 = i ∧ e.2 = f₀.1)).card := by
              apply Finset.card_le_card_of_injOn
                (fun X => if h : ∃ e ∈ X, dom e.1 = i then h.choose else f₀)
              · intro X hX
                have hX' := Finset.mem_filter.mp (Finset.mem_coe.mp hX)
                have hXa := mem_arcsFrom.mp hX'.1
                have hex : ∃ e ∈ X, dom e.1 = i := by
                  obtain ⟨e, ⟨he, hei⟩, _⟩ := hXa.2.1 i hi
                  exact ⟨e, he, hei⟩
                simp only [hex, ↓reduceDIte]
                obtain ⟨he, hei⟩ := hex.choose_spec
                apply Finset.mem_coe.mpr
                rw [Finset.mem_filter]
                refine ⟨hXa.1 he, hei, ?_⟩
                have hf₀X : f₀ ∈ X := by
                  have := hX'.2 ▸ hf₀
                  exact (Finset.mem_filter.mp this).1
                exact (hXa.2.2.2 hex.choose he f₀ hf₀X (by rw [hf₀d, hei])).symm
              · intro X hX X' hX' hXX
                have hXf := Finset.mem_filter.mp (Finset.mem_coe.mp hX)
                have hX'f := Finset.mem_filter.mp (Finset.mem_coe.mp hX')
                have hXa := mem_arcsFrom.mp hXf.1
                have hX'a := mem_arcsFrom.mp hX'f.1
                have hex : ∃ e ∈ X, dom e.1 = i := by
                  obtain ⟨e, ⟨he, hei⟩, _⟩ := hXa.2.1 i hi
                  exact ⟨e, he, hei⟩
                have hex' : ∃ e ∈ X', dom e.1 = i := by
                  obtain ⟨e, ⟨he, hei⟩, _⟩ := hX'a.2.1 i hi
                  exact ⟨e, he, hei⟩
                simp only [hex, hex', ↓reduceDIte] at hXX
                have hsplit : ∀ Z : Finset (V × V), IsArcSet dom A (run i (L + 1)) Z →
                    ∀ (hz : ∃ e ∈ Z, dom e.1 = i),
                      Z = insert hz.choose (Z.filter (fun e => dom e.1 ≠ i)) := by
                  intro Z hZ hz
                  ext e
                  rw [Finset.mem_insert, Finset.mem_filter]
                  constructor
                  · intro he
                    by_cases hei : dom e.1 = i
                    · left
                      obtain ⟨_, _, hu⟩ := hZ.2.1 i hi
                      exact (hu e ⟨he, hei⟩).trans (hu _ hz.choose_spec).symm
                    · exact Or.inr ⟨he, hei⟩
                  · rintro (rfl | ⟨he, _⟩)
                    · exact hz.choose_spec.1
                    · exact he
                rw [hsplit X hXa hex, hsplit X' hX'a hex', hXX, hXf.2, hX'f.2]
          _ ≤ T := hT _
    _ ≤ T * (arcsFrom dom A (i + 1) L).card := Nat.mul_le_mul_left _ (Finset.card_le_card himg)

/-- Counted from their end: when the tuples of `A` at every position before the last of a run of
`L ≥ 1` positions, `L ≤ k`, have at most `T` tuples into each value, the arc sets over the run
number at most `T^(L-1) |A|`. -/
theorem card_arcsFrom_le [DecidableEq V] [NeZero k] (A : Finset (V × V)) {T : ℕ} :
    ∀ (L : ℕ) (i : ZMod k), 1 ≤ L → L ≤ k →
      (∀ j : ℕ, j + 1 < L → ∀ v,
        (A.filter (fun e => dom e.1 = i + (j : ZMod k) ∧ e.2 = v)).card ≤ T) →
      (arcsFrom dom A i L).card ≤ T ^ (L - 1) * A.card
  | 0, _, h1, _, _ => absurd h1 (by omega)
  | 1, i, _, _, _ => by simpa using card_arcsFrom_one_le A i
  | L + 2, i, _, hL, hT => by
      have hstep := card_arcsFrom_succ_le (dom := dom) A i (L := L + 1) (by omega) hL
        (T := T) (fun v => by simpa using hT 0 (by omega) v)
      have hrec := card_arcsFrom_le A (L + 1) (i + 1) (by omega) (by omega) (by
        intro j hj v
        have h := hT (j + 1) (by omega) v
        rw [Nat.cast_succ] at h
        have he : i + ((j : ZMod k) + 1) = i + 1 + (j : ZMod k) := by ring
        rw [he] at h
        exact h)
      calc (arcsFrom dom A i (L + 2)).card ≤ T * (arcsFrom dom A (i + 1) (L + 1)).card := hstep
        _ ≤ T * (T ^ (L + 1 - 1) * A.card) := Nat.mul_le_mul_left _ hrec
        _ = T ^ (L + 2 - 1) * A.card := by
            rw [show L + 1 - 1 = L by omega, show L + 2 - 1 = L + 1 by omega]
            ring

/-- The run of `L` from `i`, with `L + 1 ≤ k`, is the run of `L + 1` without its last position. -/
lemma run_succ_last [NeZero k] {i : ZMod k} {L : ℕ} (hL : L + 1 ≤ k) :
    run i L = (run i (L + 1)).erase (i + (L : ZMod k)) := by
  ext j
  rw [Finset.mem_erase, mem_run, mem_run]
  constructor
  · rintro ⟨r, hr, rfl⟩
    refine ⟨?_, r, by omega, rfl⟩
    intro h
    have h' : ((r : ℕ) : ZMod k) = ((L : ℕ) : ZMod k) := add_left_cancel h
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at h'
    omega
  · rintro ⟨hne, r, hr, rfl⟩
    refine ⟨r, ?_, rfl⟩
    by_contra hge
    exact hne (by rw [show r = L by omega])

/-- Arc sets over a run of `L + 1` positions number at most `T` times those over the run of its
first `L`, when the tuples at its last position have at most `T` out of each value. -/
lemma card_arcsFrom_succ_le_fwd [DecidableEq V] [NeZero k] (A : Finset (V × V)) (i : ZMod k)
    {L : ℕ} (hL1 : 1 ≤ L) (hL : L + 1 ≤ k) {T : ℕ}
    (hT : ∀ v, (A.filter (fun e => dom e.1 = i + (L : ZMod k) ∧ e.1 = v)).card ≤ T) :
    (arcsFrom dom A i (L + 1)).card ≤ T * (arcsFrom dom A i L).card := by
  classical
  have hrun := run_succ_last (i := i) hL
  set q : ZMod k := i + (L : ZMod k) with hq
  have hlast : q ∈ run i (L + 1) := mem_run.mpr ⟨L, by omega, rfl⟩
  have himg : (arcsFrom dom A i (L + 1)).image (fun X => X.filter (fun e => dom e.1 ≠ q)) ⊆
      arcsFrom dom A i L := by
    intro Y hY
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hY
    have hXa := mem_arcsFrom.mp hX
    refine mem_arcsFrom.mpr ⟨(Finset.filter_subset _ _).trans hXa.1, ?_, ?_, ?_⟩
    · intro j hj
      rw [hrun, Finset.mem_erase] at hj
      obtain ⟨e, ⟨he, hej⟩, heu⟩ := hXa.2.1 j hj.2
      refine ⟨e, ⟨Finset.mem_filter.mpr ⟨he, hej ▸ hj.1⟩, hej⟩, ?_⟩
      rintro f ⟨hf, hfj⟩
      exact heu f ⟨(Finset.mem_filter.mp hf).1, hfj⟩
    · intro e he
      have he' := Finset.mem_filter.mp he
      rw [hrun, Finset.mem_erase]
      exact ⟨he'.2, hXa.2.2.1 e he'.1⟩
    · intro e he f hf h
      exact hXa.2.2.2 e (Finset.mem_filter.mp he).1 f (Finset.mem_filter.mp hf).1 h
  calc (arcsFrom dom A i (L + 1)).card
      ≤ T * ((arcsFrom dom A i (L + 1)).image
          (fun X => X.filter (fun e => dom e.1 ≠ q))).card := by
        apply Finset.card_le_mul_card_image
        intro Y hY
        obtain ⟨X₀, hX₀, rfl⟩ := Finset.mem_image.mp hY
        have hYa := mem_arcsFrom.mp (himg hY)
        have hp : i + ((L - 1 : ℕ) : ZMod k) ∈ run i L := mem_run.mpr ⟨L - 1, by omega, rfl⟩
        obtain ⟨f₀, ⟨hf₀, hf₀d⟩, _⟩ := hYa.2.1 _ hp
        have hstep : q = dom f₀.1 + 1 := by
          rw [hf₀d, hq, Nat.cast_sub hL1, Nat.cast_one]
          ring
        calc ((arcsFrom dom A i (L + 1)).filter
              (fun X => X.filter (fun e => dom e.1 ≠ q) =
                X₀.filter (fun e => dom e.1 ≠ q))).card
            ≤ (A.filter (fun e => dom e.1 = q ∧ e.1 = f₀.2)).card := by
              apply Finset.card_le_card_of_injOn
                (fun X => if h : ∃ e ∈ X, dom e.1 = q then h.choose else f₀)
              · intro X hX
                have hX' := Finset.mem_filter.mp (Finset.mem_coe.mp hX)
                have hXa := mem_arcsFrom.mp hX'.1
                have hex : ∃ e ∈ X, dom e.1 = q := by
                  obtain ⟨e, ⟨he, hei⟩, _⟩ := hXa.2.1 q hlast
                  exact ⟨e, he, hei⟩
                simp only [hex, ↓reduceDIte]
                obtain ⟨he, hei⟩ := hex.choose_spec
                apply Finset.mem_coe.mpr
                rw [Finset.mem_filter]
                refine ⟨hXa.1 he, hei, ?_⟩
                have hf₀X : f₀ ∈ X := by
                  have := hX'.2 ▸ hf₀
                  exact (Finset.mem_filter.mp this).1
                exact hXa.2.2.2 f₀ hf₀X hex.choose he (by rw [hei, hstep])
              · intro X hX X' hX' hXX
                have hXf := Finset.mem_filter.mp (Finset.mem_coe.mp hX)
                have hX'f := Finset.mem_filter.mp (Finset.mem_coe.mp hX')
                have hXa := mem_arcsFrom.mp hXf.1
                have hX'a := mem_arcsFrom.mp hX'f.1
                have hex : ∃ e ∈ X, dom e.1 = q := by
                  obtain ⟨e, ⟨he, hei⟩, _⟩ := hXa.2.1 q hlast
                  exact ⟨e, he, hei⟩
                have hex' : ∃ e ∈ X', dom e.1 = q := by
                  obtain ⟨e, ⟨he, hei⟩, _⟩ := hX'a.2.1 q hlast
                  exact ⟨e, he, hei⟩
                simp only [hex, hex', ↓reduceDIte] at hXX
                have hsplit : ∀ Z : Finset (V × V), IsArcSet dom A (run i (L + 1)) Z →
                    ∀ (hz : ∃ e ∈ Z, dom e.1 = q),
                      Z = insert hz.choose (Z.filter (fun e => dom e.1 ≠ q)) := by
                  intro Z hZ hz
                  ext e
                  rw [Finset.mem_insert, Finset.mem_filter]
                  constructor
                  · intro he
                    by_cases hei : dom e.1 = q
                    · left
                      obtain ⟨_, _, hu⟩ := hZ.2.1 q hlast
                      exact (hu e ⟨he, hei⟩).trans (hu _ hz.choose_spec).symm
                    · exact Or.inr ⟨he, hei⟩
                  · rintro (rfl | ⟨he, _⟩)
                    · exact hz.choose_spec.1
                    · exact he
                rw [hsplit X hXa hex, hsplit X' hX'a hex', hXX, hXf.2, hX'f.2]
          _ ≤ T := hT _
    _ ≤ T * (arcsFrom dom A i L).card := Nat.mul_le_mul_left _ (Finset.card_le_card himg)

/-- Counted from their start: when the tuples of `A` at every position after the first of a run
of `L ≥ 1` positions, `L ≤ k`, have at most `T` tuples out of each value, the arc sets over the run
number at most `T^(L-1) |A|`. -/
theorem card_arcsFrom_le_fwd [DecidableEq V] [NeZero k] (A : Finset (V × V)) {T : ℕ}
    (i : ZMod k) : ∀ (L : ℕ), 1 ≤ L → L ≤ k →
      (∀ j : ℕ, 1 ≤ j → j < L → ∀ v,
        (A.filter (fun e => dom e.1 = i + (j : ZMod k) ∧ e.1 = v)).card ≤ T) →
      (arcsFrom dom A i L).card ≤ T ^ (L - 1) * A.card
  | 0, h1, _, _ => absurd h1 (by omega)
  | 1, _, _, _ => by simpa using card_arcsFrom_one_le A i
  | L + 2, _, hL, hT => by
      have hstep := card_arcsFrom_succ_le_fwd (dom := dom) A i (L := L + 1) (by omega) hL
        (T := T) (fun v => hT (L + 1) (by omega) (by omega) v)
      have hrec := card_arcsFrom_le_fwd A i (L + 1) (by omega) (by omega)
        (fun j hj1 hj v => hT j hj1 (by omega) v)
      calc (arcsFrom dom A i (L + 2)).card ≤ T * (arcsFrom dom A i (L + 1)).card := hstep
        _ ≤ T * (T ^ (L + 1 - 1) * A.card) := Nat.mul_le_mul_left _ hrec
        _ = T ^ (L + 2 - 1) * A.card := by
            rw [show L + 1 - 1 = L by omega, show L + 2 - 1 = L + 1 by omega]
            ring

end CutValue

end BaseMonoidLattice
