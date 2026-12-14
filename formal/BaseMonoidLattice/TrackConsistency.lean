/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import Mathlib

/-!
# Global consistency: pairwise agreement is not enough

`docs/MULTI_BASE_LATTICE.md`, "Global consistency": with three or more tracks, agreement on every
pair of tracks does not imply one global order. A word's projection onto a track keeps the track's
letters (`proj`). Tracks over `{a, b}`, `{b, c}` and `{c, a}` holding `ab`, `bc` and `ca` agree on
every pair, each pair's words being the projections of one word over the pair's letters
(`pairwise_ok`), but no word projects onto all three (`no_global`). With any number of further
tracks, empty, every pair still agrees (`pairwise_more`) and no word projects onto all of them
(`no_global_more`), so synchronization is checked globally.
-/

@[expose] public section

namespace BaseMonoidLattice

namespace TrackConsistency

/-- The projection of a word onto a track's letters. -/
def proj (A : Finset (Fin 3)) (u : List (Fin 3)) : List (Fin 3) := u.filter (· ∈ A)

/-- The letters `a`, `b`, `c` are `0`, `1`, `2`; the tracks `{a, b}`, `{b, c}`, `{c, a}`. -/
def A1 : Finset (Fin 3) := {0, 1}
def A2 : Finset (Fin 3) := {1, 2}
def A3 : Finset (Fin 3) := {2, 0}

/-- Every pair agrees: `abc` projects onto `ab` and `bc`, `bca` onto `bc` and `ca`, `cab` onto
`ca` and `ab`. -/
theorem pairwise_ok :
    (proj A1 [0, 1, 2] = [0, 1] ∧ proj A2 [0, 1, 2] = [1, 2]) ∧
    (proj A2 [1, 2, 0] = [1, 2] ∧ proj A3 [1, 2, 0] = [2, 0]) ∧
    (proj A3 [2, 0, 1] = [2, 0] ∧ proj A1 [2, 0, 1] = [0, 1]) := by decide

/-- No word projects onto `ab`, `bc` and `ca` at once. -/
theorem no_global : ¬ ∃ u : List (Fin 3),
    proj A1 u = [0, 1] ∧ proj A2 u = [1, 2] ∧ proj A3 u = [2, 0] := by
  rintro ⟨u, h1, h2, h3⟩
  have hc : ∀ x : Fin 3, u.count x ≤ 1 := by
    intro x
    match x with
    | 0 =>
      have h := congrArg (List.count (0 : Fin 3)) h1
      rw [proj, List.count_filter (by decide)] at h
      rw [h]
      decide
    | 1 =>
      have h := congrArg (List.count (1 : Fin 3)) h1
      rw [proj, List.count_filter (by decide)] at h
      rw [h]
      decide
    | 2 =>
      have h := congrArg (List.count (2 : Fin 3)) h2
      rw [proj, List.count_filter (by decide)] at h
      rw [h]
      decide
  have hnd : u.Nodup := List.nodup_iff_count_le_one.mpr hc
  have hlen : u.length ≤ 3 := by simpa using hnd.length_le_card
  have key : ∀ v : List (Fin 3), v.length ≤ 3 →
      ¬ (proj A1 v = [0, 1] ∧ proj A2 v = [1, 2] ∧ proj A3 v = [2, 0]) := by
    intro v hv
    match v, hv with
    | [], _ => decide
    | [x], _ => revert x; decide
    | [x, y], _ => revert x y; decide
    | [x, y, z], _ => revert x y z; decide
    | _ :: _ :: _ :: _ :: _, hv => exact absurd hv (by simp)
  exact key u hlen ⟨h1, h2, h3⟩

/-- Track `i`: the three of the triangle, then empty tracks. -/
def tracks (i : ℕ) : Finset (Fin 3) :=
  if i = 0 then A1 else if i = 1 then A2 else if i = 2 then A3 else ∅

/-- Track `i`'s word: `ab`, `bc`, `ca`, then empty words. -/
def words (i : ℕ) : List (Fin 3) :=
  if i = 0 then [0, 1] else if i = 1 then [1, 2] else if i = 2 then [2, 0] else []

/-- A word over each pair of the triangle's tracks. -/
def pairWit (i j : ℕ) : List (Fin 3) :=
  if i = j then words i
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then [0, 1, 2]
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then [1, 2, 0]
  else [2, 0, 1]

lemma pair_ok : ∀ i < 3, ∀ j < 3,
    proj (tracks i) (pairWit i j) = words i ∧ proj (tracks j) (pairWit i j) = words j := by
  decide

lemma self_ok : ∀ i < 3, proj (tracks i) (words i) = words i := by decide

lemma beyond {i : ℕ} (hi : 3 ≤ i) : tracks i = ∅ ∧ words i = [] := by
  unfold tracks words
  simp only [show i ≠ 0 by omega, show i ≠ 1 by omega, show i ≠ 2 by omega, ↓reduceIte,
    and_self]

lemma proj_empty (u : List (Fin 3)) : proj ∅ u = [] := by
  unfold proj
  simp

lemma self_ok' (i : ℕ) : proj (tracks i) (words i) = words i := by
  by_cases hi : i < 3
  · exact self_ok i hi
  · obtain ⟨h1, h2⟩ := beyond (by omega : 3 ≤ i)
    rw [h1, h2, proj_empty]

/-- With any number of tracks, every pair agrees. -/
theorem pairwise_more (i j : ℕ) :
    ∃ u : List (Fin 3), proj (tracks i) u = words i ∧ proj (tracks j) u = words j := by
  by_cases hi : i < 3
  · by_cases hj : j < 3
    · exact ⟨pairWit i j, pair_ok i hi j hj⟩
    · obtain ⟨h1, h2⟩ := beyond (by omega : 3 ≤ j)
      exact ⟨words i, self_ok' i, by rw [h1, h2, proj_empty]⟩
  · obtain ⟨h1, h2⟩ := beyond (by omega : 3 ≤ i)
    exact ⟨words j, by rw [h1, h2, proj_empty], self_ok' j⟩

/-- With three or more tracks, no word projects onto every track's word. -/
theorem no_global_more {n : ℕ} (hn : 3 ≤ n) :
    ¬ ∃ u : List (Fin 3), ∀ i < n, proj (tracks i) u = words i := by
  rintro ⟨u, hu⟩
  exact no_global ⟨u, hu 0 (by omega), hu 1 (by omega), hu 2 (by omega)⟩

end TrackConsistency

end BaseMonoidLattice
