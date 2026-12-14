/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.EdgeExtension

/-!
# Joint readings: finer than the pair of the tracks' readings

`docs/MULTI_BASE_LATTICE.md`, "Tracks and the combined base": joint readings are readings of the
combined base that factor through no track, and they can be finer than the pair of the tracks'
readings.

Every reading of the combined base is a function of the pair of the tracks' projections
(`ReadsTrace.reads_combined_base`), so nothing is finer than that pair; a reading that factors
through no track can still be a function of the pair of its own readings of the tracks (a pair of
track readings is one). Here two tracks share a clock `0`, track `0` carries the letter `1` and
track `1` the letter `2`. The count of pairs of a `1` and a `2` in one interval, extended by the
open interval at each edge (`J`, an `EdgeExtension.ext`), is a reading of the combined base: it
holds at every cut (`J_append`) and takes one value on words with equal projections (`J_trace`).
It factors through neither track (`J_not_track0`, `J_not_track1`), and it is finer than the pair
of its own readings of the two tracks: `0 1 0 2 0` and `0 1 2 0 0` read alike on each track, but
apart jointly (`J_finer`).
-/

@[expose] public section

namespace BaseMonoidLattice

namespace JointReadings

open ProjectionLemma EdgeExtension

deriving instance DecidableEq for EdgeExtension.Ext

/-- Track `0` carries the clock `0` and the letter `1`; track `1` the clock and the letter `2`. -/
def A : Fin 2 → Finset (Fin 3) := ![{0, 1}, {0, 2}]

/-- The content of an interval: its counts of `1`s and of `2`s. -/
def β : Fin 3 → Multiplicative (ℕ × ℕ) :=
  ![1, Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1)]

/-- An interval's value: its pairs of a `1` and a `2`. -/
def φ (p : Multiplicative (ℕ × ℕ)) : Multiplicative ℕ :=
  Multiplicative.ofAdd ((Multiplicative.toAdd p).1 * (Multiplicative.toAdd p).2)

/-- The joint reading: the pair count, extended by the open interval at each edge. -/
def J (u : List (Fin 3)) : Ext φ := ext {0} β φ (fun _ => 1) u

/-- It holds at every cut. -/
theorem J_append (u v : List (Fin 3)) : J (u ++ v) = J u * J v := ext_append _ _ _ _ u v

/-- It is a reading of the combined base: one value on words with equal projections. -/
theorem J_trace {u v : List (Fin 3)} (h : ∀ i, proj A i u = proj A i v) : J u = J v := by
  have hα : ∀ a, ∃ i, a ∈ A i := by decide
  have hS : ∀ a ∈ ({0} : Finset (Fin 3)), ∀ i, a ∈ A i := by decide
  exact ReadsTrace.reads_combined_base J J_append
    (ext_comm {0} β φ (fun _ => 1) hα hS (fun _ _ _ => mul_comm _ _))
    (fun a _ => hα a) (fun a _ => hα a) h

/-- It factors through neither track: track `0` reads `1 2` and `1` alike ... -/
theorem J_not_track0 : proj A 0 [1, 2] = proj A 0 [1] ∧ J [1, 2] ≠ J [1] := by
  decide

/-- ... and track `1` reads `1 2` and `2` alike. -/
theorem J_not_track1 : proj A 1 [1, 2] = proj A 1 [2] ∧ J [1, 2] ≠ J [2] := by
  decide

/-- It is finer than the pair of its own readings of the tracks: `0 1 0 2 0` and `0 1 2 0 0` read
alike on each track but apart jointly. -/
theorem J_finer : J (proj A 0 [0, 1, 0, 2, 0]) = J (proj A 0 [0, 1, 2, 0, 0]) ∧
    J (proj A 1 [0, 1, 0, 2, 0]) = J (proj A 1 [0, 1, 2, 0, 0]) ∧
    J [0, 1, 0, 2, 0] ≠ J [0, 1, 2, 0, 0] := by
  decide

end JointReadings

end BaseMonoidLattice
