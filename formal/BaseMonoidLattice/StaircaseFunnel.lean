/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.BipartiteWidth

/-!
# The staircase funnel's widths

`docs/MULTI_BASE_LATTICE.md`, O3: the staircase funnel (`staircase_funnel` in
`tools/multi_base/multi_base_hexagon_probe.py`) gives value `i` the `s` two-step values `(i, j)`,
`j < s`, two-step value `(i, j)` joining meeting value `i + j`. Numbered value-major, as `i s + j`,
its R2 (`r2Value`) is exactly `⌈s / 2⌉` wide (`width_r2Value`): the tuples with one `j / 2` form
a chain (`coveredBy_r2Value`), and the tuples with `j = s - 1 - 2 i`, `i < ⌈s / 2⌉`, are an
antichain. So a meeting value's `s` holders stay within twice the width. Numbered by meeting value
first, as `(i + j) s + j`, the conflict moves into R1, joining first steps `2 i + e` to the
two-step values (`r1Meet`), which is exactly `s` wide (`width_r1Meet`): one chain per `j`
(`coveredBy_r1Meet`), and the tuples of meeting value `s - 1` an antichain.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace Staircase

open FlatCycles

/-- R2 of the staircase funnel, its two-step values numbered value-major. -/
def r2Value (n s : ℕ) : Finset (ℕ × ℕ) :=
  (range n ×ˢ range s).image (fun x => (x.1 * s + x.2, x.1 + x.2))

/-- R1 of the staircase funnel, its two-step values numbered by meeting value first. -/
def r1Meet (n s : ℕ) : Finset (ℕ × ℕ) :=
  ((range n ×ˢ range 2) ×ˢ range s).image
    (fun x => (2 * x.1.1 + x.1.2, (x.1.1 + x.2) * s + x.2))

lemma mem_r2Value {n s : ℕ} {p : ℕ × ℕ} :
    p ∈ r2Value n s ↔ ∃ i j, (i < n ∧ j < s) ∧ (i * s + j, i + j) = p := by
  unfold r2Value
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_r1Meet {n s : ℕ} {p : ℕ × ℕ} :
    p ∈ r1Meet n s ↔ ∃ i e j, ((i < n ∧ e < 2) ∧ j < s) ∧ (2 * i + e, (i + j) * s + j) = p := by
  unfold r1Meet
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

/-- The tuples of R2 with one `j / 2` form a chain: `⌈s / 2⌉` chains cover it. -/
lemma coveredBy_r2Value {n s : ℕ} : CoveredBy (r2Value n s) ((s + 1) / 2) := by
  refine ⟨fun c => (r2Value n s).filter (fun p => p.1 % s / 2 = c.val), fun p hp => ?_,
    fun c p hp q hq => ?_⟩
  · obtain ⟨i, j, ⟨hi, hj⟩, rfl⟩ := mem_r2Value.mp hp
    have hm : (i * s + j) % s = j := radix_mod hj
    refine Finset.mem_biUnion.mpr ⟨⟨j / 2, by omega⟩, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨hp, ?_⟩⟩
    rw [hm]
  · obtain ⟨hp, hpc⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq, hqc⟩ := Finset.mem_filter.mp hq
    obtain ⟨i, j, ⟨hi, hj⟩, rfl⟩ := mem_r2Value.mp hp
    obtain ⟨i', j', ⟨hi', hj'⟩, rfl⟩ := mem_r2Value.mp hq
    rw [radix_mod hj] at hpc
    rw [radix_mod hj'] at hqc
    unfold Comparable
    dsimp only
    rcases lt_trichotomy i i' with h | rfl | h
    · have := radix_lt (b' := j') hj h
      exact Or.inl ⟨this.le, by omega⟩
    · rcases le_total j j' with h | h
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
    · have := radix_lt (b' := j) hj' h
      exact Or.inr ⟨this.le, by omega⟩

/-- R2 numbered value-major is exactly `⌈s / 2⌉` wide once there are that many values. -/
theorem width_r2Value {n s : ℕ} (hn : (s + 1) / 2 ≤ n) :
    width (r2Value n s) = (s + 1) / 2 := by
  apply le_antisymm (width_le coveredBy_r2Value)
  refine Bipartite.le_of_antichain (coveredBy_width _)
    (fun k : Fin ((s + 1) / 2) => (k.val * s + (s - 1 - 2 * k.val), k.val + (s - 1 - 2 * k.val)))
    (fun k => mem_r2Value.mpr ⟨k.val, s - 1 - 2 * k.val, ⟨by omega, by omega⟩, rfl⟩)
    (fun k k' h => ?_)
  have hk := k.isLt
  have hk' := k'.isLt
  unfold Comparable at h
  dsimp only at h
  apply Fin.ext
  rcases lt_trichotomy k.val k'.val with hlt | heq | hlt
  · have := radix_lt (b' := s - 1 - 2 * k'.val) (show s - 1 - 2 * k.val < s by omega) hlt
    omega
  · exact heq
  · have := radix_lt (b' := s - 1 - 2 * k.val) (show s - 1 - 2 * k'.val < s by omega) hlt
    omega

/-- The tuples of R1 with one `j` form a chain: `s` chains cover it. -/
lemma coveredBy_r1Meet {n s : ℕ} : CoveredBy (r1Meet n s) s := by
  refine ⟨fun c => (r1Meet n s).filter (fun p => p.2 % s = c.val), fun p hp => ?_,
    fun c p hp q hq => ?_⟩
  · obtain ⟨i, e, j, ⟨⟨hi, he⟩, hj⟩, rfl⟩ := mem_r1Meet.mp hp
    refine Finset.mem_biUnion.mpr ⟨⟨j, hj⟩, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨hp, ?_⟩⟩
    exact radix_mod hj
  · obtain ⟨hp, hpc⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq, hqc⟩ := Finset.mem_filter.mp hq
    obtain ⟨i, e, j, ⟨⟨hi, he⟩, hj⟩, rfl⟩ := mem_r1Meet.mp hp
    obtain ⟨i', e', j', ⟨⟨hi', he'⟩, hj'⟩, rfl⟩ := mem_r1Meet.mp hq
    dsimp only at hpc hqc
    rw [radix_mod hj] at hpc
    rw [radix_mod hj'] at hqc
    have hjj : j = j' := by omega
    subst hjj
    unfold Comparable
    dsimp only
    rcases lt_trichotomy i i' with h | rfl | h
    · have := radix_lt (b' := j) hj (show i + j < i' + j by omega)
      exact Or.inl ⟨by omega, this.le⟩
    · rcases le_total e e' with h | h
      · exact Or.inl ⟨by omega, le_rfl⟩
      · exact Or.inr ⟨by omega, le_rfl⟩
    · have := radix_lt (b' := j) hj (show i' + j < i + j by omega)
      exact Or.inr ⟨by omega, this.le⟩

/-- R1 numbered by meeting value first is exactly `s` wide once there are `s` values. -/
theorem width_r1Meet {n s : ℕ} (hn : s ≤ n) : width (r1Meet n s) = s := by
  apply le_antisymm (width_le coveredBy_r1Meet)
  refine Bipartite.le_of_antichain (coveredBy_width _)
    (fun k : Fin s => (2 * k.val, (k.val + (s - 1 - k.val)) * s + (s - 1 - k.val)))
    (fun k => mem_r1Meet.mpr ⟨k.val, 0, s - 1 - k.val, ⟨⟨by omega, by norm_num⟩, by omega⟩,
      by simp⟩)
    (fun k k' h => ?_)
  have hk := k.isLt
  have hk' := k'.isLt
  unfold Comparable at h
  dsimp only at h
  have e1 : k.val + (s - 1 - k.val) = s - 1 := by omega
  have e2 : k'.val + (s - 1 - k'.val) = s - 1 := by omega
  rw [e1, e2] at h
  apply Fin.ext
  omega

end Staircase

end BaseMonoidLattice
