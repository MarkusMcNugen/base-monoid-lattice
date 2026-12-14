/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.GreedyCover
public import BaseMonoidLattice.BandSharing

/-!
# The checker's greedy chain cover of the band

On the band of width `w` on `m` values, the checker's `chain_partition` (`GreedyCover.lean`) puts
`(i, j)` in chain `bandLab m w (i, j)`, the cover of `BandSharing.lean`.

Before `(i, j)` the chains are `0, …, nch w i j - 1`, chain `c` opening at `(c, 0)`, and chain
`c`'s tail is `tail m w i j c`: `H m w i c`, the last column of row `i` with label at least `c`,
for a chain above the tuple's label; `j - 1` for the label's chain when `(i, j - 1)` is in it; and
`H m w (i - 1) c` otherwise. Read as a threshold (`bandLab_spec`), the label is at most the number
of chains, equal to it exactly in column `0` (`bandLab_le_nch`). The tails fall strictly as the
chain number rises (`tail_anti`), the first one at most `j` is the label's, or there is none and
the label opens a new chain (`tail_label_le`, `lt_tail_below`), and the step carries the state to
the next tuple's (`tail_next`, `tail_end`, `tail_start`; `gstep_band`, `stateAt_start`). So the
pass over the band in lexicographic order (`bandList`, the only strictly increasing list of the
band's tuples: `mem_bandList`, `sorted_bandList`, `eq_bandList`) puts every tuple in chain
`bandLab` (`grun_row`, `grun_rows`, `grun_band`).
-/

@[expose] public section

namespace BaseMonoidLattice

namespace GreedyBand

open Greedy BandSharing

/-- The last column of row `r` with label at least `c`. -/
def H (m w r c : ℕ) : ℕ := min (r + w - 1 - 2 * c) (m - 1 - c)

/-- The tail of chain `c` before `(i, j)`. -/
def tail (m w i j c : ℕ) : ℕ :=
  if bandLab m w (i, j) < c then H m w i c
  else if c = bandLab m w (i, j) ∧ i + 1 - w < j ∧ bandLab m w (i, j - 1) = c then j - 1
  else H m w (i - 1) c

/-- The number of chains before `(i, j)`: chain `c` opens at `(c, 0)`. -/
def nch (w i j : ℕ) : ℕ := min w (if 0 < j then i + 1 else i)

variable {m w : ℕ}

/-- The label of `(i, j)` read as a threshold: it is at most `i`, `j + 2 c + 1 ≤ i + w` and
`j + c + 1 ≤ m` hold at it, and they fail one above it. -/
lemma bandLab_spec {i j : ℕ} (h1 : j < i + w) (h2 : j < m) :
    bandLab m w (i, j) ≤ i ∧ j + 2 * bandLab m w (i, j) + 1 ≤ i + w ∧
      j + bandLab m w (i, j) + 1 ≤ m ∧
      (bandLab m w (i, j) + 1 ≤ i → j + 2 * bandLab m w (i, j) + 3 ≤ i + w →
        m < j + bandLab m w (i, j) + 2) := by
  unfold bandLab
  dsimp only
  omega

/-- A tuple's label is at most the number of chains before it, and equal exactly in column `0`. -/
lemma bandLab_le_nch {i j : ℕ} (hi : i < m) (hj : j < m) (h1 : i < j + w) (h2 : j < i + w) :
    bandLab m w (i, j) ≤ nch w i j ∧ (bandLab m w (i, j) = nch w i j ↔ j = 0) := by
  have s := bandLab_spec (m := m) (w := w) h2 hj
  unfold nch
  split_ifs <;> omega

lemma tail_anti {i j k : ℕ} (hi : i < m) (hj : j < m) (h1 : i < j + w) (h2 : j < i + w)
    (hk : k + 1 < nch w i j) : tail m w i j (k + 1) < tail m w i j k := by
  have s := bandLab_spec (m := m) (w := w) h2 hj
  have s' := bandLab_spec (m := m) (w := w) (i := i) (j := j - 1) (by omega) (by omega)
  unfold tail H
  unfold nch at hk
  split_ifs at hk ⊢ <;> omega

lemma tail_label_le {i j : ℕ} (hi : i < m) (hj : j < m) (h1 : i < j + w) (h2 : j < i + w)
    (hl : bandLab m w (i, j) < nch w i j) : tail m w i j (bandLab m w (i, j)) ≤ j := by
  have s := bandLab_spec (m := m) (w := w) h2 hj
  have s' := bandLab_spec (m := m) (w := w) (i := i) (j := j - 1) (by omega) (by omega)
  unfold tail H
  unfold nch at hl
  split_ifs at hl ⊢ <;> omega

lemma lt_tail_below {i j k : ℕ} (hj : j < m) (h2 : j < i + w) (hk : k < bandLab m w (i, j)) :
    j < tail m w i j k := by
  have s := bandLab_spec (m := m) (w := w) h2 hj
  unfold tail H
  split_ifs <;> omega

lemma tail_next {i j c : ℕ} (hj : j + 1 < m) (h1 : i < j + w) (h2 : j + 1 < i + w)
    (hc : c < nch w i (j + 1)) :
    Function.update (tail m w i j) (bandLab m w (i, j)) j c = tail m w i (j + 1) c := by
  have s := bandLab_spec (m := m) (w := w) (i := i) (j := j) (by omega) (by omega)
  have s' := bandLab_spec (m := m) (w := w) (i := i) (j := j - 1) (by omega) (by omega)
  have s1 := bandLab_spec (m := m) (w := w) (i := i) (j := j + 1) h2 hj
  rw [Function.update_apply]
  unfold tail H
  unfold nch at hc
  simp only [Nat.add_sub_cancel]
  split_ifs at hc ⊢ <;> omega

lemma tail_end {i j c : ℕ} (hj : j < m) (h1 : i < j + w) (h2 : j < i + w)
    (hlast : m ≤ j + 1 ∨ i + w ≤ j + 1) (hc : c < min w (i + 1)) :
    Function.update (tail m w i j) (bandLab m w (i, j)) j c = H m w i c := by
  have s := bandLab_spec (m := m) (w := w) h2 hj
  have s' := bandLab_spec (m := m) (w := w) (i := i) (j := j - 1) (by omega) (by omega)
  rw [Function.update_apply]
  unfold tail H
  split_ifs <;> omega

lemma tail_start {i c : ℕ} (hi : i + 1 < m) (hw : 0 < w) (hc : c < min w (i + 1)) :
    tail m w (i + 1) (i + 1 + 1 - w) c = H m w i c := by
  have s := bandLab_spec (m := m) (w := w) (i := i + 1) (j := i + 1 + 1 - w) (by omega)
    (by omega)
  unfold tail H
  simp only [Nat.add_sub_cancel]
  split_ifs <;> omega

/-- The checker's state before `(i, j)`. -/
def stateAt (m w i j : ℕ) : List (ℕ × ℕ) × ℕ := (stateOf (tail m w i j) (nch w i j), nch w i j)

/-- The checker's state after row `i`. -/
def stateEnd (m w i : ℕ) : List (ℕ × ℕ) × ℕ :=
  (stateOf (H m w i) (min w (i + 1)), min w (i + 1))

/-- The step at `(i, j)` puts it in chain `bandLab` and leads to the state before `(i, j + 1)`, or
to the state after row `i` at the row's last column. -/
lemma gstep_band {i j : ℕ} (hi : i < m) (hj : j < m) (h1 : i < j + w) (h2 : j < i + w) :
    (gstep (stateAt m w i j) j).1 = bandLab m w (i, j) ∧
      (j + 1 < min m (i + w) → (gstep (stateAt m w i j) j).2 = stateAt m w i (j + 1)) ∧
      (min m (i + w) ≤ j + 1 → (gstep (stateAt m w i j) j).2 = stateEnd m w i) := by
  obtain ⟨hle, hiff⟩ := bandLab_le_nch hi hj h1 h2
  unfold stateAt stateEnd
  rcases Nat.lt_or_ge (bandLab m w (i, j)) (nch w i j) with hl | hl
  · have hj0 : j ≠ 0 := fun h => absurd (hiff.mpr h) (Nat.ne_of_lt hl)
    rw [gstep_join hl (fun k hk => tail_anti hi hj h1 h2 hk) (tail_label_le hi hj h1 h2 hl)
      (fun k hk => lt_tail_below hj h2 hk)]
    have e1 : nch w i (j + 1) = nch w i j := by
      unfold nch
      split_ifs <;> omega
    have e2 : min w (i + 1) = nch w i j := by
      unfold nch
      split_ifs <;> omega
    refine ⟨rfl, fun hn => ?_, fun hn => ?_⟩
    · rw [e1, stateOf_congr (fun c hc => tail_next (by omega) h1 (by omega) (e1 ▸ hc))]
    · rw [e2, stateOf_congr (fun c hc => tail_end hj h1 h2 (by omega) (e2 ▸ hc))]
  · have heq : bandLab m w (i, j) = nch w i j := le_antisymm hle hl
    have hj0 : j = 0 := hiff.mp heq
    rw [gstep_new (fun k hk => lt_tail_below hj h2 (heq ▸ hk)), ← heq]
    have e1 : nch w i (j + 1) = bandLab m w (i, j) + 1 := by
      rw [heq]
      unfold nch
      split_ifs <;> omega
    have e2 : min w (i + 1) = bandLab m w (i, j) + 1 := by
      rw [heq]
      unfold nch
      split_ifs <;> omega
    refine ⟨rfl, fun hn => ?_, fun hn => ?_⟩
    · rw [e1, stateOf_congr (fun c hc => tail_next (by omega) h1 (by omega) (e1 ▸ hc))]
    · rw [e2, stateOf_congr (fun c hc => tail_end hj h1 h2 (by omega) (e2 ▸ hc))]

/-- Row `i` of the band from column `j` on. -/
def rowFrom (m w i j : ℕ) : List (ℕ × ℕ) :=
  (List.range' j (min m (i + w) - j)).map (fun j' => (i, j'))

/-- Rows `i` to `m - 1` of the band, each from its first column. -/
def rowsFrom (m w i : ℕ) : List (ℕ × ℕ) :=
  (List.range' i (m - i)).flatMap (fun r => rowFrom m w r (r + 1 - w))

/-- The band's tuples in lexicographic order. -/
def bandList (m w : ℕ) : List (ℕ × ℕ) := rowsFrom m w 0

/-- The pass over row `i` from column `j` puts each tuple in chain `bandLab` and ends in the state
after row `i`. -/
lemma grun_row {i : ℕ} (hi : i < m) : ∀ k j, j + k + 1 = min m (i + w) → i + 1 - w ≤ j →
    grun (rowFrom m w i j) (stateAt m w i j) =
      ((rowFrom m w i j).map (bandLab m w), stateEnd m w i) := by
  intro k
  induction k with
  | zero =>
    intro j hk hj
    have hrow : rowFrom m w i j = [(i, j)] := by
      unfold rowFrom
      rw [show min m (i + w) - j = 1 by omega]
      rfl
    have hs := gstep_band (m := m) (w := w) (j := j) hi (by omega) (by omega) (by omega)
    rw [hrow]
    simp only [grun, List.map_cons, List.map_nil, hs.1, hs.2.2 (by omega)]
  | succ k ih =>
    intro j hk hj
    have hrow : rowFrom m w i j = (i, j) :: rowFrom m w i (j + 1) := by
      unfold rowFrom
      rw [show min m (i + w) - j = (min m (i + w) - (j + 1)) + 1 by omega, List.range'_succ,
        List.map_cons]
    have hs := gstep_band (m := m) (w := w) (j := j) hi (by omega) (by omega) (by omega)
    rw [hrow]
    simp only [grun, List.map_cons, hs.1, hs.2.1 (by omega), ih (j + 1) (by omega) (by omega)]

lemma stateAt_start (hw : 0 < w) {i : ℕ} (hi : i + 1 < m) :
    stateAt m w (i + 1) (i + 1 + 1 - w) = stateEnd m w i := by
  have hn : nch w (i + 1) (i + 1 + 1 - w) = min w (i + 1) := by
    unfold nch
    split_ifs <;> omega
  unfold stateAt stateEnd
  rw [hn, stateOf_congr (fun c hc => tail_start hi hw hc)]

lemma grun_rows (hw : 0 < w) : ∀ k i, i + k = m →
    (grun (rowsFrom m w i) (stateAt m w i (i + 1 - w))).1 = (rowsFrom m w i).map (bandLab m w) := by
  intro k
  induction k with
  | zero =>
    intro i hk
    have he : rowsFrom m w i = [] := by
      unfold rowsFrom
      rw [show m - i = 0 by omega]
      rfl
    rw [he]
    rfl
  | succ k ih =>
    intro i hk
    have hsplit : rowsFrom m w i = rowFrom m w i (i + 1 - w) ++ rowsFrom m w (i + 1) := by
      unfold rowsFrom
      rw [show m - i = (m - (i + 1)) + 1 by omega, List.range'_succ, List.flatMap_cons]
    rw [hsplit, grun_append, List.map_append,
      grun_row (by omega) (min m (i + w) - (i + 1 - w) - 1) (i + 1 - w) (by omega) le_rfl]
    dsimp only
    congr 1
    rcases Nat.lt_or_ge (i + 1) m with h | h
    · rw [← stateAt_start hw h]
      exact ih (i + 1) (by omega)
    · have he : rowsFrom m w (i + 1) = [] := by
        unfold rowsFrom
        rw [show m - (i + 1) = 0 by omega]
        rfl
      rw [he]
      rfl

/-- `chain_partition` on the band in lexicographic order puts every tuple in chain `bandLab`. -/
theorem grun_band (hw : 0 < w) :
    (grun (bandList m w) ([], 0)).1 = (bandList m w).map (bandLab m w) := by
  have h0 : stateAt m w 0 (0 + 1 - w) = ([], 0) := by
    have hn : nch w 0 (0 + 1 - w) = 0 := by
      unfold nch
      split_ifs <;> omega
    unfold stateAt
    rw [hn]
    rfl
  unfold bandList
  rw [← h0]
  exact grun_rows hw m 0 (by omega)

lemma mem_bandList {p : ℕ × ℕ} : p ∈ bandList m w ↔ p ∈ FlatCycles.band m w := by
  obtain ⟨i, j⟩ := p
  unfold bandList rowsFrom rowFrom
  rw [List.mem_flatMap, FlatCycles.mem_band]
  constructor
  · rintro ⟨r, hr, hp⟩
    rw [List.mem_range'_1] at hr
    obtain ⟨j', hj', he⟩ := List.mem_map.mp hp
    rw [List.mem_range'_1] at hj'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    omega
  · intro h
    refine ⟨i, List.mem_range'_1.mpr ⟨by omega, by omega⟩, List.mem_map.mpr
      ⟨j, List.mem_range'_1.mpr ⟨by omega, by omega⟩, rfl⟩⟩

lemma sorted_bandList : (bandList m w).Pairwise LexLt := by
  unfold bandList rowsFrom
  rw [List.pairwise_flatMap]
  refine ⟨fun r _ => ?_, ?_⟩
  · unfold rowFrom
    rw [List.pairwise_map]
    exact (List.pairwise_lt_range' (s := r + 1 - w) (n := min m (r + w) - (r + 1 - w))).imp
      (fun h => Or.inr ⟨rfl, h⟩)
  · refine (List.pairwise_lt_range' (s := 0) (n := m - 0)).imp (fun {a b} hab x hx y hy => ?_)
    unfold rowFrom at hx hy
    obtain ⟨j1, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j2, -, rfl⟩ := List.mem_map.mp hy
    exact Or.inl hab

/-- `bandList` is the only list of the band's tuples in strictly increasing lexicographic order,
so it is what `sorted` returns on the band. -/
lemma eq_bandList {l : List (ℕ × ℕ)} (hs : l.Pairwise LexLt)
    (hm : ∀ p, p ∈ l ↔ p ∈ FlatCycles.band m w) : l = bandList m w :=
  eq_of_lexLt hs sorted_bandList (fun p => by rw [hm, mem_bandList])

end GreedyBand

end BaseMonoidLattice
