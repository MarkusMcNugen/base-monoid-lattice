/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.ClusterFamily
public import BaseMonoidLattice.LemmaTAttained
public import BaseMonoidLattice.MultKeying
public import BaseMonoidLattice.BipartiteWidth

/-!
# The held family: shared rest starts and the value keyed by multiplicity

`docs/MULTI_BASE_LATTICE.md`, R9, the held family (`held_instance` of
`tools/multi_base/multi_base_hexagon_probe.py`): R9's cluster family with its values in `w - 2`
super-groups of `2 w` that share their `w` rest starts. Its first two relations are
`LemmaTAttained.held0` and `held1` (width `w`, `held_chain0`, `held_chain1`); its two-step and
meeting relations are the cluster family's at `g = w - 2` (`ClusterFamily.rel w (w - 2) i`, so the
`X5 = (w - 2) w` rest starts); and `R5` joins every rest start `(m / 2 w) w + i` to the holder
`m (w + 1)` of each of the `2 w` members `m` of its super-group, with one dead end past the last
member of each super-group.

Every rest start is held by `2 w` values (`held_by`); the opposite-rest value's B contents still
count `(w - 2) w^2 (w 2^(w-1) - w)` (`bEntries_eq`), the holders of a rest start sharing them; and
because every rest start is held by more than the width `w`, the value keyed by multiplicity keys
all of them opposite-wise, paying the same `(w - 2) w^2 (w 2^(w-1) - w)` (`multEntries_eq`). The
family's count `N` is `(w - 2) w (2 w + 1) + …` (`card_N`, `default_values`), and `w - 2`
super-groups are the most that keep `R1` of width `w`: a `(w + 1)`-antichain appears at `w - 1`
(`width_R1`, `regrow_widens_R1`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace HeldFamily

open SixDomains
open LemmaTAttained (band part nVals hpad nY1 nQ held0 held1 mem_held0 mem_held1 heldCh0 heldCh1
  heldCh0_band heldCh0_pad band_pos nVals_pos nQ_pos part_pos nQ_le nY1_le)

/-- The held family's rest starts: `w - 2` super-groups of `w`. -/
abbrev X5 (w : ℕ) : ℕ := (w - 2) * w

/-- Relation `i` of the held family. `R0`, `R1` are `LemmaTAttained.held0`, `held1`; `R2`, `R3`,
`R4` are the cluster family's at `g = w - 2`; `R5` joins each shared rest start to every member's
holder, with one dead end past each super-group's last member. -/
noncomputable def rel (w : ℕ) : ℕ → Finset (ℕ × ℕ)
  | 0 => LemmaTAttained.held0 w
  | 1 => LemmaTAttained.held1 w
  | 2 => ClusterFamily.rel w (w - 2) 2
  | 3 => ClusterFamily.rel w (w - 2) 3
  | 4 => ClusterFamily.rel w (w - 2) 4
  | 5 => (range (LemmaTAttained.nVals w) ×ˢ range w).image
          (fun x => (x.1 / (2 * w) * w + x.2, x.1 * (w + 1))) ∪
        (range (w - 2) ×ˢ range w).image
          (fun x => (x.1 * w + x.2, (x.1 * (2 * w) + (2 * w - 1)) * (w + 1) + w - x.2))
  | _ => ∅

variable {w : ℕ}

lemma mem_rel0 {t : ℕ × ℕ} : t ∈ rel w 0 ↔
    (∃ m d, (m < LemmaTAttained.nVals w ∧ d < LemmaTAttained.band w) ∧
        (m * (w + 1), m + d) = t) ∨
      ∃ m p, (m < LemmaTAttained.nVals w ∧ p < LemmaTAttained.hpad w) ∧
        (m * (w + 1), LemmaTAttained.nY1 w + m * LemmaTAttained.hpad w + p) = t :=
  LemmaTAttained.mem_held0

lemma mem_rel1 {t : ℕ × ℕ} : t ∈ rel w 1 ↔
    ∃ y j, ((y < LemmaTAttained.nY1 w ∧ j < LemmaTAttained.part w) ∧
      y % LemmaTAttained.band w * LemmaTAttained.part w + j < LemmaTAttained.nQ w) ∧
      (y, y % LemmaTAttained.band w * LemmaTAttained.part w + j) = t :=
  LemmaTAttained.mem_held1

lemma mem_rel2 {t : ℕ × ℕ} : t ∈ rel w 2 ↔
    ∃ s i b, (((s < w ∧ i < ClusterFamily.nS w) ∧ b < w) ∧ b ∈ ClusterFamily.setAt w i) ∧
      (s * ClusterFamily.nS w + i, b * w + s) = t :=
  ClusterFamily.mem_rel2 (g := w - 2)

lemma mem_rel3 {t : ℕ × ℕ} : t ∈ rel w 3 ↔
    ∃ j s x, ((j < w ∧ s < w) ∧ x < X5 w) ∧ (j * w + s, j * X5 w + x) = t :=
  ClusterFamily.mem_rel3

lemma mem_rel4 {t : ℕ × ℕ} : t ∈ rel w 4 ↔
    ∃ j x, (j < w ∧ x < X5 w) ∧ (j * X5 w + x, x) = t :=
  ClusterFamily.mem_rel4

lemma mem_rel5 {t : ℕ × ℕ} : t ∈ rel w 5 ↔
    (∃ m i, (m < LemmaTAttained.nVals w ∧ i < w) ∧ (m / (2 * w) * w + i, m * (w + 1)) = t) ∨
      ∃ σ i, (σ < w - 2 ∧ i < w) ∧
        (σ * w + i, (σ * (2 * w) + (2 * w - 1)) * (w + 1) + w - i) = t := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

/-- The chains: `held0`, `held1`'s chains for `R0`, `R1`; the cluster family's for `R2`, `R3`,
`R4`; a rest start's by its index within its super-group for `R5`. -/
noncomputable def ch (w : ℕ) [NeZero w] : ℕ → ℕ × ℕ → Fin w
  | 0, t => LemmaTAttained.heldCh0 w t
  | 1, t => LemmaTAttained.heldCh1 w t
  | 2, t => ClusterFamily.ch w (w - 2) 2 t
  | 3, t => ClusterFamily.ch w (w - 2) 3 t
  | 4, t => ClusterFamily.ch w (w - 2) 4 t
  | 5, t => ClosedWalker.fin w (t.1 % w)
  | _, _ => ClosedWalker.fin w 0

variable [NeZero w]

lemma ch5 {m i y : ℕ} (hi : i < w) : ch w 5 (m * w + i, y) = ClosedWalker.fin w i := by
  simp only [ch]
  rw [radix_mod hi]

omit [NeZero w] in
/-- Each `R5` tuple's rest start is `σ w + i` in super-group `σ`, and its target lies in the
member values of that super-group. -/
lemma hform (hw : 3 ≤ w) {s : ℕ × ℕ} (hs : s ∈ rel w 5) :
    ∃ σ i, (σ < w - 2 ∧ i < w) ∧ s.1 = σ * w + i ∧
      σ * (2 * w) * (w + 1) ≤ s.2 ∧ s.2 < (σ + 1) * (2 * w) * (w + 1) := by
  have hw0 : 0 < 2 * w := by omega
  rcases mem_rel5.mp hs with ⟨m, i, ⟨hm, hi⟩, rfl⟩ | ⟨σ, i, ⟨hσ, hi⟩, rfl⟩
  · refine ⟨m / (2 * w), i, ⟨?_, hi⟩, rfl, ?_, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul hw0]
      have : LemmaTAttained.nVals w = (w - 2) * (2 * w) := by unfold LemmaTAttained.nVals; ring
      omega
    · exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self m (2 * w))
    · have hm2w : m + 1 ≤ (m / (2 * w) + 1) * (2 * w) := by
        have h1 := Nat.div_add_mod m (2 * w)
        have h2 := Nat.mod_lt m hw0
        have h3 : (m / (2 * w) + 1) * (2 * w) = 2 * w * (m / (2 * w)) + 2 * w := by ring
        omega
      have h4 := Nat.mul_le_mul_right (w + 1) hm2w
      have h5 : (m + 1) * (w + 1) = m * (w + 1) + (w + 1) := by ring
      omega
  · refine ⟨σ, i, ⟨hσ, hi⟩, rfl, ?_, ?_⟩
    · have : σ * (2 * w) * (w + 1) ≤ (σ * (2 * w) + (2 * w - 1)) * (w + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · have he : (σ + 1) * (2 * w) * (w + 1) = (σ * (2 * w) + (2 * w - 1)) * (w + 1) + (w + 1) := by
        have h1 : (σ + 1) * (2 * w) = σ * (2 * w) + (2 * w - 1) + 1 := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [h1, Nat.add_mul, Nat.one_mul]
      rw [he]; omega

lemma ch_chain (hw : 3 ≤ w) :
    ∀ i < 6, ∀ t ∈ rel w i, ∀ t' ∈ rel w i, ch w i t = ch w i t' → Comparable t t' := by
  intro i hi t ht t' ht' h
  interval_cases i
  · have ht0 : t ∈ LemmaTAttained.held0 w := ht
    have ht0' : t' ∈ LemmaTAttained.held0 w := ht'
    have hcc : LemmaTAttained.heldCh0 w t = LemmaTAttained.heldCh0 w t' := h
    exact LemmaTAttained.held_chain0 hw (LemmaTAttained.heldCh0 w t) t
      (Finset.mem_filter.mpr ⟨ht0, rfl⟩) t' (Finset.mem_filter.mpr ⟨ht0', hcc.symm⟩)
  · have ht1 : t ∈ LemmaTAttained.held1 w := ht
    have ht1' : t' ∈ LemmaTAttained.held1 w := ht'
    have hcc : LemmaTAttained.heldCh1 w t = LemmaTAttained.heldCh1 w t' := h
    exact LemmaTAttained.held_chain1 hw (LemmaTAttained.heldCh1 w t) t
      (Finset.mem_filter.mpr ⟨ht1, rfl⟩) t' (Finset.mem_filter.mpr ⟨ht1', hcc.symm⟩)
  · exact ClusterFamily.ch_chain w (w - 2) 2 (by norm_num) t ht t' ht' h
  · exact ClusterFamily.ch_chain w (w - 2) 3 (by norm_num) t ht t' ht' h
  · exact ClusterFamily.ch_chain w (w - 2) 4 (by norm_num) t ht t' ht' h
  · obtain ⟨σ, i, ⟨hσ, hi⟩, h1, hlo, hhi⟩ := hform hw ht
    obtain ⟨σ', i', ⟨hσ', hi'⟩, h1', hlo', hhi'⟩ := hform hw ht'
    have hch : ClosedWalker.fin w (t.1 % w) = ClosedWalker.fin w (t'.1 % w) := h
    rw [h1, h1', radix_mod hi, radix_mod hi'] at hch
    have hii := ClosedWalker.fin_inj hi hi' hch
    subst hii
    unfold Comparable
    rcases lt_trichotomy σ σ' with h4 | rfl | h4
    · have hmid : (σ + 1) * (2 * w) * (w + 1) ≤ σ' * (2 * w) * (w + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      exact Or.inl ⟨by rw [h1, h1']; have := Nat.mul_le_mul_right w h4.le; omega, by omega⟩
    · rcases le_total t.2 t'.2 with h5 | h5
      · exact Or.inl ⟨by rw [h1, h1'], h5⟩
      · exact Or.inr ⟨by rw [h1, h1'], h5⟩
    · have hmid : (σ' + 1) * (2 * w) * (w + 1) ≤ σ * (2 * w) * (w + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      exact Or.inr ⟨by rw [h1, h1']; have := Nat.mul_le_mul_right w h4.le; omega, by omega⟩

/-- The held family as a chain graph with `w` chains. -/
noncomputable abbrev graph (hw : 3 ≤ w) : ChainGraph ℕ ℕ w :=
  SixDomains.graph (ch w) (ch_chain hw)

/-- A degree no value but the holders reaches: the holders' band and padding and the `w` rest
starts they each hold, and the `2 w + 1` tuples out of a widely held rest start plus its `w`
tuples in. -/
def top (w : ℕ) : ℕ :=
  max (max (2 ^ (w - 1) - 1 + X5 w) (LemmaTAttained.band w + LemmaTAttained.part w)) (3 * w + 1)

omit [NeZero w] in
/-- The holder's padding run reaches exactly one past `top` in degree. -/
lemma hpad_eq : LemmaTAttained.hpad w = top w + 1 - LemmaTAttained.band w - w := by
  have h : 2 * w + w + 1 = 3 * w + 1 := by ring
  unfold LemmaTAttained.hpad top X5
  rw [h]

section Tuples

variable (hw : 3 ≤ w)

lemma t0 {m d : ℕ} (hm : m < LemmaTAttained.nVals w) (hd : d < LemmaTAttained.band w) :
    (6 * (m * (w + 1)), 6 * (m + d) + 1) ∈ (graph hw).E := by
  change _ ∈ E (rel w)
  simpa using mem_E_of (R := rel w) (i := 0) (a := m * (w + 1)) (b := m + d) (by norm_num)
    (mem_rel0.mpr (Or.inl ⟨m, d, ⟨hm, hd⟩, rfl⟩))

lemma t0p {m p : ℕ} (hm : m < LemmaTAttained.nVals w) (hp : p < LemmaTAttained.hpad w) :
    (6 * (m * (w + 1)),
      6 * (LemmaTAttained.nY1 w + m * LemmaTAttained.hpad w + p) + 1) ∈ (graph hw).E := by
  change _ ∈ E (rel w)
  simpa using mem_E_of (R := rel w) (i := 0) (a := m * (w + 1))
    (b := LemmaTAttained.nY1 w + m * LemmaTAttained.hpad w + p) (by norm_num)
    (mem_rel0.mpr (Or.inr ⟨m, p, ⟨hm, hp⟩, rfl⟩))

lemma t1 {y j : ℕ} (hy : y < LemmaTAttained.nY1 w) (hj : j < LemmaTAttained.part w)
    (hq : y % LemmaTAttained.band w * LemmaTAttained.part w + j < LemmaTAttained.nQ w) :
    (6 * y + 1, 6 * (y % LemmaTAttained.band w * LemmaTAttained.part w + j) + 2) ∈
      (graph hw).E := by
  change _ ∈ E (rel w)
  simpa using mem_E_of (R := rel w) (i := 1) (a := y)
    (b := y % LemmaTAttained.band w * LemmaTAttained.part w + j) (by norm_num)
    (mem_rel1.mpr ⟨y, j, ⟨⟨hy, hj⟩, hq⟩, rfl⟩)

lemma t2 {s i b : ℕ} (hs : s < w) (hi : i < ClusterFamily.nS w) (hb : b < w)
    (hbi : b ∈ ClusterFamily.setAt w i) :
    (6 * (s * ClusterFamily.nS w + i) + 2, 6 * (b * w + s) + 3) ∈ (graph hw).E := by
  change _ ∈ E (rel w)
  simpa using mem_E_of (R := rel w) (i := 2) (a := s * ClusterFamily.nS w + i) (b := b * w + s)
    (by norm_num) (mem_rel2.mpr ⟨s, i, b, ⟨⟨⟨hs, hi⟩, hb⟩, hbi⟩, rfl⟩)

lemma t3 {j s x : ℕ} (hj : j < w) (hs : s < w) (hx : x < X5 w) :
    (6 * (j * w + s) + 3, 6 * (j * X5 w + x) + 4) ∈ (graph hw).E := by
  change _ ∈ E (rel w)
  simpa using mem_E_of (R := rel w) (i := 3) (a := j * w + s) (b := j * X5 w + x)
    (by norm_num) (mem_rel3.mpr ⟨j, s, x, ⟨⟨hj, hs⟩, hx⟩, rfl⟩)

lemma t4 {j x : ℕ} (hj : j < w) (hx : x < X5 w) :
    (6 * (j * X5 w + x) + 4, 6 * x + 5) ∈ (graph hw).E := by
  change _ ∈ E (rel w)
  simpa using mem_E_of (R := rel w) (i := 4) (a := j * X5 w + x) (b := x) (by norm_num)
    (mem_rel4.mpr ⟨j, x, ⟨hj, hx⟩, rfl⟩)

lemma t5 {m i : ℕ} (hm : m < LemmaTAttained.nVals w) (hi : i < w) :
    (6 * (m / (2 * w) * w + i) + 5, 6 * (m * (w + 1))) ∈ (graph hw).E := by
  change _ ∈ E (rel w)
  simpa using mem_E_of (R := rel w) (i := 5) (a := m / (2 * w) * w + i) (b := m * (w + 1))
    (by norm_num) (mem_rel5.mpr (Or.inl ⟨m, i, ⟨hm, hi⟩, rfl⟩))

lemma t5d {σ i : ℕ} (hσ : σ < w - 2) (hi : i < w) :
    (6 * (σ * w + i) + 5, 6 * ((σ * (2 * w) + (2 * w - 1)) * (w + 1) + w - i)) ∈ (graph hw).E := by
  change _ ∈ E (rel w)
  simpa using mem_E_of (R := rel w) (i := 5) (a := σ * w + i)
    (b := (σ * (2 * w) + (2 * w - 1)) * (w + 1) + w - i) (by norm_num)
    (mem_rel5.mpr (Or.inr ⟨σ, i, ⟨hσ, hi⟩, rfl⟩))

lemma k0 {m d : ℕ} (hm : m < LemmaTAttained.nVals w) (hd : d < LemmaTAttained.band w) :
    (graph hw).chainOf (6 * (m * (w + 1)), 6 * (m + d) + 1) = ClosedWalker.fin w (d / 2) := by
  rw [chainOf_eq]
  have h1 : 6 * (m * (w + 1)) % 6 = 0 := by omega
  have h2 : 6 * (m * (w + 1)) / 6 = m * (w + 1) := by omega
  have h3 : (6 * (m + d) + 1) / 6 = m + d := by omega
  simp only [h1, h2, h3]
  exact LemmaTAttained.heldCh0_band hm hd

lemma k0p {m p : ℕ} :
    (graph hw).chainOf (6 * (m * (w + 1)),
      6 * (LemmaTAttained.nY1 w + m * LemmaTAttained.hpad w + p) + 1) =
      ClosedWalker.fin w (w - 1) := by
  rw [chainOf_eq]
  have h1 : 6 * (m * (w + 1)) % 6 = 0 := by omega
  have h2 : 6 * (m * (w + 1)) / 6 = m * (w + 1) := by omega
  have h3 : (6 * (LemmaTAttained.nY1 w + m * LemmaTAttained.hpad w + p) + 1) / 6 =
      LemmaTAttained.nY1 w + m * LemmaTAttained.hpad w + p := by omega
  simp only [h1, h2, h3]
  exact LemmaTAttained.heldCh0_pad

lemma k2 {y b s : ℕ} (hs : s < w) :
    (graph hw).chainOf (6 * y + 2, 6 * (b * w + s) + 3) = ClosedWalker.fin w b := by
  rw [chainOf_eq]
  have h1 : (6 * y + 2) % 6 = 2 := by omega
  have h2 : (6 * y + 2) / 6 = y := by omega
  have h3 : (6 * (b * w + s) + 3) / 6 = b * w + s := by omega
  simp only [h1, h2, h3]
  exact ClusterFamily.ch2 (g := w - 2) hs

lemma k4 {j x y : ℕ} (hx : x < X5 w) :
    (graph hw).chainOf (6 * (j * X5 w + x) + 4, 6 * y + 5) = ClosedWalker.fin w j := by
  rw [chainOf_eq]
  have h1 : (6 * (j * X5 w + x) + 4) % 6 = 4 := by omega
  have h2 : (6 * (j * X5 w + x) + 4) / 6 = j * X5 w + x := by omega
  simp only [h1, h2]
  exact ClusterFamily.ch4 (g := w - 2) hx

lemma k5 {a i y : ℕ} (hi : i < w) :
    (graph hw).chainOf (6 * (a * w + i) + 5, 6 * y) = ClosedWalker.fin w i := by
  rw [chainOf_eq]
  have h1 : (6 * (a * w + i) + 5) % 6 = 5 := by omega
  have h2 : (6 * (a * w + i) + 5) / 6 = a * w + i := by omega
  have h3 : 6 * y / 6 = y := by omega
  simp only [h1, h2, h3]
  exact ch5 hi

end Tuples

section Degrees

omit [NeZero w] in
lemma band_lt_nY1 {m d : ℕ} (hm : m < nVals w) (hd : d < band w) : m + d < nY1 w := by
  unfold LemmaTAttained.nY1
  omega

omit [NeZero w] in
lemma lap_lt {k : ℕ} (hw : 3 ≤ w) (hk : k < nY1 w) : k / band w < w :=
  (Nat.div_lt_iff_lt_mul (band_pos hw)).mpr (by have := nY1_le hw; omega)

omit [NeZero w] in
lemma out2_le (x : ℕ) : ((rel w 2).filter (fun t => t.1 = x)).card ≤ w :=
  ClusterFamily.out2_le (g := w - 2) x

omit [NeZero w] in
lemma out3_le (x : ℕ) : ((rel w 3).filter (fun t => t.1 = x)).card ≤ (w - 2) * w :=
  ClusterFamily.out3_le (g := w - 2) x

omit [NeZero w] in
lemma in3_le (x : ℕ) : ((rel w 2).filter (fun t => t.2 = x)).card + 1 ≤ 2 ^ (w - 1) :=
  ClusterFamily.in3_le (g := w - 2) x

omit [NeZero w] in
lemma out4_le (x : ℕ) : ((rel w 4).filter (fun t => t.1 = x)).card ≤ 1 :=
  ClusterFamily.out4_le (g := w - 2) x

omit [NeZero w] in
lemma in4_le (x : ℕ) : ((rel w 3).filter (fun t => t.2 = x)).card ≤ w :=
  ClusterFamily.in4_le (g := w - 2) x

omit [NeZero w] in
lemma in5_le (x : ℕ) : ((rel w 4).filter (fun t => t.2 = x)).card ≤ w :=
  ClusterFamily.in5_le (g := w - 2) x

omit [NeZero w] in
lemma out0_eq {x : ℕ} (hx : ∀ m < nVals w, x ≠ m * (w + 1)) :
    ((rel w 0).filter (fun t => t.1 = x)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t ht h
  rcases mem_rel0.mp ht with ⟨m, d, ⟨hm, -⟩, rfl⟩ | ⟨m, p, ⟨hm, -⟩, rfl⟩ <;>
    exact hx m hm h.symm

omit [NeZero w] in
lemma in0_le {x : ℕ} (hw : 3 ≤ w) (hx : ∀ m < nVals w, x ≠ m * (w + 1)) :
    ((rel w 5).filter (fun t => t.2 = x)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun t ht t' ht' => ?_
  obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht', h1'⟩ := Finset.mem_filter.mp ht'
  rcases mem_rel5.mp ht with ⟨m, i, ⟨hm, -⟩, rfl⟩ | ⟨σ, i, ⟨hσ, hi⟩, rfl⟩
  · exact absurd h1.symm (hx m hm)
  rcases mem_rel5.mp ht' with ⟨m', i', ⟨hm', -⟩, rfl⟩ | ⟨σ', i', ⟨hσ', hi'⟩, rfl⟩
  · exact absurd h1'.symm (hx m' hm')
  dsimp only at h1 h1'
  have e : (σ * (2 * w) + (2 * w - 1)) * (w + 1) + (w - i)
      = (σ' * (2 * w) + (2 * w - 1)) * (w + 1) + (w - i') := by omega
  obtain ⟨he1, -⟩ := radix_inj (show w - i < w + 1 by omega) (show w - i' < w + 1 by omega) e
  obtain ⟨rfl, -⟩ :=
    radix_inj (show 2 * w - 1 < 2 * w by omega) (show 2 * w - 1 < 2 * w by omega) he1
  rw [show i = i' by omega]

omit [NeZero w] in
lemma out1_le (x : ℕ) : ((rel w 1).filter (fun t => t.1 = x)).card ≤ part w := by
  have hsub : (rel w 1).filter (fun t => t.1 = x) ⊆
      (range (part w)).image (fun j => (x, x % band w * part w + j)) := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨k, j, ⟨⟨-, hj⟩, -⟩, rfl⟩ := mem_rel1.mp ht
    dsimp only at h1
    subst h1
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_range _).le)

omit [NeZero w] in
lemma out1_eq {x : ℕ} (hx : nY1 w ≤ x) : ((rel w 1).filter (fun t => t.1 = x)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t ht h
  obtain ⟨k, j, ⟨⟨hk, -⟩, -⟩, rfl⟩ := mem_rel1.mp ht
  dsimp only at h
  omega

omit [NeZero w] in
lemma in1_le {x : ℕ} (hx : x < nY1 w) :
    ((rel w 0).filter (fun t => t.2 = x)).card ≤ band w := by
  have hsub : (rel w 0).filter (fun t => t.2 = x) ⊆
      (range (band w)).image (fun d => ((x - d) * (w + 1), x)) := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    rcases mem_rel0.mp ht with ⟨m, d, ⟨-, hd⟩, rfl⟩ | ⟨m, p, -, rfl⟩
    · dsimp only at h1
      subst h1
      exact Finset.mem_image.mpr ⟨d, Finset.mem_range.mpr hd, by rw [Nat.add_sub_cancel]⟩
    · dsimp only at h1
      omega
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_range _).le)

omit [NeZero w] in
lemma in1_le' {x : ℕ} (hx : nY1 w ≤ x) :
    ((rel w 0).filter (fun t => t.2 = x)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun t ht t' ht' => ?_
  obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht', h1'⟩ := Finset.mem_filter.mp ht'
  rcases mem_rel0.mp ht with ⟨m, d, ⟨hm, hd⟩, rfl⟩ | ⟨m, p, ⟨-, hp⟩, rfl⟩
  · have := band_lt_nY1 hm hd
    dsimp only at h1
    omega
  rcases mem_rel0.mp ht' with ⟨m', d', ⟨hm', hd'⟩, rfl⟩ | ⟨m', p', ⟨-, hp'⟩, rfl⟩
  · have := band_lt_nY1 hm' hd'
    dsimp only at h1'
    omega
  dsimp only at h1 h1'
  obtain ⟨rfl, rfl⟩ := radix_inj hp hp' (by omega : m * hpad w + p = m' * hpad w + p')
  rfl

omit [NeZero w] in
lemma in2_le (hw : 3 ≤ w) (x : ℕ) : ((rel w 1).filter (fun t => t.2 = x)).card ≤ w := by
  refine card_le_of_injOn' (fun t => t.1 / band w) (fun t ht => ?_) (fun t ht t' ht' h => ?_)
  · obtain ⟨k, j, ⟨⟨hk, -⟩, -⟩, rfl⟩ := mem_rel1.mp (Finset.mem_filter.mp ht).1
    exact lap_lt hw hk
  · obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨ht', h1'⟩ := Finset.mem_filter.mp ht'
    obtain ⟨k, j, ⟨⟨hk, hj⟩, -⟩, rfl⟩ := mem_rel1.mp ht
    obtain ⟨k', j', ⟨⟨hk', hj'⟩, -⟩, rfl⟩ := mem_rel1.mp ht'
    dsimp only at h h1 h1'
    obtain ⟨hr, rfl⟩ := radix_inj hj hj'
      (by omega : k % band w * part w + j = k' % band w * part w + j')
    have e1 := Nat.div_add_mod k (band w)
    have e2 := Nat.div_add_mod k' (band w)
    rw [h, hr] at e1
    rw [show k = k' by omega]

omit [NeZero w] in
lemma out5_le (hw : 3 ≤ w) (x : ℕ) : ((rel w 5).filter (fun t => t.1 = x)).card ≤ 2 * w + 1 := by
  have hsub : (rel w 5).filter (fun t => t.1 = x) ⊆
      (range (2 * w)).image (fun r => (x, (2 * w * (x / w) + r) * (w + 1))) ∪
        {(x, (x / w * (2 * w) + (2 * w - 1)) * (w + 1) + w - x % w)} := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    rcases mem_rel5.mp ht with ⟨m, i, ⟨hm, hi⟩, rfl⟩ | ⟨σ, i, ⟨hσ, hi⟩, rfl⟩
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨m % (2 * w), Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩)
      dsimp only at h1 ⊢
      have hdm : m / (2 * w) = x / w := by rw [← h1, radix_div hi]
      have hm2 : 2 * w * (x / w) + m % (2 * w) = m := by
        rw [← hdm]; have := Nat.div_add_mod m (2 * w); omega
      rw [hm2]
      exact Prod.ext h1.symm rfl
    · refine Finset.mem_union_right _ (Finset.mem_singleton.mpr ?_)
      dsimp only at h1 ⊢
      have hσe : σ = x / w := by rw [← h1, radix_div hi]
      have hie : i = x % w := by rw [← h1, radix_mod hi]
      rw [hσe, hie]
      exact Prod.ext (Nat.div_add_mod' x w) rfl
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  rw [Finset.card_singleton]
  have himg : ((range (2 * w)).image
      (fun r => (x, (2 * w * (x / w) + r) * (w + 1)))).card ≤ 2 * w :=
    Finset.card_image_le.trans (Finset.card_range _).le
  omega

/-- Holder `m`'s padding and band lift it above `top`. -/
lemma deg_holder {m : ℕ} (hw : 3 ≤ w) (hm : m < nVals w) :
    top w + 1 ≤ (graph hw).deg (6 * (m * (w + 1))) := by
  have hsub0 : (range (band w)).image (fun d => (m * (w + 1), m + d)) ∪
      (range (hpad w)).image (fun p => (m * (w + 1), nY1 w + m * hpad w + p)) ⊆
      (rel w 0).filter (fun t => t.1 = m * (w + 1)) := by
    intro t ht
    rcases Finset.mem_union.mp ht with ht | ht
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_filter.mpr
        ⟨mem_rel0.mpr (Or.inl ⟨m, d, ⟨hm, Finset.mem_range.mp hd⟩, rfl⟩), rfl⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_filter.mpr
        ⟨mem_rel0.mpr (Or.inr ⟨m, p, ⟨hm, Finset.mem_range.mp hp⟩, rfl⟩), rfl⟩
  have hdisj : Disjoint ((range (band w)).image (fun d => (m * (w + 1), m + d)))
      ((range (hpad w)).image (fun p => (m * (w + 1), nY1 w + m * hpad w + p))) := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨p, -, hp⟩ := Finset.mem_image.mp h2
    simp only [Prod.mk.injEq] at hp
    have := band_lt_nY1 hm (Finset.mem_range.mp hd)
    omega
  have hsub5 : (range w).image (fun i => (m / (2 * w) * w + i, m * (w + 1))) ⊆
      (rel w 5).filter (fun t => t.2 = m * (w + 1)) := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_filter.mpr
      ⟨mem_rel5.mpr (Or.inl ⟨m, i, ⟨hm, Finset.mem_range.mp hi⟩, rfl⟩), rfl⟩
  have c0 := Finset.card_le_card hsub0
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (fun d d' h => by
    simp only [Prod.mk.injEq] at h; omega), Finset.card_image_of_injective _ (fun p p' h => by
    simp only [Prod.mk.injEq] at h; omega), Finset.card_range, Finset.card_range] at c0
  have c5 := Finset.card_le_card hsub5
  rw [Finset.card_image_of_injective _ (fun i i' h => by
    simp only [Prod.mk.injEq] at h; omega), Finset.card_range] at c5
  unfold ChainGraph.deg
  rw [outdeg_eq, indeg_eq]
  have h6 : 6 * (m * (w + 1)) % 6 = 0 := by omega
  have h7 : 6 * (m * (w + 1)) / 6 = m * (w + 1) := by omega
  rw [h6, h7]
  simp only [Nat.zero_add, Nat.reduceMod]
  have hpe := hpad_eq (w := w)
  omega

/-- From `w = 3` on, every value but the holders has degree at most `top`. -/
lemma deg_le (hw : 3 ≤ w) {v : ℕ} (hv : ∀ m < nVals w, v ≠ 6 * (m * (w + 1))) :
    (graph hw).deg v ≤ top w := by
  unfold ChainGraph.deg
  rw [outdeg_eq, indeg_eq]
  have h6 : v % 6 = 0 ∨ v % 6 = 1 ∨ v % 6 = 2 ∨ v % 6 = 3 ∨ v % 6 = 4 ∨ v % 6 = 5 := by omega
  rcases h6 with h | h | h | h | h | h <;> rw [h] <;> simp only [Nat.reduceAdd, Nat.reduceMod]
  · have hx : ∀ m < nVals w, v / 6 ≠ m * (w + 1) := fun m hm he => hv m hm (by omega)
    rw [out0_eq hx]
    have := in0_le hw hx
    unfold top
    omega
  · by_cases hx : v / 6 < nY1 w
    · have h1 := out1_le (w := w) (v / 6)
      have h2 := in1_le (w := w) hx
      unfold top
      omega
    · rw [out1_eq (by omega)]
      have := in1_le' (w := w) (x := v / 6) (by omega)
      unfold top
      omega
  · have h1 := out2_le (w := w) (v / 6)
    have h2 := in2_le (w := w) hw (v / 6)
    unfold top
    omega
  · have h1 := out3_le (w := w) (v / 6)
    have h2 := in3_le (w := w) (v / 6)
    unfold top X5
    omega
  · have h1 := out4_le (w := w) (v / 6)
    have h2 := in4_le (w := w) (v / 6)
    unfold top
    omega
  · have h1 := out5_le (w := w) hw (v / 6)
    have h2 := in5_le (w := w) (v / 6)
    unfold top
    omega

/-- In an order non-increasing in degree only holders precede a holder. -/
lemma before_holder (hw : 3 ≤ w) {pos : ℕ → ℕ}
    (hpos : ∀ u v, pos u < pos v → (graph hw).deg v ≤ (graph hw).deg u) {m u : ℕ}
    (hm : m < nVals w) (hu : pos u < pos (6 * (m * (w + 1)))) :
    ∃ m' < nVals w, u = 6 * (m' * (w + 1)) := by
  by_contra hne
  push Not at hne
  have h1 := hpos u _ hu
  have h2 := deg_le hw hne
  have h3 := deg_holder (w := w) hw hm
  omega

end Degrees

section Fat

omit [NeZero w] in
/-- A super-group's dead end is never a holder value: it is not a multiple of `w + 1`. -/
lemma deadend_ne {σ i m : ℕ} (hi : i < w) :
    (σ * (2 * w) + (2 * w - 1)) * (w + 1) + w - i ≠ m * (w + 1) := by
  intro h
  have hik : w - i < w + 1 := by omega
  have hD : (σ * (2 * w) + (2 * w - 1)) * (w + 1) + (w - i) = m * (w + 1) := by omega
  have hmod : ((σ * (2 * w) + (2 * w - 1)) * (w + 1) + (w - i)) % (w + 1) = w - i :=
    radix_mod hik
  rw [hD, Nat.mul_mod_left] at hmod
  omega

omit [NeZero w] in
/-- Every padding run is long enough to hold a fat partner. -/
lemma hpad_ge (hw : 3 ≤ w) : 2 ≤ hpad w := by
  have hpe := hpad_eq (w := w)
  have ht : 3 * w + 1 ≤ top w := by unfold top; omega
  have hb : band w = 2 * (w - 1) := rfl
  omega

/-- Every tuple out of the holders' domain is fat at its holder. -/
lemma fatOut0 (hw : 3 ≤ w) {e : ℕ × ℕ} (he : e ∈ (graph hw).E) (h0 : e.1 % 6 = 0) :
    (graph hw).FatOut e := by
  have hd := decode (R := rel w) (a := e.1) (b := e.2) he
  rw [h0] at hd
  rcases mem_rel0.mp hd.1 with ⟨m, d, ⟨hm, hdd⟩, h⟩ | ⟨m, p, ⟨hm, hp⟩, h⟩
  · simp only [Prod.mk.injEq] at h
    have hd' : d + 1 - 2 * (d % 2) < band w := by unfold LemmaTAttained.band at hdd ⊢; omega
    have he' : e = (6 * (m * (w + 1)), 6 * (m + d) + 1) := Prod.ext (by omega) (by omega)
    refine ⟨(6 * (m * (w + 1)), 6 * (m + (d + 1 - 2 * (d % 2))) + 1), t0 hw hm hd',
      by dsimp only; omega, by dsimp only; omega, ?_⟩
    rw [he', k0 hw hm hd', k0 hw hm hdd]
    congr 1
    omega
  · simp only [Prod.mk.injEq] at h
    have hp2 := hpad_ge hw
    have he' : e = (6 * (m * (w + 1)), 6 * (nY1 w + m * hpad w + p) + 1) :=
      Prod.ext (by omega) (by omega)
    refine ⟨(6 * (m * (w + 1)), 6 * (nY1 w + m * hpad w + (1 - p)) + 1), t0p hw hm (by omega),
      by dsimp only; omega, by dsimp only; omega, ?_⟩
    rw [he', k0p hw, k0p hw]

/-- Every tuple out of a rest start is fat there: it shares its chain with the other members'
tuples and the super-group's dead end. -/
lemma fatOut5 (hw : 3 ≤ w) {e : ℕ × ℕ} (he : e ∈ (graph hw).E) (h5 : e.1 % 6 = 5) :
    (graph hw).FatOut e := by
  have hd := decode (R := rel w) (a := e.1) (b := e.2) he
  rw [h5] at hd
  rcases mem_rel5.mp hd.1 with ⟨m, i, ⟨hm, hi⟩, h⟩ | ⟨σ, i, ⟨hσ, hi⟩, h⟩
  · simp only [Prod.mk.injEq] at h
    have hσ : m / (2 * w) < w - 2 := by
      have hv : nVals w = (w - 2) * (2 * w) := by unfold LemmaTAttained.nVals; ring
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * w)]
      rw [hv] at hm
      omega
    have he' : e = (6 * (m / (2 * w) * w + i) + 5, 6 * (m * (w + 1))) :=
      Prod.ext (by omega) (by omega)
    refine ⟨(6 * (m / (2 * w) * w + i) + 5,
      6 * ((m / (2 * w) * (2 * w) + (2 * w - 1)) * (w + 1) + w - i)), t5d hw hσ hi,
      by dsimp only; omega, ?_, ?_⟩
    · dsimp only
      intro hc
      exact deadend_ne (σ := m / (2 * w)) (m := m) hi (by omega)
    · rw [he', k5 hw hi, k5 hw hi]
  · simp only [Prod.mk.injEq] at h
    have hm : 2 * w * σ < nVals w := by
      have hv : nVals w = 2 * w * (w - 2) := by unfold LemmaTAttained.nVals; ring
      rw [hv]
      exact mul_lt_mul_of_pos_left hσ (by omega)
    have hdc : 2 * w * σ / (2 * w) = σ := Nat.mul_div_cancel_left σ (by omega)
    have he' : e = (6 * (σ * w + i) + 5,
      6 * ((σ * (2 * w) + (2 * w - 1)) * (w + 1) + w - i)) := Prod.ext (by omega) (by omega)
    have hmem : (6 * (σ * w + i) + 5, 6 * (2 * w * σ * (w + 1))) ∈ (graph hw).E := by
      have ht := t5 hw hm hi
      rwa [hdc] at ht
    refine ⟨(6 * (σ * w + i) + 5, 6 * (2 * w * σ * (w + 1))), hmem, by dsimp only; omega, ?_, ?_⟩
    · dsimp only
      intro hc
      exact deadend_ne (σ := σ) (m := 2 * w * σ) hi (by omega)
    · rw [he', k5 hw hi, k5 hw hi]

/-- No tuple out of the fourth domain is fat at its first value: each has its own. -/
lemma not_fatOut4 (hw : 3 ≤ w) {e : ℕ × ℕ} (he : e ∈ (graph hw).E) (h4 : e.1 % 6 = 4) :
    ¬ (graph hw).FatOut e := by
  rintro ⟨e', he', h1, h2, -⟩
  have hd := decode (R := rel w) (a := e.1) (b := e.2) he
  have hd' := decode (R := rel w) (a := e'.1) (b := e'.2) he'
  rw [h1] at hd'
  rw [h4] at hd hd'
  obtain ⟨j, x, ⟨-, hx⟩, h⟩ := mem_rel4.mp hd.1
  obtain ⟨j', x', ⟨-, hx'⟩, h'⟩ := mem_rel4.mp hd'.1
  simp only [Prod.mk.injEq] at h h'
  obtain ⟨-, hxx⟩ := radix_inj hx hx' (by omega : j * X5 w + x = j' * X5 w + x')
  apply h2
  omega

/-- From `w = 3` on every tuple into a meeting value is fat there: its chain holds at least two
sets. -/
lemma fatIn3 (hw : 3 ≤ w) {e : ℕ × ℕ} (he : e ∈ (graph hw).E) (h3 : e.2 % 6 = 3) :
    (graph hw).FatIn e := by
  have hd := decode (R := rel w) (a := e.1) (b := e.2) he
  have h2 : e.1 % 6 = 2 := by omega
  rw [h2] at hd
  obtain ⟨s, i, b, ⟨⟨⟨hs, hi⟩, hb⟩, -⟩, h⟩ := mem_rel2.mp hd.1
  simp only [Prod.mk.injEq] at h
  have hc := ClusterFamily.card_setAt_mem (w := w) hb
  have h4 : 4 ≤ 2 ^ (w - 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨i', hi', hne⟩ : ∃ i' ∈ (range (ClusterFamily.nS w)).filter
      (fun i => b ∈ ClusterFamily.setAt w i), i' ≠ i := by
    by_contra hall
    push Not at hall
    have : ((range (ClusterFamily.nS w)).filter
        (fun i => b ∈ ClusterFamily.setAt w i)).card ≤ 1 :=
      Finset.card_le_one.mpr (fun a ha c hc => (hall a ha).trans (hall c hc).symm)
    omega
  obtain ⟨hi'r, hbi'⟩ := Finset.mem_filter.mp hi'
  have he' : e = (6 * (s * ClusterFamily.nS w + i) + 2, 6 * (b * w + s) + 3) :=
    Prod.ext (by omega) (by omega)
  refine ⟨(6 * (s * ClusterFamily.nS w + i') + 2, 6 * (b * w + s) + 3),
    t2 hw hs (Finset.mem_range.mp hi'r) hb hbi', by rw [he'], by rw [he']; dsimp only; omega, ?_⟩
  rw [he', k2 hw hs, k2 hw hs]

end Fat

section Holder

variable {pos : ℕ → ℕ}

/-- At holder `m`'s turn every tuple whose ends are the holder or outside the holders' domain is
live. -/
lemma mem_live_holder (hw : 3 ≤ w)
    (hpos : ∀ u v, pos u < pos v → (graph hw).deg v ≤ (graph hw).deg u) {m : ℕ} (hm : m < nVals w)
    {e : ℕ × ℕ} (he : e ∈ (graph hw).E) (h1 : e.1 = 6 * (m * (w + 1)) ∨ e.1 % 6 ≠ 0)
    (h2 : e.2 = 6 * (m * (w + 1)) ∨ e.2 % 6 ≠ 0) :
    e ∈ (graph hw).liveAt pos (pos (6 * (m * (w + 1)))) := by
  rw [ChainGraph.mem_liveAt]
  have hdom : ∀ u, pos u < pos (6 * (m * (w + 1))) → u % 6 = 0 := by
    intro u hu
    obtain ⟨m', -, rfl⟩ := before_holder hw hpos hm hu
    omega
  refine ⟨he, fun hp => ?_, fun hp => ?_⟩
  · rcases h1 with h | h
    · rw [h] at hp
      exact lt_irrefl _ hp.1
    · exact h (hdom _ hp.1)
  · rcases h2 with h | h
    · rw [h] at hp
      exact lt_irrefl _ hp.1
    · exact h (hdom _ hp.1)

/-- At its turn, holder `m`'s rest starts are exactly its super-group's shared `w`. -/
lemma restStarts_holder (hw : 3 ≤ w)
    (hpos : ∀ u v, pos u < pos v → (graph hw).deg v ≤ (graph hw).deg u) {m : ℕ} (hm : m < nVals w) :
    (graph hw).restStarts ((graph hw).liveAt pos (pos (6 * (m * (w + 1)))))
      (6 * (m * (w + 1))) = (range w).image (fun i => 6 * (m / (2 * w) * w + i) + 5) := by
  ext x5
  rw [(graph hw).mem_restStarts, Finset.mem_image]
  constructor
  · rintro ⟨hl, -, -⟩
    have hE := ((graph hw).mem_liveAt.mp hl).1
    have hd := decode (R := rel w) hE
    have h5 : x5 % 6 = 5 := by omega
    have h6 : 6 * (m * (w + 1)) / 6 = m * (w + 1) := by omega
    rw [h5, h6] at hd
    rcases mem_rel5.mp hd.1 with ⟨m', i, ⟨-, hi⟩, h⟩ | ⟨σ, i, ⟨-, hi⟩, h⟩
    · simp only [Prod.mk.injEq] at h
      have hmm : m' = m := Nat.eq_of_mul_eq_mul_right (by omega) h.2
      rw [hmm] at h
      exact ⟨i, Finset.mem_range.mpr hi, by omega⟩
    · simp only [Prod.mk.injEq] at h
      exact absurd h.2 (deadend_ne hi)
  · rintro ⟨i, hi, rfl⟩
    have hi' := Finset.mem_range.mp hi
    have ht5 : (6 * (m / (2 * w) * w + i) + 5, 6 * (m * (w + 1))) ∈ (graph hw).E := t5 hw hm hi'
    refine ⟨mem_live_holder hw hpos hm ht5 (Or.inr (by omega)) (Or.inl rfl), ?_,
      fatOut5 hw ht5 (by omega)⟩
    rintro ⟨e', he', h2, h1, hch⟩
    have hd := decode (R := rel w) (a := e'.1) (b := e'.2) he'
    rw [h2] at hd
    have h5 : e'.1 % 6 = 5 := by omega
    have h6 : 6 * (m * (w + 1)) / 6 = m * (w + 1) := by omega
    rw [h5, h6] at hd
    rcases mem_rel5.mp hd.1 with ⟨m', i', ⟨-, hi''⟩, h⟩ | ⟨σ, i', ⟨-, hi''⟩, h⟩
    · simp only [Prod.mk.injEq] at h
      have hmm : m' = m := Nat.eq_of_mul_eq_mul_right (by omega) h.2
      rw [hmm] at h
      have he1 : e' = (6 * (m / (2 * w) * w + i') + 5, 6 * (m * (w + 1))) := Prod.ext (by omega) h2
      rw [he1, k5 hw hi'', k5 hw hi'] at hch
      have := ClosedWalker.fin_inj hi'' hi' hch
      apply h1
      rw [he1]
      dsimp only
      rw [this]
    · simp only [Prod.mk.injEq] at h
      exact absurd h.2 (deadend_ne hi'')

/-- Holder `m`'s band reaches every two-step value through a tuple fat at the holder. -/
lemma mem_fwdTwo_holder (hw : 3 ≤ w)
    (hpos : ∀ u v, pos u < pos v → (graph hw).deg v ≤ (graph hw).deg u) {m y : ℕ} (hm : m < nVals w)
    (hy : y < nQ w) :
    6 * y + 2 ∈ (graph hw).fwdTwo ((graph hw).liveAt pos (pos (6 * (m * (w + 1)))))
      (6 * (m * (w + 1))) := by
  have hb : 0 < band w := band_pos hw
  have hp := part_pos hw
  have hq := nQ_le hw
  have hr : y / part w < band w := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
  obtain ⟨d, hd, hdr⟩ := LemmaTAttained.exists_res hr m
  have hk : m + d < nY1 w := band_lt_nY1 hm hd
  have hq' : (m + d) % band w * part w + y % part w < nQ w := by
    rw [hdr, Nat.div_add_mod' y (part w)]
    exact hy
  have e1 := t1 hw hk (Nat.mod_lt y hp) hq'
  rw [hdr, Nat.div_add_mod' y (part w)] at e1
  exact (graph hw).mem_fwdTwo
    (mem_live_holder hw hpos hm (t0 hw hm hd) (Or.inl rfl) (Or.inr (by omega)))
    (fatOut0 hw (t0 hw hm hd) (by omega))
    (mem_live_holder hw hpos hm e1 (Or.inr (by omega)) (Or.inr (by omega)))

/-- At holder `m`'s turn a meeting value reaches a rest start through exactly one value of the
fourth domain. -/
lemma rIn_holder (hw : 3 ≤ w)
    (hpos : ∀ u v, pos u < pos v → (graph hw).deg v ≤ (graph hw).deg u) {m b s x : ℕ}
    (hm : m < nVals w) (hb : b < w) (hs : s < w) (hx : x < X5 w) :
    (graph hw).rIn ((graph hw).liveAt pos (pos (6 * (m * (w + 1)))))
      (6 * (b * w + s) + 3) (6 * x + 5) = {6 * (b * X5 w + x) + 4} := by
  ext x4
  rw [(graph hw).mem_rIn, Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2, -⟩
    have hd := decode (R := rel w) ((graph hw).mem_liveAt.mp h2).1
    have hd1 := decode (R := rel w) ((graph hw).mem_liveAt.mp h1).1
    have h3 : (6 * (b * w + s) + 3) % 6 = 3 := by omega
    have h3' : (6 * (b * w + s) + 3) / 6 = b * w + s := by omega
    rw [h3, h3'] at hd1
    have h4 : x4 % 6 = 4 := by omega
    have h5 : (6 * x + 5) / 6 = x := by omega
    rw [h4, h5] at hd
    obtain ⟨j, y, ⟨-, hy⟩, h⟩ := mem_rel4.mp hd.1
    obtain ⟨j', s', y', ⟨⟨-, hs'⟩, hy'⟩, h'⟩ := mem_rel3.mp hd1.1
    simp only [Prod.mk.injEq] at h h'
    obtain ⟨hjb, -⟩ := radix_inj hs' hs h'.1
    obtain ⟨hjj, -⟩ := radix_inj hy hy' (by omega : j * X5 w + y = j' * X5 w + y')
    have hjx : j * X5 w = b * X5 w := by rw [hjj, hjb]
    omega
  · rintro rfl
    exact ⟨mem_live_holder hw hpos hm (t3 hw hb hs hx) (Or.inr (by omega)) (Or.inr (by omega)),
      mem_live_holder hw hpos hm (t4 hw hb hx) (Or.inr (by omega)) (Or.inr (by omega)),
      not_fatOut4 hw (t4 hw hb hx) (by omega)⟩

end Holder

/-- The B content of rest start `x` at the two-step value `s nS + i`: one pair per chain of the
set. -/
noncomputable def Bset (w s i x : ℕ) : Finset (ℕ × Finset ℕ) :=
  (ClusterFamily.setAt w i).image (fun b => (6 * (b * w + s) + 3, {6 * (b * X5 w + x) + 4}))

omit [NeZero w] in
lemma card_Bset {s i x : ℕ} (hs : s < w) :
    (Bset w s i x).card = (ClusterFamily.setAt w i).card := by
  unfold Bset
  refine Finset.card_image_of_injective _ (fun b b' h => ?_)
  simp only [Prod.mk.injEq] at h
  exact (radix_inj hs hs (by omega : b * w + s = b' * w + s)).1

omit [NeZero w] in
/-- Distinct segments, sets and rest starts give distinct B contents. -/
lemma Bset_inj {s i x s' i' x' : ℕ} (hs : s < w) (hi : i < ClusterFamily.nS w) (hx : x < X5 w)
    (hs' : s' < w) (hi' : i' < ClusterFamily.nS w) (hx' : x' < X5 w)
    (h : Bset w s i x = Bset w s' i' x') : s = s' ∧ i = i' ∧ x = x' := by
  have key : ∀ {s i x s' i' x'}, s < w → x < X5 w → s' < w → x' < X5 w →
      Bset w s i x = Bset w s' i' x' →
      ∀ b ∈ ClusterFamily.setAt w i, s = s' ∧ x = x' ∧ b ∈ ClusterFamily.setAt w i' := by
    intro s i x s' i' x' hs hx hs' hx' h b hb
    have hmem : (6 * (b * w + s) + 3, ({6 * (b * X5 w + x) + 4} : Finset ℕ)) ∈
        Bset w s' i' x' := h ▸ Finset.mem_image.mpr ⟨b, hb, rfl⟩
    obtain ⟨b', hb', hbb⟩ := Finset.mem_image.mp hmem
    simp only [Prod.mk.injEq, Finset.singleton_inj] at hbb
    obtain ⟨hb1, hs1⟩ := radix_inj hs' hs (by omega : b' * w + s' = b * w + s)
    obtain ⟨-, hx1⟩ := radix_inj hx' hx (by omega : b' * X5 w + x' = b * X5 w + x)
    exact ⟨hs1.symm, hx1.symm, hb1 ▸ hb'⟩
  obtain ⟨b, hb⟩ : (ClusterFamily.setAt w i).Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le (by norm_num) (ClusterFamily.two_le_card_setAt hi))
  obtain ⟨hss, hxx, -⟩ := key hs hx hs' hx' h b hb
  refine ⟨hss, ClusterFamily.setAt_inj hi hi' (Finset.Subset.antisymm (fun c hc =>
    (key hs hx hs' hx' h c hc).2.2) (fun c hc => (key hs' hx' hs hx h.symm c hc).2.2)), hxx⟩

/-- At holder `m`'s turn the B content of a rest start at a two-step value is `Bset`. -/
lemma bnode_holder (hw : 3 ≤ w) {pos : ℕ → ℕ}
    (hpos : ∀ u v, pos u < pos v → (graph hw).deg v ≤ (graph hw).deg u) {m s i x : ℕ}
    (hm : m < nVals w) (hs : s < w) (hi : i < ClusterFamily.nS w) (hx : x < X5 w) :
    (graph hw).bnode ((graph hw).liveAt pos (pos (6 * (m * (w + 1)))))
      (6 * (s * ClusterFamily.nS w + i) + 2) (6 * x + 5) = Bset w s i x := by
  ext p
  constructor
  · intro hp
    obtain ⟨h1, h2⟩ := (graph hw).of_mem_bnode hp
    have hd := decode (R := rel w) ((graph hw).mem_liveAt.mp h1).1
    have e2 : (6 * (s * ClusterFamily.nS w + i) + 2) % 6 = 2 := by omega
    have e2' : (6 * (s * ClusterFamily.nS w + i) + 2) / 6 = s * ClusterFamily.nS w + i := by omega
    rw [e2, e2'] at hd
    obtain ⟨s', i', b, ⟨⟨⟨hs', hi'⟩, hb⟩, hbi⟩, h⟩ := mem_rel2.mp hd.1
    simp only [Prod.mk.injEq] at h
    obtain ⟨hss, hii⟩ := radix_inj hi' hi h.1
    rw [hii] at hbi
    have hp1 : p.1 = 6 * (b * w + s) + 3 := by
      rw [← hss]
      omega
    refine Finset.mem_image.mpr ⟨b, hbi, Prod.ext hp1.symm ?_⟩
    rw [h2, hp1, rIn_holder hw hpos hm hb hs hx]
  · intro hp
    obtain ⟨b, hbi, rfl⟩ := Finset.mem_image.mp hp
    have hb := Finset.mem_range.mp (ClusterFamily.setAt_sub hi hbi)
    have h := (graph hw).mem_bnode
      (mem_live_holder hw hpos hm (t2 hw hs hi hb hbi) (Or.inr (by omega)) (Or.inr (by omega)))
      (by rw [rIn_holder hw hpos hm hb hs hx]; exact Finset.singleton_nonempty _)
    rwa [rIn_holder hw hpos hm hb hs hx] at h

/-- R9's held family: in any order non-increasing in degree, from `w = 3` on, the opposite-rest
value's B contents hold `(w - 2) w^2 (w 2^(w-1) - w)` entries. The `2 w` holders of each
super-group share one set of `w` rest starts, so the count is the `w - 2` super-groups' worth,
not the `2 w (w - 2)` values' worth. -/
theorem bEntries_eq (hw : 3 ≤ w) {pos : ℕ → ℕ}
    (hpos : ∀ u v, pos u < pos v → (graph hw).deg v ≤ (graph hw).deg u) :
    (graph hw).bEntries pos = (w - 2) * w * w * (w * 2 ^ (w - 1) - w) := by
  classical
  have hX5 : X5 w = (w - 2) * w := rfl
  have hnq : nQ w = w * ClusterFamily.nS w := rfl
  have hS : 0 < ClusterFamily.nS w := by
    have := ClusterFamily.card_setAt_mem (w := w) (b := 0) (by omega)
    have h4 : 4 ≤ 2 ^ (w - 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    by_contra h0
    push Not at h0
    have hz : ClusterFamily.nS w = 0 := by omega
    rw [hz] at this
    simp at this
    omega
  set K := ((range w ×ˢ range (ClusterFamily.nS w)) ×ˢ range (X5 w)).image
    (fun p => Bset w p.1.1 p.1.2 p.2) with hKdef
  have hU : (graph hw).support.biUnion ((graph hw).bkeys pos) = K := by
    apply Finset.Subset.antisymm
    · intro B hB
      obtain ⟨v, -, hBv⟩ := Finset.mem_biUnion.mp hB
      obtain ⟨y2, hy2, x5, hx5, rfl, hne⟩ := (graph hw).bnode_of_mem_bkeys hBv
      have hA : (graph hw).liveAt pos (pos v) ⊆ (graph hw).E :=
        fun e he => ((graph hw).mem_liveAt.mp he).1
      by_cases hv : ∃ m < nVals w, v = 6 * (m * (w + 1))
      · obtain ⟨m, hm, rfl⟩ := hv
        rw [restStarts_holder hw hpos hm, Finset.mem_image] at hx5
        obtain ⟨i', hi', rfl⟩ := hx5
        obtain ⟨y1, h01, -, h12⟩ := (graph hw).fat_of_mem_fwdTwo hy2
        have hd0 := decode (R := rel w) (hA h01)
        have hd1 := decode (R := rel w) (hA h12)
        have hy1 : y1 % 6 = 1 := by omega
        rw [hy1] at hd1
        have hy2' : y2 % 6 = 2 := by omega
        obtain ⟨k, j, ⟨⟨-, -⟩, hq⟩, h⟩ := mem_rel1.mp hd1.1
        simp only [Prod.mk.injEq] at h
        have hyq : y2 / 6 < nQ w := by omega
        have hsl : y2 / 6 / ClusterFamily.nS w < w := by
          rw [Nat.div_lt_iff_lt_mul hS, ← hnq]
          exact hyq
        have hσ' : m / (2 * w) < w - 2 := by
          have hvv : nVals w = (w - 2) * (2 * w) := by unfold LemmaTAttained.nVals; ring
          rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * w), ← hvv]
          exact hm
        have hx' : m / (2 * w) * w + i' < X5 w := by
          rw [hX5]
          have h1 := Nat.mul_le_mul_right w (show m / (2 * w) + 1 ≤ w - 2 from hσ')
          rw [Nat.add_mul, Nat.one_mul] at h1
          have := Finset.mem_range.mp hi'
          omega
        have hy2e : y2 = 6 * (y2 / 6 / ClusterFamily.nS w * ClusterFamily.nS w +
            y2 / 6 % ClusterFamily.nS w) + 2 := by
          rw [Nat.div_add_mod']
          omega
        rw [hy2e, bnode_holder hw hpos hm hsl (Nat.mod_lt _ hS) hx']
        exact Finset.mem_image.mpr ⟨((y2 / 6 / ClusterFamily.nS w, y2 / 6 % ClusterFamily.nS w),
          m / (2 * w) * w + i'), Finset.mem_product.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr hsl, Finset.mem_range.mpr (Nat.mod_lt _ hS)⟩,
            Finset.mem_range.mpr hx'⟩, rfl⟩
      · exfalso
        push Not at hv
        obtain ⟨p, hp⟩ := hne
        obtain ⟨hyz, -⟩ := (graph hw).of_mem_bnode hp
        obtain ⟨x4, hx4⟩ := (graph hw).rIn_nonempty_of_mem_bnode hp
        obtain ⟨-, h45, hthin⟩ := (graph hw).mem_rIn.mp hx4
        obtain ⟨hl5, hin5, hout5⟩ := (graph hw).mem_restStarts.mp hx5
        obtain ⟨y1, h01, hf01, -⟩ := (graph hw).fat_of_mem_fwdTwo hy2
        have d01 := decode (R := rel w) (hA h01)
        have d5 := decode (R := rel w) (hA hl5)
        have d45 := decode (R := rel w) (hA h45)
        have h6 : v % 6 = 0 ∨ v % 6 = 1 ∨ v % 6 = 2 ∨ v % 6 = 3 ∨ v % 6 = 4 ∨
            v % 6 = 5 := by omega
        rcases h6 with h | h | h | h | h | h
        · rw [h] at d01
          rcases mem_rel0.mp d01.1 with ⟨m, d, ⟨hm, -⟩, he⟩ | ⟨m, p, ⟨hm, -⟩, he⟩ <;>
            simp only [Prod.mk.injEq] at he <;> exact hv m hm (by omega)
        · exact hthin (fatOut5 hw (hA h45) (by omega))
        · exact hthin (fatOut0 hw (hA h45) (by omega))
        · exact hin5 (fatIn3 hw (hA hl5) (by omega))
        · exact not_fatOut4 hw (hA h01) (by omega) hf01
        · exact not_fatOut4 hw (hA hl5) (by omega) hout5
    · intro B hB
      obtain ⟨⟨⟨s, i⟩, x⟩, hp, rfl⟩ := Finset.mem_image.mp hB
      simp only [Finset.mem_product, Finset.mem_range] at hp
      obtain ⟨⟨hs, hi⟩, hx⟩ := hp
      have hw0 : 0 < w := by omega
      have hσ : x / w < w - 2 := by
        rw [Nat.div_lt_iff_lt_mul hw0, ← hX5]
        exact hx
      have hmlt : 2 * w * (x / w) < nVals w := by
        have hvv : nVals w = 2 * w * (w - 2) := by unfold LemmaTAttained.nVals; ring
        rw [hvv]
        exact mul_lt_mul_of_pos_left hσ (by omega)
      have hmdiv : 2 * w * (x / w) / (2 * w) = x / w := by
        rw [Nat.mul_div_cancel_left]
        omega
      have hxe : x = x / w * w + x % w := (Nat.div_add_mod' x w).symm
      refine Finset.mem_biUnion.mpr ⟨6 * (2 * w * (x / w) * (w + 1)), ?_, ?_⟩
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨_, t0 (d := 0) hw hmlt (band_pos hw), rfl⟩)
      · have hy : s * ClusterFamily.nS w + i < nQ w := by
          rw [hnq]
          have h1 := Nat.mul_le_mul_right (ClusterFamily.nS w) (show s + 1 ≤ w from hs)
          rw [Nat.add_mul, Nat.one_mul] at h1
          omega
        have hrs : 6 * x + 5 ∈ (graph hw).restStarts ((graph hw).liveAt pos
            (pos (6 * (2 * w * (x / w) * (w + 1))))) (6 * (2 * w * (x / w) * (w + 1))) := by
          rw [restStarts_holder hw hpos hmlt, Finset.mem_image]
          refine ⟨x % w, Finset.mem_range.mpr (Nat.mod_lt x hw0), ?_⟩
          rw [hmdiv]
          omega
        have hB := (graph hw).mem_bkeys (mem_fwdTwo_holder hw hpos hmlt hy) hrs
        rw [bnode_holder hw hpos hmlt hs hi hx] at hB
        refine hB ?_
        unfold Bset
        exact (Finset.card_pos.mp (lt_of_lt_of_le (by norm_num)
          (ClusterFamily.two_le_card_setAt hi))).image _
  have hinj : Set.InjOn (fun p : (ℕ × ℕ) × ℕ => Bset w p.1.1 p.1.2 p.2)
      ↑((range w ×ˢ range (ClusterFamily.nS w)) ×ˢ range (X5 w)) := by
    intro p hp q hq h
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hp hq
    obtain ⟨h1, h2, h3⟩ := Bset_inj hp.1.1 hp.1.2 hp.2 hq.1.1 hq.1.2 hq.2 h
    exact Prod.ext (Prod.ext h1 h2) h3
  rw [(graph hw).bEntries_eq pos K hU, hKdef, Finset.sum_image hinj, Finset.sum_product,
    Finset.sum_product]
  have hcard : ∀ s ∈ range w, ∑ i ∈ range (ClusterFamily.nS w), ∑ _x ∈ range (X5 w),
      (Bset w s i _x).card = X5 w * ∑ i ∈ range (ClusterFamily.nS w),
        (ClusterFamily.setAt w i).card := by
    intro s hs
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_congr rfl (fun x _ => card_Bset (x := x) (i := i) (Finset.mem_range.mp hs)),
      Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [Finset.sum_congr rfl hcard, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h := ClusterFamily.sum_card_setAt w
  have h2 : 2 ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h3 : w * 2 ^ w = 2 * (w * 2 ^ (w - 1)) := by
    rw [h2]
    ring
  have hsum : ∑ i ∈ range (ClusterFamily.nS w), (ClusterFamily.setAt w i).card =
      w * 2 ^ (w - 1) - w := by omega
  rw [hsum, hX5]
  ring

/-- Each of a super-group's `w` rest starts is held by its `2 w` holders: the super-group's values
share one set of rest starts, so every rest start is held by `2 w` values. The dead-end that a rest
start also reaches is not a holder, having no out-tuple to run fat through. -/
theorem held_by (hw : 3 ≤ w) {pos : ℕ → ℕ}
    (hpos : ∀ u v, pos u < pos v → (graph hw).deg v ≤ (graph hw).deg u) {σ i : ℕ} (hσ : σ < w - 2)
    (hi : i < w) : ((graph hw).holders pos (6 * (σ * w + i) + 5)).card = 2 * w := by
  classical
  have hset : (graph hw).holders pos (6 * (σ * w + i) + 5) =
      (range (2 * w)).image (fun r => 6 * ((σ * (2 * w) + r) * (w + 1))) := by
    apply Finset.Subset.antisymm
    · intro u hu
      unfold ChainGraph.holders at hu
      obtain ⟨husupp, hurest, y, huy, huf⟩ := Finset.mem_filter.mp hu
      rw [(graph hw).mem_restStarts] at hurest
      obtain ⟨hxu, -, -⟩ := hurest
      have hxuE : (6 * (σ * w + i) + 5, u) ∈ (graph hw).E := ((graph hw).mem_liveAt.mp hxu).1
      have huyE : (u, y) ∈ (graph hw).E := ((graph hw).mem_liveAt.mp huy).1
      have d5 := decode (R := rel w) hxuE
      have hx5m : (6 * (σ * w + i) + 5) % 6 = 5 := by omega
      have hx5d : (6 * (σ * w + i) + 5) / 6 = σ * w + i := by omega
      rw [hx5m, hx5d] at d5
      have hu0 : u % 6 = 0 := by omega
      have d0 := decode (R := rel w) huyE
      rw [hu0] at d0
      have hum : ∃ m', m' < nVals w ∧ u / 6 = m' * (w + 1) := by
        rcases mem_rel0.mp d0.1 with ⟨m', d', ⟨hm', -⟩, he⟩ | ⟨m', p', ⟨hm', -⟩, he⟩ <;>
          exact ⟨m', hm', by simp only [Prod.mk.injEq] at he; omega⟩
      obtain ⟨m', hm'lt, hum'⟩ := hum
      rcases mem_rel5.mp d5.1 with ⟨m, i', ⟨hm, hi'⟩, he5⟩ | ⟨σ', i', ⟨hσ', hi'⟩, he5⟩
      · simp only [Prod.mk.injEq] at he5
        obtain ⟨hdiv, -⟩ := radix_inj hi' hi he5.1
        have hmr : m % (2 * w) ∈ range (2 * w) := Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
        refine Finset.mem_image.mpr ⟨m % (2 * w), hmr, ?_⟩
        have hmm : σ * (2 * w) + m % (2 * w) = m := by
          have h := Nat.div_add_mod' m (2 * w)
          rw [hdiv] at h
          exact h
        rw [hmm]
        omega
      · exfalso
        simp only [Prod.mk.injEq] at he5
        have heq : m' * (w + 1) + 0 =
            (σ' * (2 * w) + (2 * w - 1)) * (w + 1) + (w - i') := by omega
        obtain ⟨-, hb⟩ := radix_inj (B := w + 1) (show (0 : ℕ) < w + 1 by omega)
          (show w - i' < w + 1 by omega) heq
        omega
    · intro u hu
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hu
      have hrw := Finset.mem_range.mp hr
      have hmlt : σ * (2 * w) + r < nVals w := by
        have hvv : nVals w = (w - 2) * (2 * w) := by unfold LemmaTAttained.nVals; ring
        have h1 := Nat.mul_le_mul_right (2 * w) (show σ + 1 ≤ w - 2 from hσ)
        rw [Nat.add_mul, Nat.one_mul] at h1
        omega
      have hmdiv : (σ * (2 * w) + r) / (2 * w) = σ := radix_div hrw
      have he0 := t0 (d := 0) hw hmlt (band_pos hw)
      have hv : 6 * ((σ * (2 * w) + r) * (w + 1)) ∈ (graph hw).support :=
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, he0, rfl⟩)
      have hx : 6 * (σ * w + i) + 5 ∈ (graph hw).restStarts
          ((graph hw).liveAt pos (pos (6 * ((σ * (2 * w) + r) * (w + 1)))))
          (6 * ((σ * (2 * w) + r) * (w + 1))) := by
        rw [restStarts_holder hw hpos hmlt]
        simp only [hmdiv, Finset.mem_image, Finset.mem_range]
        exact ⟨i, hi, rfl⟩
      have hy := mem_live_holder hw hpos hmlt he0 (Or.inl rfl) (Or.inr (by omega))
      have hf := fatOut0 hw he0 (by omega)
      exact (graph hw).mem_holders hv hx hy hf
  rw [hset, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  dsimp only at hab
  have h1 : (σ * (2 * w) + a) * (w + 1) = (σ * (2 * w) + b) * (w + 1) := by omega
  have h2 : σ * (2 * w) + a = σ * (2 * w) + b := Nat.eq_of_mul_eq_mul_right (by omega) h1
  omega

/-- A rest start carrying a nonempty opposite-rest B node is one of a super-group's shared rest
starts, so it is held by `2 w` values. The value adding it is a holder; a non-holder adds none. -/
theorem holders_big (hw : 3 ≤ w) {pos : ℕ → ℕ}
    (hpos : ∀ u v, pos u < pos v → (graph hw).deg v ≤ (graph hw).deg u) {v y2 x5 : ℕ}
    (hy2 : y2 ∈ (graph hw).fwdTwo ((graph hw).liveAt pos (pos v)) v)
    (hx5 : x5 ∈ (graph hw).restStarts ((graph hw).liveAt pos (pos v)) v)
    (hne : ((graph hw).bnode ((graph hw).liveAt pos (pos v)) y2 x5).Nonempty) :
    2 * w ≤ ((graph hw).holders pos x5).card := by
  have hA : (graph hw).liveAt pos (pos v) ⊆ (graph hw).E :=
    fun e he => ((graph hw).mem_liveAt.mp he).1
  by_cases hv : ∃ m < nVals w, v = 6 * (m * (w + 1))
  · obtain ⟨m, hm, rfl⟩ := hv
    rw [restStarts_holder hw hpos hm, Finset.mem_image] at hx5
    obtain ⟨i', hi', rfl⟩ := hx5
    have hσ' : m / (2 * w) < w - 2 := by
      have hvv : nVals w = (w - 2) * (2 * w) := by unfold LemmaTAttained.nVals; ring
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * w), ← hvv]
      exact hm
    exact (held_by hw hpos hσ' (Finset.mem_range.mp hi')).ge
  · exfalso
    push Not at hv
    obtain ⟨p, hp⟩ := hne
    obtain ⟨hyz, -⟩ := (graph hw).of_mem_bnode hp
    obtain ⟨x4, hx4⟩ := (graph hw).rIn_nonempty_of_mem_bnode hp
    obtain ⟨-, h45, hthin⟩ := (graph hw).mem_rIn.mp hx4
    obtain ⟨hl5, hin5, hout5⟩ := (graph hw).mem_restStarts.mp hx5
    obtain ⟨y1, h01, hf01, -⟩ := (graph hw).fat_of_mem_fwdTwo hy2
    have d01 := decode (R := rel w) (hA h01)
    have d5 := decode (R := rel w) (hA hl5)
    have d45 := decode (R := rel w) (hA h45)
    have h6 : v % 6 = 0 ∨ v % 6 = 1 ∨ v % 6 = 2 ∨ v % 6 = 3 ∨ v % 6 = 4 ∨
        v % 6 = 5 := by omega
    rcases h6 with h | h | h | h | h | h
    · rw [h] at d01
      rcases mem_rel0.mp d01.1 with ⟨m, d, ⟨hm, -⟩, he⟩ | ⟨m, p', ⟨hm, -⟩, he⟩ <;>
        simp only [Prod.mk.injEq] at he <;> exact hv m hm (by omega)
    · exact hthin (fatOut5 hw (hA h45) (by omega))
    · exact hthin (fatOut0 hw (hA h45) (by omega))
    · exact hin5 (fatIn3 hw (hA hl5) (by omega))
    · exact not_fatOut4 hw (hA h01) (by omega) hf01
    · exact not_fatOut4 hw (hA hl5) (by omega) hout5

/-- R9's held family: in any order non-increasing in degree, from `w = 3` on, the value keyed by
multiplicity with any threshold below `2 w` keys every rest start opposite-rest, since every rest
start is held by `2 w` values. So it adds exactly the opposite-rest B entries. -/
theorem multEntries_eq (hw : 3 ≤ w) {pos : ℕ → ℕ}
    (hpos : ∀ u v, pos u < pos v → (graph hw).deg v ≤ (graph hw).deg u) {L : ℕ} (hL : L < 2 * w) :
    (graph hw).multEntries pos L = (graph hw).bEntries pos := by
  classical
  have hsub : ∀ v, (graph hw).multB pos L v ⊆ (graph hw).bkeys pos v := by
    intro v B hB
    unfold ChainGraph.multB at hB
    obtain ⟨hBimg, hBne⟩ := Finset.mem_filter.mp hB
    obtain ⟨⟨y2, x5⟩, hp, rfl⟩ := Finset.mem_image.mp hBimg
    obtain ⟨hy2, hx5f⟩ := Finset.mem_product.mp hp
    obtain ⟨hx5, -⟩ := Finset.mem_filter.mp hx5f
    dsimp only at hBne ⊢
    exact (graph hw).mem_bkeys hy2 hx5 hBne
  have hbiU : (graph hw).support.biUnion ((graph hw).multB pos L) =
      (graph hw).support.biUnion ((graph hw).bkeys pos) := by
    ext B
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨v, hv, hB⟩
      exact ⟨v, hv, hsub v hB⟩
    · rintro ⟨v, hv, hBv⟩
      obtain ⟨y2, hy2, x5, hx5, rfl, hne⟩ := (graph hw).bnode_of_mem_bkeys hBv
      exact ⟨v, hv, (graph hw).mem_multB hy2 hx5
        (lt_of_lt_of_le hL (holders_big hw hpos hy2 hx5 hne)) hne⟩
  unfold ChainGraph.multEntries ChainGraph.bEntries
  rw [hbiU]

section Size

omit [NeZero w] in
/-- `R0`'s tuples: each value's band and its padding run. -/
lemma card_rel0 : (rel w 0).card = nVals w * band w + nVals w * hpad w := by
  have hrel : rel w 0 = (range (nVals w) ×ˢ range (band w)).image
        (fun x => (x.1 * (w + 1), x.1 + x.2)) ∪ (range (nVals w) ×ˢ range (hpad w)).image
        (fun x => (x.1 * (w + 1), nY1 w + x.1 * hpad w + x.2)) := rfl
  have hinj₁ : Set.InjOn (fun x : ℕ × ℕ => (x.1 * (w + 1), x.1 + x.2))
      ↑(range (nVals w) ×ˢ range (band w)) := by
    intro x _ y _ h
    simp only [Prod.mk.injEq] at h
    have hx : x.1 = y.1 := Nat.eq_of_mul_eq_mul_right (by omega) h.1
    exact Prod.ext hx (by omega)
  have hinj₂ : Set.InjOn (fun x : ℕ × ℕ => (x.1 * (w + 1), nY1 w + x.1 * hpad w + x.2))
      ↑(range (nVals w) ×ˢ range (hpad w)) := by
    intro x _ y _ h
    simp only [Prod.mk.injEq] at h
    have hx : x.1 = y.1 := Nat.eq_of_mul_eq_mul_right (by omega) h.1
    rw [hx] at h
    exact Prod.ext hx (by omega)
  have hdisj : Disjoint ((range (nVals w) ×ˢ range (band w)).image
      (fun x : ℕ × ℕ => (x.1 * (w + 1), x.1 + x.2))) ((range (nVals w) ×ˢ range (hpad w)).image
      (fun x : ℕ × ℕ => (x.1 * (w + 1), nY1 w + x.1 * hpad w + x.2))) := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨y, -, hy⟩ := Finset.mem_image.mp h2
    simp only [Finset.mem_product, Finset.mem_range] at hx
    simp only [Prod.mk.injEq] at hy
    have := band_lt_nY1 hx.1 hx.2
    omega
  rw [hrel, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj₁,
    Finset.card_image_of_injOn hinj₂]
  simp only [Finset.card_product, Finset.card_range]

/-- `R1`'s tuples: each first step within the band's first steps takes its block. -/
noncomputable def r1h (w : ℕ) : ℕ :=
  ((range (nY1 w) ×ˢ range (part w)).filter (fun x => x.1 % band w * part w + x.2 < nQ w)).card

omit [NeZero w] in
lemma card_rel1 : (rel w 1).card = r1h w := by
  have hrel : rel w 1 = ((range (nY1 w) ×ˢ range (part w)).filter
      (fun x => x.1 % band w * part w + x.2 < nQ w)).image
        (fun x => (x.1, x.1 % band w * part w + x.2)) := rfl
  rw [hrel, Finset.card_image_of_injOn, r1h]
  intro x _ y _ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [h1] at h2
  exact Prod.ext h1 (by omega)

omit [NeZero w] in
lemma card_rel2 : 2 * (rel w 2).card + 2 * (w * w) = w * (w * 2 ^ w) :=
  ClusterFamily.card_rel2 (w := w) (g := w - 2)

omit [NeZero w] in
lemma card_rel3 : (rel w 3).card = w * w * X5 w :=
  ClusterFamily.card_rel3 (w := w) (g := w - 2)

omit [NeZero w] in
lemma card_rel4 : (rel w 4).card = w * X5 w :=
  ClusterFamily.card_rel4 (w := w) (g := w - 2)

omit [NeZero w] in
/-- `R5`'s tuples: each shared rest start to its super-group's `2 w` holders, and one dead end per
super-group. -/
lemma card_rel5 : (rel w 5).card = nVals w * w + (w - 2) * w := by
  have hrel : rel w 5 = (range (nVals w) ×ˢ range w).image
      (fun x => (x.1 / (2 * w) * w + x.2, x.1 * (w + 1))) ∪
      (range (w - 2) ×ˢ range w).image
      (fun x => (x.1 * w + x.2, (x.1 * (2 * w) + (2 * w - 1)) * (w + 1) + w - x.2)) := rfl
  have hinj₁ : Set.InjOn (fun x : ℕ × ℕ => (x.1 / (2 * w) * w + x.2, x.1 * (w + 1)))
      ↑(range (nVals w) ×ˢ range w) := by
    intro x _ y _ h
    simp only [Prod.mk.injEq] at h
    have hx1 : x.1 = y.1 := Nat.eq_of_mul_eq_mul_right (by omega) h.2
    rw [hx1] at h
    exact Prod.ext hx1 (by omega)
  have hinj₂ : Set.InjOn
      (fun x : ℕ × ℕ => (x.1 * w + x.2, (x.1 * (2 * w) + (2 * w - 1)) * (w + 1) + w - x.2))
      ↑(range (w - 2) ×ˢ range w) := by
    intro x hx y hy h
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := radix_inj hx.2 hy.2 h.1
    exact Prod.ext h1 h2
  have hdisj : Disjoint ((range (nVals w) ×ˢ range w).image
      (fun x : ℕ × ℕ => (x.1 / (2 * w) * w + x.2, x.1 * (w + 1))))
      ((range (w - 2) ×ˢ range w).image
      (fun x : ℕ × ℕ => (x.1 * w + x.2, (x.1 * (2 * w) + (2 * w - 1)) * (w + 1) + w - x.2))) := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp h2
    simp only [Finset.mem_product, Finset.mem_range] at hy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨-, hb⟩ := radix_inj (B := w + 1) (show w - y.2 < w + 1 by omega)
      (show (0 : ℕ) < w + 1 by omega)
      (show (y.1 * (2 * w) + (2 * w - 1)) * (w + 1) + (w - y.2) = x.1 * (w + 1) + 0 by omega)
    omega
  rw [hrel, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj₁,
    Finset.card_image_of_injOn hinj₂]
  simp only [Finset.card_product, Finset.card_range]

/-- `N`: the held family's tuples. -/
theorem card_N (hw : 3 ≤ w) : 2 * (graph hw).E.card + 2 * (w * w) =
    2 * (nVals w * band w + nVals w * hpad w) + 2 * r1h w + w * (w * 2 ^ w) +
      2 * (w * w * X5 w + w * X5 w + (nVals w * w + (w - 2) * w)) := by
  change 2 * (E (rel w)).card + _ = _
  rw [card_E]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  have h2 := card_rel2 (w := w)
  rw [card_rel0, card_rel1, card_rel3, card_rel4, card_rel5]
  omega

omit [NeZero w] in
/-- `R1`'s tuples as the first steps' blocks summed. -/
lemma r1h_eq : r1h w = ∑ k ∈ range (nY1 w), min (part w) (nQ w - k % band w * part w) := by
  unfold r1h
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  calc ∑ j ∈ range (part w), (if k % band w * part w + j < nQ w then 1 else 0)
      = ((range (part w)).filter (fun j => k % band w * part w + j < nQ w)).card :=
        (Finset.card_filter _ _).symm
    _ = min (part w) (nQ w - k % band w * part w) := by
        have h : (range (part w)).filter (fun j => k % band w * part w + j < nQ w) =
            range (min (part w) (nQ w - k % band w * part w)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
          omega
        rw [h, Finset.card_range]

/-- `N` read off the construction's formula. -/
lemma N_of_formula (hw : 3 ≤ w) {n : ℕ}
    (h : 2 * (nVals w * band w + nVals w * hpad w) + 2 * r1h w + w * (w * 2 ^ w) +
      2 * (w * w * X5 w + w * X5 w + (nVals w * w + (w - 2) * w)) = 2 * n + 2 * (w * w)) :
    (graph hw).E.card = n := by
  have := card_N hw
  omega

end Size

/-- `N` = 159, 692 and 2375 for `w = 3` to `5`. -/
theorem default_N : (graph (by norm_num : (3 : ℕ) ≤ 3)).E.card = 159 ∧
    (graph (by norm_num : (3 : ℕ) ≤ 4)).E.card = 692 ∧
    (graph (by norm_num : (3 : ℕ) ≤ 5)).E.card = 2375 := by
  refine ⟨N_of_formula _ ?_, N_of_formula _ ?_, N_of_formula _ ?_⟩ <;> rw [r1h_eq] <;>
    decide +kernel

/-- So the opposite-rest B entries `(w - 2) w^2 (w 2^(w-1) - w)` are 0.057, 0.081 and 0.095 `W^2 N`
for `w = 3` to `5`, with `W = w`, to the figures given. -/
theorem default_ratios :
    (0.0565 : ℚ) ≤ ((3 - 2) * 3 * 3 * (3 * 2 ^ (3 - 1) - 3) : ℕ) / (3 ^ 2 * 159) ∧
      (((3 - 2) * 3 * 3 * (3 * 2 ^ (3 - 1) - 3) : ℕ) : ℚ) / (3 ^ 2 * 159) < 0.0575 ∧
    (0.0805 : ℚ) ≤ ((4 - 2) * 4 * 4 * (4 * 2 ^ (4 - 1) - 4) : ℕ) / (4 ^ 2 * 692) ∧
      (((4 - 2) * 4 * 4 * (4 * 2 ^ (4 - 1) - 4) : ℕ) : ℚ) / (4 ^ 2 * 692) < 0.0815 ∧
    (0.0945 : ℚ) ≤ ((5 - 2) * 5 * 5 * (5 * 2 ^ (5 - 1) - 5) : ℕ) / (5 ^ 2 * 2375) ∧
      (((5 - 2) * 5 * 5 * (5 * 2 ^ (5 - 1) - 5) : ℕ) : ℚ) / (5 ^ 2 * 2375) < 0.0955 := by
  norm_num

/-- The `w - 2` super-groups keep the first steps within `w` laps of the band, so `R1`'s `w`-chain
cover (`ch` at `1`) is a valid chain decomposition and R1 has width `w`. The family saturates the
constraint: `nY1` is exactly `3` below `w · band`. -/
lemma width_R1 (hw : 3 ≤ w) : nY1 w ≤ w * band w ∧ nY1 w + 3 = w * band w := by
  refine ⟨nY1_le hw, ?_⟩
  have key : nVals w + band w + 2 = w * band w := by
    obtain ⟨n, rfl⟩ : ∃ n, w = n + 3 := ⟨w - 3, by omega⟩
    unfold LemmaTAttained.nVals LemmaTAttained.band
    have e1 : n + 3 - 1 = n + 2 := by omega
    have e2 : n + 3 - 2 = n + 1 := by omega
    rw [e1, e2]
    ring
  have hpos := band_pos hw
  unfold LemmaTAttained.nY1
  omega

/-- Regrowing to `w - 1` super-groups makes the first steps `2 w (w - 1) + band - 1`, past `w` laps
of the band, so a `w`-chain cover no longer fits and R1's width exceeds `w`. The family cannot be
regrown at fixed `w` without widening R1. -/
lemma regrow_widens_R1 (hw : 3 ≤ w) : w * band w < 2 * w * (w - 1) + band w - 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, w = n + 3 := ⟨w - 3, by omega⟩
  unfold LemmaTAttained.band
  have e1 : n + 3 - 1 = n + 2 := by omega
  rw [e1]
  have h1 : (n + 3) * (2 * (n + 2)) = 2 * (n + 3) * (n + 2) := by ring
  rw [h1]
  omega

end HeldFamily

end BaseMonoidLattice
