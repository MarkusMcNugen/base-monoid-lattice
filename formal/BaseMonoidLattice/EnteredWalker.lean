/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.MergedWalker

/-!
# R13: the shared wedge phase's references are not `O(w^2 N)`

`docs/MULTI_BASE_LATTICE.md`, refutation R13, on `entered_walker_instance(w, k, n)` of
`tools/multi_base/multi_base_hexagon_probe.py` with `gap = 2` and `n = w s`, its chain cover
stated directly. Walker `i < k` has an in-run of `r = k + B + 1` and steps to each `y1 = b < w`;
`y1 = b` holds the `n` times `t = (b + c) s + u`, its window `c < w` in chain `c`, at the value
`y2 = t w + b`; `y2` goes, in chain `i < w`, to the meeting value `t - 2 i` when `t ≥ 2 i`; meeting
value `z` goes to the hub `z / B`, for the block `B = ⌈(2 w - 1) s / w⌉` (`blk`), which reaches the
first value of every walker's in-run.
In the shared-states storage each needed meeting state costs at least one, a reference when it is
already stored, so the phase costs at least the meeting states summed.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

variable {V : Type*} [LinearOrder V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

/-- A wedge's size in the shared-states storage (`share_halves = 'state'`), given which of its
keys are not yet stored: each half's head (its two levels' size if fresh, else one), each needed
meeting state (one plus its predecessors if fresh, else one), four per product and one; nothing
without a product. -/
def sharedCost (D : Finset (V × Fin w × Fin w)) (q : V × Fin w × Fin w) (hf hb : Bool)
    (ff fb : V × Fin w → Bool) : ℕ :=
  if (G.products D q).card = 0 then 0 else
    (if hf then 2 * (G.wf1 q).card + ∑ s ∈ G.wf2 D q, (1 + G.fpreds D (G.wf1 q) s) else 1) +
    (if hb then 2 * (G.wb1 q).card + ∑ s ∈ G.wb2 D q, (1 + G.bpreds D (G.wb1 q) s) else 1) +
    ∑ s ∈ G.needF D q, (if ff s then 1 + G.fpreds D (G.wf2 D q) s else 1) +
    ∑ s ∈ G.needB D q, (if fb s then 1 + G.bpreds D (G.wb2 D q) s else 1) +
    4 * (G.products D q).card + 1

/-- Whatever is already stored, a wedge with a product pays at least one per needed forward
meeting state. -/
theorem needF_le_sharedCost {D : Finset (V × Fin w × Fin w)} {q : V × Fin w × Fin w}
    (hp : (G.products D q).Nonempty) (hf hb : Bool) (ff fb : V × Fin w → Bool) :
    (G.needF D q).card ≤ G.sharedCost D q hf hb ff fb := by
  have h0 : (G.products D q).card ≠ 0 := Finset.card_ne_zero.mpr hp
  have hs : (G.needF D q).card ≤
      ∑ s ∈ G.needF D q, (if ff s then 1 + G.fpreds D (G.wf2 D q) s else 1) := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum (fun s _ => by split_ifs <;> omega)
  unfold sharedCost
  simp only [h0, ↓reduceIte]
  omega

end ChainGraph

namespace EnteredWalker

open SixDomains

/-- A hub's block of meeting values, `⌈(2 w - 1) s / w⌉`. -/
def blk (w s : ℕ) : ℕ := ((2 * w - 1) * s + w - 1) / w

/-- A walker's in-run, `k + B + 1` for the block `B`: the probe's `k + max(n / w, B) + 1`, since
`B ≥ s` (`le_blk`). -/
def r (w k s : ℕ) : ℕ := k + blk w s + 1

/-- The `w` blocks cover the meeting values. -/
theorem mul_blk_ge (w s : ℕ) [NeZero w] : (2 * w - 1) * s ≤ w * blk w s := by
  have hw := NeZero.pos w
  have h1 := Nat.div_add_mod ((2 * w - 1) * s + w - 1) w
  have h2 := Nat.mod_lt ((2 * w - 1) * s + w - 1) hw
  unfold blk
  omega

theorem mul_blk_le (w s : ℕ) : w * blk w s ≤ (2 * w - 1) * s + w - 1 :=
  Nat.mul_div_le _ _

theorem blk_pos (w s : ℕ) [NeZero w] [NeZero s] : 0 < blk w s := by
  have hw := NeZero.pos w
  have h : 0 < (2 * w - 1) * s := Nat.mul_pos (by omega) (NeZero.pos s)
  exact Nat.div_pos (by omega) hw

theorem le_blk (w s : ℕ) [NeZero w] : s ≤ blk w s := by
  have hw := NeZero.pos w
  have h1 := mul_blk_ge w s
  have h2 : w * s ≤ (2 * w - 1) * s := Nat.mul_le_mul_right s (by omega)
  exact Nat.le_of_mul_le_mul_left (by omega : w * s ≤ w * blk w s) hw

theorem blk_le (w s : ℕ) [NeZero w] : blk w s ≤ 2 * s := by
  have hw := NeZero.pos w
  have h : blk w s < 2 * s + 1 := by
    unfold blk
    rw [Nat.div_lt_iff_lt_mul hw]
    have e1 : (2 * w - 1) * s ≤ 2 * w * s := Nat.mul_le_mul_right s (by omega)
    have e2 : (2 * s + 1) * w = 2 * w * s + w := by ring
    omega
  omega

/-- Relation `i` of the entered walker family. -/
def rel (w k s : ℕ) : ℕ → Finset (ℕ × ℕ)
  | 0 => range k ×ˢ range w
  | 1 => ((range w ×ˢ range w) ×ˢ range s).image
      (fun x => (x.1.1, ((x.1.1 + x.1.2) * s + x.2) * w + x.1.1))
  | 2 => ((((range w ×ˢ range w) ×ˢ range s) ×ˢ range w).filter
      (fun x => 2 * x.2 ≤ (x.1.1.1 + x.1.1.2) * s + x.1.2)).image
      (fun x => (((x.1.1.1 + x.1.1.2) * s + x.1.2) * w + x.1.1.1,
        (x.1.1.1 + x.1.1.2) * s + x.1.2 - 2 * x.2))
  | 3 => (range ((2 * w - 1) * s)).image (fun z => (z, z / blk w s))
  | 4 => (range w ×ˢ range k).image (fun x => (x.1, x.2 * r w k s))
  | 5 => (range k ×ˢ range (r w k s)).image (fun x => (x.1 * r w k s + x.2, x.1))
  | _ => ∅

lemma mem_rel0 {w k s : ℕ} {t : ℕ × ℕ} : t ∈ rel w k s 0 ↔ t.1 < k ∧ t.2 < w := by
  simp only [rel, Finset.mem_product, Finset.mem_range]

lemma mem_rel1 {w k s : ℕ} {t : ℕ × ℕ} : t ∈ rel w k s 1 ↔
    ∃ a b c, ((a < w ∧ b < w) ∧ c < s) ∧ (a, ((a + b) * s + c) * w + a) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel2 {w k s : ℕ} {t : ℕ × ℕ} : t ∈ rel w k s 2 ↔
    ∃ a b c d, ((((a < w ∧ b < w) ∧ c < s) ∧ d < w) ∧ 2 * d ≤ (a + b) * s + c) ∧
      (((a + b) * s + c) * w + a, (a + b) * s + c - 2 * d) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel3 {w k s : ℕ} {t : ℕ × ℕ} : t ∈ rel w k s 3 ↔
    ∃ z < (2 * w - 1) * s, (z, z / blk w s) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_range]

lemma mem_rel4 {w k s : ℕ} {t : ℕ × ℕ} : t ∈ rel w k s 4 ↔
    ∃ a b, (a < w ∧ b < k) ∧ (a, b * r w k s) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel5 {w k s : ℕ} {t : ℕ × ℕ} : t ∈ rel w k s 5 ↔
    ∃ a b, (a < k ∧ b < r w k s) ∧ (a * r w k s + b, a) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

variable (w s : ℕ) [NeZero w] [NeZero s]

/-- The chains: relation 0 by the column `b`, relation 1 by the window `c`, relation 2 by `i`,
relation 4 by the hub, the others one chain. -/
def ch : ℕ → ℕ × ℕ → Fin w
  | 0, t => ClosedWalker.fin w t.2
  | 1, t => ClosedWalker.fin w (t.2 / w / s - t.1)
  | 2, t => ClosedWalker.fin w ((t.1 / w - t.2) / 2)
  | 4, t => ClosedWalker.fin w t.1
  | _, _ => ClosedWalker.fin w 0

variable {w s}

omit [NeZero s] in
lemma ch_rel1 {a b c : ℕ} (ha : a < w) (hc : c < s) :
    ch w s 1 (a, ((a + b) * s + c) * w + a) = ClosedWalker.fin w b := by
  simp only [ch]
  rw [radix_div ha, radix_div hc]
  congr 1
  omega

omit [NeZero s] in
lemma ch_rel2 {a T d : ℕ} (ha : a < w) (hd : 2 * d ≤ T) :
    ch w s 2 (T * w + a, T - 2 * d) = ClosedWalker.fin w d := by
  simp only [ch]
  rw [radix_div ha]
  congr 1
  omega

lemma ch_chain (w k s : ℕ) [NeZero w] [NeZero s] :
    ∀ i < 6, ∀ t ∈ rel w k s i, ∀ t' ∈ rel w k s i, ch w s i t = ch w s i t' →
      Comparable t t' := by
  intro i hi t ht t' ht' h
  unfold Comparable
  interval_cases i
  · obtain ⟨-, hb⟩ := mem_rel0.mp ht
    obtain ⟨-, hb'⟩ := mem_rel0.mp ht'
    have hbb := ClosedWalker.fin_inj hb hb' h
    rcases le_total t.1 t'.1 with h1 | h1
    · exact Or.inl ⟨h1, hbb.le⟩
    · exact Or.inr ⟨h1, hbb.ge⟩
  · obtain ⟨b, c, u, ⟨⟨hb, hc⟩, hu⟩, rfl⟩ := mem_rel1.mp ht
    obtain ⟨b', c', u', ⟨⟨hb', hc'⟩, hu'⟩, rfl⟩ := mem_rel1.mp ht'
    rw [ch_rel1 hb hu, ch_rel1 hb' hu'] at h
    have hcc := ClosedWalker.fin_inj hc hc' h
    subst hcc
    dsimp only
    rcases lt_trichotomy b b' with h1 | rfl | h1
    · have e1 : b + c < b' + c := by omega
      have e2 := radix_lt (b' := u') hu e1
      exact Or.inl ⟨h1.le, (radix_lt (b' := b') hb e2).le⟩
    · rcases le_total u u' with h2 | h2
      · exact Or.inl ⟨le_refl _, by nlinarith⟩
      · exact Or.inr ⟨le_refl _, by nlinarith⟩
    · have e1 : b' + c < b + c := by omega
      have e2 := radix_lt (b' := u) hu' e1
      exact Or.inr ⟨h1.le, (radix_lt (b' := b) hb' e2).le⟩
  · obtain ⟨b, c, u, d, ⟨⟨⟨⟨hb, -⟩, -⟩, hd⟩, h2d⟩, rfl⟩ := mem_rel2.mp ht
    obtain ⟨b', c', u', d', ⟨⟨⟨⟨hb', -⟩, -⟩, hd'⟩, h2d'⟩, rfl⟩ := mem_rel2.mp ht'
    rw [ch_rel2 hb h2d, ch_rel2 hb' h2d'] at h
    have hdd := ClosedWalker.fin_inj hd hd' h
    subst hdd
    dsimp only
    rcases lt_trichotomy ((b + c) * s + u) ((b' + c') * s + u') with h1 | h1 | h1
    · exact Or.inl ⟨(radix_lt (b' := b') hb h1).le, by omega⟩
    · rw [h1]
      rcases le_total b b' with h2 | h2
      · exact Or.inl ⟨by omega, le_refl _⟩
      · exact Or.inr ⟨by omega, le_refl _⟩
    · exact Or.inr ⟨(radix_lt (b' := b) hb' h1).le, by omega⟩
  · obtain ⟨z, -, rfl⟩ := mem_rel3.mp ht
    obtain ⟨z', -, rfl⟩ := mem_rel3.mp ht'
    dsimp only
    rcases le_total z z' with h1 | h1
    · exact Or.inl ⟨h1, Nat.div_le_div_right h1⟩
    · exact Or.inr ⟨h1, Nat.div_le_div_right h1⟩
  · obtain ⟨c, i, ⟨hc, -⟩, rfl⟩ := mem_rel4.mp ht
    obtain ⟨c', i', ⟨hc', -⟩, rfl⟩ := mem_rel4.mp ht'
    have hcc := ClosedWalker.fin_inj hc hc' h
    subst hcc
    dsimp only
    rcases le_total i i' with h1 | h1
    · exact Or.inl ⟨le_refl _, Nat.mul_le_mul_right _ h1⟩
    · exact Or.inr ⟨le_refl _, Nat.mul_le_mul_right _ h1⟩
  · obtain ⟨i, u, ⟨-, hu⟩, rfl⟩ := mem_rel5.mp ht
    obtain ⟨i', u', ⟨-, hu'⟩, rfl⟩ := mem_rel5.mp ht'
    dsimp only
    rcases lt_trichotomy i i' with h1 | rfl | h1
    · exact Or.inl ⟨(radix_lt (b' := u') hu h1).le, h1.le⟩
    · omega
    · exact Or.inr ⟨(radix_lt (b' := u) hu' h1).le, h1.le⟩

/-- The entered walker family as a chain graph with `w` chains. -/
abbrev graph (w k s : ℕ) [NeZero w] [NeZero s] : ChainGraph ℕ ℕ w :=
  SixDomains.graph (ch w s) (ch_chain w k s)

variable {k : ℕ}

lemma t0 {i b : ℕ} (hi : i < k) (hb : b < w) : (6 * i, 6 * b + 1) ∈ (graph w k s).E := by
  change _ ∈ E (rel w k s)
  simpa using mem_E_of (R := rel w k s) (i := 0) (a := i) (b := b) (by norm_num)
    (mem_rel0.mpr ⟨hi, hb⟩)

lemma t1 {b c u : ℕ} (hb : b < w) (hc : c < w) (hu : u < s) :
    (6 * b + 1, 6 * (((b + c) * s + u) * w + b) + 2) ∈ (graph w k s).E := by
  change _ ∈ E (rel w k s)
  simpa using mem_E_of (R := rel w k s) (i := 1) (a := b) (b := ((b + c) * s + u) * w + b)
    (by norm_num) (mem_rel1.mpr ⟨b, c, u, ⟨⟨hb, hc⟩, hu⟩, rfl⟩)

lemma t2 {b c u d : ℕ} (hb : b < w) (hc : c < w) (hu : u < s) (hd : d < w)
    (h2d : 2 * d ≤ (b + c) * s + u) :
    (6 * (((b + c) * s + u) * w + b) + 2, 6 * ((b + c) * s + u - 2 * d) + 3) ∈
      (graph w k s).E := by
  change _ ∈ E (rel w k s)
  simpa using mem_E_of (R := rel w k s) (i := 2) (a := ((b + c) * s + u) * w + b)
    (b := (b + c) * s + u - 2 * d) (by norm_num)
    (mem_rel2.mpr ⟨b, c, u, d, ⟨⟨⟨⟨hb, hc⟩, hu⟩, hd⟩, h2d⟩, rfl⟩)

lemma t3 {z : ℕ} (hz : z < (2 * w - 1) * s) :
    (6 * z + 3, 6 * (z / blk w s) + 4) ∈ (graph w k s).E := by
  change _ ∈ E (rel w k s)
  simpa using mem_E_of (R := rel w k s) (i := 3) (a := z) (b := z / blk w s) (by norm_num)
    (mem_rel3.mpr ⟨z, hz, rfl⟩)

lemma t4 {j i : ℕ} (hj : j < w) (hi : i < k) :
    (6 * j + 4, 6 * (i * r w k s) + 5) ∈ (graph w k s).E := by
  change _ ∈ E (rel w k s)
  simpa using mem_E_of (R := rel w k s) (i := 4) (a := j) (b := i * r w k s) (by norm_num)
    (mem_rel4.mpr ⟨j, i, ⟨hj, hi⟩, rfl⟩)

lemma t5 {i u : ℕ} (hi : i < k) (hu : u < r w k s) :
    (6 * (i * r w k s + u) + 5, 6 * i) ∈ (graph w k s).E := by
  change _ ∈ E (rel w k s)
  simpa using mem_E_of (R := rel w k s) (i := 5) (a := i * r w k s + u) (b := i) (by norm_num)
    (mem_rel5.mpr ⟨i, u, ⟨hi, hu⟩, rfl⟩)

lemma k0 (i b : ℕ) : (graph w k s).chainOf (6 * i, 6 * b + 1) = ClosedWalker.fin w b := by
  rw [chainOf_eq]
  have h1 : 6 * i % 6 = 0 := by omega
  have h3 : (6 * b + 1) / 6 = b := by omega
  simp only [h1, h3]
  rfl

lemma k1 {b c u : ℕ} (hb : b < w) (hu : u < s) :
    (graph w k s).chainOf (6 * b + 1, 6 * (((b + c) * s + u) * w + b) + 2) =
      ClosedWalker.fin w c := by
  rw [chainOf_eq]
  have h1 : (6 * b + 1) % 6 = 1 := by omega
  have h2 : (6 * b + 1) / 6 = b := by omega
  have h3 : (6 * (((b + c) * s + u) * w + b) + 2) / 6 = ((b + c) * s + u) * w + b := by omega
  simp only [h1, h2, h3]
  exact ch_rel1 hb hu

lemma k2 {b T d : ℕ} (hb : b < w) (h2d : 2 * d ≤ T) :
    (graph w k s).chainOf (6 * (T * w + b) + 2, 6 * (T - 2 * d) + 3) = ClosedWalker.fin w d := by
  rw [chainOf_eq]
  have h1 : (6 * (T * w + b) + 2) % 6 = 2 := by omega
  have h2 : (6 * (T * w + b) + 2) / 6 = T * w + b := by omega
  have h3 : (6 * (T - 2 * d) + 3) / 6 = T - 2 * d := by omega
  simp only [h1, h2, h3]
  exact ch_rel2 hb h2d

lemma k3 (z y : ℕ) : (graph w k s).chainOf (6 * z + 3, 6 * y + 4) = ClosedWalker.fin w 0 := by
  rw [chainOf_eq]
  have h1 : (6 * z + 3) % 6 = 3 := by omega
  simp only [h1]
  rfl

lemma k4 (j y : ℕ) : (graph w k s).chainOf (6 * j + 4, 6 * y + 5) = ClosedWalker.fin w j := by
  rw [chainOf_eq]
  have h1 : (6 * j + 4) % 6 = 4 := by omega
  have h2 : (6 * j + 4) / 6 = j := by omega
  simp only [h1, h2]
  rfl

lemma k5 (y i : ℕ) : (graph w k s).chainOf (6 * y + 5, 6 * i) = ClosedWalker.fin w 0 := by
  rw [chainOf_eq]
  have h1 : (6 * y + 5) % 6 = 5 := by omega
  simp only [h1]
  rfl

/-- The walker wedge of walker `i` and out-chain `b`. -/
abbrev walkerWedge (i b : ℕ) : ℕ × Fin w × Fin w :=
  (6 * i, ClosedWalker.fin w 0, ClosedWalker.fin w b)

omit [NeZero w] [NeZero s] in
lemma time_lt {b c u : ℕ} (hb : b < w) (hc : c < w) (hu : u < s) :
    (b + c) * s + u < (2 * w - 1) * s := by
  have h1 : (b + c) * s + u < (b + c + 1) * s := by nlinarith
  have h2 : (b + c + 1) * s ≤ (2 * w - 1) * s := Nat.mul_le_mul_right s (by omega)
  omega

section Walks

variable {D : Finset (ℕ × Fin w × Fin w)} (hD : ∀ p ∈ D, p.1 % 6 = 0) {i b : ℕ}
  (hi : i < k) (hb : b < w)

include hD hi hb in
/-- Each walker wedge needs the forward meeting state `(t - 2 d, d)` of each of its times `t`
with `t ≥ 2 d`. -/
lemma walk_needF {c u d : ℕ} (hc : c < w) (hu : u < s) (hd : d < w)
    (h2d : 2 * d ≤ (b + c) * s + u) :
    (6 * ((b + c) * s + u - 2 * d) + 3, ClosedWalker.fin w d) ∈
      (graph w k s).needF D (walkerWedge i b) := by
  have f1 : (6 * b + 1, ClosedWalker.fin w b) ∈ (graph w k s).wf1 (walkerWedge i b) := by
    unfold ChainGraph.wf1
    exact Finset.mem_image.mpr ⟨6 * b + 1, (graph w k s).mem_outRun.mpr ⟨t0 hi hb, k0 i b⟩, rfl⟩
  have f2 : (6 * (((b + c) * s + u) * w + b) + 2, ClosedWalker.fin w c) ∈
      (graph w k s).wf2 D (walkerWedge i b) := by
    unfold ChainGraph.wf2
    rw [ChainGraph.mem_fstep]
    exact ⟨_, f1, t1 hb hc hu, k1 hb hu, ClosedWalker.notDone hD (by omega) _ _⟩
  have f3 : (6 * ((b + c) * s + u - 2 * d) + 3, ClosedWalker.fin w d) ∈
      (graph w k s).wf3 D (walkerWedge i b) := by
    unfold ChainGraph.wf3
    rw [ChainGraph.mem_fstep]
    exact ⟨_, f2, t2 hb hc hu hd h2d, k2 hb h2d, ClosedWalker.notDone hD (by omega) _ _⟩
  have hz : (b + c) * s + u - 2 * d < (2 * w - 1) * s := by
    have := time_lt hb hc hu
    omega
  have hj : ((b + c) * s + u - 2 * d) / blk w s < w := by
    rw [Nat.div_lt_iff_lt_mul (blk_pos w s)]
    have := mul_blk_ge w s
    have e : w * blk w s = blk w s * w := Nat.mul_comm _ _
    omega
  have b1 : (6 * (i * r w k s + 0) + 5, ClosedWalker.fin w 0) ∈
      (graph w k s).wb1 (walkerWedge i b) := by
    unfold ChainGraph.wb1
    exact Finset.mem_image.mpr ⟨_, (graph w k s).mem_inRun.mpr
      ⟨t5 hi (by unfold r; omega), k5 _ _⟩, rfl⟩
  have b2 : (6 * (((b + c) * s + u - 2 * d) / blk w s) + 4,
      ClosedWalker.fin w (((b + c) * s + u - 2 * d) / blk w s)) ∈
      (graph w k s).wb2 D (walkerWedge i b) := by
    unfold ChainGraph.wb2
    rw [ChainGraph.mem_bstep]
    exact ⟨_, b1, t4 hj hi, k4 _ _, ClosedWalker.notDone hD (by omega) _ _⟩
  have b3 : (6 * ((b + c) * s + u - 2 * d) + 3, ClosedWalker.fin w 0) ∈
      (graph w k s).wb3 D (walkerWedge i b) := by
    unfold ChainGraph.wb3
    rw [ChainGraph.mem_bstep]
    exact ⟨_, b2, t3 hz, k3 _ _, ClosedWalker.notDone hD (by omega) _ _⟩
  unfold ChainGraph.needF
  exact Finset.mem_filter.mpr ⟨f3, _, b3, rfl, ClosedWalker.notDone hD (by omega) _ _⟩

include hD hi hb in
/-- With `s ≥ 2 w`, each walker wedge needs at least `(w - 1) s w` forward meeting states: every
time of its windows `c ≥ 1` in every chain. -/
theorem needF_walker (hs : 2 * w ≤ s) :
    (w - 1) * s * w ≤ ((graph w k s).needF D (walkerWedge i b)).card := by
  have hsub : ((range (w - 1) ×ˢ range s) ×ˢ range w).image (fun x =>
      ((6 * ((b + (x.1.1 + 1)) * s + x.1.2 - 2 * x.2) + 3 : ℕ), ClosedWalker.fin w x.2)) ⊆
      (graph w k s).needF D (walkerWedge i b) := by
    intro st hst
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hst
    simp only [Finset.mem_product, Finset.mem_range] at hx
    have h2d : 2 * x.2 ≤ (b + (x.1.1 + 1)) * s + x.1.2 := by nlinarith
    exact walk_needF hD hi hb (by omega) hx.1.2 hx.2 h2d
  have hinj : Set.InjOn (fun x : (ℕ × ℕ) × ℕ =>
      ((6 * ((b + (x.1.1 + 1)) * s + x.1.2 - 2 * x.2) + 3 : ℕ), ClosedWalker.fin w x.2))
      ((range (w - 1) ×ˢ range s) ×ˢ range w : Finset ((ℕ × ℕ) × ℕ)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    have h1 := ClosedWalker.fin_inj hx.2 hy.2 hxy.2
    have hx2 : 2 * x.2 ≤ (b + (x.1.1 + 1)) * s + x.1.2 := by nlinarith
    have hy2 : 2 * y.2 ≤ (b + (y.1.1 + 1)) * s + y.1.2 := by nlinarith
    have h2 : (b + (x.1.1 + 1)) * s + x.1.2 = (b + (y.1.1 + 1)) * s + y.1.2 := by omega
    obtain ⟨h3, h4⟩ := radix_inj (a := b + (x.1.1 + 1)) (a' := b + (y.1.1 + 1)) hx.1.2 hy.1.2 h2
    exact Prod.ext (Prod.ext (by omega) h4) h1
  have := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_product,
    Finset.card_range, Finset.card_range, Finset.card_range] at this

include hD hi hb in
lemma walk_products :
    ((graph w k s).products D (walkerWedge i b)).Nonempty := by
  have hw := NeZero.pos w
  have h := walk_needF (k := k) hD hi hb hw (NeZero.pos s) hw (by nlinarith)
  unfold ChainGraph.needF at h
  obtain ⟨hf, x, hx, h1, h2⟩ := Finset.mem_filter.mp h
  exact ⟨_, Finset.mem_image.mpr ⟨(_, x), Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨hf, hx⟩, h1.symm, h2⟩, rfl⟩⟩

end Walks

lemma inRun_walker {i : ℕ} (hi : i < k) :
    (graph w k s).inRun (6 * i) (ClosedWalker.fin w 0) =
      (range (r w k s)).image (fun u => 6 * (i * r w k s + u) + 5) := by
  ext y
  rw [(graph w k s).mem_inRun, Finset.mem_image]
  constructor
  · rintro ⟨hE, -⟩
    have hd := decode (R := rel w k s) hE
    have ha : y % 6 = 5 := by omega
    have h2 : 6 * i / 6 = i := by omega
    rw [ha, h2] at hd
    obtain ⟨x, u, ⟨-, hu⟩, h⟩ := mem_rel5.mp hd.1
    have h3 : x * r w k s + u = y / 6 := congrArg Prod.fst h
    have h4 : x = i := congrArg Prod.snd h
    rw [h4] at h3
    exact ⟨u, Finset.mem_range.mpr hu, by omega⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨t5 hi (Finset.mem_range.mp hu), k5 _ _⟩

lemma outRun_walker {i b : ℕ} (hi : i < k) (hb : b < w) :
    (graph w k s).outRun (6 * i) (ClosedWalker.fin w b) = {6 * b + 1} := by
  ext y
  rw [(graph w k s).mem_outRun, Finset.mem_singleton]
  constructor
  · rintro ⟨hE, hc⟩
    have hd := decode (R := rel w k s) hE
    have h1 : 6 * i % 6 = 0 := by omega
    have h2 : 6 * i / 6 = i := by omega
    rw [h1, h2] at hd
    obtain ⟨-, hy⟩ := mem_rel0.mp hd.1
    have hy2 : y / 6 < w := hy
    have hy' : y = 6 * (y / 6) + 1 := by omega
    rw [hy', k0] at hc
    have h3 : y / 6 = b := ClosedWalker.fin_inj hy2 hb hc
    omega
  · rintro rfl
    exact ⟨t0 hi hb, k0 i b⟩

/-- A walker wedge has local degree `r + 1`. -/
lemma localDeg_walker {i b : ℕ} (hi : i < k) (hb : b < w) :
    (graph w k s).localDeg (6 * i) (ClosedWalker.fin w 0) (ClosedWalker.fin w b) =
      r w k s + 1 := by
  have hinj : Function.Injective (fun u : ℕ => 6 * (i * r w k s + u) + 5) := by
    intro a a' h
    have h' : 6 * (i * r w k s + a) + 5 = 6 * (i * r w k s + a') + 5 := h
    omega
  unfold ChainGraph.localDeg
  rw [inRun_walker hi, outRun_walker hi hb, Finset.card_image_of_injective _ hinj,
    Finset.card_range, Finset.card_singleton]

/-- The walker wedges: `k` walkers, one wedge per out-chain. -/
def walkers (w k s : ℕ) [NeZero w] [NeZero s] : Finset (ℕ × Fin w × Fin w) :=
  (range k ×ˢ range w).image (fun x => walkerWedge x.1 x.2)

end EnteredWalker

end BaseMonoidLattice

namespace BaseMonoidLattice

namespace EnteredWalker

open SixDomains

variable {w s k : ℕ}

lemma in1 (y : ℕ) : ((rel w k s 0).filter (fun t => t.2 = y)).card ≤ k := by
  calc _ ≤ ((range k).image (fun i => (i, y))).card := Finset.card_le_card (by
        intro t ht
        obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
        exact Finset.mem_image.mpr ⟨t.1, Finset.mem_range.mpr (mem_rel0.mp ht1).1,
          Prod.ext rfl ht2.symm⟩)
    _ ≤ (range k).card := Finset.card_image_le
    _ = k := Finset.card_range _

lemma in2 (y : ℕ) : ((rel w k s 1).filter (fun t => t.2 = y)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro t ht t' ht'
  obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht1', ht2'⟩ := Finset.mem_filter.mp ht'
  obtain ⟨b, c, u, ⟨⟨hb, -⟩, hu⟩, rfl⟩ := mem_rel1.mp ht1
  obtain ⟨b', c', u', ⟨⟨hb', -⟩, hu'⟩, rfl⟩ := mem_rel1.mp ht1'
  simp only at ht2 ht2'
  obtain ⟨h1, h2⟩ := radix_inj (a := (b + c) * s + u) (a' := (b' + c') * s + u') hb hb'
    (by omega)
  obtain ⟨h3, h4⟩ := radix_inj (a := b + c) (a' := b' + c') hu hu' h1
  rw [show c = c' by omega, h2, h4]

lemma out2 (y : ℕ) : ((rel w k s 2).filter (fun t => t.1 = y)).card ≤ w := by
  calc _ ≤ ((range w).image (fun d => (y, y / w - 2 * d))).card := Finset.card_le_card (by
        intro t ht
        obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
        obtain ⟨b, c, u, d, ⟨⟨⟨⟨hb, -⟩, -⟩, hd⟩, -⟩, rfl⟩ := mem_rel2.mp ht1
        simp only at ht2
        have h1 : (((b + c) * s + u) * w + b) / w = (b + c) * s + u := radix_div hb
        rw [ht2] at h1
        exact Finset.mem_image.mpr ⟨d, Finset.mem_range.mpr hd, by rw [h1, ht2]⟩)
    _ ≤ (range w).card := Finset.card_image_le
    _ = w := Finset.card_range _

lemma in3 (y : ℕ) : ((rel w k s 2).filter (fun t => t.2 = y)).card ≤ w * w := by
  calc _ ≤ ((range w ×ˢ range w).image (fun x => ((y + 2 * x.2) * w + x.1, y))).card :=
        Finset.card_le_card (by
          intro t ht
          obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
          obtain ⟨b, c, u, d, ⟨⟨⟨⟨hb, -⟩, -⟩, hd⟩, h2d⟩, rfl⟩ := mem_rel2.mp ht1
          simp only at ht2
          refine Finset.mem_image.mpr ⟨(b, d), Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr hb, Finset.mem_range.mpr hd⟩, ?_⟩
          rw [← ht2, show (b + c) * s + u - 2 * d + 2 * d = (b + c) * s + u by omega])
    _ ≤ (range w ×ˢ range w).card := Finset.card_image_le
    _ = w * w := by rw [Finset.card_product, Finset.card_range]

lemma out3 (y : ℕ) : ((rel w k s 3).filter (fun t => t.1 = y)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro t ht t' ht'
  obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht1', ht2'⟩ := Finset.mem_filter.mp ht'
  obtain ⟨z, -, rfl⟩ := mem_rel3.mp ht1
  obtain ⟨z', -, rfl⟩ := mem_rel3.mp ht1'
  simp only at ht2 ht2'
  rw [ht2, ht2']

lemma in4 [NeZero w] [NeZero s] (y : ℕ) :
    ((rel w k s 3).filter (fun t => t.2 = y)).card ≤ blk w s := by
  have hs := blk_pos w s
  calc _ ≤ ((range (blk w s)).image (fun u => (y * blk w s + u, y))).card :=
        Finset.card_le_card (by
          intro t ht
          obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
          obtain ⟨z, -, rfl⟩ := mem_rel3.mp ht1
          simp only at ht2
          refine Finset.mem_image.mpr ⟨z % blk w s, Finset.mem_range.mpr (Nat.mod_lt _ hs), ?_⟩
          rw [← ht2]
          exact Prod.ext (by have := Nat.div_add_mod z (blk w s); nlinarith) rfl)
    _ ≤ (range (blk w s)).card := Finset.card_image_le
    _ = blk w s := Finset.card_range _

lemma out4 (y : ℕ) : ((rel w k s 4).filter (fun t => t.1 = y)).card ≤ k := by
  calc _ ≤ ((range k).image (fun i => (y, i * r w k s))).card := Finset.card_le_card (by
        intro t ht
        obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
        obtain ⟨c, i, ⟨-, hi⟩, rfl⟩ := mem_rel4.mp ht1
        simp only at ht2
        exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, by rw [ht2]⟩)
    _ ≤ (range k).card := Finset.card_image_le
    _ = k := Finset.card_range _

lemma in5 (y : ℕ) : ((rel w k s 4).filter (fun t => t.2 = y)).card ≤ w := by
  calc _ ≤ ((range w).image (fun c => (c, y))).card := Finset.card_le_card (by
        intro t ht
        obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
        obtain ⟨c, i, ⟨hc, -⟩, rfl⟩ := mem_rel4.mp ht1
        simp only at ht2
        exact Finset.mem_image.mpr ⟨c, Finset.mem_range.mpr hc, by rw [ht2]⟩)
    _ ≤ (range w).card := Finset.card_image_le
    _ = w := Finset.card_range _

lemma out5 (y : ℕ) : ((rel w k s 5).filter (fun t => t.1 = y)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro t ht t' ht'
  obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht1', ht2'⟩ := Finset.mem_filter.mp ht'
  obtain ⟨i, u, ⟨-, hu⟩, rfl⟩ := mem_rel5.mp ht1
  obtain ⟨i', u', ⟨-, hu'⟩, rfl⟩ := mem_rel5.mp ht1'
  simp only at ht2 ht2'
  obtain ⟨h1, h2⟩ := radix_inj (a := i) (a' := i') hu hu' (by omega)
  rw [h1, h2]

end EnteredWalker

end BaseMonoidLattice

namespace BaseMonoidLattice

namespace EnteredWalker

open SixDomains

variable {w s k : ℕ} [NeZero w] [NeZero s]

lemma out1 {v : ℕ} (hv : v % 6 = 1) (c : Fin w) : ((graph w k s).outRun v c).card ≤ s := by
  have hsub : (graph w k s).outRun v c ⊆
      (range s).image (fun u => 6 * (((v / 6 + c.val) * s + u) * w + v / 6) + 2) := by
    intro z hz
    obtain ⟨hE, hc⟩ := (graph w k s).mem_outRun.mp hz
    have hd := decode (R := rel w k s) hE
    rw [hv] at hd
    obtain ⟨b, c', u, ⟨⟨hb, hc'⟩, hu⟩, h⟩ := mem_rel1.mp hd.1
    have h1 : b = v / 6 := congrArg Prod.fst h
    have h2 : ((b + c') * s + u) * w + b = z / 6 := congrArg Prod.snd h
    have hv' : v = 6 * b + 1 := by omega
    have hz' : z = 6 * (((b + c') * s + u) * w + b) + 2 := by omega
    rw [hv', hz', k1 hb hu] at hc
    have hcv : c.val = c' := by
      rw [← hc]
      simp only [ClosedWalker.fin]
      exact Nat.mod_eq_of_lt hc'
    refine Finset.mem_image.mpr ⟨u, Finset.mem_range.mpr hu, ?_⟩
    rw [hcv, ← h1, hz']
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range s).card := Finset.card_image_le
    _ = s := Finset.card_range _

/-- With `w^2 ≤ k`, every wedge outside the walkers' domain has local degree at most `r`. -/
theorem localDeg_le (hkw : w * w ≤ k) {v : ℕ} (hv : v % 6 ≠ 0) (a b : Fin w) :
    (graph w k s).localDeg v a b ≤ r w k s := by
  have hin : ((graph w k s).inRun v a).card ≤ (graph w k s).indeg v := by
    rw [← (graph w k s).sum_card_inRun v]
    exact Finset.single_le_sum (f := fun c => ((graph w k s).inRun v c).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  have hout : ((graph w k s).outRun v b).card ≤ (graph w k s).outdeg v := by
    rw [← (graph w k s).sum_card_outRun v]
    exact Finset.single_le_sum (f := fun c => ((graph w k s).outRun v c).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
  rw [indeg_eq] at hin
  rw [outdeg_eq] at hout
  have hr : r w k s = k + blk w s + 1 := rfl
  have hsb := le_blk w s
  have hww : w ≤ w * w := Nat.le_mul_self w
  unfold ChainGraph.localDeg
  have h6 : v % 6 = 1 ∨ v % 6 = 2 ∨ v % 6 = 3 ∨ v % 6 = 4 ∨ v % 6 = 5 := by omega
  rcases h6 with h | h | h | h | h <;> rw [h] at hin hout <;>
    simp only [Nat.reduceAdd, Nat.reduceMod] at hin hout
  · have h1 := in1 (w := w) (k := k) (s := s) (v / 6)
    have h2 := out1 (k := k) (s := s) h b
    omega
  · have h1 := in2 (w := w) (k := k) (s := s) (v / 6)
    have h2 := out2 (w := w) (k := k) (s := s) (v / 6)
    omega
  · have h1 := in3 (w := w) (k := k) (s := s) (v / 6)
    have h2 := out3 (w := w) (k := k) (s := s) (v / 6)
    omega
  · have h1 := in4 (w := w) (k := k) (s := s) (v / 6)
    have h2 := out4 (w := w) (k := k) (s := s) (v / 6)
    omega
  · have h1 := in5 (w := w) (k := k) (s := s) (v / 6)
    have h2 := out5 (w := w) (k := k) (s := s) (v / 6)
    omega

/-- R13: with `w^2 ≤ k` and `2 w ≤ s`, in any order of a set `H` of wedges holding the walker
wedges, non-increasing in local degree, the shared-states storage pays at least
`k w ((w - 1) s w)` for the walker wedges, whatever it has already stored. -/
theorem shared_in_order (hkw : w * w ≤ k) (hs : 2 * w ≤ s) (H : Finset (ℕ × Fin w × Fin w))
    (pos : ℕ × Fin w × Fin w → ℕ) (hH : walkers w k s ⊆ H)
    (hmono : ∀ q ∈ H, ∀ q' ∈ H, pos q < pos q' →
      (graph w k s).localDeg q'.1 q'.2.1 q'.2.2 ≤ (graph w k s).localDeg q.1 q.2.1 q.2.2)
    (hf hb : ℕ × Fin w × Fin w → Bool) (ff fb : ℕ × Fin w × Fin w → ℕ × Fin w → Bool) :
    k * w * ((w - 1) * s * w) ≤ ∑ q ∈ walkers w k s,
      (graph w k s).sharedCost (H.filter (fun p => pos p < pos q)) q (hf q) (hb q) (ff q)
        (fb q) := by
  have hinj : Set.InjOn (fun x : ℕ × ℕ => walkerWedge (w := w) x.1 x.2)
      (range k ×ˢ range w : Finset (ℕ × ℕ)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [walkerWedge, Prod.mk.injEq] at hxy
    obtain ⟨h1, -, h3⟩ := hxy
    exact Prod.ext (by omega) (ClosedWalker.fin_inj hx.2 hy.2 h3)
  have hcard : (range k ×ˢ range w).card = k * w := by
    rw [Finset.card_product, Finset.card_range, Finset.card_range]
  unfold walkers
  rw [Finset.sum_image hinj, ← hcard, ← smul_eq_mul]
  apply Finset.card_nsmul_le_sum
  intro x hx
  have hmem : walkerWedge x.1 x.2 ∈ walkers w k s := Finset.mem_image.mpr ⟨x, hx, rfl⟩
  simp only [Finset.mem_product, Finset.mem_range] at hx
  have hD : ∀ p ∈ H.filter (fun p => pos p < pos (walkerWedge (w := w) x.1 x.2)),
      p.1 % 6 = 0 := by
    intro p hp
    obtain ⟨hpH, hpq⟩ := Finset.mem_filter.mp hp
    have h1 := hmono p hpH _ (hH hmem) hpq
    have h1' : (graph w k s).localDeg (6 * x.1) (ClosedWalker.fin w 0)
        (ClosedWalker.fin w x.2) ≤ (graph w k s).localDeg p.1 p.2.1 p.2.2 := h1
    rw [localDeg_walker hx.1 hx.2] at h1'
    by_contra hne
    have h3 := localDeg_le (s := s) hkw hne p.2.1 p.2.2
    omega
  have h1 := needF_walker hD hx.1 hx.2 hs
  have h2 := (graph w k s).needF_le_sharedCost (walk_products hD hx.1 hx.2)
    (hf (walkerWedge x.1 x.2)) (hb (walkerWedge x.1 x.2)) (ff (walkerWedge x.1 x.2))
    (fb (walkerWedge x.1 x.2))
  exact le_trans h1 h2

/-- `N ≤ k w + w^2 s + w^3 s + 2 w s + w k + k r`. -/
theorem card_N_le : (graph w k s).E.card ≤
    k * w + w * w * s + w * w * s * w + 2 * w * s + w * k + k * r w k s := by
  change (E (rel w k s)).card ≤ _
  rw [card_E]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  have c0 : (rel w k s 0).card = k * w := by
    simp only [rel]
    rw [Finset.card_product, Finset.card_range, Finset.card_range]
  have c1 : (rel w k s 1).card ≤ w * w * s := by
    simp only [rel]
    calc _ ≤ ((range w ×ˢ range w) ×ˢ range s).card := Finset.card_image_le
      _ = w * w * s := by
        rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range]
  have c2 : (rel w k s 2).card ≤ w * w * s * w := by
    simp only [rel]
    calc _ ≤ _ := Finset.card_image_le
      _ ≤ (((range w ×ˢ range w) ×ˢ range s) ×ˢ range w).card := Finset.card_filter_le _ _
      _ = w * w * s * w := by
        rw [Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_range,
          Finset.card_range]
  have c3 : (rel w k s 3).card ≤ 2 * w * s := by
    simp only [rel]
    calc _ ≤ (range ((2 * w - 1) * s)).card := Finset.card_image_le
      _ = (2 * w - 1) * s := Finset.card_range _
      _ ≤ 2 * w * s := Nat.mul_le_mul_right s (by omega)
  have c4 : (rel w k s 4).card ≤ w * k := by
    simp only [rel]
    calc _ ≤ (range w ×ˢ range k).card := Finset.card_image_le
      _ = w * k := by rw [Finset.card_product, Finset.card_range, Finset.card_range]
  have c5 : (rel w k s 5).card ≤ k * r w k s := by
    simp only [rel]
    calc _ ≤ (range k ×ˢ range (r w k s)).card := Finset.card_image_le
      _ = k * r w k s := by rw [Finset.card_product, Finset.card_range, Finset.card_range]
  omega

/-- The shared-states references are not `O(w^2 N)`: with `s = k`,
`k ≥ w^3 + w^2 + 4 w + 1` and `w ≥ 4 C + 2`, the walker wedges alone pay more than
`C w^2 N`. -/
theorem shared_not_quadratic (C : ℕ) (hw : 4 * C + 2 ≤ w)
    (hk : w ^ 3 + w ^ 2 + 4 * w + 1 ≤ k) (hsk : s = k) (H : Finset (ℕ × Fin w × Fin w))
    (pos : ℕ × Fin w × Fin w → ℕ) (hH : walkers w k s ⊆ H)
    (hmono : ∀ q ∈ H, ∀ q' ∈ H, pos q < pos q' →
      (graph w k s).localDeg q'.1 q'.2.1 q'.2.2 ≤ (graph w k s).localDeg q.1 q.2.1 q.2.2)
    (hf hb : ℕ × Fin w × Fin w → Bool) (ff fb : ℕ × Fin w × Fin w → ℕ × Fin w → Bool) :
    C * w ^ 2 * (graph w k s).E.card < ∑ q ∈ walkers w k s,
      (graph w k s).sharedCost (H.filter (fun p => pos p < pos q)) q (hf q) (hb q) (ff q)
        (fb q) := by
  have hkw : w * w ≤ k := by nlinarith
  have hs : 2 * w ≤ s := by rw [hsk]; nlinarith
  have h1 := shared_in_order hkw hs H pos hH hmono hf hb ff fb
  have hN := card_N_le (w := w) (k := k) (s := s)
  have e1 : k * w + w * w * s + w * w * s * w + 2 * w * s + w * k + k * r w k s ≤
      3 * k ^ 2 + k * (w ^ 3 + w ^ 2 + 4 * w + 1) := by
    have hb := blk_le w s
    have e : k * w + w * w * s + w * w * s * w + 2 * w * s + w * k + k * (k + 2 * s + 1) =
        3 * k ^ 2 + k * (w ^ 3 + w ^ 2 + 4 * w + 1) := by
      rw [hsk]
      ring
    have h : k * r w k s ≤ k * (k + 2 * s + 1) := Nat.mul_le_mul_left k (by unfold r; omega)
    omega
  have e2 : k * (w ^ 3 + w ^ 2 + 4 * w + 1) ≤ k * k := Nat.mul_le_mul_left k hk
  have hN4 : (graph w k s).E.card ≤ 4 * k ^ 2 := by
    have := le_trans hN e1
    nlinarith
  have e3 : k * w * ((w - 1) * s * w) = (w - 1) * (k ^ 2 * w ^ 2) := by
    rw [hsk]
    ring
  have hk0 : 0 < k := by omega
  have hw0 : 0 < w := by omega
  have hpos : 0 < k ^ 2 * w ^ 2 := Nat.mul_pos (pow_pos hk0 2) (pow_pos hw0 2)
  calc C * w ^ 2 * (graph w k s).E.card ≤ C * w ^ 2 * (4 * k ^ 2) := Nat.mul_le_mul_left _ hN4
    _ = 4 * C * (k ^ 2 * w ^ 2) := by ring
    _ < (w - 1) * (k ^ 2 * w ^ 2) := (Nat.mul_lt_mul_right hpos).mpr (by omega)
    _ = k * w * ((w - 1) * s * w) := e3.symm
    _ ≤ _ := h1

end EnteredWalker

end BaseMonoidLattice
