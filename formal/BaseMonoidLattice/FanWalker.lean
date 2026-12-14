/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.ClosedWalker

/-!
# R11: the wedge phase's third steps are not `O(w^2 N)`

`docs/MULTI_BASE_LATTICE.md`, refutation R11, on `fan_walker_instance(w, k, r_u, r_z)` of
`tools/multi_base/multi_base_hexagon_probe.py` with `r_z = w^2` and `k = r_u = n = m w^2`, its chain
cover stated directly in place of the sentinels that steer the checker's greedy cover. Walker
`i < n` has an in-run of `r = 2 n + 1` and steps to each `y1 = b < w`; `b` runs in chain `c` over
the `n` values `y2 = ((c w + b) m + p) w^2 + q`; each `y2` takes, in each chain `cc`, the meeting
value `cc n + ((c w + b) m + p)`, shared by `w^2` consecutive `y2`; meeting value `cc n + z` goes
to `x4 = cc`, which reaches the first value of every walker's in-run. Every walker wedge has local
degree `r + 1` and every other wedge at most `r`, so the walker wedges come first in any order
non-increasing in local degree and none is on another's walks. Each walker wedge then pays `w^2`
third steps into each of `w^2 m` meeting states: at least `w^3 n^2` third steps over all, against
`N = 2 n^2 + n (w^3 + w^2 + 3 w + 1)`, more than `C w^2 N` once `w ≥ 3 C + 4` and `m ≥ w + 2`.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace FanWalker

open SixDomains

/-- The walkers, `k = r_u = m w^2`. -/
def n (w m : ℕ) : ℕ := m * (w * w)

/-- A walker's in-run, `k + r_u + 1`. -/
def r (w m : ℕ) : ℕ := 2 * n w m + 1

/-- Relation `i` of the fanned walker family. -/
def rel (w m : ℕ) : ℕ → Finset (ℕ × ℕ)
  | 0 => range (n w m) ×ˢ range w
  | 1 => (((range w ×ˢ range w) ×ˢ range m) ×ˢ range (w * w)).image
      (fun x => (x.1.1.1, ((x.1.1.2 * w + x.1.1.1) * m + x.1.2) * (w * w) + x.2))
  | 2 => (((range (w * w) ×ˢ range m) ×ˢ range (w * w)) ×ˢ range w).image
      (fun x => ((x.1.1.1 * m + x.1.1.2) * (w * w) + x.1.2,
        x.2 * n w m + (x.1.1.1 * m + x.1.1.2)))
  | 3 => (range w ×ˢ range (n w m)).image (fun x => (x.1 * n w m + x.2, x.1))
  | 4 => (range w ×ˢ range (n w m)).image (fun x => (x.1, x.2 * r w m))
  | 5 => (range (n w m) ×ˢ range (r w m)).image (fun x => (x.1 * r w m + x.2, x.1))
  | _ => ∅

lemma mem_rel0 {w m : ℕ} {t : ℕ × ℕ} : t ∈ rel w m 0 ↔ t.1 < n w m ∧ t.2 < w := by
  simp only [rel, Finset.mem_product, Finset.mem_range]

lemma mem_rel1 {w m : ℕ} {t : ℕ × ℕ} : t ∈ rel w m 1 ↔
    ∃ a b c d, (((a < w ∧ b < w) ∧ c < m) ∧ d < w * w) ∧
      (a, ((b * w + a) * m + c) * (w * w) + d) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel2 {w m : ℕ} {t : ℕ × ℕ} : t ∈ rel w m 2 ↔
    ∃ a b c d, (((a < w * w ∧ b < m) ∧ c < w * w) ∧ d < w) ∧
      ((a * m + b) * (w * w) + c, d * n w m + (a * m + b)) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel3 {w m : ℕ} {t : ℕ × ℕ} : t ∈ rel w m 3 ↔
    ∃ a b, (a < w ∧ b < n w m) ∧ (a * n w m + b, a) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel4 {w m : ℕ} {t : ℕ × ℕ} : t ∈ rel w m 4 ↔
    ∃ a b, (a < w ∧ b < n w m) ∧ (a, b * r w m) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel5 {w m : ℕ} {t : ℕ × ℕ} : t ∈ rel w m 5 ↔
    ∃ a b, (a < n w m ∧ b < r w m) ∧ (a * r w m + b, a) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma idx_lt {w m g p : ℕ} (hg : g < w * w) (hp : p < m) : g * m + p < n w m := by
  unfold n
  calc g * m + p < g * m + m := by omega
    _ = (g + 1) * m := by ring
    _ ≤ (w * w) * m := Nat.mul_le_mul_right m hg
    _ = m * (w * w) := by ring

lemma sq_lt {w c b : ℕ} (hc : c < w) (hb : b < w) : c * w + b < w * w := by
  calc c * w + b < c * w + w := by omega
    _ = (c + 1) * w := by ring
    _ ≤ w * w := Nat.mul_le_mul_right w hc

variable (w m : ℕ) [NeZero w] [NeZero m]

/-- The chains: relation 0 by the column `b`, relation 1 by `c`, relations 2 and 4 by `cc`, the
others one chain. -/
def ch : ℕ → ℕ × ℕ → Fin w
  | 0, t => ClosedWalker.fin w t.2
  | 1, t => ClosedWalker.fin w (t.2 / (w * w) / m / w)
  | 2, t => ClosedWalker.fin w (t.2 / n w m)
  | 4, t => ClosedWalker.fin w t.1
  | _, _ => ClosedWalker.fin w 0

variable {w m}

lemma n_pos : 0 < n w m := by
  have := NeZero.pos w
  have := NeZero.pos m
  unfold n
  positivity

omit [NeZero w] [NeZero m] in
lemma r_pos : 0 < r w m := by
  unfold r
  omega

omit [NeZero m] in
lemma ch_rel1 {a b c d : ℕ} (ha : a < w) (hc : c < m) (hd : d < w * w) :
    ch w m 1 (a, ((b * w + a) * m + c) * (w * w) + d) = ClosedWalker.fin w b := by
  simp only [ch]
  rw [radix_div hd, radix_div hc, radix_div ha]

omit [NeZero m] in
lemma ch_rel2 {x s d : ℕ} (hs : s < n w m) :
    ch w m 2 (x, d * n w m + s) = ClosedWalker.fin w d := by
  simp only [ch]
  rw [radix_div hs]

lemma ch_chain (w m : ℕ) [NeZero w] [NeZero m] :
    ∀ i < 6, ∀ t ∈ rel w m i, ∀ t' ∈ rel w m i, ch w m i t = ch w m i t' → Comparable t t' := by
  intro i hi t ht t' ht' h
  unfold Comparable
  interval_cases i
  · obtain ⟨-, hb⟩ := mem_rel0.mp ht
    obtain ⟨-, hb'⟩ := mem_rel0.mp ht'
    have hbb := ClosedWalker.fin_inj hb hb' h
    rcases le_total t.1 t'.1 with h1 | h1
    · exact Or.inl ⟨h1, hbb.le⟩
    · exact Or.inr ⟨h1, hbb.ge⟩
  · obtain ⟨a, c, p, q, ⟨⟨⟨ha, hc⟩, hp⟩, hq⟩, rfl⟩ := mem_rel1.mp ht
    obtain ⟨a', c', p', q', ⟨⟨⟨ha', hc'⟩, hp'⟩, hq'⟩, rfl⟩ := mem_rel1.mp ht'
    rw [ch_rel1 ha hp hq, ch_rel1 ha' hp' hq'] at h
    have hcc := ClosedWalker.fin_inj hc hc' h
    subst hcc
    dsimp only
    rcases lt_trichotomy a a' with h1 | rfl | h1
    · have e1 : c * w + a < c * w + a' := by omega
      have e2 := radix_lt (b' := p') hp e1
      have e3 := radix_lt (b' := q') hq e2
      exact Or.inl ⟨h1.le, e3.le⟩
    · rcases le_total (((c * w + a) * m + p) * (w * w) + q)
        (((c * w + a) * m + p') * (w * w) + q') with h2 | h2
      · exact Or.inl ⟨le_refl _, h2⟩
      · exact Or.inr ⟨le_refl _, h2⟩
    · have e1 : c * w + a' < c * w + a := by omega
      have e2 := radix_lt (b' := p) hp' e1
      have e3 := radix_lt (b' := q) hq' e2
      exact Or.inr ⟨h1.le, e3.le⟩
  · obtain ⟨g, p, q, c, ⟨⟨⟨hg, hp⟩, hq⟩, hc⟩, rfl⟩ := mem_rel2.mp ht
    obtain ⟨g', p', q', c', ⟨⟨⟨hg', hp'⟩, hq'⟩, hc'⟩, rfl⟩ := mem_rel2.mp ht'
    rw [ch_rel2 (idx_lt hg hp), ch_rel2 (idx_lt hg' hp')] at h
    have hcc := ClosedWalker.fin_inj hc hc' h
    subst hcc
    dsimp only
    rcases lt_trichotomy (g * m + p) (g' * m + p') with h1 | h1 | h1
    · exact Or.inl ⟨(radix_lt (b' := q') hq h1).le, by omega⟩
    · rw [h1]
      rcases le_total q q' with h2 | h2
      · exact Or.inl ⟨by omega, le_refl _⟩
      · exact Or.inr ⟨by omega, le_refl _⟩
    · exact Or.inr ⟨(radix_lt (b' := q) hq' h1).le, by omega⟩
  · obtain ⟨c, z, ⟨-, hz⟩, rfl⟩ := mem_rel3.mp ht
    obtain ⟨c', z', ⟨-, hz'⟩, rfl⟩ := mem_rel3.mp ht'
    dsimp only
    rcases lt_trichotomy c c' with h1 | rfl | h1
    · exact Or.inl ⟨(radix_lt (b' := z') hz h1).le, h1.le⟩
    · omega
    · exact Or.inr ⟨(radix_lt (b' := z) hz' h1).le, h1.le⟩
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

/-- The fanned walker family as a chain graph with `w` chains. -/
abbrev graph (w m : ℕ) [NeZero w] [NeZero m] : ChainGraph ℕ ℕ w :=
  SixDomains.graph (ch w m) (ch_chain w m)

/-- `N = 2 n^2 + n (w^3 + w^2 + 3 w + 1)`. -/
theorem card_N : (graph w m).E.card = 2 * n w m ^ 2 + n w m * (w ^ 3 + w ^ 2 + 3 * w + 1) := by
  change (E (rel w m)).card = _
  rw [card_E]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  have hw := NeZero.pos w
  have hn := n_pos (w := w) (m := m)
  have hr := r_pos (w := w) (m := m)
  have c0 : (rel w m 0).card = n w m * w := by
    simp only [rel]
    rw [Finset.card_product, Finset.card_range, Finset.card_range]
  have c1 : (rel w m 1).card = w * w * m * (w * w) := by
    simp only [rel]
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_product,
      Finset.card_product, Finset.card_range, Finset.card_range, Finset.card_range]
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := radix_inj (a := (x.1.1.2 * w + x.1.1.1) * m + x.1.2)
      (a' := (y.1.1.2 * w + y.1.1.1) * m + y.1.2) hx.2 hy.2 hxy.2
    obtain ⟨h3, h4⟩ := radix_inj (a := x.1.1.2 * w + x.1.1.1) (a' := y.1.1.2 * w + y.1.1.1)
      hx.1.2 hy.1.2 h1
    have h5 := hxy.1
    have h6 : x.1.1.2 = y.1.1.2 :=
      Nat.eq_of_mul_eq_mul_right hw (by omega)
    exact Prod.ext (Prod.ext (Prod.ext h5 h6) h4) h2
  have c2 : (rel w m 2).card = w * w * m * (w * w) * w := by
    simp only [rel]
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_product,
      Finset.card_product, Finset.card_range, Finset.card_range, Finset.card_range]
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := radix_inj (a := x.1.1.1 * m + x.1.1.2) (a' := y.1.1.1 * m + y.1.1.2)
      hx.1.2 hy.1.2 hxy.1
    obtain ⟨h3, h4⟩ := radix_inj (a := x.1.1.1) (a' := y.1.1.1) hx.1.1.2 hy.1.1.2 h1
    have h5 : x.2 = y.2 := Nat.eq_of_mul_eq_mul_right hn (by omega)
    exact Prod.ext (Prod.ext (Prod.ext h3 h4) h2) h5
  have c3 : (rel w m 3).card = w * n w m := by
    simp only [rel]
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    have h1 := hxy.2
    rw [h1] at hxy
    exact Prod.ext h1 (by omega)
  have c4 : (rel w m 4).card = w * n w m := by
    simp only [rel]
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    exact Prod.ext hxy.1 (Nat.eq_of_mul_eq_mul_right hr hxy.2)
  have c5 : (rel w m 5).card = n w m * r w m := by
    simp only [rel]
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    have h1 := hxy.2
    rw [h1] at hxy
    exact Prod.ext h1 (by omega)
  rw [c0, c1, c2, c3, c4, c5]
  unfold r n
  ring

lemma t0 {i b : ℕ} (hi : i < n w m) (hb : b < w) : (6 * i, 6 * b + 1) ∈ (graph w m).E := by
  change _ ∈ E (rel w m)
  simpa using mem_E_of (R := rel w m) (i := 0) (a := i) (b := b) (by norm_num)
    (mem_rel0.mpr ⟨hi, hb⟩)

lemma t1 {b c p q : ℕ} (hb : b < w) (hc : c < w) (hp : p < m) (hq : q < w * w) :
    (6 * b + 1, 6 * (((c * w + b) * m + p) * (w * w) + q) + 2) ∈ (graph w m).E := by
  change _ ∈ E (rel w m)
  simpa using mem_E_of (R := rel w m) (i := 1) (a := b)
    (b := ((c * w + b) * m + p) * (w * w) + q) (by norm_num)
    (mem_rel1.mpr ⟨b, c, p, q, ⟨⟨⟨hb, hc⟩, hp⟩, hq⟩, rfl⟩)

lemma t2 {g p q cc : ℕ} (hg : g < w * w) (hp : p < m) (hq : q < w * w) (hcc : cc < w) :
    (6 * ((g * m + p) * (w * w) + q) + 2, 6 * (cc * n w m + (g * m + p)) + 3) ∈
      (graph w m).E := by
  change _ ∈ E (rel w m)
  simpa using mem_E_of (R := rel w m) (i := 2) (a := (g * m + p) * (w * w) + q)
    (b := cc * n w m + (g * m + p)) (by norm_num)
    (mem_rel2.mpr ⟨g, p, q, cc, ⟨⟨⟨hg, hp⟩, hq⟩, hcc⟩, rfl⟩)

lemma t3 {cc z : ℕ} (hcc : cc < w) (hz : z < n w m) :
    (6 * (cc * n w m + z) + 3, 6 * cc + 4) ∈ (graph w m).E := by
  change _ ∈ E (rel w m)
  simpa using mem_E_of (R := rel w m) (i := 3) (a := cc * n w m + z) (b := cc) (by norm_num)
    (mem_rel3.mpr ⟨cc, z, ⟨hcc, hz⟩, rfl⟩)

lemma t4 {cc i : ℕ} (hcc : cc < w) (hi : i < n w m) :
    (6 * cc + 4, 6 * (i * r w m) + 5) ∈ (graph w m).E := by
  change _ ∈ E (rel w m)
  simpa using mem_E_of (R := rel w m) (i := 4) (a := cc) (b := i * r w m) (by norm_num)
    (mem_rel4.mpr ⟨cc, i, ⟨hcc, hi⟩, rfl⟩)

lemma t5 {i u : ℕ} (hi : i < n w m) (hu : u < r w m) :
    (6 * (i * r w m + u) + 5, 6 * i) ∈ (graph w m).E := by
  change _ ∈ E (rel w m)
  simpa using mem_E_of (R := rel w m) (i := 5) (a := i * r w m + u) (b := i) (by norm_num)
    (mem_rel5.mpr ⟨i, u, ⟨hi, hu⟩, rfl⟩)

lemma k0 (i b : ℕ) : (graph w m).chainOf (6 * i, 6 * b + 1) = ClosedWalker.fin w b := by
  rw [chainOf_eq]
  have h1 : 6 * i % 6 = 0 := by omega
  have h3 : (6 * b + 1) / 6 = b := by omega
  simp only [h1, h3]
  rfl

lemma k1 {b c p q : ℕ} (hb : b < w) (hp : p < m) (hq : q < w * w) :
    (graph w m).chainOf (6 * b + 1, 6 * (((c * w + b) * m + p) * (w * w) + q) + 2) =
      ClosedWalker.fin w c := by
  rw [chainOf_eq]
  have h1 : (6 * b + 1) % 6 = 1 := by omega
  have h2 : (6 * b + 1) / 6 = b := by omega
  have h3 : (6 * (((c * w + b) * m + p) * (w * w) + q) + 2) / 6 =
      ((c * w + b) * m + p) * (w * w) + q := by omega
  simp only [h1, h2, h3]
  exact ch_rel1 hb hp hq

lemma k2 {s q cc : ℕ} (hs : s < n w m) :
    (graph w m).chainOf (6 * (s * (w * w) + q) + 2, 6 * (cc * n w m + s) + 3) =
      ClosedWalker.fin w cc := by
  rw [chainOf_eq]
  have h1 : (6 * (s * (w * w) + q) + 2) % 6 = 2 := by omega
  have h3 : (6 * (cc * n w m + s) + 3) / 6 = cc * n w m + s := by omega
  simp only [h1, h3]
  exact ch_rel2 hs

lemma k3 (z cc : ℕ) : (graph w m).chainOf (6 * z + 3, 6 * cc + 4) = ClosedWalker.fin w 0 := by
  rw [chainOf_eq]
  have h1 : (6 * z + 3) % 6 = 3 := by omega
  simp only [h1]
  rfl

lemma k4 (cc y : ℕ) : (graph w m).chainOf (6 * cc + 4, 6 * y + 5) = ClosedWalker.fin w cc := by
  rw [chainOf_eq]
  have h1 : (6 * cc + 4) % 6 = 4 := by omega
  have h2 : (6 * cc + 4) / 6 = cc := by omega
  simp only [h1, h2]
  rfl

lemma k5 (y i : ℕ) : (graph w m).chainOf (6 * y + 5, 6 * i) = ClosedWalker.fin w 0 := by
  rw [chainOf_eq]
  have h1 : (6 * y + 5) % 6 = 5 := by omega
  simp only [h1]
  rfl

/-- The walker wedge of walker `i` and out-chain `b`. -/
abbrev walkerWedge (i b : ℕ) : ℕ × Fin w × Fin w :=
  (6 * i, ClosedWalker.fin w 0, ClosedWalker.fin w b)

section Walks

variable {D : Finset (ℕ × Fin w × Fin w)} (hD : ∀ p ∈ D, p.1 % 6 = 0) {i b : ℕ}
  (hi : i < n w m) (hb : b < w)

include hi hb in
lemma walk_f1 : (6 * b + 1, ClosedWalker.fin w b) ∈ (graph w m).wf1 (walkerWedge i b) := by
  unfold ChainGraph.wf1
  exact Finset.mem_image.mpr ⟨6 * b + 1, (graph w m).mem_outRun.mpr ⟨t0 hi hb, k0 i b⟩, rfl⟩

include hD hi hb in
lemma walk_f2 {c p q : ℕ} (hc : c < w) (hp : p < m) (hq : q < w * w) :
    (6 * (((c * w + b) * m + p) * (w * w) + q) + 2, ClosedWalker.fin w c) ∈
      (graph w m).wf2 D (walkerWedge i b) := by
  unfold ChainGraph.wf2
  rw [ChainGraph.mem_fstep]
  exact ⟨(6 * b + 1, ClosedWalker.fin w b), walk_f1 hi hb, t1 hb hc hp hq, k1 hb hp hq,
    ClosedWalker.notDone hD (by omega) _ _⟩

include hD hi hb in
/-- The predecessors of a forward meeting state: `w^2` second-level states each. -/
lemma preds_ge {c p cc : ℕ} (hc : c < w) (hp : p < m) (hcc : cc < w) :
    w * w ≤ (graph w m).fpreds D ((graph w m).wf2 D (walkerWedge i b))
      (6 * (cc * n w m + ((c * w + b) * m + p)) + 3, ClosedWalker.fin w cc) := by
  have hsub : (range (w * w)).image (fun q =>
      ((6 * (((c * w + b) * m + p) * (w * w) + q) + 2 : ℕ), ClosedWalker.fin w c)) ⊆
      ((graph w m).wf2 D (walkerWedge i b)).filter (fun s =>
        (s.1, 6 * (cc * n w m + ((c * w + b) * m + p)) + 3) ∈ (graph w m).E ∧
        (graph w m).chainOf (s.1, 6 * (cc * n w m + ((c * w + b) * m + p)) + 3) =
          ClosedWalker.fin w cc ∧
        (s.1, s.2, ClosedWalker.fin w cc) ∉ D) := by
    intro s hs
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hs
    rw [Finset.mem_range] at hq
    refine Finset.mem_filter.mpr ⟨walk_f2 hD hi hb hc hp hq,
      t2 (sq_lt hc hb) hp hq hcc, k2 (idx_lt (sq_lt hc hb) hp), ?_⟩
    exact ClosedWalker.notDone hD (by omega) _ _
  have hinj : Function.Injective (fun q : ℕ =>
      ((6 * (((c * w + b) * m + p) * (w * w) + q) + 2 : ℕ), ClosedWalker.fin w c)) := by
    intro x y h
    simp only [Prod.mk.injEq] at h
    omega
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at this
  exact this

include hi in
lemma walk_b1 :
    (6 * (i * r w m + 0) + 5, ClosedWalker.fin w 0) ∈ (graph w m).wb1 (walkerWedge i b) := by
  unfold ChainGraph.wb1
  exact Finset.mem_image.mpr ⟨_, (graph w m).mem_inRun.mpr ⟨t5 hi r_pos, k5 _ _⟩, rfl⟩

include hD hi in
lemma walk_b2 {cc : ℕ} (hcc : cc < w) :
    (6 * cc + 4, ClosedWalker.fin w cc) ∈ (graph w m).wb2 D (walkerWedge i b) := by
  unfold ChainGraph.wb2
  rw [ChainGraph.mem_bstep]
  exact ⟨_, walk_b1 hi, t4 hcc hi, k4 _ _, ClosedWalker.notDone hD (by omega) _ _⟩

include hD hi in
lemma walk_b3 {cc z : ℕ} (hcc : cc < w) (hz : z < n w m) :
    (6 * (cc * n w m + z) + 3, ClosedWalker.fin w 0) ∈ (graph w m).wb3 D (walkerWedge i b) := by
  unfold ChainGraph.wb3
  rw [ChainGraph.mem_bstep]
  exact ⟨_, walk_b2 hD hi hcc, t3 hcc hz, k3 _ _, ClosedWalker.notDone hD (by omega) _ _⟩

include hD hi hb in
lemma walk_f3 {c p cc : ℕ} (hc : c < w) (hp : p < m) (hcc : cc < w) :
    (6 * (cc * n w m + ((c * w + b) * m + p)) + 3, ClosedWalker.fin w cc) ∈
      (graph w m).wf3 D (walkerWedge i b) := by
  have hww : 0 < w * w := Nat.mul_pos (NeZero.pos w) (NeZero.pos w)
  unfold ChainGraph.wf3
  rw [ChainGraph.mem_fstep]
  exact ⟨_, walk_f2 hD hi hb hc hp hww, t2 (sq_lt hc hb) hp hww hcc,
    k2 (idx_lt (sq_lt hc hb) hp), ClosedWalker.notDone hD (by omega) _ _⟩

include hD hi hb in
/-- Each walker wedge pays at least `w^2` third steps into each of `w^2 m` meeting states. -/
theorem third_walker : w * w * m * (w * w) ≤ (graph w m).thirdSteps D (walkerWedge i b) := by
  set S := ((range w ×ˢ range w) ×ˢ range m).image (fun x =>
    ((6 * (x.1.2 * n w m + ((x.1.1 * w + b) * m + x.2)) + 3 : ℕ), ClosedWalker.fin w x.1.2))
    with hS
  have hsub : S ⊆ (graph w m).needF D (walkerWedge i b) := by
    intro s hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
    simp only [Finset.mem_product, Finset.mem_range] at hx
    obtain ⟨⟨hc, hcc⟩, hp⟩ := hx
    unfold ChainGraph.needF
    refine Finset.mem_filter.mpr ⟨walk_f3 hD hi hb hc hp hcc, _,
      walk_b3 hD hi hcc (idx_lt (sq_lt hc hb) hp), rfl, ?_⟩
    exact ClosedWalker.notDone hD (by omega) _ _
  have hcard : S.card = w * w * m := by
    rw [hS, Finset.card_image_of_injOn, Finset.card_product, Finset.card_product,
      Finset.card_range, Finset.card_range]
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    have h1 := ClosedWalker.fin_inj hx.1.2 hy.1.2 hxy.2
    rw [h1] at hxy
    have h2 : (x.1.1 * w + b) * m + x.2 = (y.1.1 * w + b) * m + y.2 := by omega
    obtain ⟨h3, h4⟩ := radix_inj (a := x.1.1 * w + b) (a' := y.1.1 * w + b) hx.2 hy.2 h2
    have h5 : x.1.1 = y.1.1 := Nat.eq_of_mul_eq_mul_right (NeZero.pos w) (by omega)
    exact Prod.ext (Prod.ext h5 h1) h4
  have hsum : w * w * m * (w * w) ≤
      ∑ s ∈ S, (graph w m).fpreds D ((graph w m).wf2 D (walkerWedge i b)) s := by
    rw [← hcard, ← smul_eq_mul]
    apply Finset.card_nsmul_le_sum
    intro s hs
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
    simp only [Finset.mem_product, Finset.mem_range] at hx
    exact preds_ge hD hi hb hx.1.1 hx.2 hx.1.2
  have hle := Finset.sum_le_sum_of_subset (f := fun s =>
    (graph w m).fpreds D ((graph w m).wf2 D (walkerWedge i b)) s) hsub
  unfold ChainGraph.thirdSteps
  omega

end Walks

/-- The walker wedges: `n` walkers, one wedge per out-chain. -/
def walkers (w m : ℕ) [NeZero w] [NeZero m] : Finset (ℕ × Fin w × Fin w) :=
  (range (n w m) ×ˢ range w).image (fun x => walkerWedge x.1 x.2)

/-- When every wedge done before each walker wedge is at a walker, the walker wedges pay at least
`w^3 n^2` third steps. -/
theorem third_sum (D : ℕ × Fin w × Fin w → Finset (ℕ × Fin w × Fin w))
    (hD : ∀ q ∈ walkers w m, ∀ p ∈ D q, p.1 % 6 = 0) :
    w ^ 3 * n w m ^ 2 ≤ ∑ q ∈ walkers w m, (graph w m).thirdSteps (D q) q := by
  have hinj : Set.InjOn (fun x : ℕ × ℕ => walkerWedge (w := w) x.1 x.2)
      (range (n w m) ×ˢ range w : Finset (ℕ × ℕ)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [walkerWedge, Prod.mk.injEq] at hxy
    obtain ⟨h1, -, h3⟩ := hxy
    exact Prod.ext (by omega) (ClosedWalker.fin_inj hx.2 hy.2 h3)
  have hcard : (range (n w m) ×ˢ range w).card = n w m * w := by
    rw [Finset.card_product, Finset.card_range, Finset.card_range]
  have key : n w m * w * (w * w * m * (w * w)) ≤
      ∑ q ∈ walkers w m, (graph w m).thirdSteps (D q) q := by
    unfold walkers
    rw [Finset.sum_image hinj, ← hcard, ← smul_eq_mul]
    apply Finset.card_nsmul_le_sum
    intro x hx
    have hmem : walkerWedge x.1 x.2 ∈ walkers w m := Finset.mem_image.mpr ⟨x, hx, rfl⟩
    simp only [Finset.mem_product, Finset.mem_range] at hx
    exact third_walker (hD _ hmem) hx.1 hx.2
  have e : n w m * w * (w * w * m * (w * w)) = w ^ 3 * n w m ^ 2 := by
    unfold n
    ring
  rw [← e]
  exact key

lemma inRun_walker {i : ℕ} (hi : i < n w m) :
    (graph w m).inRun (6 * i) (ClosedWalker.fin w 0) =
      (range (r w m)).image (fun u => 6 * (i * r w m + u) + 5) := by
  ext y
  rw [(graph w m).mem_inRun, Finset.mem_image]
  constructor
  · rintro ⟨hE, -⟩
    have hd := decode (R := rel w m) hE
    have ha : y % 6 = 5 := by omega
    have h2 : 6 * i / 6 = i := by omega
    rw [ha, h2] at hd
    obtain ⟨x, u, ⟨-, hu⟩, h⟩ := mem_rel5.mp hd.1
    have h3 : x * r w m + u = y / 6 := congrArg Prod.fst h
    have h4 : x = i := congrArg Prod.snd h
    rw [h4] at h3
    refine ⟨u, Finset.mem_range.mpr hu, ?_⟩
    omega
  · rintro ⟨u, hu, rfl⟩
    exact ⟨t5 hi (Finset.mem_range.mp hu), k5 _ _⟩

lemma outRun_walker {i b : ℕ} (hi : i < n w m) (hb : b < w) :
    (graph w m).outRun (6 * i) (ClosedWalker.fin w b) = {6 * b + 1} := by
  ext y
  rw [(graph w m).mem_outRun, Finset.mem_singleton]
  constructor
  · rintro ⟨hE, hc⟩
    have hd := decode (R := rel w m) hE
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
lemma localDeg_walker {i b : ℕ} (hi : i < n w m) (hb : b < w) :
    (graph w m).localDeg (6 * i) (ClosedWalker.fin w 0) (ClosedWalker.fin w b) = r w m + 1 := by
  have hinj : Function.Injective (fun u : ℕ => 6 * (i * r w m + u) + 5) := by
    intro a a' h
    have h' : 6 * (i * r w m + a) + 5 = 6 * (i * r w m + a') + 5 := h
    omega
  unfold ChainGraph.localDeg
  rw [inRun_walker hi, outRun_walker hi hb, Finset.card_image_of_injective _ hinj,
    Finset.card_range, Finset.card_singleton]

omit [NeZero w] [NeZero m] in
lemma in1 (y : ℕ) : ((rel w m 0).filter (fun t => t.2 = y)).card ≤ n w m := by
  have hsub : (rel w m 0).filter (fun t => t.2 = y) ⊆ (range (n w m)).image (fun i => (i, y)) := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
    obtain ⟨hi, -⟩ := mem_rel0.mp ht1
    exact Finset.mem_image.mpr ⟨t.1, Finset.mem_range.mpr hi, Prod.ext rfl ht2.symm⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range (n w m)).card := Finset.card_image_le
    _ = n w m := Finset.card_range _

lemma out1 {v : ℕ} (hv : v % 6 = 1) (c : Fin w) : ((graph w m).outRun v c).card ≤ n w m := by
  have hsub : (graph w m).outRun v c ⊆ (range m ×ˢ range (w * w)).image
      (fun x => 6 * (((c.val * w + v / 6) * m + x.1) * (w * w) + x.2) + 2) := by
    intro z hz
    obtain ⟨hE, hc⟩ := (graph w m).mem_outRun.mp hz
    have hd := decode (R := rel w m) hE
    rw [hv] at hd
    obtain ⟨a, c', p, q, ⟨⟨⟨ha, hc'⟩, hp⟩, hq⟩, h⟩ := mem_rel1.mp hd.1
    have h1 : a = v / 6 := congrArg Prod.fst h
    have h2 : ((c' * w + a) * m + p) * (w * w) + q = z / 6 := congrArg Prod.snd h
    have hv' : v = 6 * a + 1 := by omega
    have hz' : z = 6 * (((c' * w + a) * m + p) * (w * w) + q) + 2 := by omega
    rw [hv', hz', k1 ha hp hq] at hc
    have hcv : c.val = c' := by
      rw [← hc]
      simp only [ClosedWalker.fin]
      exact Nat.mod_eq_of_lt hc'
    refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hp, Finset.mem_range.mpr hq⟩, ?_⟩
    rw [hcv, ← h1, hz']
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range m ×ˢ range (w * w)).card := Finset.card_image_le
    _ = n w m := by rw [Finset.card_product, Finset.card_range, Finset.card_range]; rfl

omit [NeZero w] [NeZero m] in
lemma in2 (y : ℕ) : ((rel w m 1).filter (fun t => t.2 = y)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro t ht t' ht'
  obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht1', ht2'⟩ := Finset.mem_filter.mp ht'
  obtain ⟨a, c, p, q, ⟨⟨⟨ha, -⟩, hp⟩, hq⟩, rfl⟩ := mem_rel1.mp ht1
  obtain ⟨a', c', p', q', ⟨⟨⟨ha', -⟩, hp'⟩, hq'⟩, rfl⟩ := mem_rel1.mp ht1'
  simp only at ht2 ht2'
  obtain ⟨h1, h2⟩ := radix_inj (a := (c * w + a) * m + p) (a' := (c' * w + a') * m + p') hq hq'
    (by omega)
  obtain ⟨h3, h4⟩ := radix_inj (a := c * w + a) (a' := c' * w + a') hp hp' h1
  obtain ⟨h5, h6⟩ := radix_inj (a := c) (a' := c') ha ha' h3
  rw [h5, h6, h4, h2]

omit [NeZero w] [NeZero m] in
lemma out2 (y : ℕ) : ((rel w m 2).filter (fun t => t.1 = y)).card ≤ w := by
  have hsub : (rel w m 2).filter (fun t => t.1 = y) ⊆
      (range w).image (fun cc => (y, cc * n w m + y / (w * w))) := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
    obtain ⟨g, p, q, cc, ⟨⟨⟨-, -⟩, hq⟩, hcc⟩, rfl⟩ := mem_rel2.mp ht1
    simp only at ht2
    have h1 : ((g * m + p) * (w * w) + q) / (w * w) = g * m + p := radix_div hq
    rw [ht2] at h1
    exact Finset.mem_image.mpr ⟨cc, Finset.mem_range.mpr hcc, by rw [h1, ht2]⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range w).card := Finset.card_image_le
    _ = w := Finset.card_range _

omit [NeZero w] [NeZero m] in
lemma in3 (y : ℕ) : ((rel w m 2).filter (fun t => t.2 = y)).card ≤ w * w := by
  have hsub : (rel w m 2).filter (fun t => t.2 = y) ⊆
      (range (w * w)).image (fun q => ((y % n w m) * (w * w) + q, y)) := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
    obtain ⟨g, p, q, cc, ⟨⟨⟨hg, hp⟩, hq⟩, -⟩, rfl⟩ := mem_rel2.mp ht1
    simp only at ht2
    have h1 : (cc * n w m + (g * m + p)) % n w m = g * m + p := radix_mod (idx_lt hg hp)
    rw [ht2] at h1
    exact Finset.mem_image.mpr ⟨q, Finset.mem_range.mpr hq, by rw [h1, ht2]⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range (w * w)).card := Finset.card_image_le
    _ = w * w := Finset.card_range _

omit [NeZero w] [NeZero m] in
lemma out3 (y : ℕ) : ((rel w m 3).filter (fun t => t.1 = y)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro t ht t' ht'
  obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht1', ht2'⟩ := Finset.mem_filter.mp ht'
  obtain ⟨c, z, ⟨-, hz⟩, rfl⟩ := mem_rel3.mp ht1
  obtain ⟨c', z', ⟨-, hz'⟩, rfl⟩ := mem_rel3.mp ht1'
  simp only at ht2 ht2'
  obtain ⟨h1, h2⟩ := radix_inj (a := c) (a' := c') hz hz' (by omega)
  rw [h1, h2]

omit [NeZero w] [NeZero m] in
lemma in4 (y : ℕ) : ((rel w m 3).filter (fun t => t.2 = y)).card ≤ n w m := by
  have hsub : (rel w m 3).filter (fun t => t.2 = y) ⊆
      (range (n w m)).image (fun z => (y * n w m + z, y)) := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
    obtain ⟨c, z, ⟨-, hz⟩, rfl⟩ := mem_rel3.mp ht1
    simp only at ht2
    exact Finset.mem_image.mpr ⟨z, Finset.mem_range.mpr hz, by rw [ht2]⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range (n w m)).card := Finset.card_image_le
    _ = n w m := Finset.card_range _

omit [NeZero w] [NeZero m] in
lemma out4 (y : ℕ) : ((rel w m 4).filter (fun t => t.1 = y)).card ≤ n w m := by
  have hsub : (rel w m 4).filter (fun t => t.1 = y) ⊆
      (range (n w m)).image (fun i => (y, i * r w m)) := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
    obtain ⟨c, i, ⟨-, hi⟩, rfl⟩ := mem_rel4.mp ht1
    simp only at ht2
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, by rw [ht2]⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range (n w m)).card := Finset.card_image_le
    _ = n w m := Finset.card_range _

omit [NeZero w] [NeZero m] in
lemma in5 (y : ℕ) : ((rel w m 4).filter (fun t => t.2 = y)).card ≤ w := by
  have hsub : (rel w m 4).filter (fun t => t.2 = y) ⊆ (range w).image (fun cc => (cc, y)) := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
    obtain ⟨c, i, ⟨hc, -⟩, rfl⟩ := mem_rel4.mp ht1
    simp only at ht2
    exact Finset.mem_image.mpr ⟨c, Finset.mem_range.mpr hc, by rw [ht2]⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range w).card := Finset.card_image_le
    _ = w := Finset.card_range _

omit [NeZero w] [NeZero m] in
lemma out5 (y : ℕ) : ((rel w m 5).filter (fun t => t.1 = y)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro t ht t' ht'
  obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht1', ht2'⟩ := Finset.mem_filter.mp ht'
  obtain ⟨i, u, ⟨-, hu⟩, rfl⟩ := mem_rel5.mp ht1
  obtain ⟨i', u', ⟨-, hu'⟩, rfl⟩ := mem_rel5.mp ht1'
  simp only at ht2 ht2'
  obtain ⟨h1, h2⟩ := radix_inj (a := i) (a' := i') hu hu' (by omega)
  rw [h1, h2]

/-- Every wedge outside the walkers' domain has local degree at most `r`. -/
theorem localDeg_le {v : ℕ} (hv : v % 6 ≠ 0) (a b : Fin w) :
    (graph w m).localDeg v a b ≤ r w m := by
  have hin : ((graph w m).inRun v a).card ≤ (graph w m).indeg v := by
    rw [← (graph w m).sum_card_inRun v]
    exact Finset.single_le_sum (f := fun c => ((graph w m).inRun v c).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  have hout : ((graph w m).outRun v b).card ≤ (graph w m).outdeg v := by
    rw [← (graph w m).sum_card_outRun v]
    exact Finset.single_le_sum (f := fun c => ((graph w m).outRun v c).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
  rw [indeg_eq] at hin
  rw [outdeg_eq] at hout
  have hw := NeZero.pos w
  have hm := NeZero.pos m
  have hww : w ≤ w * w := Nat.le_mul_of_pos_left w hw
  have hn : w * w ≤ n w m := by unfold n; exact Nat.le_mul_of_pos_left _ hm
  have hr : r w m = 2 * n w m + 1 := rfl
  unfold ChainGraph.localDeg
  have h6 : v % 6 = 1 ∨ v % 6 = 2 ∨ v % 6 = 3 ∨ v % 6 = 4 ∨ v % 6 = 5 := by omega
  rcases h6 with h | h | h | h | h <;> rw [h] at hin hout <;>
    simp only [Nat.reduceAdd, Nat.reduceMod] at hin hout
  · have h1 := in1 (w := w) (m := m) (v / 6)
    have h2 := out1 (m := m) h b
    omega
  · have h1 := in2 (w := w) (m := m) (v / 6)
    have h2 := out2 (w := w) (m := m) (v / 6)
    omega
  · have h1 := in3 (w := w) (m := m) (v / 6)
    have h2 := out3 (w := w) (m := m) (v / 6)
    omega
  · have h1 := in4 (w := w) (m := m) (v / 6)
    have h2 := out4 (w := w) (m := m) (v / 6)
    omega
  · have h1 := in5 (w := w) (m := m) (v / 6)
    have h2 := out5 (w := w) (m := m) (v / 6)
    omega

/-- R11: in any order of a set `H` of wedges holding the walker wedges, non-increasing in local
degree, every wedge done before a walker wedge is a walker's, so the walker wedges pay at least
`w^3 n^2` third steps. -/
theorem third_in_order (H : Finset (ℕ × Fin w × Fin w)) (pos : ℕ × Fin w × Fin w → ℕ)
    (hH : walkers w m ⊆ H)
    (hmono : ∀ q ∈ H, ∀ q' ∈ H, pos q < pos q' →
      (graph w m).localDeg q'.1 q'.2.1 q'.2.2 ≤ (graph w m).localDeg q.1 q.2.1 q.2.2) :
    w ^ 3 * n w m ^ 2 ≤
      ∑ q ∈ walkers w m, (graph w m).thirdSteps (H.filter (fun p => pos p < pos q)) q := by
  apply third_sum
  intro q hq p hp
  obtain ⟨hpH, hpq⟩ := Finset.mem_filter.mp hp
  have h1 := hmono p hpH q (hH hq) hpq
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
  simp only [Finset.mem_product, Finset.mem_range] at hx
  have h1' : (graph w m).localDeg (6 * x.1) (ClosedWalker.fin w 0) (ClosedWalker.fin w x.2) ≤
      (graph w m).localDeg p.1 p.2.1 p.2.2 := h1
  rw [localDeg_walker hx.1 hx.2] at h1'
  by_contra hne
  have h3 := localDeg_le (m := m) hne p.2.1 p.2.2
  omega

/-- The third steps are not `O(w^2 N)`: with `w ≥ 3 C + 4` and `m ≥ w + 2` they exceed
`C w^2 N`. -/
theorem third_not_quadratic (C : ℕ) (hw : 3 * C + 4 ≤ w) (hm : w + 2 ≤ m)
    (H : Finset (ℕ × Fin w × Fin w)) (pos : ℕ × Fin w × Fin w → ℕ) (hH : walkers w m ⊆ H)
    (hmono : ∀ q ∈ H, ∀ q' ∈ H, pos q < pos q' →
      (graph w m).localDeg q'.1 q'.2.1 q'.2.2 ≤ (graph w m).localDeg q.1 q.2.1 q.2.2) :
    C * w ^ 2 * (graph w m).E.card <
      ∑ q ∈ walkers w m, (graph w m).thirdSteps (H.filter (fun p => pos p < pos q)) q := by
  have h1 := third_in_order H pos hH hmono
  rw [card_N]
  have hn1 : w ^ 3 + w ^ 2 + 3 * w + 1 ≤ n w m := by
    unfold n
    have e1 : (w + 2) * (w * w) ≤ m * (w * w) := Nat.mul_le_mul_right _ hm
    have e2 : 3 * w + 1 ≤ w * w := by nlinarith
    nlinarith
  have hn0 : 0 < n w m := n_pos
  have hN : 2 * n w m ^ 2 + n w m * (w ^ 3 + w ^ 2 + 3 * w + 1) ≤ 3 * n w m ^ 2 := by
    have := Nat.mul_le_mul_left (n w m) hn1
    nlinarith
  have hw0 : 0 < w := NeZero.pos w
  have hw2 : 0 < w ^ 2 * n w m ^ 2 := Nat.mul_pos (pow_pos hw0 2) (pow_pos hn0 2)
  have k1 : C * w ^ 2 * (2 * n w m ^ 2 + n w m * (w ^ 3 + w ^ 2 + 3 * w + 1)) ≤
      C * w ^ 2 * (3 * n w m ^ 2) := Nat.mul_le_mul_left _ hN
  have k2 : (3 * C + 4) * (w ^ 2 * n w m ^ 2) ≤ w * (w ^ 2 * n w m ^ 2) :=
    Nat.mul_le_mul_right _ hw
  have k3 : w ^ 3 * n w m ^ 2 = w * (w ^ 2 * n w m ^ 2) := by ring
  have k4 : C * w ^ 2 * (3 * n w m ^ 2) = 3 * C * (w ^ 2 * n w m ^ 2) := by ring
  have key : C * w ^ 2 * (2 * n w m ^ 2 + n w m * (w ^ 3 + w ^ 2 + 3 * w + 1)) <
      w ^ 3 * n w m ^ 2 := by
    rw [k3]
    calc C * w ^ 2 * (2 * n w m ^ 2 + n w m * (w ^ 3 + w ^ 2 + 3 * w + 1))
        ≤ 3 * C * (w ^ 2 * n w m ^ 2) := k4 ▸ k1
      _ < (3 * C + 4) * (w ^ 2 * n w m ^ 2) := by nlinarith
      _ ≤ w * (w ^ 2 * n w m ^ 2) := k2
  exact lt_of_lt_of_le key h1

end FanWalker

end BaseMonoidLattice
