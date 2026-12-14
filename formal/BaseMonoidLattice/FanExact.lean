/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.FanWalker

/-!
# R11's third steps, exactly

`docs/MULTI_BASE_LATTICE.md`, refutation R11, on `fan_walker_instance(w, k, r_u, r_z)` of
`tools/multi_base/multi_base_hexagon_probe.py` with `r_u = p r_z`, `r_z = z`, its chain cover
stated directly: `k` walkers with in-runs of `k + r_u + 1` step to `w` values `y1`, each with an
out-run of `r_u` in each of `w` chains; every `y2` takes one meeting value in each of `w` chains,
each meeting value taking `z` consecutive `y2` and going to the hub `x4` of its chain, and each
hub goes to the first value of every walker's in-run. Once `z ≥ w^2` the walker wedges have the
highest local degree (`localDeg_walker`, `localDeg_le`), so in any order non-increasing in local
degree only walker wedges are done before a walker wedge, and each then pays exactly `w^2 r_u`
forward and `w^2 r_u / z` backward third steps (`third_walker_eq`): `k w^3 r_u (1 + 1 / z)` over
all (`third_in_order_eq`). With `r_u = k` and `z = w^2`, `k = m w^2`, that is `(w^3 + w) k^2`
against `N = 2 k^2 + k (w^3 + w^2 + 3 w + 1)` (`doc_third`, `doc_N`), whose ratio to `w^2 N`
tends to `(w + 1 / w) / 2` as `k` grows (`tendsto_doc`) and lies between `w / 3 - 1 / 9` and
`w / 3` at `k = w^3` (`near_third_at_cube`).
-/

@[expose] public section

open Finset Filter Topology

namespace BaseMonoidLattice

namespace FanExact

open SixDomains

/-- The meeting values per chain, `w^2 p`. -/
def Mv (w p : ℕ) : ℕ := w * w * p

/-- A walker's in-run, `k + r_u + 1` with `r_u = p z`. -/
def r (k p z : ℕ) : ℕ := k + p * z + 1

/-- Relation `i` of the fanned walker family: `k` walkers, `r_u = p z` values `y2` per `y1` and
chain, each meeting value taking `z` consecutive `y2`. -/
def rel (w k p z : ℕ) : ℕ → Finset (ℕ × ℕ)
  | 0 => range k ×ˢ range w
  | 1 => (((range w ×ˢ range w) ×ˢ range p) ×ˢ range z).image
      (fun x => (x.1.1.1, ((x.1.1.2 * w + x.1.1.1) * p + x.1.2) * z + x.2))
  | 2 => (((range (w * w) ×ˢ range p) ×ˢ range z) ×ˢ range w).image
      (fun x => ((x.1.1.1 * p + x.1.1.2) * z + x.1.2, x.2 * Mv w p + (x.1.1.1 * p + x.1.1.2)))
  | 3 => (range w ×ˢ range (Mv w p)).image (fun x => (x.1 * Mv w p + x.2, x.1))
  | 4 => (range w ×ˢ range k).image (fun x => (x.1, x.2 * r k p z))
  | 5 => (range k ×ˢ range (r k p z)).image (fun x => (x.1 * r k p z + x.2, x.1))
  | _ => ∅

lemma mem_rel0 {w k p z : ℕ} {t : ℕ × ℕ} : t ∈ rel w k p z 0 ↔ t.1 < k ∧ t.2 < w := by
  simp only [rel, Finset.mem_product, Finset.mem_range]

lemma mem_rel1 {w k p z : ℕ} {t : ℕ × ℕ} : t ∈ rel w k p z 1 ↔
    ∃ a b c d, (((a < w ∧ b < w) ∧ c < p) ∧ d < z) ∧
      (a, ((b * w + a) * p + c) * z + d) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel2 {w k p z : ℕ} {t : ℕ × ℕ} : t ∈ rel w k p z 2 ↔
    ∃ a b c d, (((a < w * w ∧ b < p) ∧ c < z) ∧ d < w) ∧
      ((a * p + b) * z + c, d * Mv w p + (a * p + b)) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel3 {w k p z : ℕ} {t : ℕ × ℕ} : t ∈ rel w k p z 3 ↔
    ∃ a b, (a < w ∧ b < Mv w p) ∧ (a * Mv w p + b, a) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel4 {w k p z : ℕ} {t : ℕ × ℕ} : t ∈ rel w k p z 4 ↔
    ∃ a b, (a < w ∧ b < k) ∧ (a, b * r k p z) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel5 {w k p z : ℕ} {t : ℕ × ℕ} : t ∈ rel w k p z 5 ↔
    ∃ a b, (a < k ∧ b < r k p z) ∧ (a * r k p z + b, a) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma idx_lt {w p g c : ℕ} (hg : g < w * w) (hc : c < p) : g * p + c < Mv w p := by
  unfold Mv
  calc g * p + c < g * p + p := by omega
    _ = (g + 1) * p := by ring
    _ ≤ (w * w) * p := Nat.mul_le_mul_right p hg

lemma r_pos {k p z : ℕ} : 0 < r k p z := by
  unfold r
  omega

/-- The chains: relation 0 by the column `b`, relation 1 by `c`, relations 2 and 4 by `cc`, the
others one chain. -/
def ch (w p z : ℕ) [NeZero w] : ℕ → ℕ × ℕ → Fin w
  | 0, t => ClosedWalker.fin w t.2
  | 1, t => ClosedWalker.fin w (t.2 / z / p / w)
  | 2, t => ClosedWalker.fin w (t.2 / Mv w p)
  | 4, t => ClosedWalker.fin w t.1
  | _, _ => ClosedWalker.fin w 0

lemma ch_rel1 {w p z : ℕ} [NeZero w] {a b c d : ℕ} (ha : a < w) (hc : c < p) (hd : d < z) :
    ch w p z 1 (a, ((b * w + a) * p + c) * z + d) = ClosedWalker.fin w b := by
  simp only [ch]
  rw [radix_div hd, radix_div hc, radix_div ha]

lemma ch_rel2 {w p z : ℕ} [NeZero w] {x s d : ℕ} (hs : s < Mv w p) :
    ch w p z 2 (x, d * Mv w p + s) = ClosedWalker.fin w d := by
  simp only [ch]
  rw [radix_div hs]

lemma ch_chain (w k p z : ℕ) [NeZero w] :
    ∀ i < 6, ∀ t ∈ rel w k p z i, ∀ t' ∈ rel w k p z i, ch w p z i t = ch w p z i t' →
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
  · obtain ⟨a, c, p1, q, ⟨⟨⟨ha, hc⟩, hp⟩, hq⟩, rfl⟩ := mem_rel1.mp ht
    obtain ⟨a', c', p1', q', ⟨⟨⟨ha', hc'⟩, hp'⟩, hq'⟩, rfl⟩ := mem_rel1.mp ht'
    rw [ch_rel1 ha hp hq, ch_rel1 ha' hp' hq'] at h
    have hcc := ClosedWalker.fin_inj hc hc' h
    subst hcc
    dsimp only
    rcases lt_trichotomy a a' with h1 | rfl | h1
    · have e1 : c * w + a < c * w + a' := by omega
      have e2 := radix_lt (b' := p1') hp e1
      have e3 := radix_lt (b' := q') hq e2
      exact Or.inl ⟨h1.le, e3.le⟩
    · rcases le_total (((c * w + a) * p + p1) * z + q)
        (((c * w + a) * p + p1') * z + q') with h2 | h2
      · exact Or.inl ⟨le_refl _, h2⟩
      · exact Or.inr ⟨le_refl _, h2⟩
    · have e1 : c * w + a' < c * w + a := by omega
      have e2 := radix_lt (b' := p1) hp' e1
      have e3 := radix_lt (b' := q) hq' e2
      exact Or.inr ⟨h1.le, e3.le⟩
  · obtain ⟨g, p1, q, c, ⟨⟨⟨hg, hp⟩, hq⟩, hc⟩, rfl⟩ := mem_rel2.mp ht
    obtain ⟨g', p1', q', c', ⟨⟨⟨hg', hp'⟩, hq'⟩, hc'⟩, rfl⟩ := mem_rel2.mp ht'
    rw [ch_rel2 (idx_lt hg hp), ch_rel2 (idx_lt hg' hp')] at h
    have hcc := ClosedWalker.fin_inj hc hc' h
    subst hcc
    dsimp only
    rcases lt_trichotomy (g * p + p1) (g' * p + p1') with h1 | h1 | h1
    · exact Or.inl ⟨(radix_lt (b' := q') hq h1).le, by omega⟩
    · rw [h1]
      rcases le_total q q' with h2 | h2
      · exact Or.inl ⟨by omega, le_refl _⟩
      · exact Or.inr ⟨by omega, le_refl _⟩
    · exact Or.inr ⟨(radix_lt (b' := q) hq' h1).le, by omega⟩
  · obtain ⟨c, s, ⟨-, hs⟩, rfl⟩ := mem_rel3.mp ht
    obtain ⟨c', s', ⟨-, hs'⟩, rfl⟩ := mem_rel3.mp ht'
    dsimp only
    rcases lt_trichotomy c c' with h1 | rfl | h1
    · exact Or.inl ⟨(radix_lt (b' := s') hs h1).le, h1.le⟩
    · omega
    · exact Or.inr ⟨(radix_lt (b' := s) hs' h1).le, h1.le⟩
  · obtain ⟨c, j, ⟨hc, -⟩, rfl⟩ := mem_rel4.mp ht
    obtain ⟨c', j', ⟨hc', -⟩, rfl⟩ := mem_rel4.mp ht'
    have hcc := ClosedWalker.fin_inj hc hc' h
    subst hcc
    dsimp only
    rcases le_total j j' with h1 | h1
    · exact Or.inl ⟨le_refl _, Nat.mul_le_mul_right _ h1⟩
    · exact Or.inr ⟨le_refl _, Nat.mul_le_mul_right _ h1⟩
  · obtain ⟨j, u, ⟨-, hu⟩, rfl⟩ := mem_rel5.mp ht
    obtain ⟨j', u', ⟨-, hu'⟩, rfl⟩ := mem_rel5.mp ht'
    dsimp only
    rcases lt_trichotomy j j' with h1 | rfl | h1
    · exact Or.inl ⟨(radix_lt (b' := u') hu h1).le, h1.le⟩
    · omega
    · exact Or.inr ⟨(radix_lt (b' := u) hu' h1).le, h1.le⟩

/-- The fanned walker family as a chain graph with `w` chains. -/
abbrev graph (w k p z : ℕ) [NeZero w] : ChainGraph ℕ ℕ w :=
  SixDomains.graph (ch w p z) (ch_chain w k p z)

/-- `N = 2 w k + w^2 r_u + w^3 r_u + w^3 p + k (k + r_u + 1)`, `r_u = p z`. -/
theorem card_N {w k p z : ℕ} [NeZero w] : (graph w k p z).E.card =
    2 * (w * k) + w ^ 2 * (p * z) + w ^ 3 * (p * z) + w ^ 3 * p + k * (k + p * z + 1) := by
  change (E (rel w k p z)).card = _
  rw [card_E]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  have hw := NeZero.pos w
  have hr := r_pos (k := k) (p := p) (z := z)
  have c0 : (rel w k p z 0).card = k * w := by
    simp only [rel]
    rw [Finset.card_product, Finset.card_range, Finset.card_range]
  have c1 : (rel w k p z 1).card = w * w * p * z := by
    simp only [rel]
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_product,
      Finset.card_product, Finset.card_range, Finset.card_range, Finset.card_range]
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := radix_inj (a := (x.1.1.2 * w + x.1.1.1) * p + x.1.2)
      (a' := (y.1.1.2 * w + y.1.1.1) * p + y.1.2) hx.2 hy.2 hxy.2
    obtain ⟨h3, h4⟩ := radix_inj (a := x.1.1.2 * w + x.1.1.1) (a' := y.1.1.2 * w + y.1.1.1)
      hx.1.2 hy.1.2 h1
    have h5 := hxy.1
    have h6 : x.1.1.2 = y.1.1.2 := Nat.eq_of_mul_eq_mul_right hw (by omega)
    exact Prod.ext (Prod.ext (Prod.ext h5 h6) h4) h2
  have c2 : (rel w k p z 2).card = w * w * p * z * w := by
    simp only [rel]
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_product,
      Finset.card_product, Finset.card_range, Finset.card_range, Finset.card_range,
      Finset.card_range]
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := radix_inj (a := x.1.1.1 * p + x.1.1.2) (a' := y.1.1.1 * p + y.1.1.2)
      hx.1.2 hy.1.2 hxy.1
    obtain ⟨h3, h4⟩ := radix_inj (a := x.1.1.1) (a' := y.1.1.1) hx.1.1.2 hy.1.1.2 h1
    obtain ⟨h5, -⟩ := radix_inj (a := x.2) (a' := y.2) (idx_lt hx.1.1.1 hx.1.1.2)
      (idx_lt hy.1.1.1 hy.1.1.2) hxy.2
    exact Prod.ext (Prod.ext (Prod.ext h3 h4) h2) h5
  have c3 : (rel w k p z 3).card = w * Mv w p := by
    simp only [rel]
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    have h1 := hxy.2
    rw [h1] at hxy
    exact Prod.ext h1 (by omega)
  have c4 : (rel w k p z 4).card = w * k := by
    simp only [rel]
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    exact Prod.ext hxy.1 (Nat.eq_of_mul_eq_mul_right hr hxy.2)
  have c5 : (rel w k p z 5).card = k * r k p z := by
    simp only [rel]
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    have h1 := hxy.2
    rw [h1] at hxy
    exact Prod.ext h1 (by omega)
  rw [c0, c1, c2, c3, c4, c5]
  unfold r Mv
  ring

section Tuples

variable {w k p z : ℕ} [NeZero w]

lemma t0 {i b : ℕ} (hi : i < k) (hb : b < w) : (6 * i, 6 * b + 1) ∈ (graph w k p z).E := by
  change _ ∈ E (rel w k p z)
  simpa using mem_E_of (R := rel w k p z) (i := 0) (a := i) (b := b) (by norm_num)
    (mem_rel0.mpr ⟨hi, hb⟩)

lemma t1 {b c q1 q : ℕ} (hb : b < w) (hc : c < w) (hq1 : q1 < p) (hq : q < z) :
    (6 * b + 1, 6 * (((c * w + b) * p + q1) * z + q) + 2) ∈ (graph w k p z).E := by
  change _ ∈ E (rel w k p z)
  simpa using mem_E_of (R := rel w k p z) (i := 1) (a := b)
    (b := ((c * w + b) * p + q1) * z + q) (by norm_num)
    (mem_rel1.mpr ⟨b, c, q1, q, ⟨⟨⟨hb, hc⟩, hq1⟩, hq⟩, rfl⟩)

lemma t2 {g q1 q cc : ℕ} (hg : g < w * w) (hq1 : q1 < p) (hq : q < z) (hcc : cc < w) :
    (6 * ((g * p + q1) * z + q) + 2, 6 * (cc * Mv w p + (g * p + q1)) + 3) ∈
      (graph w k p z).E := by
  change _ ∈ E (rel w k p z)
  simpa using mem_E_of (R := rel w k p z) (i := 2) (a := (g * p + q1) * z + q)
    (b := cc * Mv w p + (g * p + q1)) (by norm_num)
    (mem_rel2.mpr ⟨g, q1, q, cc, ⟨⟨⟨hg, hq1⟩, hq⟩, hcc⟩, rfl⟩)

lemma t3 {cc s : ℕ} (hcc : cc < w) (hs : s < Mv w p) :
    (6 * (cc * Mv w p + s) + 3, 6 * cc + 4) ∈ (graph w k p z).E := by
  change _ ∈ E (rel w k p z)
  simpa using mem_E_of (R := rel w k p z) (i := 3) (a := cc * Mv w p + s) (b := cc)
    (by norm_num) (mem_rel3.mpr ⟨cc, s, ⟨hcc, hs⟩, rfl⟩)

lemma t4 {cc i : ℕ} (hcc : cc < w) (hi : i < k) :
    (6 * cc + 4, 6 * (i * r k p z) + 5) ∈ (graph w k p z).E := by
  change _ ∈ E (rel w k p z)
  simpa using mem_E_of (R := rel w k p z) (i := 4) (a := cc) (b := i * r k p z) (by norm_num)
    (mem_rel4.mpr ⟨cc, i, ⟨hcc, hi⟩, rfl⟩)

lemma t5 {i u : ℕ} (hi : i < k) (hu : u < r k p z) :
    (6 * (i * r k p z + u) + 5, 6 * i) ∈ (graph w k p z).E := by
  change _ ∈ E (rel w k p z)
  simpa using mem_E_of (R := rel w k p z) (i := 5) (a := i * r k p z + u) (b := i)
    (by norm_num) (mem_rel5.mpr ⟨i, u, ⟨hi, hu⟩, rfl⟩)

lemma k0 (i b : ℕ) : (graph w k p z).chainOf (6 * i, 6 * b + 1) = ClosedWalker.fin w b := by
  rw [chainOf_eq]
  have h1 : 6 * i % 6 = 0 := by omega
  have h3 : (6 * b + 1) / 6 = b := by omega
  simp only [h1, h3]
  rfl

lemma k1 {b c q1 q : ℕ} (hb : b < w) (hq1 : q1 < p) (hq : q < z) :
    (graph w k p z).chainOf (6 * b + 1, 6 * (((c * w + b) * p + q1) * z + q) + 2) =
      ClosedWalker.fin w c := by
  rw [chainOf_eq]
  have h1 : (6 * b + 1) % 6 = 1 := by omega
  have h2 : (6 * b + 1) / 6 = b := by omega
  have h3 : (6 * (((c * w + b) * p + q1) * z + q) + 2) / 6 =
      ((c * w + b) * p + q1) * z + q := by omega
  simp only [h1, h2, h3]
  exact ch_rel1 hb hq1 hq

lemma k2 {s q cc : ℕ} (hs : s < Mv w p) :
    (graph w k p z).chainOf (6 * (s * z + q) + 2, 6 * (cc * Mv w p + s) + 3) =
      ClosedWalker.fin w cc := by
  rw [chainOf_eq]
  have h1 : (6 * (s * z + q) + 2) % 6 = 2 := by omega
  have h3 : (6 * (cc * Mv w p + s) + 3) / 6 = cc * Mv w p + s := by omega
  simp only [h1, h3]
  exact ch_rel2 hs

lemma k3 (s cc : ℕ) : (graph w k p z).chainOf (6 * s + 3, 6 * cc + 4) = ClosedWalker.fin w 0 := by
  rw [chainOf_eq]
  have h1 : (6 * s + 3) % 6 = 3 := by omega
  simp only [h1]
  rfl

lemma k4 (cc y : ℕ) : (graph w k p z).chainOf (6 * cc + 4, 6 * y + 5) = ClosedWalker.fin w cc := by
  rw [chainOf_eq]
  have h1 : (6 * cc + 4) % 6 = 4 := by omega
  have h2 : (6 * cc + 4) / 6 = cc := by omega
  simp only [h1, h2]
  rfl

lemma k5 (y i : ℕ) : (graph w k p z).chainOf (6 * y + 5, 6 * i) = ClosedWalker.fin w 0 := by
  rw [chainOf_eq]
  have h1 : (6 * y + 5) % 6 = 5 := by omega
  simp only [h1]
  rfl

end Tuples

/-- The walker wedge of walker `i` and out-chain `b`. -/
abbrev walkerWedge {w : ℕ} [NeZero w] (i b : ℕ) : ℕ × Fin w × Fin w :=
  (6 * i, ClosedWalker.fin w 0, ClosedWalker.fin w b)

/-- A walker wedge's forward second level: `y1 = b`'s values `y2` in every chain `c`. -/
def F2 (w p z b : ℕ) [NeZero w] : Finset (ℕ × Fin w) :=
  ((range w ×ˢ range p) ×ˢ range z).image
    (fun x => (6 * (((x.1.1 * w + b) * p + x.1.2) * z + x.2) + 2, ClosedWalker.fin w x.1.1))

/-- A walker wedge's forward meeting states. -/
def F3 (w p b : ℕ) [NeZero w] : Finset (ℕ × Fin w) :=
  ((range w ×ˢ range w) ×ˢ range p).image
    (fun x => (6 * (x.1.2 * Mv w p + ((x.1.1 * w + b) * p + x.2)) + 3, ClosedWalker.fin w x.1.2))

/-- A walker wedge's backward second level: the `w` hubs `x4`. -/
def B2 (w : ℕ) [NeZero w] : Finset (ℕ × Fin w) :=
  (range w).image (fun cc => (6 * cc + 4, ClosedWalker.fin w cc))

/-- A walker wedge's backward meeting states: every meeting value. -/
def B3 (w p : ℕ) [NeZero w] : Finset (ℕ × Fin w) :=
  (range w ×ˢ range (Mv w p)).image
    (fun x => (6 * (x.1 * Mv w p + x.2) + 3, ClosedWalker.fin w 0))

/-- The backward meeting states a walker wedge's products need: those its forward half meets. -/
def NB (w p b : ℕ) [NeZero w] : Finset (ℕ × Fin w) :=
  ((range w ×ˢ range w) ×ˢ range p).image
    (fun x => (6 * (x.1.2 * Mv w p + ((x.1.1 * w + b) * p + x.2)) + 3, ClosedWalker.fin w 0))

section Walks

variable {w k p z : ℕ} [NeZero w] {D : Finset (ℕ × Fin w × Fin w)}
  (hD : ∀ q ∈ D, q.1 % 6 = 0) {i b : ℕ} (hi : i < k) (hb : b < w)

include hi in
lemma inRun_walker :
    (graph w k p z).inRun (6 * i) (ClosedWalker.fin w 0) =
      (range (r k p z)).image (fun u => 6 * (i * r k p z + u) + 5) := by
  ext y
  rw [(graph w k p z).mem_inRun, Finset.mem_image]
  constructor
  · rintro ⟨hE, -⟩
    have hd := decode (R := rel w k p z) hE
    have ha : y % 6 = 5 := by omega
    have h2 : 6 * i / 6 = i := by omega
    rw [ha, h2] at hd
    obtain ⟨x, u, ⟨-, hu⟩, h⟩ := mem_rel5.mp hd.1
    have h3 : x * r k p z + u = y / 6 := congrArg Prod.fst h
    have h4 : x = i := congrArg Prod.snd h
    rw [h4] at h3
    refine ⟨u, Finset.mem_range.mpr hu, ?_⟩
    omega
  · rintro ⟨u, hu, rfl⟩
    exact ⟨t5 hi (Finset.mem_range.mp hu), k5 _ _⟩

include hi hb in
lemma outRun_walker :
    (graph w k p z).outRun (6 * i) (ClosedWalker.fin w b) = {6 * b + 1} := by
  ext y
  rw [(graph w k p z).mem_outRun, Finset.mem_singleton]
  constructor
  · rintro ⟨hE, hc⟩
    have hd := decode (R := rel w k p z) hE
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

include hi hb in
/-- A walker wedge has local degree `r + 1`. -/
lemma localDeg_walker :
    (graph w k p z).localDeg (6 * i) (ClosedWalker.fin w 0) (ClosedWalker.fin w b) =
      r k p z + 1 := by
  have hinj : Function.Injective (fun u : ℕ => 6 * (i * r k p z + u) + 5) := by
    intro a a' h
    have h' : 6 * (i * r k p z + a) + 5 = 6 * (i * r k p z + a') + 5 := h
    omega
  unfold ChainGraph.localDeg
  rw [inRun_walker hi, outRun_walker hi hb, Finset.card_image_of_injective _ hinj,
    Finset.card_range, Finset.card_singleton]

include hi hb in
lemma wf1_eq :
    (graph w k p z).wf1 (walkerWedge i b) = {(6 * b + 1, ClosedWalker.fin w b)} := by
  unfold ChainGraph.wf1
  rw [outRun_walker hi hb, Finset.image_singleton]

include hD hi hb in
lemma wf2_eq : (graph w k p z).wf2 D (walkerWedge i b) = F2 w p z b := by
  ext ⟨y, c⟩
  unfold ChainGraph.wf2
  rw [ChainGraph.mem_fstep, wf1_eq hi hb, F2, Finset.mem_image]
  constructor
  · rintro ⟨s, hs, hE, hc, -⟩
    rw [Finset.mem_singleton] at hs
    subst hs
    dsimp only at hE hc
    have hd := decode (R := rel w k p z) hE
    have h1 : (6 * b + 1) % 6 = 1 := by omega
    have h2 : (6 * b + 1) / 6 = b := by omega
    rw [h1, h2] at hd
    obtain ⟨a, c', q1, q, ⟨⟨⟨ha, hc'⟩, hq1⟩, hq⟩, h⟩ := mem_rel1.mp hd.1
    have h3 : a = b := congrArg Prod.fst h
    have h4 : ((c' * w + a) * p + q1) * z + q = y / 6 := congrArg Prod.snd h
    subst h3
    have hy : y = 6 * (((c' * w + a) * p + q1) * z + q) + 2 := by omega
    subst hy
    rw [k1 hb hq1 hq] at hc
    exact ⟨((c', q1), q), Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hc', Finset.mem_range.mpr hq1⟩, Finset.mem_range.mpr hq⟩,
      by rw [hc]⟩
  · rintro ⟨⟨⟨c', q1⟩, q⟩, hx, he⟩
    simp only [Finset.mem_product, Finset.mem_range] at hx
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨(6 * b + 1, ClosedWalker.fin w b), Finset.mem_singleton_self _,
      t1 hb hx.1.1 hx.1.2 hx.2, k1 hb hx.1.2 hx.2, ClosedWalker.notDone hD (by omega) _ _⟩

include hD hi hb in
lemma wf3_eq [NeZero z] : (graph w k p z).wf3 D (walkerWedge i b) = F3 w p b := by
  ext ⟨y, c⟩
  unfold ChainGraph.wf3
  rw [ChainGraph.mem_fstep, wf2_eq hD hi hb, F3, Finset.mem_image]
  constructor
  · rintro ⟨s, hs, hE, hc, -⟩
    obtain ⟨⟨⟨c1, q1⟩, q⟩, hx, rfl⟩ := Finset.mem_image.mp hs
    simp only [Finset.mem_product, Finset.mem_range] at hx
    dsimp only at hE hc
    have hd := decode (R := rel w k p z) hE
    have h1 : (6 * (((c1 * w + b) * p + q1) * z + q) + 2) % 6 = 2 := by omega
    have h2 : (6 * (((c1 * w + b) * p + q1) * z + q) + 2) / 6 =
        ((c1 * w + b) * p + q1) * z + q := by omega
    rw [h1, h2] at hd
    obtain ⟨g, q2, q', cc, ⟨⟨⟨hg, hq2⟩, hq'⟩, hcc⟩, h⟩ := mem_rel2.mp hd.1
    have h3 : (g * p + q2) * z + q' = ((c1 * w + b) * p + q1) * z + q := congrArg Prod.fst h
    have h4 : cc * Mv w p + (g * p + q2) = y / 6 := congrArg Prod.snd h
    obtain ⟨h5, -⟩ := radix_inj hq' hx.2 h3
    rw [h5] at h4
    have hy : y = 6 * (cc * Mv w p + ((c1 * w + b) * p + q1)) + 3 := by omega
    subst hy
    have hs' : (c1 * w + b) * p + q1 < Mv w p := idx_lt (FanWalker.sq_lt hx.1.1 hb) hx.1.2
    rw [k2 hs'] at hc
    exact ⟨((c1, cc), q1), Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hx.1.1, Finset.mem_range.mpr hcc⟩, Finset.mem_range.mpr hx.1.2⟩,
      by rw [hc]⟩
  · rintro ⟨⟨⟨c1, cc⟩, q1⟩, hx, he⟩
    simp only [Finset.mem_product, Finset.mem_range] at hx
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hz : 0 < z := NeZero.pos z
    exact ⟨_, Finset.mem_image.mpr ⟨((c1, q1), 0), Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hx.1.1, Finset.mem_range.mpr hx.2⟩,
        Finset.mem_range.mpr hz⟩, rfl⟩,
      t2 (FanWalker.sq_lt hx.1.1 hb) hx.2 hz hx.1.2,
      k2 (idx_lt (FanWalker.sq_lt hx.1.1 hb) hx.2), ClosedWalker.notDone hD (by omega) _ _⟩

include hD hi in
lemma wb2_eq : (graph w k p z).wb2 D (walkerWedge i b) = B2 w := by
  ext ⟨x, c⟩
  constructor
  · intro ht
    unfold ChainGraph.wb2 at ht
    obtain ⟨s, hs, hE, hc, -⟩ := ChainGraph.mem_bstep.mp ht
    unfold ChainGraph.wb1 at hs
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hs
    rw [inRun_walker hi] at hy
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hy
    dsimp only at hE hc
    have hd := decode (R := rel w k p z) hE
    have hx : x % 6 = 4 := by omega
    have h2 : (6 * (i * r k p z + u) + 5) / 6 = i * r k p z + u := by omega
    rw [hx, h2] at hd
    obtain ⟨a, b', ⟨ha, -⟩, h⟩ := mem_rel4.mp hd.1
    have h3 : a = x / 6 := congrArg Prod.fst h
    have hx' : x = 6 * a + 4 := by omega
    subst hx'
    rw [k4] at hc
    exact Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr ha, by rw [hc]⟩
  · intro ht
    obtain ⟨cc, hcc, he⟩ := Finset.mem_image.mp ht
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [Finset.mem_range] at hcc
    unfold ChainGraph.wb2
    rw [ChainGraph.mem_bstep]
    refine ⟨(6 * (i * r k p z) + 5, ClosedWalker.fin w 0), ?_, t4 hcc hi, k4 _ _,
      ClosedWalker.notDone hD (by omega) _ _⟩
    unfold ChainGraph.wb1
    refine Finset.mem_image.mpr ⟨6 * (i * r k p z) + 5,
      (graph w k p z).mem_inRun.mpr ⟨?_, k5 _ _⟩, rfl⟩
    simpa using t5 (w := w) (z := z) hi (r_pos (k := k) (p := p) (z := z))

/-- A meeting value of block `a` joins only the block's hub `x4 = a`. -/
lemma x4_of_mem {a s cc : ℕ} (hs : s < Mv w p)
    (hE : (6 * (a * Mv w p + s) + 3, 6 * cc + 4) ∈ (graph w k p z).E) : cc = a := by
  have hd := decode (R := rel w k p z) hE
  have h1 : (6 * (a * Mv w p + s) + 3) % 6 = 3 := by omega
  have h2 : (6 * (a * Mv w p + s) + 3) / 6 = a * Mv w p + s := by omega
  have h3 : (6 * cc + 4) / 6 = cc := by omega
  rw [h1, h2, h3] at hd
  obtain ⟨a', s', ⟨-, hs'⟩, h⟩ := mem_rel3.mp hd.1
  have h4 : a' * Mv w p + s' = a * Mv w p + s := congrArg Prod.fst h
  have h5 : a' = cc := congrArg Prod.snd h
  obtain ⟨h6, -⟩ := radix_inj hs' hs h4
  rw [← h5, h6]

include hD hi in
lemma wb3_eq : (graph w k p z).wb3 D (walkerWedge i b) = B3 w p := by
  ext ⟨y, c⟩
  constructor
  · intro ht
    unfold ChainGraph.wb3 at ht
    obtain ⟨s, hs, hE, hc, -⟩ := ChainGraph.mem_bstep.mp ht
    rw [wb2_eq hD hi] at hs
    obtain ⟨cc, -, rfl⟩ := Finset.mem_image.mp hs
    dsimp only at hE hc
    have hd := decode (R := rel w k p z) hE
    have hy : y % 6 = 3 := by omega
    have h2 : (6 * cc + 4) / 6 = cc := by omega
    rw [hy, h2] at hd
    obtain ⟨a, s', ⟨ha, hs'⟩, h⟩ := mem_rel3.mp hd.1
    have h3 : a * Mv w p + s' = y / 6 := congrArg Prod.fst h
    have hy6 : y = 6 * (a * Mv w p + s') + 3 := by omega
    subst hy6
    rw [k3] at hc
    exact Finset.mem_image.mpr ⟨(a, s'), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha,
      Finset.mem_range.mpr hs'⟩, by rw [hc]⟩
  · intro ht
    obtain ⟨⟨cc, s'⟩, hx, he⟩ := Finset.mem_image.mp ht
    simp only [Finset.mem_product, Finset.mem_range] at hx
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    unfold ChainGraph.wb3
    rw [ChainGraph.mem_bstep, wb2_eq hD hi]
    exact ⟨(6 * cc + 4, ClosedWalker.fin w cc),
      Finset.mem_image.mpr ⟨cc, Finset.mem_range.mpr hx.1, rfl⟩, t3 hx.1 hx.2, k3 _ _,
      ClosedWalker.notDone hD (by omega) _ _⟩

include hD hi hb in
/-- A forward meeting state's predecessors: the `z` values `y2` of its group. -/
lemma fpreds_eq {c cc q1 : ℕ} (hc : c < w) (hcc : cc < w) (hq1 : q1 < p) :
    (graph w k p z).fpreds D ((graph w k p z).wf2 D (walkerWedge i b))
      (6 * (cc * Mv w p + ((c * w + b) * p + q1)) + 3, ClosedWalker.fin w cc) = z := by
  rw [wf2_eq hD hi hb]
  unfold ChainGraph.fpreds
  dsimp only
  have hidx : (c * w + b) * p + q1 < Mv w p := idx_lt (FanWalker.sq_lt hc hb) hq1
  have e : (F2 w p z b).filter (fun s =>
      (s.1, 6 * (cc * Mv w p + ((c * w + b) * p + q1)) + 3) ∈ (graph w k p z).E ∧
      (graph w k p z).chainOf (s.1, 6 * (cc * Mv w p + ((c * w + b) * p + q1)) + 3) =
        ClosedWalker.fin w cc ∧
      (s.1, s.2, ClosedWalker.fin w cc) ∉ D) =
      (range z).image
        (fun q => (6 * (((c * w + b) * p + q1) * z + q) + 2, ClosedWalker.fin w c)) := by
    ext ⟨y, c'⟩
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hs, hE, -, -⟩
      obtain ⟨⟨⟨c2, q2⟩, q⟩, hx, he⟩ := Finset.mem_image.mp hs
      simp only [Finset.mem_product, Finset.mem_range] at hx
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      dsimp only at hE
      have hd := decode (R := rel w k p z) hE
      have h1 : (6 * (((c2 * w + b) * p + q2) * z + q) + 2) % 6 = 2 := by omega
      have h2 : (6 * (((c2 * w + b) * p + q2) * z + q) + 2) / 6 =
          ((c2 * w + b) * p + q2) * z + q := by omega
      have h3 : (6 * (cc * Mv w p + ((c * w + b) * p + q1)) + 3) / 6 =
          cc * Mv w p + ((c * w + b) * p + q1) := by omega
      rw [h1, h2, h3] at hd
      obtain ⟨g, q3, q', cc', ⟨⟨⟨hg, hq3⟩, hq'⟩, -⟩, h⟩ := mem_rel2.mp hd.1
      have h4 : (g * p + q3) * z + q' = ((c2 * w + b) * p + q2) * z + q := congrArg Prod.fst h
      have h5 : cc' * Mv w p + (g * p + q3) = cc * Mv w p + ((c * w + b) * p + q1) :=
        congrArg Prod.snd h
      obtain ⟨h6, -⟩ := radix_inj hq' hx.2 h4
      obtain ⟨-, h7⟩ := radix_inj (idx_lt hg hq3) hidx h5
      rw [h6] at h7
      obtain ⟨h8, h9⟩ := radix_inj hx.1.2 hq1 h7
      have h10 : c2 = c := Nat.eq_of_mul_eq_mul_right (NeZero.pos w) (by omega)
      subst h10
      subst h9
      exact ⟨q, Finset.mem_range.mpr hx.2, rfl⟩
    · rintro ⟨q, hq, he⟩
      rw [Finset.mem_range] at hq
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨Finset.mem_image.mpr ⟨((c, q1), q), Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hc, Finset.mem_range.mpr hq1⟩, Finset.mem_range.mpr hq⟩, rfl⟩,
        t2 (FanWalker.sq_lt hc hb) hq1 hq hcc, k2 hidx, ClosedWalker.notDone hD (by omega) _ _⟩
  rw [e, Finset.card_image_of_injective, Finset.card_range]
  intro q q' h
  simp only [Prod.mk.injEq] at h
  omega

include hD hi hb in
/-- Every forward meeting state is needed. -/
lemma needF_eq [NeZero z] : (graph w k p z).needF D (walkerWedge i b) = F3 w p b := by
  unfold ChainGraph.needF
  rw [wf3_eq hD hi hb, Finset.filter_true_of_mem]
  intro f hf
  obtain ⟨⟨⟨c, cc⟩, q1⟩, hx, rfl⟩ := Finset.mem_image.mp hf
  simp only [Finset.mem_product, Finset.mem_range] at hx
  have hidx : (c * w + b) * p + q1 < Mv w p := idx_lt (FanWalker.sq_lt hx.1.1 hb) hx.2
  refine ⟨(6 * (cc * Mv w p + ((c * w + b) * p + q1)) + 3, ClosedWalker.fin w 0), ?_, rfl,
    ClosedWalker.notDone hD (by omega) _ _⟩
  rw [wb3_eq hD hi]
  exact Finset.mem_image.mpr ⟨(cc, (c * w + b) * p + q1), Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr hx.1.2, Finset.mem_range.mpr hidx⟩, rfl⟩

include hD hi hb in
/-- The needed backward meeting states: those at the meeting values the forward half meets. -/
lemma needB_eq [NeZero z] : (graph w k p z).needB D (walkerWedge i b) = NB w p b := by
  unfold ChainGraph.needB
  rw [wb3_eq hD hi, wf3_eq hD hi hb]
  ext ⟨y, c⟩
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hy, f, hf, hfe, -⟩
    obtain ⟨⟨cc, s'⟩, hx, he⟩ := Finset.mem_image.mp hy
    simp only [Finset.mem_product, Finset.mem_range] at hx
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨⟨⟨c1, cc1⟩, q1⟩, hx1, rfl⟩ := Finset.mem_image.mp hf
    simp only [Finset.mem_product, Finset.mem_range] at hx1
    dsimp only at hfe
    have hidx := idx_lt (FanWalker.sq_lt hx1.1.1 hb) hx1.2
    obtain ⟨h1, h2⟩ := radix_inj hidx hx.2
      (by omega : cc1 * Mv w p + ((c1 * w + b) * p + q1) = cc * Mv w p + s')
    subst h1
    subst h2
    exact Finset.mem_image.mpr ⟨((c1, cc1), q1), Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hx1.1.1, Finset.mem_range.mpr hx1.1.2⟩,
        Finset.mem_range.mpr hx1.2⟩, rfl⟩
  · intro hy
    obtain ⟨⟨⟨c1, cc⟩, q1⟩, hx, he⟩ := Finset.mem_image.mp hy
    simp only [Finset.mem_product, Finset.mem_range] at hx
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have hidx := idx_lt (FanWalker.sq_lt hx.1.1 hb) hx.2
    refine ⟨Finset.mem_image.mpr ⟨(cc, (c1 * w + b) * p + q1), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hx.1.2, Finset.mem_range.mpr hidx⟩, rfl⟩, ?_⟩
    exact ⟨(6 * (cc * Mv w p + ((c1 * w + b) * p + q1)) + 3, ClosedWalker.fin w cc),
      Finset.mem_image.mpr ⟨((c1, cc), q1), Finset.mem_product.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hx.1.1, Finset.mem_range.mpr hx.1.2⟩,
          Finset.mem_range.mpr hx.2⟩, rfl⟩,
      rfl, ClosedWalker.notDone hD (by omega) _ _⟩

include hD hi in
/-- Each backward meeting state is one third step from its hub. -/
lemma bpreds_eq {s : ℕ × Fin w} (hs : s ∈ B3 w p) :
    (graph w k p z).bpreds D ((graph w k p z).wb2 D (walkerWedge i b)) s = 1 := by
  apply le_antisymm
  · rw [wb2_eq hD hi]
    obtain ⟨⟨cc, s'⟩, hx, rfl⟩ := Finset.mem_image.mp hs
    simp only [Finset.mem_product, Finset.mem_range] at hx
    unfold ChainGraph.bpreds
    rw [Finset.card_le_one]
    intro t ht t' ht'
    obtain ⟨htw, htE, -, -⟩ := Finset.mem_filter.mp ht
    obtain ⟨htw', htE', -, -⟩ := Finset.mem_filter.mp ht'
    obtain ⟨c1, -, rfl⟩ := Finset.mem_image.mp htw
    obtain ⟨c2, -, rfl⟩ := Finset.mem_image.mp htw'
    dsimp only at htE htE'
    rw [x4_of_mem hx.2 htE, x4_of_mem hx.2 htE']
  · apply ChainGraph.bpreds_pos
    have h : s ∈ (graph w k p z).wb3 D (walkerWedge i b) := by
      rw [wb3_eq hD hi]
      exact hs
    exact h

end Walks

lemma card_F3 {w p b : ℕ} [NeZero w] (hb : b < w) : (F3 w p b).card = w * w * p := by
  unfold F3
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_product, Finset.card_range,
    Finset.card_range]
  intro x hx y hy hxy
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
  simp only [Prod.mk.injEq] at hxy
  have h1 : x.1.2 * Mv w p + ((x.1.1 * w + b) * p + x.2) =
      y.1.2 * Mv w p + ((y.1.1 * w + b) * p + y.2) := by omega
  obtain ⟨h2, h3⟩ := radix_inj (idx_lt (FanWalker.sq_lt hx.1.1 hb) hx.2)
    (idx_lt (FanWalker.sq_lt hy.1.1 hb) hy.2) h1
  obtain ⟨h4, h5⟩ := radix_inj hx.2 hy.2 h3
  have h6 : x.1.1 = y.1.1 := Nat.eq_of_mul_eq_mul_right (NeZero.pos w) (by omega)
  exact Prod.ext (Prod.ext h6 h2) h5

lemma card_NB {w p b : ℕ} [NeZero w] (hb : b < w) : (NB w p b).card = w * w * p := by
  unfold NB
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_product, Finset.card_range,
    Finset.card_range]
  intro x hx y hy hxy
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
  simp only [Prod.mk.injEq] at hxy
  have h1 : x.1.2 * Mv w p + ((x.1.1 * w + b) * p + x.2) =
      y.1.2 * Mv w p + ((y.1.1 * w + b) * p + y.2) := by omega
  obtain ⟨h2, h3⟩ := radix_inj (idx_lt (FanWalker.sq_lt hx.1.1 hb) hx.2)
    (idx_lt (FanWalker.sq_lt hy.1.1 hb) hy.2) h1
  obtain ⟨h4, h5⟩ := radix_inj hx.2 hy.2 h3
  have h6 : x.1.1 = y.1.1 := Nat.eq_of_mul_eq_mul_right (NeZero.pos w) (by omega)
  exact Prod.ext (Prod.ext h6 h2) h5

/-- Each walker wedge pays exactly `w^2 r_u` forward and `w^2 p = w^2 r_u / z` backward third
steps, when only walker wedges are done. -/
theorem third_walker_eq {w k p z : ℕ} [NeZero w] [NeZero z] {D : Finset (ℕ × Fin w × Fin w)}
    (hD : ∀ q ∈ D, q.1 % 6 = 0) {i b : ℕ} (hi : i < k) (hb : b < w) :
    (graph w k p z).thirdSteps D (walkerWedge i b) = w * w * p * z + w * w * p := by
  unfold ChainGraph.thirdSteps
  rw [needF_eq hD hi hb, needB_eq hD hi hb]
  have h1 : ∑ s ∈ F3 w p b,
      (graph w k p z).fpreds D ((graph w k p z).wf2 D (walkerWedge i b)) s =
        ∑ _s ∈ F3 w p b, z := by
    apply Finset.sum_congr rfl
    intro s hs
    obtain ⟨⟨⟨c, cc⟩, q1⟩, hx, rfl⟩ := Finset.mem_image.mp hs
    simp only [Finset.mem_product, Finset.mem_range] at hx
    exact fpreds_eq hD hi hb hx.1.1 hx.1.2 hx.2
  have h2 : ∑ s ∈ NB w p b,
      (graph w k p z).bpreds D ((graph w k p z).wb2 D (walkerWedge i b)) s =
        ∑ _s ∈ NB w p b, 1 := by
    apply Finset.sum_congr rfl
    intro s hs
    apply bpreds_eq hD hi
    obtain ⟨⟨⟨c, cc⟩, q1⟩, hx, rfl⟩ := Finset.mem_image.mp hs
    simp only [Finset.mem_product, Finset.mem_range] at hx
    exact Finset.mem_image.mpr ⟨(cc, (c * w + b) * p + q1), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hx.1.2,
        Finset.mem_range.mpr (idx_lt (FanWalker.sq_lt hx.1.1 hb) hx.2)⟩, rfl⟩
  rw [h1, h2, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, card_F3 hb,
    card_NB hb]
  ring

/-! ### Only walker wedges come before a walker wedge -/

section Degrees

variable {w k p z : ℕ} [NeZero w]

omit [NeZero w] in
lemma in1 (y : ℕ) : ((rel w k p z 0).filter (fun t => t.2 = y)).card ≤ k := by
  have hsub : (rel w k p z 0).filter (fun t => t.2 = y) ⊆ (range k).image (fun i => (i, y)) := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
    obtain ⟨hi, -⟩ := mem_rel0.mp ht1
    exact Finset.mem_image.mpr ⟨t.1, Finset.mem_range.mpr hi, Prod.ext rfl ht2.symm⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range k).card := Finset.card_image_le
    _ = k := Finset.card_range _

lemma out1 {v : ℕ} (hv : v % 6 = 1) (c : Fin w) :
    ((graph w k p z).outRun v c).card ≤ p * z := by
  have hsub : (graph w k p z).outRun v c ⊆ (range p ×ˢ range z).image
      (fun x => 6 * (((c.val * w + v / 6) * p + x.1) * z + x.2) + 2) := by
    intro y hy
    obtain ⟨hE, hc⟩ := (graph w k p z).mem_outRun.mp hy
    have hd := decode (R := rel w k p z) hE
    rw [hv] at hd
    obtain ⟨a, c', q1, q, ⟨⟨⟨ha, hc'⟩, hq1⟩, hq⟩, h⟩ := mem_rel1.mp hd.1
    have h1 : a = v / 6 := congrArg Prod.fst h
    have h2 : ((c' * w + a) * p + q1) * z + q = y / 6 := congrArg Prod.snd h
    have hv' : v = 6 * a + 1 := by omega
    have hy' : y = 6 * (((c' * w + a) * p + q1) * z + q) + 2 := by omega
    rw [hv', hy', k1 ha hq1 hq] at hc
    have hcv : c.val = c' := by
      rw [← hc]
      simp only [ClosedWalker.fin]
      exact Nat.mod_eq_of_lt hc'
    refine Finset.mem_image.mpr ⟨(q1, q), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hq1, Finset.mem_range.mpr hq⟩, ?_⟩
    rw [hcv, ← h1, hy']
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range p ×ˢ range z).card := Finset.card_image_le
    _ = p * z := by rw [Finset.card_product, Finset.card_range, Finset.card_range]

omit [NeZero w] in
lemma in2 (y : ℕ) : ((rel w k p z 1).filter (fun t => t.2 = y)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro t ht t' ht'
  obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht1', ht2'⟩ := Finset.mem_filter.mp ht'
  obtain ⟨a, c, q1, q, ⟨⟨⟨ha, -⟩, hq1⟩, hq⟩, rfl⟩ := mem_rel1.mp ht1
  obtain ⟨a', c', q1', q', ⟨⟨⟨ha', -⟩, hq1'⟩, hq'⟩, rfl⟩ := mem_rel1.mp ht1'
  simp only at ht2 ht2'
  obtain ⟨h1, h2⟩ := radix_inj (a := (c * w + a) * p + q1) (a' := (c' * w + a') * p + q1')
    hq hq' (by omega)
  obtain ⟨h3, h4⟩ := radix_inj (a := c * w + a) (a' := c' * w + a') hq1 hq1' h1
  obtain ⟨h5, h6⟩ := radix_inj (a := c) (a' := c') ha ha' h3
  rw [h5, h6, h4, h2]

omit [NeZero w] in
lemma out2 (y : ℕ) : ((rel w k p z 2).filter (fun t => t.1 = y)).card ≤ w := by
  have hsub : (rel w k p z 2).filter (fun t => t.1 = y) ⊆
      (range w).image (fun cc => (y, cc * Mv w p + y / z)) := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
    obtain ⟨g, q1, q, cc, ⟨⟨⟨-, -⟩, hq⟩, hcc⟩, rfl⟩ := mem_rel2.mp ht1
    simp only at ht2
    have h1 : ((g * p + q1) * z + q) / z = g * p + q1 := radix_div hq
    rw [ht2] at h1
    exact Finset.mem_image.mpr ⟨cc, Finset.mem_range.mpr hcc, by rw [h1, ht2]⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range w).card := Finset.card_image_le
    _ = w := Finset.card_range _

omit [NeZero w] in
lemma in3 (y : ℕ) : ((rel w k p z 2).filter (fun t => t.2 = y)).card ≤ z := by
  have hsub : (rel w k p z 2).filter (fun t => t.2 = y) ⊆
      (range z).image (fun q => ((y % Mv w p) * z + q, y)) := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
    obtain ⟨g, q1, q, cc, ⟨⟨⟨hg, hq1⟩, hq⟩, -⟩, rfl⟩ := mem_rel2.mp ht1
    simp only at ht2
    have h1 : (cc * Mv w p + (g * p + q1)) % Mv w p = g * p + q1 := radix_mod (idx_lt hg hq1)
    rw [ht2] at h1
    exact Finset.mem_image.mpr ⟨q, Finset.mem_range.mpr hq, by rw [h1, ht2]⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range z).card := Finset.card_image_le
    _ = z := Finset.card_range _

omit [NeZero w] in
lemma out3 (y : ℕ) : ((rel w k p z 3).filter (fun t => t.1 = y)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro t ht t' ht'
  obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht1', ht2'⟩ := Finset.mem_filter.mp ht'
  obtain ⟨c, s, ⟨-, hs⟩, rfl⟩ := mem_rel3.mp ht1
  obtain ⟨c', s', ⟨-, hs'⟩, rfl⟩ := mem_rel3.mp ht1'
  simp only at ht2 ht2'
  obtain ⟨h1, h2⟩ := radix_inj (a := c) (a' := c') hs hs' (by omega)
  rw [h1, h2]

omit [NeZero w] in
lemma in4 (y : ℕ) : ((rel w k p z 3).filter (fun t => t.2 = y)).card ≤ Mv w p := by
  have hsub : (rel w k p z 3).filter (fun t => t.2 = y) ⊆
      (range (Mv w p)).image (fun s => (y * Mv w p + s, y)) := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
    obtain ⟨c, s, ⟨-, hs⟩, rfl⟩ := mem_rel3.mp ht1
    simp only at ht2
    exact Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs, by rw [ht2]⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range (Mv w p)).card := Finset.card_image_le
    _ = Mv w p := Finset.card_range _

omit [NeZero w] in
lemma out4 (y : ℕ) : ((rel w k p z 4).filter (fun t => t.1 = y)).card ≤ k := by
  have hsub : (rel w k p z 4).filter (fun t => t.1 = y) ⊆
      (range k).image (fun i => (y, i * r k p z)) := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
    obtain ⟨c, i, ⟨-, hi⟩, rfl⟩ := mem_rel4.mp ht1
    simp only at ht2
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, by rw [ht2]⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range k).card := Finset.card_image_le
    _ = k := Finset.card_range _

omit [NeZero w] in
lemma in5 (y : ℕ) : ((rel w k p z 4).filter (fun t => t.2 = y)).card ≤ w := by
  have hsub : (rel w k p z 4).filter (fun t => t.2 = y) ⊆
      (range w).image (fun cc => (cc, y)) := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
    obtain ⟨c, i, ⟨hc, -⟩, rfl⟩ := mem_rel4.mp ht1
    simp only at ht2
    exact Finset.mem_image.mpr ⟨c, Finset.mem_range.mpr hc, by rw [ht2]⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range w).card := Finset.card_image_le
    _ = w := Finset.card_range _

omit [NeZero w] in
lemma out5 (y : ℕ) : ((rel w k p z 5).filter (fun t => t.1 = y)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro t ht t' ht'
  obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht1', ht2'⟩ := Finset.mem_filter.mp ht'
  obtain ⟨i, u, ⟨-, hu⟩, rfl⟩ := mem_rel5.mp ht1
  obtain ⟨i', u', ⟨-, hu'⟩, rfl⟩ := mem_rel5.mp ht1'
  simp only at ht2 ht2'
  obtain ⟨h1, h2⟩ := radix_inj (a := i) (a' := i') hu hu' (by omega)
  rw [h1, h2]

/-- With `z ≥ w^2`, every wedge outside the walkers' domain has local degree at most `r`. -/
theorem localDeg_le (hz : w * w ≤ z) (hp : 1 ≤ p) {v : ℕ} (hv : v % 6 ≠ 0) (a b : Fin w) :
    (graph w k p z).localDeg v a b ≤ r k p z := by
  have hin : ((graph w k p z).inRun v a).card ≤ (graph w k p z).indeg v := by
    rw [← (graph w k p z).sum_card_inRun v]
    exact Finset.single_le_sum (f := fun c => ((graph w k p z).inRun v c).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  have hout : ((graph w k p z).outRun v b).card ≤ (graph w k p z).outdeg v := by
    rw [← (graph w k p z).sum_card_outRun v]
    exact Finset.single_le_sum (f := fun c => ((graph w k p z).outRun v c).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
  rw [indeg_eq] at hin
  rw [outdeg_eq] at hout
  have hw := NeZero.pos w
  have hww : w ≤ w * w := Nat.le_mul_self w
  have hpz : z ≤ p * z := Nat.le_mul_of_pos_left z hp
  have hMv : Mv w p ≤ p * z := by
    unfold Mv
    rw [Nat.mul_comm p z]
    exact Nat.mul_le_mul_right p hz
  have hr : r k p z = k + p * z + 1 := rfl
  unfold ChainGraph.localDeg
  have h6 : v % 6 = 1 ∨ v % 6 = 2 ∨ v % 6 = 3 ∨ v % 6 = 4 ∨ v % 6 = 5 := by omega
  rcases h6 with h | h | h | h | h <;> rw [h] at hin hout <;>
    simp only [Nat.reduceAdd, Nat.reduceMod] at hin hout
  · have h1 := in1 (w := w) (k := k) (p := p) (z := z) (v / 6)
    have h2 := out1 (k := k) (p := p) (z := z) h b
    omega
  · have h1 := in2 (w := w) (k := k) (p := p) (z := z) (v / 6)
    have h2 := out2 (w := w) (k := k) (p := p) (z := z) (v / 6)
    omega
  · have h1 := in3 (w := w) (k := k) (p := p) (z := z) (v / 6)
    have h2 := out3 (w := w) (k := k) (p := p) (z := z) (v / 6)
    omega
  · have h1 := in4 (w := w) (k := k) (p := p) (z := z) (v / 6)
    have h2 := out4 (w := w) (k := k) (p := p) (z := z) (v / 6)
    omega
  · have h1 := in5 (w := w) (k := k) (p := p) (z := z) (v / 6)
    have h2 := out5 (w := w) (k := k) (p := p) (z := z) (v / 6)
    omega

end Degrees

/-- The walker wedges: `k` walkers, one wedge per out-chain. -/
def walkers (w k : ℕ) [NeZero w] : Finset (ℕ × Fin w × Fin w) :=
  (range k ×ˢ range w).image (fun x => walkerWedge x.1 x.2)

/-- R11, exactly: with `z ≥ w^2`, in any order of a set `H` of wedges holding the walker wedges,
non-increasing in local degree, the walker wedges pay exactly `k w (w^2 r_u + w^2 p)` third
steps, that is `k w^3 r_u (1 + 1 / z)`. -/
theorem third_in_order_eq {w k p z : ℕ} [NeZero w] [NeZero z] (hz : w * w ≤ z) (hp : 1 ≤ p)
    (H : Finset (ℕ × Fin w × Fin w)) (pos : ℕ × Fin w × Fin w → ℕ) (hH : walkers w k ⊆ H)
    (hmono : ∀ q ∈ H, ∀ q' ∈ H, pos q < pos q' →
      (graph w k p z).localDeg q'.1 q'.2.1 q'.2.2 ≤ (graph w k p z).localDeg q.1 q.2.1 q.2.2) :
    ∑ q ∈ walkers w k, (graph w k p z).thirdSteps (H.filter (fun p' => pos p' < pos q)) q =
      k * w * (w * w * p * z + w * w * p) := by
  have hinj : Set.InjOn (fun x : ℕ × ℕ => walkerWedge (w := w) x.1 x.2)
      (range k ×ˢ range w : Finset (ℕ × ℕ)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [walkerWedge, Prod.mk.injEq] at hxy
    obtain ⟨h1, -, h3⟩ := hxy
    exact Prod.ext (by omega) (ClosedWalker.fin_inj hx.2 hy.2 h3)
  have hconst : ∀ x ∈ range k ×ˢ range w,
      (graph w k p z).thirdSteps (H.filter (fun p' => pos p' < pos (walkerWedge x.1 x.2)))
        (walkerWedge x.1 x.2) = w * w * p * z + w * w * p := by
    intro x hx
    have hmem : walkerWedge x.1 x.2 ∈ walkers w k := Finset.mem_image.mpr ⟨x, hx, rfl⟩
    simp only [Finset.mem_product, Finset.mem_range] at hx
    apply third_walker_eq _ hx.1 hx.2
    intro q hq
    obtain ⟨hqH, hqpos⟩ := Finset.mem_filter.mp hq
    have h1 := hmono q hqH _ (hH hmem) hqpos
    have h1' : (graph w k p z).localDeg (6 * x.1) (ClosedWalker.fin w 0)
        (ClosedWalker.fin w x.2) ≤ (graph w k p z).localDeg q.1 q.2.1 q.2.2 := h1
    rw [localDeg_walker hx.1 hx.2] at h1'
    by_contra hne
    have h3 := localDeg_le (k := k) hz hp hne q.2.1 q.2.2
    omega
  unfold walkers
  rw [Finset.sum_image hinj, Finset.sum_congr rfl hconst, Finset.sum_const,
    Finset.card_product, Finset.card_range, Finset.card_range, smul_eq_mul]

/-! ### The doc's instance: `r_u = k = m w^2`, `z = w^2` -/

/-- With `r_u = k = m w^2` and `z = w^2`, the walker wedges pay `(w^3 + w) k^2` third steps. -/
theorem doc_third {w m : ℕ} [NeZero w] [NeZero m] (H : Finset (ℕ × Fin w × Fin w))
    (pos : ℕ × Fin w × Fin w → ℕ) (hH : walkers w (m * (w * w)) ⊆ H)
    (hmono : ∀ q ∈ H, ∀ q' ∈ H, pos q < pos q' →
      (graph w (m * (w * w)) m (w * w)).localDeg q'.1 q'.2.1 q'.2.2 ≤
        (graph w (m * (w * w)) m (w * w)).localDeg q.1 q.2.1 q.2.2) :
    ∑ q ∈ walkers w (m * (w * w)),
      (graph w (m * (w * w)) m (w * w)).thirdSteps (H.filter (fun p' => pos p' < pos q)) q =
        (w ^ 3 + w) * (m * (w * w)) ^ 2 := by
  rw [third_in_order_eq le_rfl (NeZero.pos m) H pos hH hmono]
  ring

/-- With `r_u = k = m w^2` and `z = w^2`, `N = 2 k^2 + k (w^3 + w^2 + 3 w + 1)`. -/
theorem doc_N {w m : ℕ} [NeZero w] : (graph w (m * (w * w)) m (w * w)).E.card =
    2 * (m * (w * w)) ^ 2 + m * (w * w) * (w ^ 3 + w ^ 2 + 3 * w + 1) := by
  rw [card_N]
  ring

/-- The third steps' ratio to `w^2 N`, `(w^3 + w) k^2 / (w^2 (2 k^2 + k (w^3 + w^2 + 3 w + 1)))`,
tends to `(w + 1 / w) / 2` as `k = m w^2` grows. -/
theorem tendsto_doc {w : ℕ} (hw : 1 ≤ w) :
    Tendsto (fun m : ℕ => (((w ^ 3 + w) * (m * (w * w)) ^ 2 : ℕ) : ℝ) /
      ((w : ℝ) ^ 2 * ((2 * (m * (w * w)) ^ 2 + m * (w * w) * (w ^ 3 + w ^ 2 + 3 * w + 1) : ℕ) :
        ℝ))) atTop (𝓝 (((w : ℝ) + 1 / w) / 2)) := by
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have hk : Tendsto (fun m : ℕ => ((m : ℝ) * (w * w))) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  have hck : Tendsto (fun m : ℕ => ((w : ℝ) ^ 3 + w ^ 2 + 3 * w + 1) / ((m : ℝ) * (w * w)))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hk
  have h := (((tendsto_const_nhds (x := (2 : ℝ))).add hck).inv₀ (by norm_num)).const_mul
    (((w : ℝ) ^ 3 + w) / w ^ 2)
  have hval : ((w : ℝ) ^ 3 + w) / w ^ 2 * (2 + 0)⁻¹ = ((w : ℝ) + 1 / w) / 2 := by
    field_simp
    ring
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hk0 : (0 : ℝ) < (m : ℝ) * (w * w) := by positivity
  push_cast
  field_simp

/-- At `k = w^3` the ratio lies between `w / 3 - 1 / 9` and `w / 3`. -/
theorem near_third_at_cube {w : ℕ} (hw : 1 ≤ w) :
    (w : ℝ) / 3 - 1 / 9 ≤ (((w ^ 3 + w) * (w * (w * w)) ^ 2 : ℕ) : ℝ) /
        ((w : ℝ) ^ 2 * ((2 * (w * (w * w)) ^ 2 + w * (w * w) * (w ^ 3 + w ^ 2 + 3 * w + 1) : ℕ) :
          ℝ)) ∧
      (((w ^ 3 + w) * (w * (w * w)) ^ 2 : ℕ) : ℝ) /
        ((w : ℝ) ^ 2 * ((2 * (w * (w * w)) ^ 2 + w * (w * w) * (w ^ 3 + w ^ 2 + 3 * w + 1) : ℕ) :
          ℝ)) ≤ (w : ℝ) / 3 := by
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hw0 : (0 : ℝ) < w := by linarith
  push_cast
  have hden : (0 : ℝ) < (w : ℝ) ^ 2 * (2 * ((w : ℝ) * (w * w)) ^ 2 +
      (w : ℝ) * (w * w) * ((w : ℝ) ^ 3 + w ^ 2 + 3 * w + 1)) := by positivity
  constructor
  · rw [le_div_iff₀ hden]
    nlinarith [pow_pos hw0 5, pow_pos hw0 7]
  · rw [div_le_iff₀ hden]
    nlinarith [pow_pos hw0 6, pow_pos hw0 8]

end FanExact

end BaseMonoidLattice
