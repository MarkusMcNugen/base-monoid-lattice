/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.MergedWalker

/-!
# R12's meeting states, exactly

`docs/MULTI_BASE_LATTICE.md`, refutation R12, on `merged_walker_instance(w, k, r_u)` of
`tools/multi_base/multi_base_hexagon_probe.py` with `r_u = u`, its chain cover stated directly:
`k` walkers with in-runs of `k + u + 1` step to `w` values `y1`; `y1 = b` runs in chain `c` over
the `u` values `y2 = (c w + b) u + t`, each going, in chain `b`, to the meeting value `c u + t`, so
every `y1` reaches the same `w u` meeting values; meeting value `s` goes to `x4 = s / u`, which
reaches the first value of every walker's in-run. Once `w ≤ k + u` every walker wedge has the
highest local degree (`localDeg_walker`, `localDeg_le`), so in any order non-increasing in local
degree only walker wedges are done before a walker wedge, and each meets exactly the `w u`
meeting values (`meetVals_walker_eq`): `k w^2 u` meeting values over all (`meet_in_order_eq`),
against `N = 2 w k + 2 w^2 u + w u + k^2 + k u + k` (`card_N`). With `k = u = n` that is
`w^2 n^2` against `N = 2 n^2 + n (2 w^2 + 3 w + 1)`, whose ratio to `w N` tends to `w / 2`
(`tendsto_doc`).
-/

@[expose] public section

open Finset Filter Topology

namespace BaseMonoidLattice

namespace MergedExact

open SixDomains

/-- A walker's in-run, `k + u + 1`. -/
def r (k u : ℕ) : ℕ := k + u + 1

/-- Relation `i` of the merged walker family with `k` walkers and `u` values `y2` per `y1` and
chain. -/
def rel (w k u : ℕ) : ℕ → Finset (ℕ × ℕ)
  | 0 => range k ×ˢ range w
  | 1 => ((range w ×ˢ range w) ×ˢ range u).image
      (fun x => (x.1.1, (x.1.2 * w + x.1.1) * u + x.2))
  | 2 => ((range w ×ˢ range w) ×ˢ range u).image
      (fun x => ((x.1.2 * w + x.1.1) * u + x.2, x.1.2 * u + x.2))
  | 3 => (range w ×ˢ range u).image (fun x => (x.1 * u + x.2, x.1))
  | 4 => (range w ×ˢ range k).image (fun x => (x.1, x.2 * r k u))
  | 5 => (range k ×ˢ range (r k u)).image (fun x => (x.1 * r k u + x.2, x.1))
  | _ => ∅

lemma mem_rel0 {w k u : ℕ} {t : ℕ × ℕ} : t ∈ rel w k u 0 ↔ t.1 < k ∧ t.2 < w := by
  simp only [rel, Finset.mem_product, Finset.mem_range]

lemma mem_rel1 {w k u : ℕ} {t : ℕ × ℕ} : t ∈ rel w k u 1 ↔
    ∃ a b c, ((a < w ∧ b < w) ∧ c < u) ∧ (a, (b * w + a) * u + c) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel2 {w k u : ℕ} {t : ℕ × ℕ} : t ∈ rel w k u 2 ↔
    ∃ a b c, ((a < w ∧ b < w) ∧ c < u) ∧ ((b * w + a) * u + c, b * u + c) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel3 {w k u : ℕ} {t : ℕ × ℕ} : t ∈ rel w k u 3 ↔
    ∃ a b, (a < w ∧ b < u) ∧ (a * u + b, a) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel4 {w k u : ℕ} {t : ℕ × ℕ} : t ∈ rel w k u 4 ↔
    ∃ a b, (a < w ∧ b < k) ∧ (a, b * r k u) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel5 {w k u : ℕ} {t : ℕ × ℕ} : t ∈ rel w k u 5 ↔
    ∃ a b, (a < k ∧ b < r k u) ∧ (a * r k u + b, a) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma r_pos {k u : ℕ} : 0 < r k u := by
  unfold r
  omega

/-- The chains: relation 0 by the column `b`, relation 1 by `c`, relation 2 by `b`, relation 4
by the hub, the others one chain. -/
def ch (w u : ℕ) [NeZero w] : ℕ → ℕ × ℕ → Fin w
  | 0, t => ClosedWalker.fin w t.2
  | 1, t => ClosedWalker.fin w (t.2 / u / w)
  | 2, t => ClosedWalker.fin w (t.1 / u % w)
  | 4, t => ClosedWalker.fin w t.1
  | _, _ => ClosedWalker.fin w 0

lemma ch_rel1 {w u : ℕ} [NeZero w] {a b c : ℕ} (ha : a < w) (hc : c < u) :
    ch w u 1 (a, (b * w + a) * u + c) = ClosedWalker.fin w b := by
  simp only [ch]
  rw [radix_div hc, radix_div ha]

lemma ch_rel2 {w u : ℕ} [NeZero w] {a b c y : ℕ} (ha : a < w) (hc : c < u) :
    ch w u 2 ((b * w + a) * u + c, y) = ClosedWalker.fin w a := by
  simp only [ch]
  rw [radix_div hc, radix_mod ha]

lemma ch_chain (w k u : ℕ) [NeZero w] :
    ∀ i < 6, ∀ t ∈ rel w k u i, ∀ t' ∈ rel w k u i, ch w u i t = ch w u i t' →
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
  · obtain ⟨a, c, v, ⟨⟨ha, hc⟩, hv⟩, rfl⟩ := mem_rel1.mp ht
    obtain ⟨a', c', v', ⟨⟨ha', hc'⟩, hv'⟩, rfl⟩ := mem_rel1.mp ht'
    rw [ch_rel1 ha hv, ch_rel1 ha' hv'] at h
    have hcc := ClosedWalker.fin_inj hc hc' h
    subst hcc
    dsimp only
    rcases lt_trichotomy a a' with h1 | rfl | h1
    · have e1 : c * w + a < c * w + a' := by omega
      exact Or.inl ⟨h1.le, (radix_lt (b' := v') hv e1).le⟩
    · rcases le_total v v' with h2 | h2
      · exact Or.inl ⟨le_refl _, by omega⟩
      · exact Or.inr ⟨le_refl _, by omega⟩
    · have e1 : c * w + a' < c * w + a := by omega
      exact Or.inr ⟨h1.le, (radix_lt (b' := v) hv' e1).le⟩
  · obtain ⟨a, c, v, ⟨⟨ha, hc⟩, hv⟩, rfl⟩ := mem_rel2.mp ht
    obtain ⟨a', c', v', ⟨⟨ha', hc'⟩, hv'⟩, rfl⟩ := mem_rel2.mp ht'
    rw [ch_rel2 ha hv, ch_rel2 ha' hv'] at h
    have haa := ClosedWalker.fin_inj ha ha' h
    subst haa
    dsimp only
    rcases lt_trichotomy c c' with h1 | rfl | h1
    · have e1 : c * w + a < c' * w + a := by
        have := Nat.mul_le_mul_right w (Nat.succ_le_of_lt h1)
        rw [Nat.succ_mul] at this
        omega
      exact Or.inl ⟨(radix_lt (b' := v') hv e1).le, (radix_lt (b' := v') hv h1).le⟩
    · rcases le_total v v' with h2 | h2
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
    · have e1 : c' * w + a < c * w + a := by
        have := Nat.mul_le_mul_right w (Nat.succ_le_of_lt h1)
        rw [Nat.succ_mul] at this
        omega
      exact Or.inr ⟨(radix_lt (b' := v) hv' e1).le, (radix_lt (b' := v) hv' h1).le⟩
  · obtain ⟨c, v, ⟨-, hv⟩, rfl⟩ := mem_rel3.mp ht
    obtain ⟨c', v', ⟨-, hv'⟩, rfl⟩ := mem_rel3.mp ht'
    dsimp only
    rcases lt_trichotomy c c' with h1 | rfl | h1
    · exact Or.inl ⟨(radix_lt (b' := v') hv h1).le, h1.le⟩
    · omega
    · exact Or.inr ⟨(radix_lt (b' := v) hv' h1).le, h1.le⟩
  · obtain ⟨c, j, ⟨hc, -⟩, rfl⟩ := mem_rel4.mp ht
    obtain ⟨c', j', ⟨hc', -⟩, rfl⟩ := mem_rel4.mp ht'
    have hcc := ClosedWalker.fin_inj hc hc' h
    subst hcc
    dsimp only
    rcases le_total j j' with h1 | h1
    · exact Or.inl ⟨le_refl _, Nat.mul_le_mul_right _ h1⟩
    · exact Or.inr ⟨le_refl _, Nat.mul_le_mul_right _ h1⟩
  · obtain ⟨j, v, ⟨-, hv⟩, rfl⟩ := mem_rel5.mp ht
    obtain ⟨j', v', ⟨-, hv'⟩, rfl⟩ := mem_rel5.mp ht'
    dsimp only
    rcases lt_trichotomy j j' with h1 | rfl | h1
    · exact Or.inl ⟨(radix_lt (b' := v') hv h1).le, h1.le⟩
    · omega
    · exact Or.inr ⟨(radix_lt (b' := v) hv' h1).le, h1.le⟩

/-- The merged walker family as a chain graph with `w` chains. -/
abbrev graph (w k u : ℕ) [NeZero w] : ChainGraph ℕ ℕ w :=
  SixDomains.graph (ch w u) (ch_chain w k u)

/-- `N = 2 w k + 2 w^2 u + w u + k^2 + k u + k`. -/
theorem card_N {w k u : ℕ} [NeZero w] : (graph w k u).E.card =
    2 * (w * k) + 2 * (w ^ 2 * u) + w * u + k * (k + u + 1) := by
  change (E (rel w k u)).card = _
  rw [card_E]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  have hw := NeZero.pos w
  have hr := r_pos (k := k) (u := u)
  have c0 : (rel w k u 0).card = k * w := by
    simp only [rel]
    rw [Finset.card_product, Finset.card_range, Finset.card_range]
  have c1 : (rel w k u 1).card = w * w * u := by
    simp only [rel]
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_product,
      Finset.card_range, Finset.card_range]
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := radix_inj (a := x.1.2 * w + x.1.1) (a' := y.1.2 * w + y.1.1)
      hx.2 hy.2 hxy.2
    have h3 := hxy.1
    have h4 : x.1.2 = y.1.2 := Nat.eq_of_mul_eq_mul_right hw (by omega)
    exact Prod.ext (Prod.ext h3 h4) h2
  have c2 : (rel w k u 2).card = w * w * u := by
    simp only [rel]
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_product,
      Finset.card_range, Finset.card_range]
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := radix_inj (a := x.1.2 * w + x.1.1) (a' := y.1.2 * w + y.1.1)
      hx.2 hy.2 hxy.1
    obtain ⟨h3, h4⟩ := radix_inj (a := x.1.2) (a' := y.1.2) hx.1.1 hy.1.1 h1
    exact Prod.ext (Prod.ext h4 h3) h2
  have c3 : (rel w k u 3).card = w * u := by
    simp only [rel]
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    have h1 := hxy.2
    rw [h1] at hxy
    exact Prod.ext h1 (by omega)
  have c4 : (rel w k u 4).card = w * k := by
    simp only [rel]
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    exact Prod.ext hxy.1 (Nat.eq_of_mul_eq_mul_right hr hxy.2)
  have c5 : (rel w k u 5).card = k * r k u := by
    simp only [rel]
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    have h1 := hxy.2
    rw [h1] at hxy
    exact Prod.ext h1 (by omega)
  rw [c0, c1, c2, c3, c4, c5]
  unfold r
  ring

section Tuples

variable {w k u : ℕ} [NeZero w]

lemma t0 {i b : ℕ} (hi : i < k) (hb : b < w) : (6 * i, 6 * b + 1) ∈ (graph w k u).E := by
  change _ ∈ E (rel w k u)
  simpa using mem_E_of (R := rel w k u) (i := 0) (a := i) (b := b) (by norm_num)
    (mem_rel0.mpr ⟨hi, hb⟩)

lemma t1 {b c v : ℕ} (hb : b < w) (hc : c < w) (hv : v < u) :
    (6 * b + 1, 6 * ((c * w + b) * u + v) + 2) ∈ (graph w k u).E := by
  change _ ∈ E (rel w k u)
  simpa using mem_E_of (R := rel w k u) (i := 1) (a := b) (b := (c * w + b) * u + v)
    (by norm_num) (mem_rel1.mpr ⟨b, c, v, ⟨⟨hb, hc⟩, hv⟩, rfl⟩)

lemma t2 {b c v : ℕ} (hb : b < w) (hc : c < w) (hv : v < u) :
    (6 * ((c * w + b) * u + v) + 2, 6 * (c * u + v) + 3) ∈ (graph w k u).E := by
  change _ ∈ E (rel w k u)
  simpa using mem_E_of (R := rel w k u) (i := 2) (a := (c * w + b) * u + v) (b := c * u + v)
    (by norm_num) (mem_rel2.mpr ⟨b, c, v, ⟨⟨hb, hc⟩, hv⟩, rfl⟩)

lemma t3 {c v : ℕ} (hc : c < w) (hv : v < u) :
    (6 * (c * u + v) + 3, 6 * c + 4) ∈ (graph w k u).E := by
  change _ ∈ E (rel w k u)
  simpa using mem_E_of (R := rel w k u) (i := 3) (a := c * u + v) (b := c) (by norm_num)
    (mem_rel3.mpr ⟨c, v, ⟨hc, hv⟩, rfl⟩)

lemma t4 {c i : ℕ} (hc : c < w) (hi : i < k) :
    (6 * c + 4, 6 * (i * r k u) + 5) ∈ (graph w k u).E := by
  change _ ∈ E (rel w k u)
  simpa using mem_E_of (R := rel w k u) (i := 4) (a := c) (b := i * r k u) (by norm_num)
    (mem_rel4.mpr ⟨c, i, ⟨hc, hi⟩, rfl⟩)

lemma t5 {i v : ℕ} (hi : i < k) (hv : v < r k u) :
    (6 * (i * r k u + v) + 5, 6 * i) ∈ (graph w k u).E := by
  change _ ∈ E (rel w k u)
  simpa using mem_E_of (R := rel w k u) (i := 5) (a := i * r k u + v) (b := i) (by norm_num)
    (mem_rel5.mpr ⟨i, v, ⟨hi, hv⟩, rfl⟩)

lemma k0 (i b : ℕ) : (graph w k u).chainOf (6 * i, 6 * b + 1) = ClosedWalker.fin w b := by
  rw [chainOf_eq]
  have h1 : 6 * i % 6 = 0 := by omega
  have h3 : (6 * b + 1) / 6 = b := by omega
  simp only [h1, h3]
  rfl

lemma k1 {b c v : ℕ} (hb : b < w) (hv : v < u) :
    (graph w k u).chainOf (6 * b + 1, 6 * ((c * w + b) * u + v) + 2) = ClosedWalker.fin w c := by
  rw [chainOf_eq]
  have h1 : (6 * b + 1) % 6 = 1 := by omega
  have h2 : (6 * b + 1) / 6 = b := by omega
  have h3 : (6 * ((c * w + b) * u + v) + 2) / 6 = (c * w + b) * u + v := by omega
  simp only [h1, h2, h3]
  exact ch_rel1 hb hv

lemma k2 {b c v : ℕ} (hb : b < w) (hv : v < u) :
    (graph w k u).chainOf (6 * ((c * w + b) * u + v) + 2, 6 * (c * u + v) + 3) =
      ClosedWalker.fin w b := by
  rw [chainOf_eq]
  have h1 : (6 * ((c * w + b) * u + v) + 2) % 6 = 2 := by omega
  have h2 : (6 * ((c * w + b) * u + v) + 2) / 6 = (c * w + b) * u + v := by omega
  simp only [h1, h2]
  exact ch_rel2 hb hv

lemma k3 (s c : ℕ) : (graph w k u).chainOf (6 * s + 3, 6 * c + 4) = ClosedWalker.fin w 0 := by
  rw [chainOf_eq]
  have h1 : (6 * s + 3) % 6 = 3 := by omega
  simp only [h1]
  rfl

lemma k4 (c y : ℕ) : (graph w k u).chainOf (6 * c + 4, 6 * y + 5) = ClosedWalker.fin w c := by
  rw [chainOf_eq]
  have h1 : (6 * c + 4) % 6 = 4 := by omega
  have h2 : (6 * c + 4) / 6 = c := by omega
  simp only [h1, h2]
  rfl

lemma k5 (y i : ℕ) : (graph w k u).chainOf (6 * y + 5, 6 * i) = ClosedWalker.fin w 0 := by
  rw [chainOf_eq]
  have h1 : (6 * y + 5) % 6 = 5 := by omega
  simp only [h1]
  rfl

end Tuples

/-- The walker wedge of walker `i` and out-chain `b`. -/
abbrev walkerWedge {w : ℕ} [NeZero w] (i b : ℕ) : ℕ × Fin w × Fin w :=
  (6 * i, ClosedWalker.fin w 0, ClosedWalker.fin w b)

/-- The meeting values, `6 s + 3` for `s < w u`. -/
def meets (w u : ℕ) : Finset ℕ := (range (w * u)).image (fun s => 6 * s + 3)

lemma card_meets (w u : ℕ) : (meets w u).card = w * u := by
  unfold meets
  rw [Finset.card_image_of_injective, Finset.card_range]
  intro a b h
  simp only at h
  omega

section Walks

variable {w k u : ℕ} [NeZero w] {D : Finset (ℕ × Fin w × Fin w)} (hD : ∀ q ∈ D, q.1 % 6 = 0)
  {i b : ℕ} (hi : i < k) (hb : b < w)

include hi hb in
lemma outRun_walker :
    (graph w k u).outRun (6 * i) (ClosedWalker.fin w b) = {6 * b + 1} := by
  ext y
  rw [(graph w k u).mem_outRun, Finset.mem_singleton]
  constructor
  · rintro ⟨hE, hc⟩
    have hd := decode (R := rel w k u) hE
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

include hi in
lemma inRun_walker :
    (graph w k u).inRun (6 * i) (ClosedWalker.fin w 0) =
      (range (r k u)).image (fun v => 6 * (i * r k u + v) + 5) := by
  ext y
  rw [(graph w k u).mem_inRun, Finset.mem_image]
  constructor
  · rintro ⟨hE, -⟩
    have hd := decode (R := rel w k u) hE
    have ha : y % 6 = 5 := by omega
    have h2 : 6 * i / 6 = i := by omega
    rw [ha, h2] at hd
    obtain ⟨x, v, ⟨-, hv⟩, h⟩ := mem_rel5.mp hd.1
    have h3 : x * r k u + v = y / 6 := congrArg Prod.fst h
    have h4 : x = i := congrArg Prod.snd h
    rw [h4] at h3
    refine ⟨v, Finset.mem_range.mpr hv, ?_⟩
    omega
  · rintro ⟨v, hv, rfl⟩
    exact ⟨t5 hi (Finset.mem_range.mp hv), k5 _ _⟩

include hi hb in
/-- A walker wedge has local degree `r + 1`. -/
lemma localDeg_walker :
    (graph w k u).localDeg (6 * i) (ClosedWalker.fin w 0) (ClosedWalker.fin w b) =
      r k u + 1 := by
  have hinj : Function.Injective (fun v : ℕ => 6 * (i * r k u + v) + 5) := by
    intro a a' h
    have h' : 6 * (i * r k u + a) + 5 = 6 * (i * r k u + a') + 5 := h
    omega
  unfold ChainGraph.localDeg
  rw [inRun_walker hi, outRun_walker hi hb, Finset.card_image_of_injective _ hinj,
    Finset.card_range, Finset.card_singleton]

include hD hi hb in
/-- Each walker wedge meets every meeting value `c u + v`. -/
lemma walk_meet {c v : ℕ} (hc : c < w) (hv : v < u) :
    6 * (c * u + v) + 3 ∈ (graph w k u).meetVals D (walkerWedge i b) := by
  have f1 : (6 * b + 1, ClosedWalker.fin w b) ∈ (graph w k u).wf1 (walkerWedge i b) := by
    unfold ChainGraph.wf1
    exact Finset.mem_image.mpr ⟨6 * b + 1, (graph w k u).mem_outRun.mpr ⟨t0 hi hb, k0 i b⟩, rfl⟩
  have f2 : (6 * ((c * w + b) * u + v) + 2, ClosedWalker.fin w c) ∈
      (graph w k u).wf2 D (walkerWedge i b) := by
    unfold ChainGraph.wf2
    rw [ChainGraph.mem_fstep]
    exact ⟨_, f1, t1 hb hc hv, k1 hb hv, ClosedWalker.notDone hD (by omega) _ _⟩
  have f3 : (6 * (c * u + v) + 3, ClosedWalker.fin w b) ∈
      (graph w k u).wf3 D (walkerWedge i b) := by
    unfold ChainGraph.wf3
    rw [ChainGraph.mem_fstep]
    exact ⟨_, f2, t2 hb hc hv, k2 hb hv, ClosedWalker.notDone hD (by omega) _ _⟩
  have b1 : (6 * (i * r k u) + 5, ClosedWalker.fin w 0) ∈
      (graph w k u).wb1 (walkerWedge i b) := by
    unfold ChainGraph.wb1
    refine Finset.mem_image.mpr ⟨_, (graph w k u).mem_inRun.mpr ⟨?_, k5 _ _⟩, rfl⟩
    simpa using t5 (w := w) hi (r_pos (k := k) (u := u))
  have b2 : (6 * c + 4, ClosedWalker.fin w c) ∈ (graph w k u).wb2 D (walkerWedge i b) := by
    unfold ChainGraph.wb2
    rw [ChainGraph.mem_bstep]
    exact ⟨_, b1, t4 hc hi, k4 _ _, ClosedWalker.notDone hD (by omega) _ _⟩
  have b3 : (6 * (c * u + v) + 3, ClosedWalker.fin w 0) ∈
      (graph w k u).wb3 D (walkerWedge i b) := by
    unfold ChainGraph.wb3
    rw [ChainGraph.mem_bstep]
    exact ⟨_, b2, t3 hc hv, k3 _ _, ClosedWalker.notDone hD (by omega) _ _⟩
  exact Finset.mem_image.mpr ⟨_, ChainGraph.mem_products f3 b3
    (ClosedWalker.notDone hD (by omega) _ _), rfl⟩

include hi hb in
/-- A walker wedge's meeting values are meeting values of the family. -/
lemma meetVals_sub : (graph w k u).meetVals D (walkerWedge i b) ⊆ meets w u := by
  intro y hy
  obtain ⟨⟨y', c, c'⟩, hp, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨⟨f, bk⟩, hfb, he⟩ := Finset.mem_image.mp hp
  obtain ⟨hfb', hfb1, -⟩ := Finset.mem_filter.mp hfb
  obtain ⟨hf, -⟩ := Finset.mem_product.mp hfb'
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, -, -⟩ := he
  unfold ChainGraph.wf3 at hf
  obtain ⟨s, hs, hE, -, -⟩ := ChainGraph.mem_fstep.mp hf
  unfold ChainGraph.wf2 at hs
  obtain ⟨s0, hs0, hE0, -, -⟩ := ChainGraph.mem_fstep.mp hs
  unfold ChainGraph.wf1 at hs0
  obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp hs0
  rw [outRun_walker hi hb, Finset.mem_singleton] at hy0
  subst hy0
  dsimp only at hE0 hE ⊢
  have hd0 := decode (R := rel w k u) hE0
  have hs2 : s.1 % 6 = 2 := by omega
  have hd := decode (R := rel w k u) hE
  rw [hs2] at hd
  obtain ⟨a, c1, v, ⟨⟨-, hc1⟩, hv⟩, h⟩ := mem_rel2.mp hd.1
  have h1 : c1 * u + v = f.1 / 6 := congrArg Prod.snd h
  have hf3 : f.1 % 6 = 3 := by omega
  have hlt : c1 * u + v < w * u := by
    calc c1 * u + v < c1 * u + u := by omega
      _ = (c1 + 1) * u := by ring
      _ ≤ w * u := Nat.mul_le_mul_right u hc1
  exact Finset.mem_image.mpr ⟨c1 * u + v, Finset.mem_range.mpr hlt, by omega⟩

include hD hi hb in
/-- Each walker wedge meets exactly the `w u` meeting values. -/
theorem meetVals_walker_eq : (graph w k u).meetVals D (walkerWedge i b) = meets w u := by
  apply Finset.Subset.antisymm (meetVals_sub hi hb)
  intro y hy
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hy
  rw [Finset.mem_range] at hs
  have hu : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h0 | h0
    · rw [h0, Nat.mul_zero] at hs
      omega
    · exact h0
  have hc : s / u < w := (Nat.div_lt_iff_lt_mul hu).mpr hs
  have e : s = s / u * u + s % u := (Nat.div_add_mod' s u).symm
  rw [e]
  exact walk_meet hD hi hb hc (Nat.mod_lt _ hu)

end Walks

/-! ### Only walker wedges come before a walker wedge -/

section Degrees

variable {w k u : ℕ} [NeZero w]

omit [NeZero w] in
lemma in1 (y : ℕ) : ((rel w k u 0).filter (fun t => t.2 = y)).card ≤ k := by
  have hsub : (rel w k u 0).filter (fun t => t.2 = y) ⊆ (range k).image (fun i => (i, y)) := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
    obtain ⟨hi, -⟩ := mem_rel0.mp ht1
    exact Finset.mem_image.mpr ⟨t.1, Finset.mem_range.mpr hi, Prod.ext rfl ht2.symm⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range k).card := Finset.card_image_le
    _ = k := Finset.card_range _

lemma out1 {v : ℕ} (hv : v % 6 = 1) (c : Fin w) : ((graph w k u).outRun v c).card ≤ u := by
  have hsub : (graph w k u).outRun v c ⊆ (range u).image
      (fun x => 6 * ((c.val * w + v / 6) * u + x) + 2) := by
    intro y hy
    obtain ⟨hE, hc⟩ := (graph w k u).mem_outRun.mp hy
    have hd := decode (R := rel w k u) hE
    rw [hv] at hd
    obtain ⟨a, c', t, ⟨⟨ha, hc'⟩, ht⟩, h⟩ := mem_rel1.mp hd.1
    have h1 : a = v / 6 := congrArg Prod.fst h
    have h2 : (c' * w + a) * u + t = y / 6 := congrArg Prod.snd h
    have hv' : v = 6 * a + 1 := by omega
    have hy' : y = 6 * ((c' * w + a) * u + t) + 2 := by omega
    rw [hv', hy', k1 ha ht] at hc
    have hcv : c.val = c' := by
      rw [← hc]
      simp only [ClosedWalker.fin]
      exact Nat.mod_eq_of_lt hc'
    refine Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr ht, ?_⟩
    rw [hcv, ← h1, hy']
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range u).card := Finset.card_image_le
    _ = u := Finset.card_range _

omit [NeZero w] in
lemma in2 (y : ℕ) : ((rel w k u 1).filter (fun t => t.2 = y)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro t ht t' ht'
  obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht1', ht2'⟩ := Finset.mem_filter.mp ht'
  obtain ⟨a, c, v, ⟨⟨ha, -⟩, hv⟩, rfl⟩ := mem_rel1.mp ht1
  obtain ⟨a', c', v', ⟨⟨ha', -⟩, hv'⟩, rfl⟩ := mem_rel1.mp ht1'
  simp only at ht2 ht2'
  obtain ⟨h1, h2⟩ := radix_inj (a := c * w + a) (a' := c' * w + a') hv hv' (by omega)
  obtain ⟨h3, h4⟩ := radix_inj (a := c) (a' := c') ha ha' h1
  rw [h3, h4, h2]

omit [NeZero w] in
lemma out2 (y : ℕ) : ((rel w k u 2).filter (fun t => t.1 = y)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro t ht t' ht'
  obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht1', ht2'⟩ := Finset.mem_filter.mp ht'
  obtain ⟨a, c, v, ⟨⟨ha, -⟩, hv⟩, rfl⟩ := mem_rel2.mp ht1
  obtain ⟨a', c', v', ⟨⟨ha', -⟩, hv'⟩, rfl⟩ := mem_rel2.mp ht1'
  simp only at ht2 ht2'
  obtain ⟨h1, h2⟩ := radix_inj (a := c * w + a) (a' := c' * w + a') hv hv' (by omega)
  obtain ⟨h3, h4⟩ := radix_inj (a := c) (a' := c') ha ha' h1
  rw [h3, h4, h2]

omit [NeZero w] in
lemma in3 (y : ℕ) : ((rel w k u 2).filter (fun t => t.2 = y)).card ≤ w := by
  have hsub : (rel w k u 2).filter (fun t => t.2 = y) ⊆
      (range w).image (fun a => ((y / u * w + a) * u + y % u, y)) := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
    obtain ⟨a, c, v, ⟨⟨ha, -⟩, hv⟩, rfl⟩ := mem_rel2.mp ht1
    simp only at ht2
    have h1 : (c * u + v) / u = c := radix_div hv
    have h2 : (c * u + v) % u = v := radix_mod hv
    rw [ht2] at h1 h2
    exact Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr ha, by rw [h1, h2, ht2]⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range w).card := Finset.card_image_le
    _ = w := Finset.card_range _

omit [NeZero w] in
lemma out3 (y : ℕ) : ((rel w k u 3).filter (fun t => t.1 = y)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro t ht t' ht'
  obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht1', ht2'⟩ := Finset.mem_filter.mp ht'
  obtain ⟨c, v, ⟨-, hv⟩, rfl⟩ := mem_rel3.mp ht1
  obtain ⟨c', v', ⟨-, hv'⟩, rfl⟩ := mem_rel3.mp ht1'
  simp only at ht2 ht2'
  obtain ⟨h1, h2⟩ := radix_inj (a := c) (a' := c') hv hv' (by omega)
  rw [h1, h2]

omit [NeZero w] in
lemma in4 (y : ℕ) : ((rel w k u 3).filter (fun t => t.2 = y)).card ≤ u := by
  have hsub : (rel w k u 3).filter (fun t => t.2 = y) ⊆
      (range u).image (fun v => (y * u + v, y)) := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
    obtain ⟨c, v, ⟨-, hv⟩, rfl⟩ := mem_rel3.mp ht1
    simp only at ht2
    exact Finset.mem_image.mpr ⟨v, Finset.mem_range.mpr hv, by rw [ht2]⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range u).card := Finset.card_image_le
    _ = u := Finset.card_range _

omit [NeZero w] in
lemma out4 (y : ℕ) : ((rel w k u 4).filter (fun t => t.1 = y)).card ≤ k := by
  have hsub : (rel w k u 4).filter (fun t => t.1 = y) ⊆
      (range k).image (fun i => (y, i * r k u)) := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
    obtain ⟨c, i, ⟨-, hi⟩, rfl⟩ := mem_rel4.mp ht1
    simp only at ht2
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, by rw [ht2]⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range k).card := Finset.card_image_le
    _ = k := Finset.card_range _

omit [NeZero w] in
lemma in5 (y : ℕ) : ((rel w k u 4).filter (fun t => t.2 = y)).card ≤ w := by
  have hsub : (rel w k u 4).filter (fun t => t.2 = y) ⊆
      (range w).image (fun c => (c, y)) := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
    obtain ⟨c, i, ⟨hc, -⟩, rfl⟩ := mem_rel4.mp ht1
    simp only at ht2
    exact Finset.mem_image.mpr ⟨c, Finset.mem_range.mpr hc, by rw [ht2]⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range w).card := Finset.card_image_le
    _ = w := Finset.card_range _

omit [NeZero w] in
lemma out5 (y : ℕ) : ((rel w k u 5).filter (fun t => t.1 = y)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro t ht t' ht'
  obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht1', ht2'⟩ := Finset.mem_filter.mp ht'
  obtain ⟨i, v, ⟨-, hv⟩, rfl⟩ := mem_rel5.mp ht1
  obtain ⟨i', v', ⟨-, hv'⟩, rfl⟩ := mem_rel5.mp ht1'
  simp only at ht2 ht2'
  obtain ⟨h1, h2⟩ := radix_inj (a := i) (a' := i') hv hv' (by omega)
  rw [h1, h2]

/-- With `w ≤ k + u`, every wedge outside the walkers' domain has local degree at most `r`. -/
theorem localDeg_le (hwku : w ≤ k + u) {v : ℕ} (hv : v % 6 ≠ 0) (a b : Fin w) :
    (graph w k u).localDeg v a b ≤ r k u := by
  have hin : ((graph w k u).inRun v a).card ≤ (graph w k u).indeg v := by
    rw [← (graph w k u).sum_card_inRun v]
    exact Finset.single_le_sum (f := fun c => ((graph w k u).inRun v c).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  have hout : ((graph w k u).outRun v b).card ≤ (graph w k u).outdeg v := by
    rw [← (graph w k u).sum_card_outRun v]
    exact Finset.single_le_sum (f := fun c => ((graph w k u).outRun v c).card)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
  rw [indeg_eq] at hin
  rw [outdeg_eq] at hout
  have hr : r k u = k + u + 1 := rfl
  have hw := NeZero.pos w
  unfold ChainGraph.localDeg
  have h6 : v % 6 = 1 ∨ v % 6 = 2 ∨ v % 6 = 3 ∨ v % 6 = 4 ∨ v % 6 = 5 := by omega
  rcases h6 with h | h | h | h | h <;> rw [h] at hin hout <;>
    simp only [Nat.reduceAdd, Nat.reduceMod] at hin hout
  · have h1 := in1 (w := w) (k := k) (u := u) (v / 6)
    have h2 := out1 (k := k) (u := u) h b
    omega
  · have h1 := in2 (w := w) (k := k) (u := u) (v / 6)
    have h2 := out2 (w := w) (k := k) (u := u) (v / 6)
    omega
  · have h1 := in3 (w := w) (k := k) (u := u) (v / 6)
    have h2 := out3 (w := w) (k := k) (u := u) (v / 6)
    omega
  · have h1 := in4 (w := w) (k := k) (u := u) (v / 6)
    have h2 := out4 (w := w) (k := k) (u := u) (v / 6)
    omega
  · have h1 := in5 (w := w) (k := k) (u := u) (v / 6)
    have h2 := out5 (w := w) (k := k) (u := u) (v / 6)
    omega

end Degrees

/-- The walker wedges: `k` walkers, one wedge per out-chain. -/
def walkers (w k : ℕ) [NeZero w] : Finset (ℕ × Fin w × Fin w) :=
  (range k ×ˢ range w).image (fun x => walkerWedge x.1 x.2)

/-- R12, exactly: with `w ≤ k + u`, in any order of a set `H` of wedges holding the walker wedges,
non-increasing in local degree, the walker wedges meet exactly `k w^2 u` meeting values. -/
theorem meet_in_order_eq {w k u : ℕ} [NeZero w] (hwku : w ≤ k + u)
    (H : Finset (ℕ × Fin w × Fin w)) (pos : ℕ × Fin w × Fin w → ℕ) (hH : walkers w k ⊆ H)
    (hmono : ∀ q ∈ H, ∀ q' ∈ H, pos q < pos q' →
      (graph w k u).localDeg q'.1 q'.2.1 q'.2.2 ≤ (graph w k u).localDeg q.1 q.2.1 q.2.2) :
    ∑ q ∈ walkers w k, ((graph w k u).meetVals (H.filter (fun p' => pos p' < pos q)) q).card =
      k * w * (w * u) := by
  have hinj : Set.InjOn (fun x : ℕ × ℕ => walkerWedge (w := w) x.1 x.2)
      (range k ×ˢ range w : Finset (ℕ × ℕ)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [walkerWedge, Prod.mk.injEq] at hxy
    obtain ⟨h1, -, h3⟩ := hxy
    exact Prod.ext (by omega) (ClosedWalker.fin_inj hx.2 hy.2 h3)
  have hconst : ∀ x ∈ range k ×ˢ range w,
      ((graph w k u).meetVals (H.filter (fun p' => pos p' < pos (walkerWedge x.1 x.2)))
        (walkerWedge x.1 x.2)).card = w * u := by
    intro x hx
    have hmem : walkerWedge x.1 x.2 ∈ walkers w k := Finset.mem_image.mpr ⟨x, hx, rfl⟩
    simp only [Finset.mem_product, Finset.mem_range] at hx
    rw [meetVals_walker_eq _ hx.1 hx.2, card_meets]
    intro q hq
    obtain ⟨hqH, hqpos⟩ := Finset.mem_filter.mp hq
    have h1 := hmono q hqH _ (hH hmem) hqpos
    have h1' : (graph w k u).localDeg (6 * x.1) (ClosedWalker.fin w 0)
        (ClosedWalker.fin w x.2) ≤ (graph w k u).localDeg q.1 q.2.1 q.2.2 := h1
    rw [localDeg_walker hx.1 hx.2] at h1'
    by_contra hne
    have h3 := localDeg_le (u := u) hwku hne q.2.1 q.2.2
    omega
  unfold walkers
  rw [Finset.sum_image hinj, Finset.sum_congr rfl hconst, Finset.sum_const,
    Finset.card_product, Finset.card_range, Finset.card_range, smul_eq_mul]

/-- With `k = u = n`, `N = 2 n^2 + n (2 w^2 + 3 w + 1)`. -/
theorem doc_N {w n : ℕ} [NeZero w] :
    (graph w n n).E.card = 2 * n ^ 2 + n * (2 * w ^ 2 + 3 * w + 1) := by
  rw [card_N]
  ring

/-- With `k = u = n`, the meeting values summed, `w^2 n^2`, over `w N` tend to `w / 2`. -/
theorem tendsto_doc {w : ℕ} (hw : 1 ≤ w) :
    Tendsto (fun n : ℕ => ((n * w * (w * n) : ℕ) : ℝ) /
      ((w : ℝ) * ((2 * n ^ 2 + n * (2 * w ^ 2 + 3 * w + 1) : ℕ) : ℝ))) atTop
      (𝓝 ((w : ℝ) / 2)) := by
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have hc : Tendsto (fun n : ℕ => (2 * (w : ℝ) ^ 2 + 3 * w + 1) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have h := (((tendsto_const_nhds (x := (2 : ℝ))).add hc).inv₀ (by norm_num)).const_mul (w : ℝ)
  have hval : (w : ℝ) * (2 + 0)⁻¹ = (w : ℝ) / 2 := by ring
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  push_cast
  field_simp

end MergedExact

end BaseMonoidLattice
