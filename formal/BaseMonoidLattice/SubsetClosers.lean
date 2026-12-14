/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.StartKeyed
public import BaseMonoidLattice.ClosedWalker

/-!
# R8: the start-keyed value's R entries beyond the first are not `O(w^2 N)`

`docs/MULTI_BASE_LATTICE.md`, refutation R8, on a subset closers family in the manner of
`multi_base_hexagon_startkey.py subsets`, its chain cover stated directly in `2 k + 1` chains.
Alpha `a < M` runs fat, in each chain `c < 2 k`, into two first steps `2 (c M + a) + e`; that
first step joins the hubs `c (2 k) + c2`, chain `c2`; hub `h` holds the `r` meeting values
`h r + t`; meeting value `h r + t` joins the values `h (2 k) + c3` of the fourth domain, chain
`c3`; each of those joins every closer `j < 2 k`, chain `j`; and closer `2 i + b` feeds alpha `a`,
chain `2 i + b`, when bit `i` of `a` is `b`. So alpha `a`'s rest starts are one closer of each
pair, `k` in all, a different set for each `a < 2^k`. Closer `j` also feeds a dummy, which makes
its tuples fat at it. Each alpha is padded by one run of private first steps past every other
value's degree.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace SubsetClosers

open SixDomains

/-- A degree no value outside the alphas' domain exceeds. -/
def top (k M r : ℕ) : ℕ := 2 * M + r + 8 * (k * k * k) + 2 * k + 1

/-- An alpha's padding run. -/
def pad (k M r : ℕ) : ℕ := top k M r + 1

/-- Alpha `a`'s closer of pair `i`: `2 i` plus bit `i` of `a`. -/
def closer (a i : ℕ) : ℕ := 2 * i + (a.testBit i).toNat

lemma closer_lt {a i k : ℕ} (hi : i < k) : closer a i < 2 * k := by
  have := Bool.toNat_le (a.testBit i)
  unfold closer
  omega

/-- Relation `i` of the subset closers family. -/
def rel (k M r : ℕ) : ℕ → Finset (ℕ × ℕ)
  | 0 => ((range M ×ˢ range (2 * k)) ×ˢ range 2).image
        (fun x => (x.1.1, 2 * (x.1.2 * M + x.1.1) + x.2)) ∪
      (range M ×ˢ range (pad k M r)).image (fun x => (x.1, 4 * k * M + x.1 * pad k M r + x.2))
  | 1 => (((range (2 * k) ×ˢ range M) ×ˢ range 2) ×ˢ range (2 * k)).image
      (fun x => (2 * (x.1.1.1 * M + x.1.1.2) + x.1.2, x.1.1.1 * (2 * k) + x.2))
  | 2 => (range (2 * k * (2 * k)) ×ˢ range r).image (fun x => (x.1, x.1 * r + x.2))
  | 3 => ((range (2 * k * (2 * k)) ×ˢ range r) ×ˢ range (2 * k)).image
      (fun x => (x.1.1 * r + x.1.2, x.1.1 * (2 * k) + x.2))
  | 4 => range (2 * k * (2 * k) * (2 * k)) ×ˢ range (2 * k)
  | 5 => (range M ×ˢ range k).image (fun x => (closer x.1 x.2, x.1)) ∪
      (range (2 * k)).image (fun j => (j, M + j))
  | _ => ∅

lemma mem_rel0 {k M r : ℕ} {t : ℕ × ℕ} : t ∈ rel k M r 0 ↔
    (∃ a c e, ((a < M ∧ c < 2 * k) ∧ e < 2) ∧ (a, 2 * (c * M + a) + e) = t) ∨
    (∃ a p, (a < M ∧ p < pad k M r) ∧ (a, 4 * k * M + a * pad k M r + p) = t) := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel1 {k M r : ℕ} {t : ℕ × ℕ} : t ∈ rel k M r 1 ↔
    ∃ c a e c2, (((c < 2 * k ∧ a < M) ∧ e < 2) ∧ c2 < 2 * k) ∧
      (2 * (c * M + a) + e, c * (2 * k) + c2) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel2 {k M r : ℕ} {t : ℕ × ℕ} : t ∈ rel k M r 2 ↔
    ∃ h u, (h < 2 * k * (2 * k) ∧ u < r) ∧ (h, h * r + u) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel3 {k M r : ℕ} {t : ℕ × ℕ} : t ∈ rel k M r 3 ↔
    ∃ h u c, ((h < 2 * k * (2 * k) ∧ u < r) ∧ c < 2 * k) ∧
      (h * r + u, h * (2 * k) + c) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel4 {k M r : ℕ} {t : ℕ × ℕ} : t ∈ rel k M r 4 ↔
    t.1 < 2 * k * (2 * k) * (2 * k) ∧ t.2 < 2 * k := by
  simp only [rel, Finset.mem_product, Finset.mem_range]

lemma mem_rel5 {k M r : ℕ} {t : ℕ × ℕ} : t ∈ rel k M r 5 ↔
    (∃ a i, (a < M ∧ i < k) ∧ (closer a i, a) = t) ∨ (∃ j < 2 * k, (j, M + j) = t) := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

/-- The chains: a first step by its chain `c`, the padding in chain `2 k`, a hub tuple by `c2`,
one chain of hub-to-meeting tuples, a fourth-domain tuple by `c3`, and closer tuples by the
closer. -/
def ch (k M _r : ℕ) : ℕ → ℕ × ℕ → Fin (2 * k + 1)
  | 0, t => if t.2 < 4 * k * M then ClosedWalker.fin (2 * k + 1) (t.2 / 2 / M)
      else ClosedWalker.fin (2 * k + 1) (2 * k)
  | 1, t => ClosedWalker.fin (2 * k + 1) (t.2 % (2 * k))
  | 3, t => ClosedWalker.fin (2 * k + 1) (t.2 % (2 * k))
  | 4, t => ClosedWalker.fin (2 * k + 1) t.2
  | 5, t => ClosedWalker.fin (2 * k + 1) t.1
  | _, _ => ClosedWalker.fin (2 * k + 1) 0

lemma ch0 {k M r a c e : ℕ} (ha : a < M) (hc : c < 2 * k) (he : e < 2) :
    ch k M r 0 (a, 2 * (c * M + a) + e) = ClosedWalker.fin (2 * k + 1) c := by
  have h1 : (c + 1) * M ≤ 2 * k * M := Nat.mul_le_mul_right M (by omega)
  have h2 : 2 * (c * M + a) + e < 4 * k * M := by nlinarith
  simp only [ch, h2, ↓reduceIte]
  congr 1
  have h3 : (2 * (c * M + a) + e) / 2 = c * M + a := by omega
  rw [h3, radix_div ha]

lemma ch0_pad {k M r a p : ℕ} :
    ch k M r 0 (a, 4 * k * M + a * pad k M r + p) = ClosedWalker.fin (2 * k + 1) (2 * k) := by
  have h1 : ¬ (4 * k * M + a * pad k M r + p < 4 * k * M) := by omega
  simp only [ch, h1, ↓reduceIte]

lemma ch1 {k M r x c c2 : ℕ} (hc2 : c2 < 2 * k) :
    ch k M r 1 (x, c * (2 * k) + c2) = ClosedWalker.fin (2 * k + 1) c2 := by
  simp only [ch]
  rw [radix_mod hc2]

lemma ch3 {k M r x h c : ℕ} (hc : c < 2 * k) :
    ch k M r 3 (x, h * (2 * k) + c) = ClosedWalker.fin (2 * k + 1) c := by
  simp only [ch]
  rw [radix_mod hc]

lemma ch_chain (k M r : ℕ) :
    ∀ i < 6, ∀ t ∈ rel k M r i, ∀ t' ∈ rel k M r i, ch k M r i t = ch k M r i t' →
      Comparable t t' := by
  intro i hi t ht t' ht' h
  unfold Comparable
  interval_cases i
  · rcases mem_rel0.mp ht with ⟨a, c, e, ⟨⟨ha, hc⟩, he⟩, rfl⟩ | ⟨a, p, ⟨ha, hp⟩, rfl⟩ <;>
      rcases mem_rel0.mp ht' with ⟨a', c', e', ⟨⟨ha', hc'⟩, he'⟩, rfl⟩ | ⟨a', p', ⟨ha', hp'⟩, rfl⟩
    · rw [ch0 ha hc he, ch0 ha' hc' he'] at h
      have hcc := ClosedWalker.fin_inj (by omega) (by omega) h
      subst hcc
      dsimp only
      omega
    · rw [ch0 ha hc he, ch0_pad] at h
      have := ClosedWalker.fin_inj (by omega) (by omega) h
      omega
    · rw [ch0_pad, ch0 ha' hc' he'] at h
      have := ClosedWalker.fin_inj (by omega) (by omega) h
      omega
    · dsimp only
      rcases lt_trichotomy a a' with h1 | rfl | h1
      · exact Or.inl ⟨h1.le, by have := radix_lt (b' := p') hp h1; omega⟩
      · omega
      · exact Or.inr ⟨h1.le, by have := radix_lt (b' := p) hp' h1; omega⟩
  · obtain ⟨c, a, e, c2, ⟨⟨⟨hc, ha⟩, he⟩, hc2⟩, rfl⟩ := mem_rel1.mp ht
    obtain ⟨c', a', e', c2', ⟨⟨⟨hc', ha'⟩, he'⟩, hc2'⟩, rfl⟩ := mem_rel1.mp ht'
    rw [ch1 hc2, ch1 hc2'] at h
    have hcc := ClosedWalker.fin_inj (by omega) (by omega) h
    subst hcc
    dsimp only
    rcases lt_trichotomy c c' with h1 | rfl | h1
    · have h2 := radix_lt (b' := a') ha h1
      have h3 : c * (2 * k) < c' * (2 * k) := Nat.mul_lt_mul_of_pos_right h1 (by omega)
      exact Or.inl ⟨by omega, by omega⟩
    · omega
    · have h2 := radix_lt (b' := a) ha' h1
      have h3 : c' * (2 * k) < c * (2 * k) := Nat.mul_lt_mul_of_pos_right h1 (by omega)
      exact Or.inr ⟨by omega, by omega⟩
  · obtain ⟨h0, u, ⟨-, hu⟩, rfl⟩ := mem_rel2.mp ht
    obtain ⟨h0', u', ⟨-, hu'⟩, rfl⟩ := mem_rel2.mp ht'
    dsimp only
    rcases lt_trichotomy h0 h0' with h1 | rfl | h1
    · exact Or.inl ⟨h1.le, (radix_lt (b' := u') hu h1).le⟩
    · omega
    · exact Or.inr ⟨h1.le, (radix_lt (b' := u) hu' h1).le⟩
  · obtain ⟨h0, u, c, ⟨⟨-, hu⟩, hc⟩, rfl⟩ := mem_rel3.mp ht
    obtain ⟨h0', u', c', ⟨⟨-, hu'⟩, hc'⟩, rfl⟩ := mem_rel3.mp ht'
    rw [ch3 hc, ch3 hc'] at h
    have hcc := ClosedWalker.fin_inj (by omega) (by omega) h
    subst hcc
    dsimp only
    rcases lt_trichotomy h0 h0' with h1 | rfl | h1
    · have h3 : h0 * (2 * k) < h0' * (2 * k) := Nat.mul_lt_mul_of_pos_right h1 (by omega)
      exact Or.inl ⟨(radix_lt (b' := u') hu h1).le, by omega⟩
    · omega
    · have h3 : h0' * (2 * k) < h0 * (2 * k) := Nat.mul_lt_mul_of_pos_right h1 (by omega)
      exact Or.inr ⟨(radix_lt (b' := u) hu' h1).le, by omega⟩
  · obtain ⟨-, hj⟩ := mem_rel4.mp ht
    obtain ⟨-, hj'⟩ := mem_rel4.mp ht'
    have h' : ClosedWalker.fin (2 * k + 1) t.2 = ClosedWalker.fin (2 * k + 1) t'.2 := h
    have hjj := ClosedWalker.fin_inj (by omega) (by omega) h'
    rcases le_total t.1 t'.1 with h1 | h1
    · exact Or.inl ⟨h1, hjj.le⟩
    · exact Or.inr ⟨h1, hjj.ge⟩
  · have hlt : ∀ s ∈ rel k M r 5, s.1 < 2 * k := by
      intro s hs
      rcases mem_rel5.mp hs with ⟨a, i, ⟨-, hi⟩, rfl⟩ | ⟨j, hj, rfl⟩
      · exact closer_lt hi
      · exact hj
    have h' : ClosedWalker.fin (2 * k + 1) t.1 = ClosedWalker.fin (2 * k + 1) t'.1 := h
    have hjj := ClosedWalker.fin_inj (by have := hlt t ht; omega)
      (by have := hlt t' ht'; omega) h'
    rcases le_total t.2 t'.2 with h1 | h1
    · exact Or.inl ⟨hjj.le, h1⟩
    · exact Or.inr ⟨hjj.ge, h1⟩

/-- The subset closers family as a chain graph with `2 k + 1` chains. -/
abbrev graph (k M r : ℕ) : ChainGraph ℕ ℕ (2 * k + 1) :=
  SixDomains.graph (ch k M r) (ch_chain k M r)

variable {k M r : ℕ}

lemma t0 {a c e : ℕ} (ha : a < M) (hc : c < 2 * k) (he : e < 2) :
    (6 * a, 6 * (2 * (c * M + a) + e) + 1) ∈ (graph k M r).E := by
  change _ ∈ E (rel k M r)
  simpa using mem_E_of (R := rel k M r) (i := 0) (a := a) (b := 2 * (c * M + a) + e)
    (by norm_num) (mem_rel0.mpr (Or.inl ⟨a, c, e, ⟨⟨ha, hc⟩, he⟩, rfl⟩))

lemma t0p {a p : ℕ} (ha : a < M) (hp : p < pad k M r) :
    (6 * a, 6 * (4 * k * M + a * pad k M r + p) + 1) ∈ (graph k M r).E := by
  change _ ∈ E (rel k M r)
  simpa using mem_E_of (R := rel k M r) (i := 0) (a := a)
    (b := 4 * k * M + a * pad k M r + p) (by norm_num)
    (mem_rel0.mpr (Or.inr ⟨a, p, ⟨ha, hp⟩, rfl⟩))

lemma t1 {c a e c2 : ℕ} (hc : c < 2 * k) (ha : a < M) (he : e < 2) (hc2 : c2 < 2 * k) :
    (6 * (2 * (c * M + a) + e) + 1, 6 * (c * (2 * k) + c2) + 2) ∈ (graph k M r).E := by
  change _ ∈ E (rel k M r)
  simpa using mem_E_of (R := rel k M r) (i := 1) (a := 2 * (c * M + a) + e)
    (b := c * (2 * k) + c2) (by norm_num)
    (mem_rel1.mpr ⟨c, a, e, c2, ⟨⟨⟨hc, ha⟩, he⟩, hc2⟩, rfl⟩)

lemma t2 {h u : ℕ} (hh : h < 2 * k * (2 * k)) (hu : u < r) :
    (6 * h + 2, 6 * (h * r + u) + 3) ∈ (graph k M r).E := by
  change _ ∈ E (rel k M r)
  simpa using mem_E_of (R := rel k M r) (i := 2) (a := h) (b := h * r + u) (by norm_num)
    (mem_rel2.mpr ⟨h, u, ⟨hh, hu⟩, rfl⟩)

lemma t3 {h u c : ℕ} (hh : h < 2 * k * (2 * k)) (hu : u < r) (hc : c < 2 * k) :
    (6 * (h * r + u) + 3, 6 * (h * (2 * k) + c) + 4) ∈ (graph k M r).E := by
  change _ ∈ E (rel k M r)
  simpa using mem_E_of (R := rel k M r) (i := 3) (a := h * r + u) (b := h * (2 * k) + c)
    (by norm_num) (mem_rel3.mpr ⟨h, u, c, ⟨⟨hh, hu⟩, hc⟩, rfl⟩)

lemma t4 {q j : ℕ} (hq : q < 2 * k * (2 * k) * (2 * k)) (hj : j < 2 * k) :
    (6 * q + 4, 6 * j + 5) ∈ (graph k M r).E := by
  change _ ∈ E (rel k M r)
  simpa using mem_E_of (R := rel k M r) (i := 4) (a := q) (b := j) (by norm_num)
    (mem_rel4.mpr ⟨hq, hj⟩)

lemma t5 {a i : ℕ} (ha : a < M) (hi : i < k) :
    (6 * closer a i + 5, 6 * a) ∈ (graph k M r).E := by
  change _ ∈ E (rel k M r)
  simpa using mem_E_of (R := rel k M r) (i := 5) (a := closer a i) (b := a) (by norm_num)
    (mem_rel5.mpr (Or.inl ⟨a, i, ⟨ha, hi⟩, rfl⟩))

lemma t5d {j : ℕ} (hj : j < 2 * k) : (6 * j + 5, 6 * (M + j)) ∈ (graph k M r).E := by
  change _ ∈ E (rel k M r)
  simpa using mem_E_of (R := rel k M r) (i := 5) (a := j) (b := M + j) (by norm_num)
    (mem_rel5.mpr (Or.inr ⟨j, hj, rfl⟩))

lemma k0 {a c e : ℕ} (ha : a < M) (hc : c < 2 * k) (he : e < 2) :
    (graph k M r).chainOf (6 * a, 6 * (2 * (c * M + a) + e) + 1) =
      ClosedWalker.fin (2 * k + 1) c := by
  rw [chainOf_eq]
  have h1 : 6 * a % 6 = 0 := by omega
  have h2 : 6 * a / 6 = a := by omega
  have h3 : (6 * (2 * (c * M + a) + e) + 1) / 6 = 2 * (c * M + a) + e := by omega
  simp only [h1, h2, h3]
  exact ch0 ha hc he

lemma k0p {a p : ℕ} :
    (graph k M r).chainOf (6 * a, 6 * (4 * k * M + a * pad k M r + p) + 1) =
      ClosedWalker.fin (2 * k + 1) (2 * k) := by
  rw [chainOf_eq]
  have h1 : 6 * a % 6 = 0 := by omega
  have h2 : 6 * a / 6 = a := by omega
  have h3 : (6 * (4 * k * M + a * pad k M r + p) + 1) / 6 = 4 * k * M + a * pad k M r + p := by
    omega
  simp only [h1, h2, h3]
  exact ch0_pad

lemma k4 {q j : ℕ} :
    (graph k M r).chainOf (6 * q + 4, 6 * j + 5) = ClosedWalker.fin (2 * k + 1) j := by
  rw [chainOf_eq]
  have h1 : (6 * q + 4) % 6 = 4 := by omega
  have h2 : (6 * q + 4) / 6 = q := by omega
  have h3 : (6 * j + 5) / 6 = j := by omega
  simp only [h1, h2, h3]
  rfl

lemma k5 {a i : ℕ} :
    (graph k M r).chainOf (6 * closer a i + 5, 6 * a) =
      ClosedWalker.fin (2 * k + 1) (closer a i) := by
  rw [chainOf_eq]
  have h1 : (6 * closer a i + 5) % 6 = 5 := by omega
  have h2 : (6 * closer a i + 5) / 6 = closer a i := by omega
  have h3 : 6 * a / 6 = a := by omega
  simp only [h1, h2, h3]
  rfl

lemma k5d {j : ℕ} :
    (graph k M r).chainOf (6 * j + 5, 6 * (M + j)) = ClosedWalker.fin (2 * k + 1) j := by
  rw [chainOf_eq]
  have h1 : (6 * j + 5) % 6 = 5 := by omega
  have h2 : (6 * j + 5) / 6 = j := by omega
  have h3 : 6 * (M + j) / 6 = M + j := by omega
  simp only [h1, h2, h3]
  rfl

section Degrees

lemma out1 (y : ℕ) : ((rel k M r 1).filter (fun t => t.1 = y)).card ≤ 2 * k := by
  have hsub : (rel k M r 1).filter (fun t => t.1 = y) ⊆
      (range (2 * k)).image (fun c2 => (y, y / 2 / M * (2 * k) + c2)) := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨c, a, e, c2, ⟨⟨⟨-, ha⟩, he⟩, hc2⟩, rfl⟩ := mem_rel1.mp ht
    dsimp only at h1
    subst h1
    refine Finset.mem_image.mpr ⟨c2, Finset.mem_range.mpr hc2, ?_⟩
    have h2 : (2 * (c * M + a) + e) / 2 = c * M + a := by omega
    rw [h2, radix_div ha]
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range (2 * k)).card := Finset.card_image_le
    _ = 2 * k := Finset.card_range _

lemma in1 (y : ℕ) : ((rel k M r 0).filter (fun t => t.2 = y)).card ≤ 2 := by
  have hsub : (rel k M r 0).filter (fun t => t.2 = y) ⊆
      {(y / 2 % M, y), ((y - 4 * k * M) / pad k M r, y)} := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    rcases mem_rel0.mp ht with ⟨a, c, e, ⟨⟨ha, -⟩, he⟩, rfl⟩ | ⟨a, p, ⟨-, hp⟩, rfl⟩
    · dsimp only at h1
      subst h1
      refine Finset.mem_insert.mpr (Or.inl (Prod.ext ?_ rfl))
      dsimp only
      have h2 : (2 * (c * M + a) + e) / 2 = c * M + a := by omega
      rw [h2, radix_mod ha]
    · dsimp only at h1
      subst h1
      refine Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Prod.ext ?_ rfl)))
      dsimp only
      have h2 : 4 * k * M + a * pad k M r + p - 4 * k * M = a * pad k M r + p := by omega
      rw [h2, radix_div hp]
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

lemma out2 (h : ℕ) : ((rel k M r 2).filter (fun t => t.1 = h)).card ≤ r := by
  have hsub : (rel k M r 2).filter (fun t => t.1 = h) ⊆
      (range r).image (fun u => (h, h * r + u)) := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨h0, u, ⟨-, hu⟩, rfl⟩ := mem_rel2.mp ht
    dsimp only at h1
    subst h1
    exact Finset.mem_image.mpr ⟨u, Finset.mem_range.mpr hu, rfl⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range r).card := Finset.card_image_le
    _ = r := Finset.card_range _

lemma in2 (h : ℕ) : ((rel k M r 1).filter (fun t => t.2 = h)).card ≤ 2 * M := by
  have hsub : (rel k M r 1).filter (fun t => t.2 = h) ⊆
      (range M ×ˢ range 2).image (fun x => (2 * (h / (2 * k) * M + x.1) + x.2, h)) := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨c, a, e, c2, ⟨⟨⟨-, ha⟩, he⟩, hc2⟩, rfl⟩ := mem_rel1.mp ht
    dsimp only at h1
    subst h1
    refine Finset.mem_image.mpr ⟨(a, e), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr ha, Finset.mem_range.mpr he⟩, ?_⟩
    dsimp only
    rw [radix_div hc2]
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range M ×ˢ range 2).card := Finset.card_image_le
    _ = 2 * M := by rw [Finset.card_product, Finset.card_range, Finset.card_range, Nat.mul_comm]

lemma out3 (z : ℕ) : ((rel k M r 3).filter (fun t => t.1 = z)).card ≤ 2 * k := by
  have hsub : (rel k M r 3).filter (fun t => t.1 = z) ⊆
      (range (2 * k)).image (fun c => (z, z / r * (2 * k) + c)) := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨h0, u, c, ⟨⟨-, hu⟩, hc⟩, rfl⟩ := mem_rel3.mp ht
    dsimp only at h1
    subst h1
    refine Finset.mem_image.mpr ⟨c, Finset.mem_range.mpr hc, ?_⟩
    rw [radix_div hu]
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range (2 * k)).card := Finset.card_image_le
    _ = 2 * k := Finset.card_range _

lemma in3 (z : ℕ) : ((rel k M r 2).filter (fun t => t.2 = z)).card ≤ 1 := by
  have hsub : (rel k M r 2).filter (fun t => t.2 = z) ⊆ {(z / r, z)} := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨h0, u, ⟨-, hu⟩, rfl⟩ := mem_rel2.mp ht
    dsimp only at h1
    subst h1
    refine Finset.mem_singleton.mpr (Prod.ext ?_ rfl)
    dsimp only
    rw [radix_div hu]
  exact (Finset.card_le_card hsub).trans (Finset.card_singleton _).le

lemma out4 (q : ℕ) : ((rel k M r 4).filter (fun t => t.1 = q)).card ≤ 2 * k := by
  have hsub : (rel k M r 4).filter (fun t => t.1 = q) ⊆
      (range (2 * k)).image (fun j => (q, j)) := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨-, hj⟩ := mem_rel4.mp ht
    exact Finset.mem_image.mpr ⟨t.2, Finset.mem_range.mpr hj, Prod.ext h1.symm rfl⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range (2 * k)).card := Finset.card_image_le
    _ = 2 * k := Finset.card_range _

lemma in4 (q : ℕ) : ((rel k M r 3).filter (fun t => t.2 = q)).card ≤ r := by
  have hsub : (rel k M r 3).filter (fun t => t.2 = q) ⊆
      (range r).image (fun u => (q / (2 * k) * r + u, q)) := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨h0, u, c, ⟨⟨-, hu⟩, hc⟩, rfl⟩ := mem_rel3.mp ht
    dsimp only at h1
    subst h1
    refine Finset.mem_image.mpr ⟨u, Finset.mem_range.mpr hu, ?_⟩
    rw [radix_div hc]
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range r).card := Finset.card_image_le
    _ = r := Finset.card_range _

lemma out5 (j : ℕ) : ((rel k M r 5).filter (fun t => t.1 = j)).card ≤ M + 1 := by
  have hsub : (rel k M r 5).filter (fun t => t.1 = j) ⊆
      (range M).image (fun a => (j, a)) ∪ {(j, M + j)} := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    rcases mem_rel5.mp ht with ⟨a, i, ⟨ha, -⟩, rfl⟩ | ⟨j', -, rfl⟩
    · dsimp only at h1
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨a, Finset.mem_range.mpr ha, Prod.ext h1.symm rfl⟩)
    · dsimp only at h1
      subst h1
      exact Finset.mem_union_right _ (Finset.mem_singleton.mpr rfl)
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le ((range M).image (fun a => (j, a))) {(j, M + j)}
  have h3 : ((range M).image (fun a => (j, a))).card ≤ M :=
    Finset.card_image_le.trans (Finset.card_range M).le
  rw [Finset.card_singleton] at h2
  omega

lemma in5 (j : ℕ) : ((rel k M r 4).filter (fun t => t.2 = j)).card ≤ 8 * (k * k * k) := by
  have hsub : (rel k M r 4).filter (fun t => t.2 = j) ⊆
      (range (2 * k * (2 * k) * (2 * k))).image (fun q => (q, j)) := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨hq, -⟩ := mem_rel4.mp ht
    exact Finset.mem_image.mpr ⟨t.1, Finset.mem_range.mpr hq, Prod.ext rfl h1.symm⟩
  have h8 : 2 * k * (2 * k) * (2 * k) = 8 * (k * k * k) := by ring
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ (range (2 * k * (2 * k) * (2 * k))).card := Finset.card_image_le
    _ = 8 * (k * k * k) := by rw [Finset.card_range, h8]

/-- Every value outside the alphas' domain has degree at most `top`. -/
lemma deg_le (hk : 0 < k) {v : ℕ} (hv : v % 6 ≠ 0) : (graph k M r).deg v ≤ top k M r := by
  unfold ChainGraph.deg
  rw [outdeg_eq, indeg_eq]
  have h6 : v % 6 = 1 ∨ v % 6 = 2 ∨ v % 6 = 3 ∨ v % 6 = 4 ∨ v % 6 = 5 := by omega
  have hk3 : 1 ≤ k * k * k := Nat.one_le_iff_ne_zero.mpr (by positivity)
  unfold top
  rcases h6 with h | h | h | h | h <;> rw [h] <;> simp only [Nat.reduceAdd, Nat.reduceMod]
  · have h1 := out1 (k := k) (M := M) (r := r) (v / 6)
    have h2 := in1 (k := k) (M := M) (r := r) (v / 6)
    omega
  · have h1 := out2 (k := k) (M := M) (r := r) (v / 6)
    have h2 := in2 (k := k) (M := M) (r := r) (v / 6)
    omega
  · have h1 := out3 (k := k) (M := M) (r := r) (v / 6)
    have h2 := in3 (k := k) (M := M) (r := r) (v / 6)
    omega
  · have h1 := out4 (k := k) (M := M) (r := r) (v / 6)
    have h2 := in4 (k := k) (M := M) (r := r) (v / 6)
    omega
  · have h1 := out5 (k := k) (M := M) (r := r) (v / 6)
    have h2 := in5 (k := k) (M := M) (r := r) (v / 6)
    omega

/-- An alpha's padding alone lifts its degree past `top`. -/
lemma deg_alpha {a : ℕ} (ha : a < M) : top k M r < (graph k M r).deg (6 * a) := by
  have hsub : (range (pad k M r)).image (fun p => (a, 4 * k * M + a * pad k M r + p)) ⊆
      (rel k M r 0).filter (fun t => t.1 = a) := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_filter.mpr
      ⟨mem_rel0.mpr (Or.inr ⟨a, p, ⟨ha, Finset.mem_range.mp hp⟩, rfl⟩), rfl⟩
  have hinj : Function.Injective (fun p => (a, 4 * k * M + a * pad k M r + p)) := by
    intro p p' h
    simp only [Prod.mk.injEq] at h
    omega
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at h1
  unfold ChainGraph.deg
  rw [outdeg_eq]
  have h6 : 6 * a % 6 = 0 := by omega
  have h7 : 6 * a / 6 = a := by omega
  rw [h6, h7]
  unfold pad at h1
  omega

end Degrees

section Alpha

variable {pos : ℕ → ℕ}
  (hpos : ∀ u v, pos u < pos v → (graph k M r).deg v ≤ (graph k M r).deg u)

include hpos in
/-- In an order non-increasing in degree, at alpha `a`'s turn every tuple with no other value of
the alphas' domain is live. -/
lemma mem_live_alpha (hk : 0 < k) {a : ℕ} (ha : a < M) {e : ℕ × ℕ} (he : e ∈ (graph k M r).E)
    (h1 : e.1 = 6 * a ∨ e.1 % 6 ≠ 0) (h2 : e.2 = 6 * a ∨ e.2 % 6 ≠ 0) :
    e ∈ (graph k M r).liveAt pos (pos (6 * a)) := by
  rw [ChainGraph.mem_liveAt]
  have hdom : ∀ u, pos u < pos (6 * a) → u % 6 = 0 := by
    intro u hu
    by_contra hne
    have h3 := hpos u (6 * a) hu
    have h4 := deg_le (M := M) (r := r) hk hne
    have h5 := deg_alpha (k := k) (r := r) ha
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

/-- Alpha `a`'s rest-start values: its closers, `6 j + 5`. -/
def S (k a : ℕ) : Finset ℕ := (range k).image (fun i => 6 * closer a i + 5)

include hpos in
/-- At its turn, alpha `a`'s rest starts are exactly its closers. -/
lemma restStarts_alpha (hk : 0 < k) {a : ℕ} (ha : a < M) :
    (graph k M r).restStarts ((graph k M r).liveAt pos (pos (6 * a))) (6 * a) = S k a := by
  ext x5
  rw [(graph k M r).mem_restStarts]
  constructor
  · rintro ⟨hl, -, -⟩
    have hE : (x5, 6 * a) ∈ (graph k M r).E := ((graph k M r).mem_liveAt.mp hl).1
    have hd := decode (R := rel k M r) hE
    have h5 : x5 % 6 = 5 := by omega
    have h6 : 6 * a / 6 = a := by omega
    rw [h5, h6] at hd
    rcases mem_rel5.mp hd.1 with ⟨a', i, ⟨-, hi⟩, h⟩ | ⟨j, -, h⟩
    · have haa : a' = a := congrArg Prod.snd h
      have hx : closer a' i = x5 / 6 := congrArg Prod.fst h
      subst haa
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, by omega⟩
    · have : M + j = a := congrArg Prod.snd h
      omega
  · intro hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi' := Finset.mem_range.mp hi
    have hc := closer_lt (a := a) hi'
    refine ⟨mem_live_alpha hpos hk ha (t5 ha hi') (Or.inr (by omega)) (Or.inl rfl), ?_, ?_⟩
    · rintro ⟨e', he', h2, h1, hch⟩
      have hd := decode (R := rel k M r) (a := e'.1) (b := e'.2) he'
      rw [h2] at hd
      have h5 : e'.1 % 6 = 5 := by omega
      have h6 : 6 * a / 6 = a := by omega
      rw [h5, h6] at hd
      rcases mem_rel5.mp hd.1 with ⟨a', i', ⟨-, hi''⟩, h⟩ | ⟨j, -, h⟩
      · have haa : a' = a := congrArg Prod.snd h
        have hx : closer a' i' = e'.1 / 6 := congrArg Prod.fst h
        subst haa
        have he1 : e' = (6 * closer a' i' + 5, 6 * a') := Prod.ext (by omega) h2
        rw [he1, k5, k5] at hch
        have := ClosedWalker.fin_inj (by have := closer_lt (a := a') hi''; omega)
          (by omega) hch
        apply h1
        rw [he1]
        dsimp only
        rw [this]
      · have : M + j = a := congrArg Prod.snd h
        omega
    · refine ⟨(6 * closer a i + 5, 6 * (M + closer a i)), t5d hc, rfl, ?_, ?_⟩
      · dsimp only
        omega
      · rw [k5d, k5]

include hpos in
/-- Every closer reaches every meeting value through a value of the fourth domain joined thin
there. -/
lemma rIn_nonempty (hk : 0 < k) {a h u j : ℕ} (ha : a < M) (hh : h < 2 * k * (2 * k))
    (hu : u < r) (hj : j < 2 * k) :
    ((graph k M r).rIn ((graph k M r).liveAt pos (pos (6 * a))) (6 * (h * r + u) + 3)
      (6 * j + 5)).Nonempty := by
  have hq : h * (2 * k) + 0 < 2 * k * (2 * k) * (2 * k) := by
    have := Nat.mul_lt_mul_of_pos_right hh (by omega : 0 < 2 * k)
    omega
  refine ⟨6 * (h * (2 * k) + 0) + 4, (graph k M r).mem_rIn.mpr ⟨?_, ?_, ?_⟩⟩
  · exact mem_live_alpha hpos hk ha (t3 hh hu (by omega)) (Or.inr (by omega)) (Or.inr (by omega))
  · exact mem_live_alpha hpos hk ha (t4 hq hj) (Or.inr (by omega)) (Or.inr (by omega))
  · rintro ⟨e', he', h1, h2, hch⟩
    have hd := decode (R := rel k M r) (a := e'.1) (b := e'.2) he'
    rw [h1] at hd
    have h4 : (6 * (h * (2 * k) + 0) + 4) % 6 = 4 := by omega
    rw [h4] at hd
    have h5 : e'.2 % 6 = 5 := by omega
    have he1 : e' = (6 * (h * (2 * k) + 0) + 4, 6 * (e'.2 / 6) + 5) := Prod.ext h1 (by omega)
    rw [he1, k4, k4] at hch
    have hlt := (mem_rel4.mp hd.1).2
    have := ClosedWalker.fin_inj (by omega) (by omega) hch
    apply h2
    rw [he1]
    dsimp only
    rw [this]

include hpos in
/-- Alpha `a`'s fat forward walk reaches every meeting value. -/
lemma mem_fwdMeet_alpha (hk : 0 < k) {a h u : ℕ} (ha : a < M) (hh : h < 2 * k * (2 * k))
    (hu : u < r) :
    6 * (h * r + u) + 3 ∈
      (graph k M r).fwdMeet ((graph k M r).liveAt pos (pos (6 * a))) (6 * a) := by
  have h2k : 0 < 2 * k := by omega
  have hdiv : h / (2 * k) * (2 * k) + h % (2 * k) = h := Nat.div_add_mod' h (2 * k)
  have hc : h / (2 * k) < 2 * k := by
    rw [Nat.div_lt_iff_lt_mul h2k]
    exact hh
  have hc2 : h % (2 * k) < 2 * k := Nat.mod_lt _ h2k
  have e1 := t1 (r := r) hc ha (by norm_num : 0 < 2) hc2
  rw [hdiv] at e1
  refine (graph k M r).mem_fwdMeet
    (mem_live_alpha hpos hk ha (t0 ha hc (by norm_num : 0 < 2)) (Or.inl rfl) (Or.inr (by omega)))
    ⟨(6 * a, 6 * (2 * (h / (2 * k) * M + a) + 1) + 1), t0 ha hc (by norm_num), rfl,
      by dsimp only; omega, by rw [k0 ha hc (by norm_num), k0 ha hc (by norm_num)]⟩
    (mem_live_alpha hpos hk ha e1 (Or.inr (by omega)) (Or.inr (by omega)))
    (mem_live_alpha hpos hk ha (t2 hh hu) (Or.inr (by omega)) (Or.inr (by omega)))

include hpos in
/-- At its turn alpha `a` keys every meeting value with its own set of closers. -/
lemma mem_ukeys_alpha (hk : 0 < k) {a h u : ℕ} (ha : a < M) (hh : h < 2 * k * (2 * k))
    (hu : u < r) : (6 * (h * r + u) + 3, S k a) ∈ (graph k M r).ukeys pos (6 * a) := by
  have hrs := restStarts_alpha hpos hk ha
  have hrset : (graph k M r).rset ((graph k M r).liveAt pos (pos (6 * a))) (6 * a)
      (6 * (h * r + u) + 3) = S k a := by
    rw [← hrs]
    ext x5
    rw [(graph k M r).mem_rset]
    constructor
    · exact fun hx => hx.1
    · intro hx
      refine ⟨hx, ?_⟩
      rw [hrs] at hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact rIn_nonempty hpos hk ha hh hu (closer_lt (Finset.mem_range.mp hi))
  have hne : ((graph k M r).rset ((graph k M r).liveAt pos (pos (6 * a))) (6 * a)
      (6 * (h * r + u) + 3)).Nonempty := by
    rw [hrset]
    exact ⟨_, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk, rfl⟩⟩
  have := (graph k M r).mem_ukeys (mem_fwdMeet_alpha hpos hk ha hh hu) hne
  rwa [hrset] at this

end Alpha

lemma closer_inj {a i i' : ℕ} (h : closer a i = closer a i') : i = i' := by
  have h1 := Bool.toNat_le (a.testBit i)
  have h2 := Bool.toNat_le (a.testBit i')
  unfold closer at h
  omega

lemma card_S (k a : ℕ) : (S k a).card = k := by
  unfold S
  rw [Finset.card_image_of_injective _ (fun i i' h => closer_inj (by simpa using h)),
    Finset.card_range]

/-- Distinct alphas below `2^k` have distinct sets of closers. -/
lemma S_inj {a a' : ℕ} (ha : a < 2 ^ k) (ha' : a' < 2 ^ k) (h : S k a = S k a') : a = a' := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · have hm : 6 * closer a i + 5 ∈ S k a' :=
      h ▸ Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
    obtain ⟨i', -, hii⟩ := Finset.mem_image.mp hm
    have hc : closer a' i' = closer a i := by omega
    have h1 := Bool.toNat_le (a.testBit i)
    have h2 := Bool.toNat_le (a'.testBit i')
    unfold closer at hc
    have hi'i : i' = i := by omega
    subst hi'i
    have h3 : (a'.testBit i').toNat = (a.testBit i').toNat := by omega
    cases ha1 : a.testBit i' <;> cases ha2 : a'.testBit i' <;> simp_all
  · have hk : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)]

/-- R8: in any order non-increasing in degree, with `M ≤ 2^k` alphas, every meeting value carries
`M` distinct U contents of `k` rest starts each, so the start-keyed value's R entries beyond the
first in distinct U contents number at least `(2 k)^2 r M (k - 1)`. -/
theorem extra_ge (hk : 0 < k) (hM : M ≤ 2 ^ k) {pos : ℕ → ℕ}
    (hpos : ∀ u v, pos u < pos v → (graph k M r).deg v ≤ (graph k M r).deg u) :
    2 * k * (2 * k) * r * M * (k - 1) ≤ (graph k M r).extraDistinct pos := by
  classical
  set K := (((range (2 * k * (2 * k)) ×ˢ range r) ×ˢ range M).image
    (fun x => (6 * (x.1.1 * r + x.1.2) + 3, S k x.2))) with hKdef
  have hK : K ⊆ (graph k M r).support.biUnion ((graph k M r).ukeys pos) := by
    intro p hp
    obtain ⟨⟨⟨h, u⟩, a⟩, hx, rfl⟩ := Finset.mem_image.mp hp
    simp only [Finset.mem_product, Finset.mem_range] at hx
    obtain ⟨⟨hh, hu⟩, ha⟩ := hx
    refine Finset.mem_biUnion.mpr ⟨6 * a, ?_, mem_ukeys_alpha hpos hk ha hh hu⟩
    exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨_, t0 (r := r) (e := 0) ha (by omega : 0 < 2 * k) (by norm_num), rfl⟩)
  have hinj : Set.InjOn (fun x : (ℕ × ℕ) × ℕ => (6 * (x.1.1 * r + x.1.2) + 3, S k x.2))
      ↑((range (2 * k * (2 * k)) ×ˢ range r) ×ˢ range M) := by
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := hxy
    have h3 : x.1.1 * r + x.1.2 = y.1.1 * r + y.1.2 := by omega
    obtain ⟨h4, h5⟩ := radix_inj hx.1.2 hy.1.2 h3
    have h6 := S_inj (by omega) (by omega) h2
    exact Prod.ext (Prod.ext h4 h5) h6
  have hsum := (graph k M r).sum_le_extraDistinct pos K hK
  rw [hKdef, Finset.sum_image hinj] at hsum
  simp only [card_S] at hsum
  rw [Finset.sum_const, Finset.card_product, Finset.card_product, Finset.card_range,
    Finset.card_range, Finset.card_range, smul_eq_mul] at hsum
  exact hsum

/-- `N`: the six relations' sizes summed, at most. -/
theorem card_N_le : (graph k M r).E.card ≤ M * (2 * k) * 2 + M * pad k M r +
    2 * k * M * 2 * (2 * k) + 2 * k * (2 * k) * r + 2 * k * (2 * k) * r * (2 * k) +
    2 * k * (2 * k) * (2 * k) * (2 * k) + (M * k + 2 * k) := by
  change (E (rel k M r)).card ≤ _
  rw [card_E]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  have c0 : (rel k M r 0).card ≤ M * (2 * k) * 2 + M * pad k M r := by
    simp only [rel]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · calc _ ≤ ((range M ×ˢ range (2 * k)) ×ˢ range 2).card := Finset.card_image_le
        _ = M * (2 * k) * 2 := by
          rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range,
            Finset.card_range]
    · calc _ ≤ (range M ×ˢ range (pad k M r)).card := Finset.card_image_le
        _ = M * pad k M r := by rw [Finset.card_product, Finset.card_range, Finset.card_range]
  have c1 : (rel k M r 1).card ≤ 2 * k * M * 2 * (2 * k) := by
    simp only [rel]
    calc _ ≤ (((range (2 * k) ×ˢ range M) ×ˢ range 2) ×ˢ range (2 * k)).card :=
          Finset.card_image_le
      _ = 2 * k * M * 2 * (2 * k) := by
        rw [Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_range,
          Finset.card_range, Finset.card_range]
  have c2 : (rel k M r 2).card ≤ 2 * k * (2 * k) * r := by
    simp only [rel]
    calc _ ≤ (range (2 * k * (2 * k)) ×ˢ range r).card := Finset.card_image_le
      _ = 2 * k * (2 * k) * r := by rw [Finset.card_product, Finset.card_range, Finset.card_range]
  have c3 : (rel k M r 3).card ≤ 2 * k * (2 * k) * r * (2 * k) := by
    simp only [rel]
    calc _ ≤ ((range (2 * k * (2 * k)) ×ˢ range r) ×ˢ range (2 * k)).card :=
          Finset.card_image_le
      _ = 2 * k * (2 * k) * r * (2 * k) := by
        rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range,
          Finset.card_range]
  have c4 : (rel k M r 4).card ≤ 2 * k * (2 * k) * (2 * k) * (2 * k) := by
    simp only [rel]
    rw [Finset.card_product, Finset.card_range, Finset.card_range]
  have c5 : (rel k M r 5).card ≤ M * k + 2 * k := by
    simp only [rel]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · calc _ ≤ (range M ×ˢ range k).card := Finset.card_image_le
        _ = M * k := by rw [Finset.card_product, Finset.card_range, Finset.card_range]
    · calc _ ≤ (range (2 * k)).card := Finset.card_image_le
        _ = 2 * k := Finset.card_range _
  omega

/-- `2^k` outgrows `64 k^4` from `k = 25`. -/
lemma pow_ge (hk : 25 ≤ k) : 64 * k ^ 4 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : (n + 1) ^ 4 ≤ 2 * n ^ 4 := by nlinarith [sq_nonneg (n * n), sq_nonneg n]
    calc 64 * (n + 1) ^ 4 ≤ 2 * (64 * n ^ 4) := by nlinarith
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (n + 1) := by ring

/-- R8 refuted: with `2^k` alphas and `2^k` meeting values per hub, the start-keyed value's R
entries beyond the first in distinct U contents exceed `C (2 k + 1)^2 N` for the cover's
`2 k + 1` chains once `k ≥ 12 C + 25`, in any order non-increasing in degree. -/
theorem extra_not_quadratic (C : ℕ) (hk : 12 * C + 25 ≤ k) {pos : ℕ → ℕ}
    (hpos : ∀ u v, pos u < pos v →
      (graph k (2 ^ k) (2 ^ k)).deg v ≤ (graph k (2 ^ k) (2 ^ k)).deg u) :
    C * (2 * k + 1) ^ 2 * (graph k (2 ^ k) (2 ^ k)).E.card <
      (graph k (2 ^ k) (2 ^ k)).extraDistinct pos := by
  have h1 := extra_ge (r := 2 ^ k) (by omega) (le_refl _) hpos
  have hN := card_N_le (k := k) (M := 2 ^ k) (r := 2 ^ k)
  have hX := pow_ge (k := k) (by omega)
  generalize hXdef : 2 ^ k = X at h1 hN hX
  have hk1 : 1 ≤ k := by omega
  have hk3 : 37 * (k * k * k) ≤ X := by nlinarith [pow_pos (by omega : 0 < k) 4]
  have hk4 : 16 * (k * k * k * k) + 2 * k ≤ X := by nlinarith [pow_pos (by omega : 0 < k) 4]
  have hX1 : 1 ≤ X := by nlinarith
  have hN5 : (graph k X X).E.card ≤ 5 * (X * X) := by
    have e1 : X * (2 * k) * 2 + X * pad k X X + 2 * k * X * 2 * (2 * k) + 2 * k * (2 * k) * X +
        2 * k * (2 * k) * X * (2 * k) + 2 * k * (2 * k) * (2 * k) * (2 * k) + (X * k + 2 * k) =
        3 * (X * X) + X * (16 * (k * k * k) + 12 * (k * k) + 7 * k + 2) +
          (16 * (k * k * k * k) + 2 * k) := by
      unfold pad top
      ring
    have e2 : X * (16 * (k * k * k) + 12 * (k * k) + 7 * k + 2) ≤ X * X := by
      apply Nat.mul_le_mul_left
      nlinarith
    have e3 : 16 * (k * k * k * k) + 2 * k ≤ X * X := le_trans hk4 (Nat.le_mul_self X)
    omega
  have hsq : (2 * k + 1) ^ 2 ≤ 9 * (k * k) := by nlinarith
  have hpos' : 0 < k * k * (X * X) := by positivity
  have hC : 45 * C < 4 * (k - 1) := by omega
  calc C * (2 * k + 1) ^ 2 * (graph k X X).E.card ≤ C * (9 * (k * k)) * (5 * (X * X)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left C hsq) hN5
    _ = 45 * C * (k * k * (X * X)) := by ring
    _ < 4 * (k - 1) * (k * k * (X * X)) := (Nat.mul_lt_mul_right hpos').mpr hC
    _ = 2 * k * (2 * k) * X * X * (k - 1) := by ring
    _ ≤ _ := h1

end SubsetClosers

end BaseMonoidLattice
