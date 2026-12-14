/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.StartKeyed
public import BaseMonoidLattice.ClosedWalker
public import BaseMonoidLattice.SubsetSizes

/-!
# R8's subset family: the start-keyed count exactly

`docs/MULTI_BASE_LATTICE.md`, R8, O2 as first stated: the subset family
(`multi_base_hexagon_startkey.py subsets`, over `closers_instance` and `tight_instance`), its
chain cover stated directly in `w + 1` chains. There are `m + w` alphas: alpha `v` runs fat, in
each chain `c < w`, into two first steps `2 (c (m + w) + v) + e`, the first of which joins the
forward hubs `c w + c2`, chain `c2`; hub `h` holds the `run` meeting values `h run + t`; meeting
value `h run + t` joins, in each chain `c`, one backward hub, which feeds closers `j < w`,
chain `j`, as the backward side `K` sets (`Back`); closer `j` feeds alpha `v < m` when `F v j`,
and the sentinel alpha `m + w - 1 - j` alone; and each alpha has `P` private hexagons, as
`tight_instance` sets them, which lift it above every other value in degree. Private tuples run
in the padding chain `w`. The subset family takes `F = feeds w`, bit `j` of
`(v mod (2^w - 1)) + 1`, and `K = subsetBack`, backward hubs `h w + c` each feeding every
closer; the cross family (`CrossFamily.lean`) another `K`.

When `K` keeps every closer's backward hubs below the alphas' degree (`Narrow`), in any order
non-increasing in degree every alpha comes before every other value (`deg_lt`, `before_alpha`).
In any order where only alphas precede an alpha, at its turn alpha `a < m` has exactly its
closers as rest starts and keys each of the `|Z| = w^2 run` meeting values with them
(`restStarts_alpha`, `mem_ukeys_alpha`), while every other value has at most one rest start
(`restStarts_le`). So the count is `|Z|` times the sum, over the alphas' distinct closer sets,
of their sizes less one (`extra_eq`). For bitmask closers with `m ≥ 2^w - 1` that is
`|Z| (w 2^(w-1) - 2^w + 1)` (`feeds_extra_eq`, `subset_extra_eq`), which the
default `m = w^3` meets exactly for `w ≤ 9` (`pow_le_cube`, `cube_lt_pow`); with `w^3` alphas on
distinct sets of `ceil(w/2)` closers, possible from `w = 14` (`exists_half`), it is
`2 w^8 (ceil(w/2) - 1)` (`half_extra_eq`) against `N = 11 w^6 + O(w^5)` (`card_N`,
`half_card_N`), and over `w (w + 1)^2 N` it tends to `1 / 11` (`tendsto_half_ratio`).
-/

@[expose] public section

open Finset Filter Topology

namespace BaseMonoidLattice

namespace SubsetFamily

open SixDomains

/-- Private hexagons per alpha, as `tight_instance` sets them. -/
def P (w m run : ℕ) : ℕ := (max (m + w + run) (w ^ 3 + (m + w)) - 2 * w) / 2 + 2

/-- Where private values start: past every other value of every domain, `nb` backward hubs per
chain and block. -/
def off (nb w m run : ℕ) : ℕ := 2 * w * (m + w) + w * w * run + w * w * nb * w + w + 1

/-- Closer `j` feeds alpha `v < m`: bit `j` of `(v mod (2^w - 1)) + 1`. -/
def feeds (w v j : ℕ) : Bool := (v % (2 ^ w - 1) + 1).testBit j

/-- The private values: one per alpha and private hexagon. -/
def priv (nb w m run : ℕ) : Finset ℕ :=
  (range (m + w) ×ˢ range (P w m run)).image (fun x => off nb w m run + x.1 * P w m run + x.2)

/-- The family's backward side: meeting value `h run + t` joins, in chain `c`, the backward hub
`(h nb + q t c) w + c`, one of `nb` per chain and block, and backward hub `b` feeds closer `j`
when `G b j`, so that every meeting value reaches every closer. -/
structure Back (w run : ℕ) where
  nb : ℕ
  q : ℕ → ℕ → ℕ
  G : ℕ → ℕ → Bool
  q_lt : ∀ t < run, ∀ c < w, q t c < nb
  q_mono : ∀ c < w, ∀ t t', t ≤ t' → t' < run → q t c ≤ q t' c
  reach : ∀ h < w * w, ∀ t < run, ∀ j < w, ∃ c < w, G ((h * nb + q t c) * w + c) j = true

/-- Relation `i` of the family whose closer `j` feeds alpha `v < m` when `F v j`, with the
backward side `K`. -/
def rel (F : ℕ → ℕ → Bool) {w run : ℕ} (K : Back w run) (m : ℕ) : ℕ → Finset (ℕ × ℕ)
  | 0 => ((range (m + w) ×ˢ range w) ×ˢ range 2).image
        (fun x => (x.1.1, 2 * (x.1.2 * (m + w) + x.1.1) + x.2)) ∪
      (range (m + w) ×ˢ range (P w m run)).image
        (fun x => (x.1, off K.nb w m run + x.1 * P w m run + x.2))
  | 1 => ((range w ×ˢ range (m + w)) ×ˢ range w).image
        (fun x => (2 * (x.1.1 * (m + w) + x.1.2), x.1.1 * w + x.2)) ∪
      (priv K.nb w m run).image (fun y => (y, y))
  | 2 => (range (w * w) ×ˢ range run).image (fun x => (x.1, x.1 * run + x.2)) ∪
      (priv K.nb w m run).image (fun y => (y, y))
  | 3 => ((range (w * w) ×ˢ range run) ×ˢ range w).image
        (fun x => (x.1.1 * run + x.1.2, (x.1.1 * K.nb + K.q x.1.2 x.2) * w + x.2)) ∪
      (priv K.nb w m run).image (fun y => (y, y))
  | 4 => (range (w * w * K.nb * w) ×ˢ range w).filter (fun x => K.G x.1 x.2) ∪
      (priv K.nb w m run).image (fun y => (y, y))
  | 5 => ((range m ×ˢ range w).filter (fun x => F x.1 x.2)).image (fun x => (x.2, x.1)) ∪
      (range w).image (fun k => (w - 1 - k, m + k)) ∪
      (range (m + w) ×ˢ range (P w m run)).image
        (fun x => (off K.nb w m run + x.1 * P w m run + x.2, x.1))
  | _ => ∅

variable {F : ℕ → ℕ → Bool} {w m run : ℕ} {K : Back w run}

lemma mem_priv {y : ℕ} : y ∈ priv K.nb w m run ↔
    ∃ a p, (a < m + w ∧ p < P w m run) ∧ off K.nb w m run + a * P w m run + p = y := by
  simp only [priv, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma off_le_of_priv {y : ℕ} (h : y ∈ priv K.nb w m run) : off K.nb w m run ≤ y := by
  obtain ⟨a, p, -, rfl⟩ := mem_priv.mp h
  omega

lemma mem_rel0 {t : ℕ × ℕ} : t ∈ rel F K m 0 ↔
    (∃ a c e, ((a < m + w ∧ c < w) ∧ e < 2) ∧ (a, 2 * (c * (m + w) + a) + e) = t) ∨
    (∃ a p, (a < m + w ∧ p < P w m run) ∧ (a, off K.nb w m run + a * P w m run + p) = t) := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel1 {t : ℕ × ℕ} : t ∈ rel F K m 1 ↔
    (∃ c a c2, ((c < w ∧ a < m + w) ∧ c2 < w) ∧ (2 * (c * (m + w) + a), c * w + c2) = t) ∨
    (∃ y ∈ priv K.nb w m run, (y, y) = t) := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel2 {t : ℕ × ℕ} : t ∈ rel F K m 2 ↔
    (∃ h u, (h < w * w ∧ u < run) ∧ (h, h * run + u) = t) ∨
    (∃ y ∈ priv K.nb w m run, (y, y) = t) := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel3 {t : ℕ × ℕ} : t ∈ rel F K m 3 ↔
    (∃ h u c, ((h < w * w ∧ u < run) ∧ c < w) ∧
      (h * run + u, (h * K.nb + K.q u c) * w + c) = t) ∨
    (∃ y ∈ priv K.nb w m run, (y, y) = t) := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel4 {t : ℕ × ℕ} : t ∈ rel F K m 4 ↔
    ((t.1 < w * w * K.nb * w ∧ t.2 < w) ∧ K.G t.1 t.2 = true) ∨
      (∃ y ∈ priv K.nb w m run, (y, y) = t) := by
  simp only [rel, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Finset.mem_image]

lemma mem_rel5 {t : ℕ × ℕ} : t ∈ rel F K m 5 ↔
    (∃ v j, ((v < m ∧ j < w) ∧ F v j = true) ∧ (j, v) = t) ∨
    (∃ k < w, (w - 1 - k, m + k) = t) ∨
    (∃ a p, (a < m + w ∧ p < P w m run) ∧ (off K.nb w m run + a * P w m run + p, a) = t) := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range, Prod.exists, or_assoc]

/-- The chains: a first step by its chain `c`, a hub tuple by `c2`, one chain of hub-to-meeting
tuples, a backward-hub tuple by `c3`, closer tuples by the closer, and private tuples in the
padding chain `w`. -/
def ch (nb w m _run : ℕ) : ℕ → ℕ × ℕ → Fin (w + 1)
  | 0, t => if t.2 < 2 * w * (m + w) then ClosedWalker.fin (w + 1) (t.2 / 2 / (m + w))
      else ClosedWalker.fin (w + 1) w
  | 1, t => if t.2 < w * w then ClosedWalker.fin (w + 1) (t.2 % w) else ClosedWalker.fin (w + 1) w
  | 3, t => if t.2 < w * w * nb * w then ClosedWalker.fin (w + 1) (t.2 % w)
      else ClosedWalker.fin (w + 1) w
  | 4, t => if t.2 < w then ClosedWalker.fin (w + 1) t.2 else ClosedWalker.fin (w + 1) w
  | 5, t => if t.1 < w then ClosedWalker.fin (w + 1) t.1 else ClosedWalker.fin (w + 1) w
  | _, _ => ClosedWalker.fin (w + 1) 0

lemma off_gt : 2 * w * (m + w) < off K.nb w m run ∧ w * w * run < off K.nb w m run ∧
    w * w * K.nb * w < off K.nb w m run ∧ w < off K.nb w m run := by
  unfold off
  omega

lemma ch_ne {c : ℕ} (hc : c < w)
    (h : ClosedWalker.fin (w + 1) c = ClosedWalker.fin (w + 1) w) : False := by
  have := ClosedWalker.fin_inj (by omega) (by omega) h
  omega

lemma comparable_priv {y y' : ℕ} : Comparable (y, y) (y', y') := by
  unfold Comparable
  rcases le_total y y' with h | h
  · exact Or.inl ⟨h, h⟩
  · exact Or.inr ⟨h, h⟩

lemma comparable_radix {B a a' b b' : ℕ} (hb : b < B) (hb' : b' < B) :
    Comparable (a, a * B + b) (a', a' * B + b') := by
  unfold Comparable
  rcases lt_trichotomy a a' with h | rfl | h
  · exact Or.inl ⟨h.le, (radix_lt (b' := b') hb h).le⟩
  · rcases le_total b b' with h' | h'
    · exact Or.inl ⟨le_rfl, by omega⟩
    · exact Or.inr ⟨le_rfl, by omega⟩
  · exact Or.inr ⟨h.le, (radix_lt (b' := b) hb' h).le⟩

/-- A meeting value's backward hubs lie below `w^2 nb w`. -/
lemma bk_lt {h u c : ℕ} (hh : h < w * w) (hu : u < run) (hc : c < w) :
    (h * K.nb + K.q u c) * w + c < w * w * K.nb * w := by
  have hq := K.q_lt u hu c hc
  have h1 : h * K.nb + K.q u c < w * w * K.nb := by
    have : (h + 1) * K.nb ≤ w * w * K.nb := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have h2 : (h * K.nb + K.q u c + 1) * w ≤ w * w * K.nb * w := Nat.mul_le_mul_right _ (by omega)
  nlinarith

/-- In one chain the backward hubs follow the meeting values' order. -/
lemma bk_mono {h u h' u' c : ℕ} (hu : u < run) (hu' : u' < run) (hc : c < w)
    (hle : h * run + u ≤ h' * run + u') :
    h * K.nb + K.q u c ≤ h' * K.nb + K.q u' c := by
  rcases lt_trichotomy h h' with h3 | rfl | h3
  · have hq := K.q_lt u hu c hc
    have : (h + 1) * K.nb ≤ h' * K.nb := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  · have := K.q_mono c hc u u' (by omega) hu'
    omega
  · have := radix_lt (b' := u) hu' h3
    omega

lemma ch_chain (F : ℕ → ℕ → Bool) {w run : ℕ} (K : Back w run) (m : ℕ) :
    ∀ i < 6, ∀ t ∈ rel F K m i, ∀ t' ∈ rel F K m i, ch K.nb w m run i t = ch K.nb w m run i t' →
      Comparable t t' := by
  intro i hi t ht t' ht' h
  obtain ⟨g1, g2, g3, g4⟩ := off_gt (K := K) (m := m)
  interval_cases i
  · rcases mem_rel0.mp ht with ⟨a, c, e, ⟨⟨ha, hc⟩, he⟩, rfl⟩ | ⟨a, p, ⟨ha, hp⟩, rfl⟩ <;>
      rcases mem_rel0.mp ht' with ⟨a', c', e', ⟨⟨ha', hc'⟩, he'⟩, rfl⟩ | ⟨a', p', ⟨ha', hp'⟩, rfl⟩
    · have hb : ∀ {a c e}, a < m + w → c < w → e < 2 →
          2 * (c * (m + w) + a) + e < 2 * w * (m + w) ∧
            (2 * (c * (m + w) + a) + e) / 2 / (m + w) = c := by
        intro a c e ha hc he
        have h1 : (c + 1) * (m + w) ≤ w * (m + w) := Nat.mul_le_mul_right _ (by omega)
        refine ⟨by nlinarith, ?_⟩
        rw [show (2 * (c * (m + w) + a) + e) / 2 = c * (m + w) + a by omega, radix_div ha]
      obtain ⟨h1, h2⟩ := hb ha hc he
      obtain ⟨h1', h2'⟩ := hb ha' hc' he'
      simp only [ch, h1, h1', ↓reduceIte, h2, h2'] at h
      have hcc := ClosedWalker.fin_inj (by omega) (by omega) h
      subst hcc
      unfold Comparable
      dsimp only
      rcases lt_trichotomy a a' with h3 | rfl | h3
      · exact Or.inl ⟨h3.le, by omega⟩
      · omega
      · exact Or.inr ⟨h3.le, by omega⟩
    · have h1 : 2 * (c * (m + w) + a) + e < 2 * w * (m + w) := by
        have : (c + 1) * (m + w) ≤ w * (m + w) := Nat.mul_le_mul_right _ (by omega)
        nlinarith
      have h1' : ¬ (off K.nb w m run + a' * P w m run + p' < 2 * w * (m + w)) := by omega
      simp only [ch, h1, h1', ↓reduceIte] at h
      rw [show (2 * (c * (m + w) + a) + e) / 2 = c * (m + w) + a by omega, radix_div ha] at h
      exact (ch_ne hc h).elim
    · have h1 : 2 * (c' * (m + w) + a') + e' < 2 * w * (m + w) := by
        have : (c' + 1) * (m + w) ≤ w * (m + w) := Nat.mul_le_mul_right _ (by omega)
        nlinarith
      have h1' : ¬ (off K.nb w m run + a * P w m run + p < 2 * w * (m + w)) := by omega
      simp only [ch, h1, h1', ↓reduceIte] at h
      rw [show (2 * (c' * (m + w) + a') + e') / 2 = c' * (m + w) + a' by omega,
        radix_div ha'] at h
      exact (ch_ne hc' h.symm).elim
    · unfold Comparable
      dsimp only
      rcases lt_trichotomy a a' with h3 | rfl | h3
      · exact Or.inl ⟨h3.le, by have := radix_lt (b' := p') hp h3; omega⟩
      · rcases le_total p p' with h4 | h4
        · exact Or.inl ⟨le_rfl, by omega⟩
        · exact Or.inr ⟨le_rfl, by omega⟩
      · exact Or.inr ⟨h3.le, by have := radix_lt (b' := p) hp' h3; omega⟩
  · rcases mem_rel1.mp ht with ⟨c, a, c2, ⟨⟨hc, ha⟩, hc2⟩, rfl⟩ | ⟨y, hy, rfl⟩ <;>
      rcases mem_rel1.mp ht' with ⟨c', a', c2', ⟨⟨hc', ha'⟩, hc2'⟩, rfl⟩ | ⟨y', hy', rfl⟩
    · have h1 : c * w + c2 < w * w := by nlinarith
      have h1' : c' * w + c2' < w * w := by nlinarith
      simp only [ch, h1, h1', ↓reduceIte, radix_mod hc2, radix_mod hc2'] at h
      have hcc := ClosedWalker.fin_inj (by omega) (by omega) h
      subst hcc
      unfold Comparable
      dsimp only
      rcases lt_trichotomy c c' with h3 | rfl | h3
      · have h4 := radix_lt (b' := a') ha h3
        have h5 : c * w < c' * w := Nat.mul_lt_mul_of_pos_right h3 (by omega)
        exact Or.inl ⟨by omega, by omega⟩
      · rcases le_total a a' with h4 | h4
        · exact Or.inl ⟨by omega, le_rfl⟩
        · exact Or.inr ⟨by omega, le_rfl⟩
      · have h4 := radix_lt (b' := a) ha' h3
        have h5 : c' * w < c * w := Nat.mul_lt_mul_of_pos_right h3 (by omega)
        exact Or.inr ⟨by omega, by omega⟩
    · have h1 : c * w + c2 < w * w := by nlinarith
      have h1' : ¬ (y' < w * w) := by have := off_le_of_priv hy'; nlinarith
      simp only [ch, h1, h1', ↓reduceIte, radix_mod hc2] at h
      exact (ch_ne hc2 h).elim
    · have h1 : c' * w + c2' < w * w := by nlinarith
      have h1' : ¬ (y < w * w) := by have := off_le_of_priv hy; nlinarith
      simp only [ch, h1, h1', ↓reduceIte, radix_mod hc2'] at h
      exact (ch_ne hc2' h.symm).elim
    · exact comparable_priv
  · rcases mem_rel2.mp ht with ⟨h0, u, ⟨hh, hu⟩, rfl⟩ | ⟨y, hy, rfl⟩ <;>
      rcases mem_rel2.mp ht' with ⟨h0', u', ⟨hh', hu'⟩, rfl⟩ | ⟨y', hy', rfl⟩
    · exact comparable_radix hu hu'
    · have := off_le_of_priv hy'
      have h5 : h0 * run + u < w * w * run := by nlinarith
      exact Or.inl ⟨by nlinarith, by omega⟩
    · have := off_le_of_priv hy
      have h5 : h0' * run + u' < w * w * run := by nlinarith
      exact Or.inr ⟨by nlinarith, by omega⟩
    · exact comparable_priv
  · rcases mem_rel3.mp ht with ⟨h0, u, c, ⟨⟨hh, hu⟩, hc⟩, rfl⟩ | ⟨y, hy, rfl⟩ <;>
      rcases mem_rel3.mp ht' with ⟨h0', u', c', ⟨⟨hh', hu'⟩, hc'⟩, rfl⟩ | ⟨y', hy', rfl⟩
    · have h1 := bk_lt (K := K) hh hu hc
      have h1' := bk_lt (K := K) hh' hu' hc'
      simp only [ch, h1, h1', ↓reduceIte, radix_mod hc, radix_mod hc'] at h
      have hcc := ClosedWalker.fin_inj (by omega) (by omega) h
      subst hcc
      unfold Comparable
      dsimp only
      rcases le_total (h0 * run + u) (h0' * run + u') with h3 | h3
      · have := Nat.mul_le_mul_right w (bk_mono (K := K) hu hu' hc h3)
        exact Or.inl ⟨h3, by omega⟩
      · have := Nat.mul_le_mul_right w (bk_mono (K := K) hu' hu hc h3)
        exact Or.inr ⟨h3, by omega⟩
    · have h1 := bk_lt (K := K) hh hu hc
      have h1' : ¬ (y' < w * w * K.nb * w) := by have := off_le_of_priv hy'; omega
      simp only [ch, h1, h1', ↓reduceIte, radix_mod hc] at h
      exact (ch_ne hc h).elim
    · have h1 := bk_lt (K := K) hh' hu' hc'
      have h1' : ¬ (y < w * w * K.nb * w) := by have := off_le_of_priv hy; omega
      simp only [ch, h1, h1', ↓reduceIte, radix_mod hc'] at h
      exact (ch_ne hc' h.symm).elim
    · exact comparable_priv
  · rcases mem_rel4.mp ht with ⟨⟨hb, hj⟩, -⟩ | ⟨y, hy, rfl⟩ <;>
      rcases mem_rel4.mp ht' with ⟨⟨hb', hj'⟩, -⟩ | ⟨y', hy', rfl⟩
    · simp only [ch, hj, hj', ↓reduceIte] at h
      have hjj := ClosedWalker.fin_inj (by omega) (by omega) h
      unfold Comparable
      rcases le_total t.1 t'.1 with h3 | h3
      · exact Or.inl ⟨h3, hjj.le⟩
      · exact Or.inr ⟨h3, hjj.ge⟩
    · have h1' : ¬ (y' < w) := by have := off_le_of_priv hy'; omega
      simp only [ch, hj, h1', ↓reduceIte] at h
      exact (ch_ne hj h).elim
    · have h1 : ¬ (y < w) := by have := off_le_of_priv hy; omega
      simp only [ch, hj', h1, ↓reduceIte] at h
      exact (ch_ne hj' h.symm).elim
    · exact comparable_priv
  · have hcl : ∀ s ∈ rel F K m 5, s.1 < w ∨ off K.nb w m run ≤ s.1 := by
      intro s hs
      rcases mem_rel5.mp hs with ⟨v, j, ⟨⟨-, hj⟩, -⟩, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨a, p, -, rfl⟩
      · exact Or.inl hj
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    have hpriv : ∀ s ∈ rel F K m 5, off K.nb w m run ≤ s.1 →
        ∃ a p, p < P w m run ∧ s = (off K.nb w m run + a * P w m run + p, a) := by
      intro s hs hge
      rcases mem_rel5.mp hs with ⟨v, j, ⟨⟨-, hj⟩, -⟩, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨a, p, ⟨-, hp⟩, rfl⟩
      · exact absurd hge (by omega)
      · exact absurd hge (by omega)
      · exact ⟨a, p, hp, rfl⟩
    rcases hcl t ht with h1 | h1 <;> rcases hcl t' ht' with h1' | h1'
    · simp only [ch, h1, h1', ↓reduceIte] at h
      have hjj := ClosedWalker.fin_inj (by omega) (by omega) h
      unfold Comparable
      rcases le_total t.2 t'.2 with h3 | h3
      · exact Or.inl ⟨hjj.le, h3⟩
      · exact Or.inr ⟨hjj.ge, h3⟩
    · have h2 : ¬ (t'.1 < w) := by omega
      simp only [ch, h1, h2, ↓reduceIte] at h
      exact (ch_ne h1 h).elim
    · have h2 : ¬ (t.1 < w) := by omega
      simp only [ch, h1', h2, ↓reduceIte] at h
      exact (ch_ne h1' h.symm).elim
    · obtain ⟨a, p, hp, rfl⟩ := hpriv t ht h1
      obtain ⟨a', p', hp', rfl⟩ := hpriv t' ht' h1'
      unfold Comparable
      dsimp only
      rcases lt_trichotomy a a' with h3 | rfl | h3
      · exact Or.inl ⟨by have := radix_lt (b' := p') hp h3; omega, h3.le⟩
      · rcases le_total p p' with h4 | h4
        · exact Or.inl ⟨by omega, le_rfl⟩
        · exact Or.inr ⟨by omega, le_rfl⟩
      · exact Or.inr ⟨by have := radix_lt (b' := p) hp' h3; omega, h3.le⟩

/-- The family as a chain graph with `w + 1` chains. -/
abbrev graph (F : ℕ → ℕ → Bool) {w run : ℕ} (K : Back w run) (m : ℕ) : ChainGraph ℕ ℕ (w + 1) :=
  SixDomains.graph (ch K.nb w m run) (ch_chain F K m)

/-- The `w` sentinel tuples are pairwise incomparable, so every chain cover of the closers'
relation spends `w` chains on them, one per closer. -/
lemma sentinels_incomparable {k k' : ℕ} (hk : k < w) (hk' : k' < w) (hne : k ≠ k') :
    ¬ Comparable (w - 1 - k, m + k) (w - 1 - k', m + k') := by
  simp only [Comparable]
  omega

lemma t0 {a c e : ℕ} (ha : a < m + w) (hc : c < w) (he : e < 2) :
    (6 * a, 6 * (2 * (c * (m + w) + a) + e) + 1) ∈ (graph F K m).E := by
  change _ ∈ E (rel F K m)
  simpa using mem_E_of (R := rel F K m) (i := 0) (by norm_num)
    (mem_rel0.mpr (Or.inl ⟨a, c, e, ⟨⟨ha, hc⟩, he⟩, rfl⟩))

lemma t1 {c a c2 : ℕ} (hc : c < w) (ha : a < m + w) (hc2 : c2 < w) :
    (6 * (2 * (c * (m + w) + a)) + 1, 6 * (c * w + c2) + 2) ∈ (graph F K m).E := by
  change _ ∈ E (rel F K m)
  simpa using mem_E_of (R := rel F K m) (i := 1) (by norm_num)
    (mem_rel1.mpr (Or.inl ⟨c, a, c2, ⟨⟨hc, ha⟩, hc2⟩, rfl⟩))

lemma t2 {h u : ℕ} (hh : h < w * w) (hu : u < run) :
    (6 * h + 2, 6 * (h * run + u) + 3) ∈ (graph F K m).E := by
  change _ ∈ E (rel F K m)
  simpa using mem_E_of (R := rel F K m) (i := 2) (by norm_num)
    (mem_rel2.mpr (Or.inl ⟨h, u, ⟨hh, hu⟩, rfl⟩))

lemma t3 {h u c : ℕ} (hh : h < w * w) (hu : u < run) (hc : c < w) :
    (6 * (h * run + u) + 3, 6 * ((h * K.nb + K.q u c) * w + c) + 4) ∈ (graph F K m).E := by
  change _ ∈ E (rel F K m)
  simpa using mem_E_of (R := rel F K m) (i := 3) (a := h * run + u)
    (b := (h * K.nb + K.q u c) * w + c) (by norm_num)
    (mem_rel3.mpr (Or.inl ⟨h, u, c, ⟨⟨hh, hu⟩, hc⟩, rfl⟩))

lemma t4 {b j : ℕ} (hb : b < w * w * K.nb * w) (hj : j < w) (hG : K.G b j = true) :
    (6 * b + 4, 6 * j + 5) ∈ (graph F K m).E := by
  change _ ∈ E (rel F K m)
  simpa using mem_E_of (R := rel F K m) (i := 4) (a := b) (b := j) (by norm_num)
    (mem_rel4.mpr (Or.inl ⟨⟨hb, hj⟩, hG⟩))

lemma t5 {v j : ℕ} (hv : v < m) (hj : j < w) (hf : F v j = true) :
    (6 * j + 5, 6 * v) ∈ (graph F K m).E := by
  change _ ∈ E (rel F K m)
  simpa using mem_E_of (R := rel F K m) (i := 5) (by norm_num)
    (mem_rel5.mpr (Or.inl ⟨v, j, ⟨⟨hv, hj⟩, hf⟩, rfl⟩))

/-- An alpha's out-tuples: two first steps per chain and its private ones. -/
lemma outdeg_alpha {a : ℕ} (ha : a < m + w) :
    2 * w + P w m run ≤ ((rel F K m 0).filter (fun t => t.1 = a)).card := by
  have g := (off_gt (K := K) (m := m)).1
  let f₁ : ℕ × ℕ → ℕ × ℕ := fun x => (a, 2 * (x.1 * (m + w) + a) + x.2)
  let f₂ : ℕ → ℕ × ℕ := fun p => (a, off K.nb w m run + a * P w m run + p)
  have hsub : (range w ×ˢ range 2).image f₁ ∪ (range (P w m run)).image f₂ ⊆
      (rel F K m 0).filter (fun t => t.1 = a) := by
    intro t ht
    rcases Finset.mem_union.mp ht with ht | ht
    · obtain ⟨⟨c, e⟩, hx, rfl⟩ := Finset.mem_image.mp ht
      simp only [Finset.mem_product, Finset.mem_range] at hx
      exact Finset.mem_filter.mpr ⟨mem_rel0.mpr (Or.inl ⟨a, c, e, ⟨⟨ha, hx.1⟩, hx.2⟩, rfl⟩), rfl⟩
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
      exact Finset.mem_filter.mpr
        ⟨mem_rel0.mpr (Or.inr ⟨a, p, ⟨ha, Finset.mem_range.mp hp⟩, rfl⟩), rfl⟩
  have hinj₁ : Set.InjOn f₁ ↑(range w ×ˢ range 2) := by
    intro x hx y hy h
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [f₁, Prod.mk.injEq] at h
    have h1 : x.1 * (m + w) + a = y.1 * (m + w) + a := by omega
    have h2 := (radix_inj ha ha h1).1
    exact Prod.ext h2 (by omega)
  have hinj₂ : Function.Injective f₂ := by
    intro p p' h
    simp only [f₂, Prod.mk.injEq] at h
    omega
  have hdisj : Disjoint ((range w ×ˢ range 2).image f₁) ((range (P w m run)).image f₂) := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    obtain ⟨⟨c, e⟩, hx, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨p, -, hp⟩ := Finset.mem_image.mp h2
    simp only [Finset.mem_product, Finset.mem_range] at hx
    simp only [f₁, f₂, Prod.mk.injEq] at hp
    have : (c + 1) * (m + w) ≤ w * (m + w) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have h := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj₁,
    Finset.card_image_of_injective _ hinj₂, Finset.card_product, Finset.card_range,
    Finset.card_range, Finset.card_range] at h
  omega

/-- An alpha's in-tuples include its private ones. -/
lemma indeg_alpha {a : ℕ} (ha : a < m + w) :
    P w m run ≤ ((rel F K m 5).filter (fun t => t.2 = a)).card := by
  have hsub : (range (P w m run)).image (fun p => (off K.nb w m run + a * P w m run + p, a)) ⊆
      (rel F K m 5).filter (fun t => t.2 = a) := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_filter.mpr
      ⟨mem_rel5.mpr (Or.inr (Or.inr ⟨a, p, ⟨ha, Finset.mem_range.mp hp⟩, rfl⟩)), rfl⟩
  have hinj : Function.Injective (fun p => (off K.nb w m run + a * P w m run + p, a)) := by
    intro p p' h
    simp only [Prod.mk.injEq] at h
    omega
  have h := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injective _ hinj, Finset.card_range] at h

/-- So an alpha's degree is at least `2 w + 2 P`. -/
lemma deg_alpha {a : ℕ} (ha : a < m + w) :
    2 * w + 2 * P w m run ≤ (graph F K m).deg (6 * a) := by
  unfold ChainGraph.deg
  rw [outdeg_eq, indeg_eq]
  have h6 : 6 * a % 6 = 0 := by omega
  have h7 : 6 * a / 6 = a := by omega
  rw [h6, h7]
  have h1 := outdeg_alpha (F := F) (K := K) ha
  have h2 := indeg_alpha (F := F) (K := K) ha
  simp only [Nat.zero_add, Nat.reduceMod] at h2 ⊢
  omega

/-- An alpha's out-tuples: at most two first steps per chain and its private ones. -/
lemma outdeg_alpha_le {a : ℕ} :
    ((rel F K m 0).filter (fun t => t.1 = a)).card ≤ 2 * w + P w m run := by
  have hsub : (rel F K m 0).filter (fun t => t.1 = a) ⊆
      (range w ×ˢ range 2).image (fun x => (a, 2 * (x.1 * (m + w) + a) + x.2)) ∪
        (range (P w m run)).image (fun p => (a, off K.nb w m run + a * P w m run + p)) := by
    intro t ht
    obtain ⟨ht, hx⟩ := Finset.mem_filter.mp ht
    rcases mem_rel0.mp ht with ⟨a', c, e, ⟨⟨-, hc⟩, he⟩, rfl⟩ | ⟨a', p, ⟨-, hp⟩, rfl⟩
    · dsimp only at hx
      subst hx
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(c, e),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr hc, Finset.mem_range.mpr he⟩, rfl⟩)
    · dsimp only at hx
      subst hx
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, Finset.mem_range.mpr hp, rfl⟩)
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ (range w ×ˢ range 2).card + (range (P w m run)).card :=
        Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 2 * w + P w m run := by
        rw [Finset.card_product, Finset.card_range, Finset.card_range, Finset.card_range]
        ring

/-- An alpha's in-tuples: at most one per closer, a sentinel's closer, and its private ones. -/
lemma indeg_alpha_le {a : ℕ} :
    ((rel F K m 5).filter (fun t => t.2 = a)).card ≤ w + 1 + P w m run := by
  have hsub : (rel F K m 5).filter (fun t => t.2 = a) ⊆
      ((range w).image (fun j => (j, a)) ∪ {(w - 1 - (a - m), a)}) ∪
        (range (P w m run)).image (fun p => (off K.nb w m run + a * P w m run + p, a)) := by
    intro t ht
    obtain ⟨ht, hx⟩ := Finset.mem_filter.mp ht
    rcases mem_rel5.mp ht with ⟨v, j, ⟨⟨-, hj⟩, -⟩, rfl⟩ | ⟨k, -, rfl⟩ | ⟨a', p, ⟨-, hp⟩, rfl⟩
    · dsimp only at hx
      subst hx
      exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩))
    · dsimp only at hx
      subst hx
      refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton.mpr ?_))
      rw [show m + k - m = k by omega]
    · dsimp only at hx
      subst hx
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, Finset.mem_range.mpr hp, rfl⟩)
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add (Finset.card_union_le _ _) le_rfl
    _ ≤ (range w).card + 1 + (range (P w m run)).card := by
        rw [Finset.card_singleton]
        exact Nat.add_le_add (Nat.add_le_add_right Finset.card_image_le 1) Finset.card_image_le
    _ = w + 1 + P w m run := by rw [Finset.card_range, Finset.card_range]

/-- So an alpha's degree is at most `3 w + 1 + 2 P`. -/
lemma deg_alpha_le {a : ℕ} : (graph F K m).deg (6 * a) ≤ 3 * w + 1 + 2 * P w m run := by
  unfold ChainGraph.deg
  rw [outdeg_eq, indeg_eq]
  have h6 : 6 * a % 6 = 0 := by omega
  have h7 : 6 * a / 6 = a := by omega
  rw [h6, h7]
  have h1 := outdeg_alpha_le (F := F) (K := K) (m := m) (a := a)
  have h2 := indeg_alpha_le (F := F) (K := K) (m := m) (a := a)
  simp only [Nat.zero_add, Nat.reduceMod]
  omega

/-- A closer takes every backward hub feeding it. -/
lemma indeg_closer_ge {j : ℕ} (hj : j < w) :
    ((range (w * w * K.nb * w)).filter (fun b => K.G b j = true)).card ≤
      (graph F K m).indeg (6 * j + 5) := by
  rw [indeg_eq]
  have h1 : (6 * j + 5) % 6 = 5 := by omega
  have h2 : (6 * j + 5) / 6 = j := by omega
  rw [h1, h2]
  simp only [Nat.reduceAdd, Nat.reduceMod]
  have hsub : ((range (w * w * K.nb * w)).filter (fun b => K.G b j = true)).image
      (fun b => (b, j)) ⊆ (rel F K m 4).filter (fun t => t.2 = j) := by
    intro t ht
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hb, hG⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr
      ⟨mem_rel4.mpr (Or.inl ⟨⟨Finset.mem_range.mp hb, hj⟩, hG⟩), rfl⟩
  calc _ = _ := (Finset.card_image_of_injective _ (fun b b' h => (Prod.mk.inj h).1)).symm
    _ ≤ _ := Finset.card_le_card hsub

/-- A first step has one in-tuple. -/
lemma in1_le (x : ℕ) : ((rel F K m 0).filter (fun t => t.2 = x)).card ≤ 1 := by
  have g := (off_gt (K := K) (m := m)).1
  refine Finset.card_le_one.mpr fun t ht t' ht' => ?_
  obtain ⟨ht, hx⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht', hx'⟩ := Finset.mem_filter.mp ht'
  rcases mem_rel0.mp ht with ⟨a, c, e, ⟨⟨ha, hc⟩, he⟩, rfl⟩ | ⟨a, p, ⟨ha, hp⟩, rfl⟩ <;>
    rcases mem_rel0.mp ht' with ⟨a', c', e', ⟨⟨ha', hc'⟩, he'⟩, rfl⟩ | ⟨a', p', ⟨ha', hp'⟩, rfl⟩ <;>
    simp only at hx hx'
  · have h1 : c * (m + w) + a = c' * (m + w) + a' := by omega
    obtain ⟨rfl, rfl⟩ := radix_inj ha ha' h1
    have : e = e' := by omega
    rw [this]
  · have : (c + 1) * (m + w) ≤ w * (m + w) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  · have : (c' + 1) * (m + w) ≤ w * (m + w) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  · have h1 : a * P w m run + p = a' * P w m run + p' := by omega
    obtain ⟨rfl, rfl⟩ := radix_inj hp hp' h1
    rfl

lemma ww_lt_off : w * w < off K.nb w m run := by
  have h1 := (off_gt (K := K) (m := m)).1
  have h2 : w * w ≤ 2 * w * (m + w) := by nlinarith
  omega

/-- A first step's hub tuples: one per chain, and its private one. -/
lemma out1_le (x : ℕ) : ((rel F K m 1).filter (fun t => t.1 = x)).card ≤ w + 1 := by
  have g := (off_gt (K := K) (m := m)).1
  have g' := ww_lt_off (K := K) (m := m)
  refine card_le_of_injOn' (fun t => if t.2 < w * w then t.2 % w else w)
    (fun t ht => ?_) (fun t ht t' ht' h => ?_)
  · rcases mem_rel1.mp (Finset.mem_filter.mp ht).1 with
      ⟨c, a, c2, ⟨⟨hc, ha⟩, hc2⟩, rfl⟩ | ⟨y, hy, rfl⟩
    · have h1 : c * w + c2 < w * w := by nlinarith
      simp only [h1, ↓reduceIte, radix_mod hc2]
      omega
    · have h1 : ¬ (y < w * w) := by have := off_le_of_priv hy; omega
      simp only [h1, ↓reduceIte]
      omega
  · obtain ⟨ht, hx⟩ := Finset.mem_filter.mp ht
    obtain ⟨ht', hx'⟩ := Finset.mem_filter.mp ht'
    rcases mem_rel1.mp ht with ⟨c, a, c2, ⟨⟨hc, ha⟩, hc2⟩, rfl⟩ | ⟨y, hy, rfl⟩ <;>
      rcases mem_rel1.mp ht' with ⟨c', a', c2', ⟨⟨hc', ha'⟩, hc2'⟩, rfl⟩ | ⟨y', hy', rfl⟩ <;>
      simp only at hx hx'
    · have h1 : c * w + c2 < w * w := by nlinarith
      have h1' : c' * w + c2' < w * w := by nlinarith
      simp only [h1, h1', ↓reduceIte, radix_mod hc2, radix_mod hc2'] at h
      have h2 : c * (m + w) + a = c' * (m + w) + a' := by omega
      obtain ⟨rfl, rfl⟩ := radix_inj ha ha' h2
      rw [h]
    · have := off_le_of_priv hy'
      have : (c + 1) * (m + w) ≤ w * (m + w) := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    · have := off_le_of_priv hy
      have : (c' + 1) * (m + w) ≤ w * (m + w) := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    · rw [show y = y' by omega]

/-- A hub's in-tuples: one per alpha of its chain, and its private one. -/
lemma in2_le (x : ℕ) : ((rel F K m 1).filter (fun t => t.2 = x)).card ≤ m + w + 1 := by
  have g := (off_gt (K := K) (m := m)).1
  have g' := ww_lt_off (K := K) (m := m)
  refine card_le_of_injOn' (fun t => if t.1 < 2 * w * (m + w) then t.1 / 2 % (m + w) else m + w)
    (fun t ht => ?_) (fun t ht t' ht' h => ?_)
  · rcases mem_rel1.mp (Finset.mem_filter.mp ht).1 with
      ⟨c, a, c2, ⟨⟨hc, ha⟩, hc2⟩, rfl⟩ | ⟨y, hy, rfl⟩
    · have h1 : 2 * (c * (m + w) + a) < 2 * w * (m + w) := by
        have : (c + 1) * (m + w) ≤ w * (m + w) := Nat.mul_le_mul_right _ (by omega)
        nlinarith
      simp only [h1, ↓reduceIte]
      have := Nat.mod_lt (2 * (c * (m + w) + a) / 2) (show 0 < m + w by omega)
      omega
    · have h1 : ¬ (y < 2 * w * (m + w)) := by have := off_le_of_priv hy; omega
      simp only [h1, ↓reduceIte]
      omega
  · obtain ⟨ht, hx⟩ := Finset.mem_filter.mp ht
    obtain ⟨ht', hx'⟩ := Finset.mem_filter.mp ht'
    rcases mem_rel1.mp ht with ⟨c, a, c2, ⟨⟨hc, ha⟩, hc2⟩, rfl⟩ | ⟨y, hy, rfl⟩ <;>
      rcases mem_rel1.mp ht' with ⟨c', a', c2', ⟨⟨hc', ha'⟩, hc2'⟩, rfl⟩ | ⟨y', hy', rfl⟩ <;>
      simp only at hx hx'
    · have h1 : 2 * (c * (m + w) + a) < 2 * w * (m + w) := by
        have : (c + 1) * (m + w) ≤ w * (m + w) := Nat.mul_le_mul_right _ (by omega)
        nlinarith
      have h1' : 2 * (c' * (m + w) + a') < 2 * w * (m + w) := by
        have : (c' + 1) * (m + w) ≤ w * (m + w) := Nat.mul_le_mul_right _ (by omega)
        nlinarith
      simp only [h1, h1', ↓reduceIte] at h
      rw [show 2 * (c * (m + w) + a) / 2 = c * (m + w) + a by omega,
        show 2 * (c' * (m + w) + a') / 2 = c' * (m + w) + a' by omega,
        radix_mod ha, radix_mod ha'] at h
      subst h
      obtain ⟨rfl, rfl⟩ := radix_inj hc2 hc2' (by omega : c * w + c2 = c' * w + c2')
      rfl
    · have := off_le_of_priv hy'
      have : c * w + c2 < w * w := by nlinarith
      omega
    · have := off_le_of_priv hy
      have : c' * w + c2' < w * w := by nlinarith
      omega
    · rw [show y = y' by omega]

/-- A hub's meeting tuples: its run, and its private one. -/
lemma out2_le (x : ℕ) : ((rel F K m 2).filter (fun t => t.1 = x)).card ≤ run + 1 := by
  have g := (off_gt (K := K) (m := m)).2.1
  have g' := ww_lt_off (K := K) (m := m)
  refine card_le_of_injOn' (fun t => if t.2 < w * w * run then t.2 % run else run)
    (fun t ht => ?_) (fun t ht t' ht' h => ?_)
  · rcases mem_rel2.mp (Finset.mem_filter.mp ht).1 with ⟨h0, u, ⟨hh, hu⟩, rfl⟩ | ⟨y, hy, rfl⟩
    · have h1 : h0 * run + u < w * w * run := by nlinarith
      simp only [h1, ↓reduceIte, radix_mod hu]
      omega
    · have h1 : ¬ (y < w * w * run) := by have := off_le_of_priv hy; omega
      simp only [h1, ↓reduceIte]
      omega
  · obtain ⟨ht, hx⟩ := Finset.mem_filter.mp ht
    obtain ⟨ht', hx'⟩ := Finset.mem_filter.mp ht'
    rcases mem_rel2.mp ht with ⟨h0, u, ⟨hh, hu⟩, rfl⟩ | ⟨y, hy, rfl⟩ <;>
      rcases mem_rel2.mp ht' with ⟨h0', u', ⟨hh', hu'⟩, rfl⟩ | ⟨y', hy', rfl⟩ <;>
      simp only at hx hx'
    · have h1 : h0 * run + u < w * w * run := by nlinarith
      have h1' : h0' * run + u' < w * w * run := by nlinarith
      simp only [h1, h1', ↓reduceIte, radix_mod hu, radix_mod hu'] at h
      rw [show h0 = h0' by omega, h]
    · have := off_le_of_priv hy'
      omega
    · have := off_le_of_priv hy
      omega
    · rw [show y = y' by omega]

/-- A meeting value has one in-tuple. -/
lemma in3_le (x : ℕ) : ((rel F K m 2).filter (fun t => t.2 = x)).card ≤ 1 := by
  have g := (off_gt (K := K) (m := m)).2.1
  refine Finset.card_le_one.mpr fun t ht t' ht' => ?_
  obtain ⟨ht, hx⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht', hx'⟩ := Finset.mem_filter.mp ht'
  rcases mem_rel2.mp ht with ⟨h0, u, ⟨hh, hu⟩, rfl⟩ | ⟨y, hy, rfl⟩ <;>
    rcases mem_rel2.mp ht' with ⟨h0', u', ⟨hh', hu'⟩, rfl⟩ | ⟨y', hy', rfl⟩ <;>
    simp only at hx hx'
  · obtain ⟨rfl, rfl⟩ := radix_inj hu hu' (by omega : h0 * run + u = h0' * run + u')
    rfl
  · have := off_le_of_priv hy'
    have : h0 * run + u < w * w * run := by nlinarith
    omega
  · have := off_le_of_priv hy
    have : h0' * run + u' < w * w * run := by nlinarith
    omega
  · rw [show y = y' by omega]

/-- A meeting value's backward-hub tuples: one per chain, and its private one. -/
lemma out3_le (x : ℕ) : ((rel F K m 3).filter (fun t => t.1 = x)).card ≤ w + 1 := by
  have g := off_gt (K := K) (m := m)
  refine card_le_of_injOn' (fun t => if t.2 < w * w * K.nb * w then t.2 % w else w)
    (fun t ht => ?_) (fun t ht t' ht' h => ?_)
  · rcases mem_rel3.mp (Finset.mem_filter.mp ht).1 with
      ⟨h0, u, c, ⟨⟨hh, hu⟩, hc⟩, rfl⟩ | ⟨y, hy, rfl⟩
    · simp only [bk_lt (K := K) hh hu hc, ↓reduceIte, radix_mod hc]
      omega
    · have h1 : ¬ (y < w * w * K.nb * w) := by have := off_le_of_priv hy; omega
      simp only [h1, ↓reduceIte]
      omega
  · obtain ⟨ht, hx⟩ := Finset.mem_filter.mp ht
    obtain ⟨ht', hx'⟩ := Finset.mem_filter.mp ht'
    rcases mem_rel3.mp ht with ⟨h0, u, c, ⟨⟨hh, hu⟩, hc⟩, rfl⟩ | ⟨y, hy, rfl⟩ <;>
      rcases mem_rel3.mp ht' with ⟨h0', u', c', ⟨⟨hh', hu'⟩, hc'⟩, rfl⟩ | ⟨y', hy', rfl⟩ <;>
      simp only at hx hx'
    · simp only [bk_lt (K := K) hh hu hc, bk_lt (K := K) hh' hu' hc', ↓reduceIte, radix_mod hc,
        radix_mod hc'] at h
      obtain ⟨rfl, rfl⟩ := radix_inj hu hu' (by omega : h0 * run + u = h0' * run + u')
      rw [h]
    · have := off_le_of_priv hy'
      have : h0 * run + u < w * w * run := by nlinarith
      omega
    · have := off_le_of_priv hy
      have : h0' * run + u' < w * w * run := by nlinarith
      omega
    · rw [show y = y' by omega]

/-- A backward hub's in-tuples: its block's meeting values, and its private one. -/
lemma in4_le (x : ℕ) : ((rel F K m 3).filter (fun t => t.2 = x)).card ≤ run + 1 := by
  have g := off_gt (K := K) (m := m)
  refine card_le_of_injOn' (fun t => if t.1 < w * w * run then t.1 % run else run)
    (fun t ht => ?_) (fun t ht t' ht' h => ?_)
  · rcases mem_rel3.mp (Finset.mem_filter.mp ht).1 with
      ⟨h0, u, c, ⟨⟨hh, hu⟩, hc⟩, rfl⟩ | ⟨y, hy, rfl⟩
    · have h1 : h0 * run + u < w * w * run := by nlinarith
      simp only [h1, ↓reduceIte, radix_mod hu]
      omega
    · have h1 : ¬ (y < w * w * run) := by have := off_le_of_priv hy; omega
      simp only [h1, ↓reduceIte]
      omega
  · obtain ⟨ht, hx⟩ := Finset.mem_filter.mp ht
    obtain ⟨ht', hx'⟩ := Finset.mem_filter.mp ht'
    rcases mem_rel3.mp ht with ⟨h0, u, c, ⟨⟨hh, hu⟩, hc⟩, rfl⟩ | ⟨y, hy, rfl⟩ <;>
      rcases mem_rel3.mp ht' with ⟨h0', u', c', ⟨⟨hh', hu'⟩, hc'⟩, rfl⟩ | ⟨y', hy', rfl⟩ <;>
      simp only at hx hx'
    · have h1 : h0 * run + u < w * w * run := by nlinarith
      have h1' : h0' * run + u' < w * w * run := by nlinarith
      simp only [h1, h1', ↓reduceIte, radix_mod hu, radix_mod hu'] at h
      obtain ⟨h2, rfl⟩ := radix_inj hc hc' (by omega :
        (h0 * K.nb + K.q u c) * w + c = (h0' * K.nb + K.q u' c') * w + c')
      obtain ⟨rfl, -⟩ := radix_inj (K.q_lt u hu c hc) (K.q_lt u' hu' c hc) h2
      rw [h]
    · have := off_le_of_priv hy'
      have := bk_lt (K := K) hh hu hc
      omega
    · have := off_le_of_priv hy
      have := bk_lt (K := K) hh' hu' hc'
      omega
    · rw [show y = y' by omega]

/-- A backward hub's closer tuples: one per closer, and its private one. -/
lemma out4_le (x : ℕ) : ((rel F K m 4).filter (fun t => t.1 = x)).card ≤ w + 1 := by
  have g := off_gt (K := K) (m := m)
  refine card_le_of_injOn' (fun t => if t.2 < w then t.2 else w)
    (fun t _ => by split_ifs <;> omega) (fun t ht t' ht' h => ?_)
  obtain ⟨ht, hx⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht', hx'⟩ := Finset.mem_filter.mp ht'
  rcases mem_rel4.mp ht with ⟨⟨hb, hj⟩, -⟩ | ⟨y, hy, rfl⟩ <;>
    rcases mem_rel4.mp ht' with ⟨⟨hb', hj'⟩, -⟩ | ⟨y', hy', rfl⟩
  · simp only [hj, hj', ↓reduceIte] at h
    exact Prod.ext (hx.trans hx'.symm) h
  · have := off_le_of_priv hy'
    simp only at hx'
    omega
  · have := off_le_of_priv hy
    simp only at hx
    omega
  · simp only at hx hx'
    rw [show y = y' by omega]

/-- A closer's backward-hub tuples: one per backward hub feeding it, and its private one. -/
lemma in5_le (x : ℕ) : ((rel F K m 4).filter (fun t => t.2 = x)).card ≤
    ((range (w * w * K.nb * w)).filter (fun b => K.G b x = true)).card + 1 := by
  have hsub : (rel F K m 4).filter (fun t => t.2 = x) ⊆
      ((range (w * w * K.nb * w)).filter (fun b => K.G b x = true)).image (fun b => (b, x)) ∪
        {(x, x)} := by
    intro t ht
    obtain ⟨ht, hx⟩ := Finset.mem_filter.mp ht
    rcases mem_rel4.mp ht with ⟨⟨hb, -⟩, hG⟩ | ⟨y, -, rfl⟩
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t.1, ?_, Prod.ext rfl hx.symm⟩)
      rw [hx] at hG
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb, hG⟩
    · dsimp only at hx
      subst hx
      exact Finset.mem_union_right _ (Finset.mem_singleton.mpr rfl)
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := by
      rw [Finset.card_singleton]
      exact Nat.add_le_add_right Finset.card_image_le 1

/-- A closer's alpha tuples: one per alpha below `m`, and its sentinel; a private value's one. -/
lemma out5_le (x : ℕ) : ((rel F K m 5).filter (fun t => t.1 = x)).card ≤ m + 1 := by
  have g := off_gt (K := K) (m := m)
  refine card_le_of_injOn' (fun t => if t.2 < m then t.2 else m)
    (fun t _ => by split_ifs <;> omega) (fun t ht t' ht' h => ?_)
  obtain ⟨ht, hx⟩ := Finset.mem_filter.mp ht
  obtain ⟨ht', hx'⟩ := Finset.mem_filter.mp ht'
  rcases mem_rel5.mp ht with ⟨v, j, ⟨⟨hv, hj⟩, -⟩, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨a, p, ⟨ha, hp⟩, rfl⟩ <;>
    rcases mem_rel5.mp ht' with ⟨v', j', ⟨⟨hv', hj'⟩, -⟩, rfl⟩ | ⟨k', hk', rfl⟩ |
      ⟨a', p', ⟨ha', hp'⟩, rfl⟩ <;>
    simp only at hx hx' h
  · simp only [hv, hv', ↓reduceIte] at h
    rw [h, show j = j' by omega]
  · split_ifs at h <;> omega
  · omega
  · split_ifs at h <;> omega
  · rw [show k = k' by omega]
  · omega
  · omega
  · omega
  · obtain ⟨rfl, rfl⟩ := radix_inj hp hp' (by omega : a * P w m run + p = a' * P w m run + p')
    rfl

/-- No tuple leaves a value of the alphas' domain past the alphas. -/
lemma out0_eq {x : ℕ} (hx : m + w ≤ x) :
    ((rel F K m 0).filter (fun t => t.1 = x)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t ht h
  rcases mem_rel0.mp ht with ⟨a, c, e, ⟨⟨ha, -⟩, -⟩, rfl⟩ | ⟨a, p, ⟨ha, -⟩, rfl⟩ <;>
    simp only at h <;> omega

/-- No tuple enters a value of the alphas' domain past the alphas. -/
lemma in0_eq {x : ℕ} (hx : m + w ≤ x) :
    ((rel F K m 5).filter (fun t => t.2 = x)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t ht h
  rcases mem_rel5.mp ht with ⟨v, j, ⟨⟨hv, -⟩, -⟩, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨a, p, ⟨ha, -⟩, rfl⟩ <;>
    simp only at h <;> omega

/-- A bound on every closer's backward hubs that keeps the closers below the alphas. -/
def Narrow (K : Back w run) : Prop :=
  ∀ j, ((range (w * w * K.nb * w)).filter (fun b => K.G b j = true)).card ≤
    max (w + run) (w ^ 3 + w)

/-- With `K` narrow every value but the alphas has degree at most
`max (m + w + run) (w^3 + (m + w)) + 2`. -/
lemma deg_le (hK : Narrow K) {v : ℕ} (hv : v % 6 ≠ 0 ∨ m + w ≤ v / 6) :
    (graph F K m).deg v ≤ max (m + w + run) (w ^ 3 + (m + w)) + 2 := by
  unfold ChainGraph.deg
  rw [outdeg_eq, indeg_eq]
  have h6 : v % 6 = 0 ∨ v % 6 = 1 ∨ v % 6 = 2 ∨ v % 6 = 3 ∨ v % 6 = 4 ∨ v % 6 = 5 := by omega
  rcases h6 with h | h | h | h | h | h <;> rw [h] <;> simp only [Nat.reduceAdd, Nat.reduceMod]
  · have hx : m + w ≤ v / 6 := by omega
    rw [out0_eq hx, in0_eq hx]
    omega
  · have h1 := out1_le (F := F) (K := K) (m := m) (v / 6)
    have h2 := in1_le (F := F) (K := K) (m := m) (v / 6)
    omega
  · have h1 := out2_le (F := F) (K := K) (m := m) (v / 6)
    have h2 := in2_le (F := F) (K := K) (m := m) (v / 6)
    omega
  · have h1 := out3_le (F := F) (K := K) (m := m) (v / 6)
    have h2 := in3_le (F := F) (K := K) (m := m) (v / 6)
    omega
  · have h1 := out4_le (F := F) (K := K) (m := m) (v / 6)
    have h2 := in4_le (F := F) (K := K) (m := m) (v / 6)
    omega
  · have h1 := out5_le (F := F) (K := K) (m := m) (v / 6)
    have h2 := in5_le (F := F) (K := K) (m := m) (v / 6)
    have h3 := hK (v / 6)
    omega

/-- With `K` narrow every value but the alphas has degree below every alpha's. -/
lemma deg_lt (hK : Narrow K) {v a : ℕ} (hv : v % 6 ≠ 0 ∨ m + w ≤ v / 6) (ha : a < m + w) :
    (graph F K m).deg v < (graph F K m).deg (6 * a) := by
  have h1 := deg_le (F := F) hK hv
  have h2 := deg_alpha (F := F) (K := K) ha
  have hw : w ≤ w ^ 3 := Nat.le_self_pow (by norm_num) w
  unfold P at h2
  omega

/-- Outside the closers' relation a tuple's chain depends on its second value alone. -/
lemma ch_snd {i : ℕ} (hi : i ≠ 5) {t t' : ℕ × ℕ} (h : t.2 = t'.2) :
    ch K.nb w m run i t = ch K.nb w m run i t' := by
  match i, hi with
  | 0, _ => simp only [ch, h]
  | 1, _ => simp only [ch, h]
  | 2, _ => rfl
  | 3, _ => simp only [ch, h]
  | 4, _ => simp only [ch, h]
  | 5, hi => exact absurd rfl hi
  | n + 6, _ => rfl

/-- So the in-tuples of a value outside the alphas' domain all share one chain. -/
lemma in_chain {v : ℕ} (hv : v % 6 ≠ 0) {e e' : ℕ × ℕ} (he : e ∈ (graph F K m).E)
    (he' : e' ∈ (graph F K m).E) (h2 : e.2 = v) (h2' : e'.2 = v) :
    (graph F K m).chainOf e = (graph F K m).chainOf e' := by
  have d := dom_step (R := rel F K m) (a := e.1) (b := e.2) he
  have d' := dom_step (R := rel F K m) (a := e'.1) (b := e'.2) he'
  rw [chainOf_eq, chainOf_eq]
  have h1 : e'.1 % 6 = e.1 % 6 := by omega
  rw [h1]
  exact ch_snd (by omega) (by simp only [h2, h2'])

lemma t3' {z c : ℕ} (hz : z < w * w * run) (hc : c < w) :
    (6 * z + 3, 6 * ((z / run * K.nb + K.q (z % run) c) * w + c) + 4) ∈ (graph F K m).E := by
  have hr : 0 < run := Nat.pos_of_ne_zero (by rintro rfl; rw [Nat.mul_zero] at hz; omega)
  have h1 : z / run < w * w := (Nat.div_lt_iff_lt_mul hr).mpr hz
  have h2 := t3 (F := F) (K := K) (m := m) h1 (Nat.mod_lt z hr) hc
  rwa [Nat.div_add_mod' z run] at h2

lemma t5s {j : ℕ} (hj : j < w) : (6 * j + 5, 6 * (m + (w - 1 - j))) ∈ (graph F K m).E := by
  change _ ∈ E (rel F K m)
  simpa using mem_E_of (R := rel F K m) (i := 5) (a := j) (b := m + (w - 1 - j))
    (by norm_num) (mem_rel5.mpr (Or.inr (Or.inl
      ⟨w - 1 - j, by omega, by rw [show w - 1 - (w - 1 - j) = j by omega]⟩)))

lemma t5p {a p : ℕ} (ha : a < m + w) (hp : p < P w m run) :
    (6 * (off K.nb w m run + a * P w m run + p) + 5, 6 * a) ∈ (graph F K m).E := by
  change _ ∈ E (rel F K m)
  simpa using mem_E_of (R := rel F K m) (i := 5) (a := off K.nb w m run + a * P w m run + p)
    (b := a) (by norm_num) (mem_rel5.mpr (Or.inr (Or.inr ⟨a, p, ⟨ha, hp⟩, rfl⟩)))

lemma k0 {a c e : ℕ} (ha : a < m + w) (hc : c < w) (he : e < 2) :
    (graph F K m).chainOf (6 * a, 6 * (2 * (c * (m + w) + a) + e) + 1) =
      ClosedWalker.fin (w + 1) c := by
  rw [chainOf_eq]
  have h1 : 6 * a % 6 = 0 := by omega
  have h2 : 6 * a / 6 = a := by omega
  have h3 : (6 * (2 * (c * (m + w) + a) + e) + 1) / 6 = 2 * (c * (m + w) + a) + e := by omega
  have h4 : 2 * (c * (m + w) + a) + e < 2 * w * (m + w) := by
    have : (c + 1) * (m + w) ≤ w * (m + w) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  have h5 : (2 * (c * (m + w) + a) + e) / 2 / (m + w) = c := by
    rw [show (2 * (c * (m + w) + a) + e) / 2 = c * (m + w) + a by omega, radix_div ha]
  simp only [h1, h2, h3, ch, h4, ↓reduceIte, h5]

lemma k4 {b j : ℕ} (hj : j < w) :
    (graph F K m).chainOf (6 * b + 4, 6 * j + 5) = ClosedWalker.fin (w + 1) j := by
  rw [chainOf_eq]
  have h1 : (6 * b + 4) % 6 = 4 := by omega
  have h2 : (6 * b + 4) / 6 = b := by omega
  have h3 : (6 * j + 5) / 6 = j := by omega
  simp only [h1, h2, h3, ch, hj, ↓reduceIte]

lemma k5 {j v : ℕ} (hj : j < w) :
    (graph F K m).chainOf (6 * j + 5, 6 * v) = ClosedWalker.fin (w + 1) j := by
  rw [chainOf_eq]
  have h1 : (6 * j + 5) % 6 = 5 := by omega
  have h2 : (6 * j + 5) / 6 = j := by omega
  have h3 : 6 * v / 6 = v := by omega
  simp only [h1, h2, h3, ch, hj, ↓reduceIte]

lemma k5w {y v : ℕ} (hy : w ≤ y) :
    (graph F K m).chainOf (6 * y + 5, 6 * v) = ClosedWalker.fin (w + 1) w := by
  rw [chainOf_eq]
  have h1 : (6 * y + 5) % 6 = 5 := by omega
  have h2 : (6 * y + 5) / 6 = y := by omega
  have h3 : 6 * v / 6 = v := by omega
  have h4 : ¬ (y < w) := by omega
  simp only [h1, h2, h3, ch, h4, ↓reduceIte]

/-- Each private in-tuple of an alpha is fat at the alpha: its other private in-tuples share the
padding chain. -/
lemma fatIn_priv {a p : ℕ} (ha : a < m + w) (hp : p < P w m run) :
    (graph F K m).FatIn (6 * (off K.nb w m run + a * P w m run + p) + 5, 6 * a) := by
  have g := off_gt (K := K) (m := m)
  have hP : 2 ≤ P w m run := by unfold P; omega
  have hy1 : w ≤ off K.nb w m run + a * P w m run + (1 - p) := by omega
  have hy2 : w ≤ off K.nb w m run + a * P w m run + p := by omega
  refine ⟨(6 * (off K.nb w m run + a * P w m run + (1 - p)) + 5, 6 * a), t5p ha (by omega), rfl,
    by dsimp only; omega, ?_⟩
  rw [k5w hy1, k5w hy2]

/-- Every value but the alphas below `m` has at most one rest start over any tuples: outside the
alphas' domain its in-tuples share a chain, and a sentinel's only in-tuple thin at it is its
closer's. -/
lemma restStarts_le {A : Finset (ℕ × ℕ)} (hA : A ⊆ (graph F K m).E) {v : ℕ}
    (hv : v % 6 ≠ 0 ∨ m ≤ v / 6) : ((graph F K m).restStarts A v).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun x hx x' hx' => ?_
  rw [(graph F K m).mem_restStarts] at hx hx'
  have hE := hA hx.1
  have hE' := hA hx'.1
  by_cases h6 : v % 6 = 0
  · have hm : m ≤ v / 6 := by omega
    have key : ∀ y, (y, v) ∈ (graph F K m).E → ¬ (graph F K m).FatIn (y, v) →
        y = 6 * (w - 1 - (v / 6 - m)) + 5 := by
      intro y hy hthin
      have hd := decode (R := rel F K m) hy
      have h5 : y % 6 = 5 := by omega
      rw [h5] at hd
      rcases mem_rel5.mp hd.1 with ⟨v', j, ⟨⟨hv', -⟩, -⟩, h⟩ | ⟨k, hk, h⟩ | ⟨a, p, ⟨ha, hp⟩, h⟩
      · simp only [Prod.mk.injEq] at h
        omega
      · simp only [Prod.mk.injEq] at h
        omega
      · simp only [Prod.mk.injEq] at h
        exfalso
        apply hthin
        have hy' : y = 6 * (off K.nb w m run + a * P w m run + p) + 5 := by omega
        have hv6 : v = 6 * a := by omega
        rw [hy', hv6]
        exact fatIn_priv ha hp
    rw [key x hE hx.2.1, key x' hE' hx'.2.1]
  · by_contra hne
    exact hx.2.1 ⟨(x', v), hE', rfl, Ne.symm hne, in_chain h6 hE' hE rfl rfl⟩

/-- Alpha `a`'s closers: the `j < w` with `F a j`. -/
def sub (F : ℕ → ℕ → Bool) (w a : ℕ) : Finset ℕ := (range w).filter (fun j => F a j = true)

/-- Alpha `a`'s rest-start values, `6 j + 5` over its closers. -/
def S (F : ℕ → ℕ → Bool) (w a : ℕ) : Finset ℕ := (sub F w a).image (fun j => 6 * j + 5)

lemma mem_S {a x : ℕ} : x ∈ S F w a ↔ ∃ j < w, F a j = true ∧ 6 * j + 5 = x := by
  simp only [S, sub, Finset.mem_image, Finset.mem_filter, Finset.mem_range, and_assoc]

/-- In an order non-increasing in degree, with `K` narrow, only alphas come before an alpha. -/
lemma before_alpha (hK : Narrow K) {pos : ℕ → ℕ}
    (hpos : ∀ u v, pos u < pos v → (graph F K m).deg v ≤ (graph F K m).deg u) :
    ∀ a < m + w, ∀ u, pos u < pos (6 * a) → u % 6 = 0 ∧ u / 6 < m + w := by
  intro a ha u hu
  by_contra hne
  have h1 := hpos u (6 * a) hu
  have h2 := deg_lt (F := F) hK (v := u) (by omega) ha
  omega

section Alpha

variable {pos : ℕ → ℕ}
  (hfirst : ∀ a < m + w, ∀ u, pos u < pos (6 * a) → u % 6 = 0 ∧ u / 6 < m + w)

include hfirst in
/-- At alpha `a`'s turn every tuple whose ends are `6 a` or outside the alphas' domain is live. -/
lemma mem_live_alpha {a : ℕ} (ha : a < m + w) {e : ℕ × ℕ} (he : e ∈ (graph F K m).E)
    (h1 : e.1 = 6 * a ∨ e.1 % 6 ≠ 0) (h2 : e.2 = 6 * a ∨ e.2 % 6 ≠ 0) :
    e ∈ (graph F K m).liveAt pos (pos (6 * a)) := by
  rw [ChainGraph.mem_liveAt]
  refine ⟨he, fun hp => ?_, fun hp => ?_⟩
  · rcases h1 with h | h
    · rw [h] at hp
      exact lt_irrefl _ hp.1
    · exact h (hfirst a ha _ hp.1).1
  · rcases h2 with h | h
    · rw [h] at hp
      exact lt_irrefl _ hp.1
    · exact h (hfirst a ha _ hp.1).1

include hfirst in
/-- At its turn, alpha `a < m`'s rest starts are exactly its closers. -/
lemma restStarts_alpha {a : ℕ} (ha : a < m) :
    (graph F K m).restStarts ((graph F K m).liveAt pos (pos (6 * a))) (6 * a) =
      S F w a := by
  have g := off_gt (K := K) (m := m)
  ext x5
  rw [(graph F K m).mem_restStarts, mem_S]
  constructor
  · rintro ⟨hl, hthin, -⟩
    have hE : (x5, 6 * a) ∈ (graph F K m).E := ((graph F K m).mem_liveAt.mp hl).1
    have hd := decode (R := rel F K m) hE
    have h5 : x5 % 6 = 5 := by omega
    have h6 : 6 * a / 6 = a := by omega
    rw [h5, h6] at hd
    rcases mem_rel5.mp hd.1 with ⟨v, j, ⟨⟨-, hj⟩, hf⟩, h⟩ | ⟨k, -, h⟩ | ⟨a', p, ⟨ha', hp⟩, h⟩
    · simp only [Prod.mk.injEq] at h
      obtain ⟨hj5, rfl⟩ := h
      exact ⟨j, hj, hf, by omega⟩
    · simp only [Prod.mk.injEq] at h
      omega
    · simp only [Prod.mk.injEq] at h
      exfalso
      apply hthin
      have hx5 : x5 = 6 * (off K.nb w m run + a' * P w m run + p) + 5 := by omega
      rw [hx5, show a = a' by omega]
      exact fatIn_priv ha' hp
  · rintro ⟨j, hj, hf, rfl⟩
    refine ⟨mem_live_alpha hfirst (by omega) (t5 ha hj hf) (Or.inr (by omega)) (Or.inl rfl), ?_, ?_⟩
    · rintro ⟨e', he', h2, h1, hch⟩
      have hd := decode (R := rel F K m) (a := e'.1) (b := e'.2) he'
      rw [h2] at hd
      have h5 : e'.1 % 6 = 5 := by omega
      have h6 : 6 * a / 6 = a := by omega
      rw [h5, h6] at hd
      rcases mem_rel5.mp hd.1 with ⟨v, j', ⟨⟨-, hj'⟩, -⟩, h⟩ | ⟨k, -, h⟩ | ⟨a', p, -, h⟩
      · simp only [Prod.mk.injEq] at h
        have he1 : e' = (6 * j' + 5, 6 * a) := Prod.ext (by omega) h2
        rw [he1, k5 hj', k5 hj] at hch
        have := ClosedWalker.fin_inj (by omega) (by omega) hch
        apply h1
        rw [he1]
        dsimp only
        rw [this]
      · simp only [Prod.mk.injEq] at h
        omega
      · simp only [Prod.mk.injEq] at h
        have he1 : e' = (6 * (off K.nb w m run + a' * P w m run + p) + 5, 6 * a) :=
          Prod.ext (by omega) h2
        have hy : w ≤ off K.nb w m run + a' * P w m run + p := by omega
        rw [he1, k5w hy, k5 hj] at hch
        exact ch_ne hj hch.symm
    · refine ⟨(6 * j + 5, 6 * (m + (w - 1 - j))), t5s hj, rfl, by dsimp only; omega, ?_⟩
      rw [k5 hj, k5 hj]

include hfirst in
/-- Every closer reaches every meeting value through a backward hub joined thin there. -/
lemma rIn_nonempty {a z j : ℕ} (ha : a < m + w) (hz : z < w * w * run) (hj : j < w) :
    ((graph F K m).rIn ((graph F K m).liveAt pos (pos (6 * a))) (6 * z + 3)
      (6 * j + 5)).Nonempty := by
  have hr : 0 < run := Nat.pos_of_ne_zero (by rintro rfl; rw [Nat.mul_zero] at hz; omega)
  have hh : z / run < w * w := (Nat.div_lt_iff_lt_mul hr).mpr hz
  obtain ⟨c, hc, hG⟩ := K.reach (z / run) hh (z % run) (Nat.mod_lt z hr) j hj
  have hb := bk_lt (K := K) hh (Nat.mod_lt z hr) hc
  set b := (z / run * K.nb + K.q (z % run) c) * w + c with hbdef
  refine ⟨6 * b + 4, (graph F K m).mem_rIn.mpr ⟨?_, ?_, ?_⟩⟩
  · exact mem_live_alpha hfirst ha (t3' hz hc) (Or.inr (by omega)) (Or.inr (by omega))
  · exact mem_live_alpha hfirst ha (t4 hb hj hG) (Or.inr (by omega)) (Or.inr (by omega))
  · rintro ⟨e', he', h1, h2, hch⟩
    have hd := decode (R := rel F K m) (a := e'.1) (b := e'.2) he'
    rw [h1] at hd
    have h4 : (6 * b + 4) % 6 = 4 := by omega
    have h4' : (6 * b + 4) / 6 = b := by omega
    rw [h4, h4'] at hd
    rcases mem_rel4.mp hd.1 with ⟨⟨-, hj'⟩, -⟩ | ⟨y, hy, hyy⟩
    · have hj'' : e'.2 / 6 < w := hj'
      have he1 : e' = (6 * b + 4, 6 * (e'.2 / 6) + 5) := Prod.ext h1 (by omega)
      rw [he1, k4 hj'', k4 hj] at hch
      have := ClosedWalker.fin_inj (by omega) (by omega) hch
      apply h2
      rw [he1]
      dsimp only
      rw [this]
    · simp only [Prod.mk.injEq] at hyy
      have := off_le_of_priv hy
      have g := off_gt (K := K) (m := m)
      omega

include hfirst in
/-- Alpha `a`'s fat forward walk reaches every meeting value. -/
lemma mem_fwdMeet_alpha (hw : 0 < w) {a z : ℕ} (ha : a < m + w) (hz : z < w * w * run) :
    6 * z + 3 ∈
      (graph F K m).fwdMeet ((graph F K m).liveAt pos (pos (6 * a))) (6 * a) := by
  have hr : 0 < run := Nat.pos_of_ne_zero (by rintro rfl; rw [Nat.mul_zero] at hz; omega)
  have hh : z / run < w * w := (Nat.div_lt_iff_lt_mul hr).mpr hz
  have hc : z / run / w < w := by
    rw [Nat.div_lt_iff_lt_mul hw]
    exact hh
  have hc2 : z / run % w < w := Nat.mod_lt _ hw
  have e0 := t0 (F := F) (K := K) ha hc (by norm_num : 0 < 2)
  have e0' := t0 (F := F) (K := K) ha hc (by norm_num : 1 < 2)
  have k00 := k0 (F := F) (K := K) ha hc (by norm_num : 0 < 2)
  have k01 := k0 (F := F) (K := K) ha hc (by norm_num : 1 < 2)
  rw [Nat.add_zero (2 * (z / run / w * (m + w) + a))] at e0 k00
  have e1 := t1 (F := F) (K := K) hc ha hc2
  rw [Nat.div_add_mod' (z / run) w] at e1
  have e2 := t2 (F := F) (K := K) (m := m) hh (Nat.mod_lt z hr)
  rw [Nat.div_add_mod' z run] at e2
  exact (graph F K m).mem_fwdMeet
    (mem_live_alpha hfirst ha e0 (Or.inl rfl) (Or.inr (by omega)))
    ⟨_, e0', rfl, by dsimp only; omega, by rw [k01, k00]⟩
    (mem_live_alpha hfirst ha e1 (Or.inr (by omega)) (Or.inr (by omega)))
    (mem_live_alpha hfirst ha e2 (Or.inr (by omega)) (Or.inr (by omega)))

include hfirst in
/-- At its turn every rest start of alpha `a < m` reaches each meeting value. -/
lemma rset_alpha (hw : 0 < w) {a z : ℕ} (ha : a < m) (hz : z < w * w * run) :
    (graph F K m).rset ((graph F K m).liveAt pos (pos (6 * a))) (6 * a) (6 * z + 3) =
      S F w a := by
  have hrs := restStarts_alpha (F := F) (K := K) hfirst ha
  rw [← hrs]
  ext x5
  rw [(graph F K m).mem_rset]
  refine ⟨fun hx => hx.1, fun hx => ⟨hx, ?_⟩⟩
  rw [hrs, mem_S] at hx
  obtain ⟨j, hj, -, rfl⟩ := hx
  exact rIn_nonempty hfirst (by omega) hz hj

include hfirst in
/-- At its turn alpha `a < m` keys every meeting value with its closers. -/
lemma mem_ukeys_alpha (hw : 0 < w) {a z : ℕ} (ha : a < m) (hz : z < w * w * run)
    (hne : (S F w a).Nonempty) :
    (6 * z + 3, S F w a) ∈ (graph F K m).ukeys pos (6 * a) := by
  have hrset := rset_alpha (F := F) (K := K) hfirst hw ha hz
  have hne' : ((graph F K m).rset ((graph F K m).liveAt pos (pos (6 * a))) (6 * a)
      (6 * z + 3)).Nonempty := by
    rw [hrset]
    exact hne
  have := (graph F K m).mem_ukeys (mem_fwdMeet_alpha hfirst hw (by omega) hz) hne'
  rwa [hrset] at this

include hfirst in
/-- A value whose node from alpha `a < m`'s rest starts is not empty is a meeting value. -/
lemma meeting_of_rset {a z : ℕ} (ha : a < m)
    (hne : ((graph F K m).rset ((graph F K m).liveAt pos (pos (6 * a))) (6 * a)
      z).Nonempty) : z % 6 = 3 ∧ z / 6 < w * w * run := by
  obtain ⟨x5, hx5⟩ := hne
  rw [(graph F K m).mem_rset, restStarts_alpha hfirst ha, mem_S] at hx5
  obtain ⟨⟨j, hj, -, rfl⟩, x4, hx4⟩ := hx5
  rw [(graph F K m).mem_rIn] at hx4
  obtain ⟨h1, h2, -⟩ := hx4
  have hE1 : (z, x4) ∈ (graph F K m).E := ((graph F K m).mem_liveAt.mp h1).1
  have hE2 : (x4, 6 * j + 5) ∈ (graph F K m).E := ((graph F K m).mem_liveAt.mp h2).1
  have d1 := decode (R := rel F K m) hE1
  have d2 := decode (R := rel F K m) hE2
  have g := off_gt (K := K) (m := m)
  have h4 : x4 % 6 = 4 := by omega
  have h3 : z % 6 = 3 := by omega
  rw [h4, show (6 * j + 5) / 6 = j by omega] at d2
  rw [h3] at d1
  have hx4 : x4 / 6 < w * w * K.nb * w := by
    rcases mem_rel4.mp d2.1 with ⟨⟨hb, -⟩, -⟩ | ⟨y, hy, hyy⟩
    · exact hb
    · simp only [Prod.mk.injEq] at hyy
      have := off_le_of_priv hy
      omega
  refine ⟨h3, ?_⟩
  rcases mem_rel3.mp d1.1 with ⟨h0, u, c, ⟨⟨hh, hu⟩, -⟩, hzz⟩ | ⟨y, hy, hyy⟩
  · simp only [Prod.mk.injEq] at hzz
    have : h0 * run + u < w * w * run := by nlinarith
    omega
  · simp only [Prod.mk.injEq] at hyy
    have := off_le_of_priv hy
    omega

end Alpha

/-- The keys counted: each meeting value with each nonempty closer set of an alpha below `m`. -/
def keys (F : ℕ → ℕ → Bool) (w m run : ℕ) : Finset (ℕ × Finset ℕ) :=
  (range (w * w * run) ×ˢ ((range m).image (S F w)).filter (fun s => s.Nonempty)).image
    (fun p => (6 * p.1 + 3, p.2))

/-- R8 exactly, for any closer sets and backward side: in any order in which only alphas precede
an alpha, the start-keyed value's R entries beyond the first in distinct U contents number
`|Z| = w^2 run` times the sum, over the alphas' distinct closer sets, of their sizes less one. -/
theorem extra_eq (hw : 0 < w) {pos : ℕ → ℕ}
    (hfirst : ∀ a < m + w, ∀ u, pos u < pos (6 * a) → u % 6 = 0 ∧ u / 6 < m + w) :
    (graph F K m).extraDistinct pos =
      w * w * run * ∑ s ∈ (range m).image (S F w), (s.card - 1) := by
  classical
  have hK : keys F w m run ⊆
      (graph F K m).support.biUnion ((graph F K m).ukeys pos) := by
    intro k hk
    obtain ⟨⟨z, s⟩, hx, rfl⟩ := Finset.mem_image.mp hk
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_image] at hx
    obtain ⟨hz, ⟨a, ha, rfl⟩, hne⟩ := hx
    refine Finset.mem_biUnion.mpr ⟨6 * a, ?_, mem_ukeys_alpha hfirst hw ha hz hne⟩
    exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨_, t0 (F := F) (K := K) (e := 0) (by omega : a < m + w) hw (by norm_num), rfl⟩)
  have h1 : ∀ k ∈ (graph F K m).support.biUnion ((graph F K m).ukeys pos),
      k ∉ keys F w m run → k.2.card ≤ 1 := by
    intro k hk hkK
    by_contra hlt
    push Not at hlt
    obtain ⟨v, -, hkv⟩ := Finset.mem_biUnion.mp hk
    obtain ⟨-, hk2⟩ := (graph F K m).of_mem_ukeys hkv
    have hlive : (graph F K m).liveAt pos (pos v) ⊆ (graph F K m).E :=
      fun e he => ((graph F K m).mem_liveAt.mp he).1
    have hsub := Finset.card_le_card (fun x (hx : x ∈ k.2) =>
      ((graph F K m).mem_rset.mp (hk2 ▸ hx)).1)
    have hv : v % 6 = 0 ∧ v / 6 < m := by
      by_contra hv
      have := restStarts_le (F := F) hlive (v := v) (by omega)
      omega
    obtain ⟨a, rfl⟩ : ∃ a, v = 6 * a := ⟨v / 6, by omega⟩
    have ha : a < m := by omega
    have hne : ((graph F K m).rset ((graph F K m).liveAt pos (pos (6 * a))) (6 * a)
        k.1).Nonempty := by
      rw [← hk2]
      exact Finset.card_pos.mp (by omega)
    obtain ⟨hz3, hz⟩ := meeting_of_rset hfirst ha hne
    have hS := rset_alpha (F := F) (K := K) hfirst hw ha hz
    rw [show 6 * (k.1 / 6) + 3 = k.1 by omega, ← hk2] at hS
    apply hkK
    refine Finset.mem_image.mpr ⟨(k.1 / 6, k.2), ?_, Prod.ext (by dsimp only; omega) rfl⟩
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_image]
    exact ⟨hz, ⟨a, ha, hS.symm⟩, Finset.card_pos.mp (by omega)⟩
  have hinj : Set.InjOn (fun p : ℕ × Finset ℕ => (6 * p.1 + 3, p.2))
      ↑(range (w * w * run) ×ˢ ((range m).image (S F w)).filter (fun s => s.Nonempty)) := by
    intro p _ q _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by omega) h.2
  rw [(graph F K m).extraDistinct_eq pos (keys F w m run) hK h1, keys,
    Finset.sum_image hinj, Finset.sum_product]
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]
  congr 1
  exact Finset.sum_filter_of_ne (fun s _ hs => Finset.card_pos.mp (by omega))

/-- The subset family's backward side: meeting value `h run + t` joins the backward hub `h w + c`
in chain `c`, and every backward hub feeds every closer. -/
def subsetBack (w run : ℕ) : Back w run where
  nb := 1
  q := fun _ _ => 0
  G := fun _ _ => true
  q_lt := fun _ _ _ _ => Nat.one_pos
  q_mono := fun _ _ _ _ _ _ => le_rfl
  reach := fun _ _ _ _ _ hj => ⟨0, by omega, rfl⟩

/-- Its closers each take `w^3` backward hubs, which keeps them below the alphas. -/
lemma subsetBack_narrow : Narrow (subsetBack w run) := by
  intro j
  have h : (range (w * w * (subsetBack w run).nb * w)).filter
      (fun b => (subsetBack w run).G b j = true) = range (w * w * 1 * w) :=
    Finset.filter_true_of_mem (fun _ _ => rfl)
  rw [h, Finset.card_range]
  have : w * w * 1 * w = w ^ 3 := by ring
  omega

/-- The rest-start sets are the closer sets placed on the closers' domain. -/
lemma sum_S : ∑ s ∈ (range m).image (S F w), (s.card - 1) =
    ∑ t ∈ (range m).image (sub F w), (t.card - 1) := by
  have hS : (range m).image (S F w) =
      ((range m).image (sub F w)).image (fun t => t.image (fun j => 6 * j + 5)) := by
    rw [Finset.image_image]
    rfl
  have hinj : Function.Injective (fun j : ℕ => 6 * j + 5) := fun x y h => by
    dsimp only at h
    omega
  rw [hS, Finset.sum_image (fun t _ t' _ h => Finset.image_injective hinj h)]
  exact Finset.sum_congr rfl (fun t _ => by rw [Finset.card_image_of_injective _ hinj])

/-- In the subset family every alpha has a closer: `(a mod (2^w - 1)) + 1` is a nonzero number
below `2^w`. -/
lemma feeds_nonempty (hw : 0 < w) (a : ℕ) : (sub (feeds w) w a).Nonempty := by
  have h2 : 2 ≤ 2 ^ w := by simpa using Nat.pow_le_pow_right (show 0 < 2 by norm_num) hw
  have hlt : a % (2 ^ w - 1) + 1 < 2 ^ w := by
    have := Nat.mod_lt a (show 0 < 2 ^ w - 1 by omega)
    omega
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty, sub, Finset.filter_eq_empty_iff] at hne
  have h0 : a % (2 ^ w - 1) + 1 = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit]
    by_cases hi : i < w
    · have := hne (Finset.mem_range.mpr hi)
      simpa only [feeds, Bool.not_eq_true] using this
    · exact Nat.testBit_eq_false_of_lt
        (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (by omega)))
  omega

/-- Below `2^w - 1` the subset family's alphas have distinct closer sets. -/
lemma sub_feeds_inj {a a' : ℕ} (ha : a < 2 ^ w - 1) (ha' : a' < 2 ^ w - 1)
    (h : sub (feeds w) w a = sub (feeds w) w a') : a = a' := by
  have e1 : a % (2 ^ w - 1) = a := Nat.mod_eq_of_lt ha
  have e2 : a' % (2 ^ w - 1) = a' := Nat.mod_eq_of_lt ha'
  have h1 : a + 1 = a' + 1 := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < w
    · have hm : i ∈ sub (feeds w) w a ↔ i ∈ sub (feeds w) w a' := by rw [h]
      simp only [sub, Finset.mem_filter, Finset.mem_range, hi, true_and, feeds, e1, e2] at hm
      exact Bool.eq_iff_iff.mpr hm
    · have hp : 2 ^ w ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)]
  omega

/-- With `m ≥ 2^w - 1` alphas the subset family's closer sets are every nonempty subset of the
`w` closers. -/
lemma image_sub_feeds (hw : 0 < w) (hm : 2 ^ w - 1 ≤ m) :
    (range m).image (sub (feeds w) w) = (range w).powerset.erase ∅ := by
  apply Finset.eq_of_subset_of_card_le
  · intro s hs
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hs
    exact Finset.mem_erase.mpr ⟨(feeds_nonempty hw a).ne_empty,
      Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
  · have hinj : Set.InjOn (sub (feeds w) w) ↑(range (2 ^ w - 1)) := by
      intro a ha a' ha' h
      simp only [Finset.coe_range, Set.mem_Iio] at ha ha'
      exact sub_feeds_inj ha ha' h
    rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset,
      Finset.card_range]
    calc 2 ^ w - 1 = ((range (2 ^ w - 1)).image (sub (feeds w) w)).card := by
          rw [Finset.card_image_of_injOn hinj, Finset.card_range]
      _ ≤ ((range m).image (sub (feeds w) w)).card :=
          Finset.card_le_card (Finset.image_subset_image (fun x hx => Finset.mem_range.mpr
            (lt_of_lt_of_le (Finset.mem_range.mp hx) hm)))

/-- With `w ≥ 1` closers and `m ≥ 2^w - 1` alphas the bitmask closer sets give
`w 2^(w-1) - 2^w + 1` entries beyond the first per meeting value. -/
lemma sum_feeds (hw : 0 < w) (hm : 2 ^ w - 1 ≤ m) :
    ∑ s ∈ (range m).image (S (feeds w) w), (s.card - 1) = w * 2 ^ (w - 1) + 1 - 2 ^ w := by
  rw [sum_S, image_sub_feeds hw hm,
    Finset.sum_erase (f := fun t : Finset ℕ => t.card - 1) _ (by simp)]
  have h := SubsetSizes.sum_card_sub_one w
  have h2 : 2 ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have h3 : w * 2 ^ w = 2 * (w * 2 ^ (w - 1)) := by
    rw [h2]
    ring
  omega

/-- R8's count for bitmask closers over any narrow backward side: with `w ≥ 1` closers and
`m ≥ 2^w - 1` alphas, in any order non-increasing in degree, `|Z| (w 2^(w-1) - 2^w + 1)` with
`|Z| = w^2 run`. -/
theorem feeds_extra_eq (hw : 0 < w) (hm : 2 ^ w - 1 ≤ m) (hK : Narrow K) {pos : ℕ → ℕ}
    (hpos : ∀ u v, pos u < pos v → (graph (feeds w) K m).deg v ≤ (graph (feeds w) K m).deg u) :
    (graph (feeds w) K m).extraDistinct pos = w * w * run * (w * 2 ^ (w - 1) + 1 - 2 ^ w) := by
  rw [extra_eq hw (before_alpha hK hpos), sum_feeds hw hm]

/-- R8's subset family exactly: with `w ≥ 1` closers and `m ≥ 2^w - 1` alphas, in any order
non-increasing in degree, the count is `|Z| (w 2^(w-1) - 2^w + 1)` with `|Z| = w^2 run`. -/
theorem subset_extra_eq (hw : 0 < w) (hm : 2 ^ w - 1 ≤ m) {pos : ℕ → ℕ}
    (hpos : ∀ u v, pos u < pos v →
      (graph (feeds w) (subsetBack w run) m).deg v ≤ (graph (feeds w) (subsetBack w run) m).deg u) :
    (graph (feeds w) (subsetBack w run) m).extraDistinct pos =
      w * w * run * (w * 2 ^ (w - 1) + 1 - 2 ^ w) :=
  feeds_extra_eq hw hm subsetBack_narrow hpos

/-- The default `m = w^3` alphas cover every nonempty subset from `w = 1` to `9`. -/
lemma pow_le_cube (hw : 1 ≤ w) (hw9 : w ≤ 9) : 2 ^ w - 1 ≤ w ^ 3 := by
  interval_cases w <;> norm_num

/-- From `w = 10` on they do not: `w^3 < 2^w - 1`. -/
lemma cube_lt_pow (hw : 10 ≤ w) : w ^ 3 < 2 ^ w - 1 := by
  induction w, hw using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : (n + 1) ^ 3 ≤ 2 * n ^ 3 := by nlinarith [Nat.mul_le_mul_right (n ^ 2) hn]
    have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    omega

/-- R8's subset family at its default, `m = w^3` alphas and runs `2 w^3`, for `1 ≤ w ≤ 9`: the
count is `2 w^5 (w 2^(w-1) - 2^w + 1)`. -/
theorem subset_default (hw : 1 ≤ w) (hw9 : w ≤ 9) {pos : ℕ → ℕ}
    (hpos : ∀ u v, pos u < pos v → (graph (feeds w) (subsetBack w (2 * w ^ 3)) (w ^ 3)).deg v ≤
      (graph (feeds w) (subsetBack w (2 * w ^ 3)) (w ^ 3)).deg u) :
    (graph (feeds w) (subsetBack w (2 * w ^ 3)) (w ^ 3)).extraDistinct pos =
      2 * w ^ 5 * (w * 2 ^ (w - 1) + 1 - 2 ^ w) := by
  rw [subset_extra_eq (by omega) (pow_le_cube hw hw9) hpos,
    show w * w * (2 * w ^ 3) = 2 * w ^ 5 by ring]

/-- The default counts for `w = 2` to `5`: 64, 2430, 34816 and 306250. -/
theorem subset_default_values :
    [2, 3, 4, 5].map (fun w : ℕ => 2 * w ^ 5 * (w * 2 ^ (w - 1) + 1 - 2 ^ w)) =
      [64, 2430, 34816, 306250] := by
  decide

/-- R8's second family: alphas whose closer sets are distinct sets of one size `k`. In any order
non-increasing in degree the count is `|Z| m (k - 1)`. -/
theorem uniform_extra_eq (hw : 0 < w) {T : ℕ → Finset ℕ} {k : ℕ}
    (hT : ∀ a < m, T a ⊆ range w ∧ (T a).card = k) (hinj : Set.InjOn T ↑(range m))
    {pos : ℕ → ℕ}
    (hpos : ∀ u v, pos u < pos v →
      (graph (fun a j => decide (j ∈ T a)) (subsetBack w run) m).deg v ≤
        (graph (fun a j => decide (j ∈ T a)) (subsetBack w run) m).deg u) :
    (graph (fun a j => decide (j ∈ T a)) (subsetBack w run) m).extraDistinct pos =
      w * w * run * (m * (k - 1)) := by
  have hsub : ∀ a < m, sub (fun a j => decide (j ∈ T a)) w a = T a := by
    intro a ha
    ext j
    simp only [sub, Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_range.mp ((hT a ha).1 h), h⟩⟩
  have hinj' : Set.InjOn (sub (fun a j => decide (j ∈ T a)) w) ↑(range m) := by
    intro a ha a' ha' h
    rw [hsub a (Finset.mem_range.mp (Finset.mem_coe.mp ha)),
      hsub a' (Finset.mem_range.mp (Finset.mem_coe.mp ha'))] at h
    exact hinj ha ha' h
  have hsum : ∑ a ∈ range m, ((sub (fun a j => decide (j ∈ T a)) w a).card - 1) =
      m * (k - 1) := by
    rw [Finset.sum_congr rfl (g := fun _ => k - 1) (fun a ha => by
      rw [hsub a (Finset.mem_range.mp ha), (hT a (Finset.mem_range.mp ha)).2]),
      Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [extra_eq hw (before_alpha subsetBack_narrow hpos), sum_S, Finset.sum_image hinj', hsum]

/-- From `w = 14` on there are `w^3` distinct sets of `ceil(w/2)` closers. -/
theorem exists_half (hw : 14 ≤ w) : ∃ T : ℕ → Finset ℕ,
    (∀ a < w ^ 3, T a ⊆ range w ∧ (T a).card = (w + 1) / 2) ∧
      Set.InjOn T ↑(range (w ^ 3)) := by
  classical
  have hcard : w ^ 3 ≤ Fintype.card ((range w).powersetCard ((w + 1) / 2)) := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_range]
    exact SubsetSizes.cube_le_choose_half hw
  let e := Fintype.equivFin ((range w).powersetCard ((w + 1) / 2))
  refine ⟨fun a => if h : a < Fintype.card ((range w).powersetCard ((w + 1) / 2)) then
    (e.symm ⟨a, h⟩).1 else ∅, fun a ha => ?_, fun a ha a' ha' heq => ?_⟩
  · have h : a < Fintype.card ((range w).powersetCard ((w + 1) / 2)) := by omega
    simp only [h, ↓reduceDIte]
    exact Finset.mem_powersetCard.mp (e.symm ⟨a, h⟩).2
  · have h : a < Fintype.card ((range w).powersetCard ((w + 1) / 2)) := by
      have := Finset.mem_range.mp (Finset.mem_coe.mp ha)
      omega
    have h' : a' < Fintype.card ((range w).powersetCard ((w + 1) / 2)) := by
      have := Finset.mem_range.mp (Finset.mem_coe.mp ha')
      omega
    simp only [h, h', ↓reduceDIte] at heq
    have := e.symm.injective (Subtype.ext heq)
    simpa using this

/-- R8's second family at its default, `w^3` alphas on distinct sets of `ceil(w/2)` closers and
runs `2 w^3`: the count is `2 w^8 (ceil(w/2) - 1)`. -/
theorem half_extra_eq (hw : 0 < w) {T : ℕ → Finset ℕ}
    (hT : ∀ a < w ^ 3, T a ⊆ range w ∧ (T a).card = (w + 1) / 2)
    (hinj : Set.InjOn T ↑(range (w ^ 3))) {pos : ℕ → ℕ}
    (hpos : ∀ u v, pos u < pos v →
      (graph (fun a j => decide (j ∈ T a)) (subsetBack w (2 * w ^ 3)) (w ^ 3)).deg v ≤
        (graph (fun a j => decide (j ∈ T a)) (subsetBack w (2 * w ^ 3)) (w ^ 3)).deg u) :
    (graph (fun a j => decide (j ∈ T a)) (subsetBack w (2 * w ^ 3)) (w ^ 3)).extraDistinct pos =
      2 * w ^ 8 * ((w + 1) / 2 - 1) := by
  rw [uniform_extra_eq hw hT hinj hpos]
  ring

section Size

lemma card_priv : (priv K.nb w m run).card = (m + w) * P w m run := by
  have hinj : Set.InjOn (fun x : ℕ × ℕ => off K.nb w m run + x.1 * P w m run + x.2)
      ↑(range (m + w) ×ˢ range (P w m run)) := by
    intro x hx y hy h
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    dsimp only at h
    obtain ⟨h1, h2⟩ := radix_inj hx.2 hy.2 (by omega :
      x.1 * P w m run + x.2 = y.1 * P w m run + y.2)
    exact Prod.ext h1 h2
  rw [priv, Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range,
    Finset.card_range]

lemma card_diag : ((priv K.nb w m run).image (fun y => (y, y))).card = (m + w) * P w m run := by
  rw [Finset.card_image_of_injective _ (fun y y' h => (Prod.mk.inj h).1), card_priv]

lemma disjoint_diag {A : Finset (ℕ × ℕ)} (h : ∀ t ∈ A, t.1 < off K.nb w m run) :
    Disjoint A ((priv K.nb w m run).image (fun y => (y, y))) := by
  rw [Finset.disjoint_left]
  intro t ht ht'
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ht'
  have := off_le_of_priv hy
  have := h _ ht
  dsimp only at this
  omega

lemma card_rel0 : (rel F K m 0).card = (m + w) * w * 2 + (m + w) * P w m run := by
  have g := (off_gt (K := K) (m := m)).1
  have hrel : rel F K m 0 = ((range (m + w) ×ˢ range w) ×ˢ range 2).image
        (fun x => (x.1.1, 2 * (x.1.2 * (m + w) + x.1.1) + x.2)) ∪
      (range (m + w) ×ˢ range (P w m run)).image
        (fun x => (x.1, off K.nb w m run + x.1 * P w m run + x.2)) := rfl
  have hinj₁ : Set.InjOn (fun x : (ℕ × ℕ) × ℕ => (x.1.1, 2 * (x.1.2 * (m + w) + x.1.1) + x.2))
      ↑((range (m + w) ×ˢ range w) ×ˢ range 2) := by
    intro x hx y hy h
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at h
    have h2 : x.2 = y.2 := by omega
    obtain ⟨h3, -⟩ := radix_inj hx.1.1 hy.1.1 (by omega :
      x.1.2 * (m + w) + x.1.1 = y.1.2 * (m + w) + y.1.1)
    exact Prod.ext (Prod.ext h.1 h3) h2
  have hinj₂ : Set.InjOn (fun x : ℕ × ℕ => (x.1, off K.nb w m run + x.1 * P w m run + x.2))
      ↑(range (m + w) ×ˢ range (P w m run)) := by
    intro x _ y _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [h1] at h2
    exact Prod.ext h1 (by omega)
  have hdisj : Disjoint (((range (m + w) ×ˢ range w) ×ˢ range 2).image
      (fun x : (ℕ × ℕ) × ℕ => (x.1.1, 2 * (x.1.2 * (m + w) + x.1.1) + x.2)))
      ((range (m + w) ×ˢ range (P w m run)).image
        (fun x : ℕ × ℕ => (x.1, off K.nb w m run + x.1 * P w m run + x.2))) := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨y, -, hy⟩ := Finset.mem_image.mp h2
    simp only [Finset.mem_product, Finset.mem_range] at hx
    simp only [Prod.mk.injEq] at hy
    have : (x.1.2 + 1) * (m + w) ≤ w * (m + w) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  rw [hrel, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj₁,
    Finset.card_image_of_injOn hinj₂]
  simp only [Finset.card_product, Finset.card_range]

lemma card_rel1 : (rel F K m 1).card = w * (m + w) * w + (m + w) * P w m run := by
  have g := (off_gt (K := K) (m := m)).1
  have hrel : rel F K m 1 = ((range w ×ˢ range (m + w)) ×ˢ range w).image
        (fun x => (2 * (x.1.1 * (m + w) + x.1.2), x.1.1 * w + x.2)) ∪
      (priv K.nb w m run).image (fun y => (y, y)) := rfl
  have hinj : Set.InjOn (fun x : (ℕ × ℕ) × ℕ => (2 * (x.1.1 * (m + w) + x.1.2), x.1.1 * w + x.2))
      ↑((range w ×ˢ range (m + w)) ×ˢ range w) := by
    intro x hx y hy h
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := radix_inj hx.1.2 hy.1.2 (by omega :
      x.1.1 * (m + w) + x.1.2 = y.1.1 * (m + w) + y.1.2)
    obtain ⟨-, h3⟩ := radix_inj hx.2 hy.2 (by rw [h1] at h; exact h.2 :
      y.1.1 * w + x.2 = y.1.1 * w + y.2)
    exact Prod.ext (Prod.ext h1 h2) h3
  have hdisj := disjoint_diag (K := K) (m := m)
    (A := ((range w ×ˢ range (m + w)) ×ˢ range w).image
      (fun x : (ℕ × ℕ) × ℕ => (2 * (x.1.1 * (m + w) + x.1.2), x.1.1 * w + x.2))) (by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    simp only [Finset.mem_product, Finset.mem_range] at hx
    have : (x.1.1 + 1) * (m + w) ≤ w * (m + w) := Nat.mul_le_mul_right _ (by omega)
    dsimp only
    nlinarith)
  rw [hrel, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj, card_diag]
  simp only [Finset.card_product, Finset.card_range]

lemma card_rel2 : (rel F K m 2).card = w * w * run + (m + w) * P w m run := by
  have g := ww_lt_off (K := K) (m := m)
  have hrel : rel F K m 2 = (range (w * w) ×ˢ range run).image
        (fun x => (x.1, x.1 * run + x.2)) ∪ (priv K.nb w m run).image (fun y => (y, y)) := rfl
  have hinj : Set.InjOn (fun x : ℕ × ℕ => (x.1, x.1 * run + x.2))
      ↑(range (w * w) ×ˢ range run) := by
    intro x _ y _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [h1] at h2
    exact Prod.ext h1 (by omega)
  have hdisj := disjoint_diag (K := K) (m := m)
    (A := (range (w * w) ×ˢ range run).image (fun x : ℕ × ℕ => (x.1, x.1 * run + x.2))) (by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    simp only [Finset.mem_product, Finset.mem_range] at hx
    dsimp only
    omega)
  rw [hrel, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj, card_diag]
  simp only [Finset.card_product, Finset.card_range]

lemma card_rel3 : (rel F K m 3).card = w * w * run * w + (m + w) * P w m run := by
  have g := (off_gt (K := K) (m := m)).2.1
  have hrel : rel F K m 3 = ((range (w * w) ×ˢ range run) ×ˢ range w).image
        (fun x => (x.1.1 * run + x.1.2, (x.1.1 * K.nb + K.q x.1.2 x.2) * w + x.2)) ∪
      (priv K.nb w m run).image (fun y => (y, y)) := rfl
  have hinj : Set.InjOn
      (fun x : (ℕ × ℕ) × ℕ => (x.1.1 * run + x.1.2, (x.1.1 * K.nb + K.q x.1.2 x.2) * w + x.2))
      ↑((range (w * w) ×ˢ range run) ×ˢ range w) := by
    intro x hx y hy h
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := radix_inj hx.1.2 hy.1.2 h.1
    obtain ⟨-, h3⟩ := radix_inj hx.2 hy.2 h.2
    exact Prod.ext (Prod.ext h1 h2) h3
  have hdisj := disjoint_diag (K := K) (m := m)
    (A := ((range (w * w) ×ˢ range run) ×ˢ range w).image (fun x : (ℕ × ℕ) × ℕ =>
      (x.1.1 * run + x.1.2, (x.1.1 * K.nb + K.q x.1.2 x.2) * w + x.2))) (by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    simp only [Finset.mem_product, Finset.mem_range] at hx
    have : x.1.1 * run + x.1.2 < w * w * run := by nlinarith
    dsimp only
    omega)
  rw [hrel, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj, card_diag]
  simp only [Finset.card_product, Finset.card_range]

/-- The backward-hub tuples: one per backward hub and closer it feeds. -/
def nBack (K : Back w run) : ℕ :=
  ((range (w * w * K.nb * w) ×ˢ range w).filter (fun x => K.G x.1 x.2 = true)).card

lemma card_rel4 : (rel F K m 4).card = nBack K + (m + w) * P w m run := by
  have g := (off_gt (K := K) (m := m)).2.2.1
  have hrel : rel F K m 4 = (range (w * w * K.nb * w) ×ˢ range w).filter
      (fun x => K.G x.1 x.2) ∪ (priv K.nb w m run).image (fun y => (y, y)) := rfl
  have hdisj := disjoint_diag (K := K) (m := m)
    (A := (range (w * w * K.nb * w) ×ˢ range w).filter (fun x => K.G x.1 x.2 = true)) (by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
    omega)
  rw [hrel, Finset.card_union_of_disjoint hdisj, card_diag, nBack]

/-- In the subset family every backward hub feeds every closer: `w^4` tuples. -/
lemma nBack_subset : nBack (subsetBack w run) = w * w * w * w := by
  unfold nBack
  have h : (range (w * w * (subsetBack w run).nb * w) ×ˢ range w).filter
      (fun x => (subsetBack w run).G x.1 x.2 = true) = range (w * w * 1 * w) ×ˢ range w :=
    Finset.filter_true_of_mem (fun _ _ => rfl)
  rw [h, Finset.card_product, Finset.card_range, Finset.card_range]
  ring

/-- The closer tuples number the closer sets' sizes summed. -/
lemma card_closers : ((range m ×ˢ range w).filter (fun x => F x.1 x.2 = true)).card =
    ∑ a ∈ range m, (sub F w a).card := by
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [sub, Finset.card_filter]

lemma card_rel5 : (rel F K m 5).card =
    ∑ a ∈ range m, (sub F w a).card + w + (m + w) * P w m run := by
  have g := (off_gt (K := K) (m := m)).2.2.2
  have hrel : rel F K m 5 =
      ((range m ×ˢ range w).filter (fun x => F x.1 x.2)).image (fun x => (x.2, x.1)) ∪
      (range w).image (fun k => (w - 1 - k, m + k)) ∪
      (range (m + w) ×ˢ range (P w m run)).image
        (fun x => (off K.nb w m run + x.1 * P w m run + x.2, x.1)) := rfl
  have hinj₁ : Set.InjOn (fun x : ℕ × ℕ => (x.2, x.1))
      ↑((range m ×ˢ range w).filter (fun x => F x.1 x.2)) := by
    intro x _ y _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1
  have hinj₂ : Set.InjOn (fun k : ℕ => (w - 1 - k, m + k)) ↑(range w) := by
    intro k _ k' _ h
    simp only [Prod.mk.injEq] at h
    omega
  have hinj₃ : Set.InjOn (fun x : ℕ × ℕ => (off K.nb w m run + x.1 * P w m run + x.2, x.1))
      ↑(range (m + w) ×ˢ range (P w m run)) := by
    intro x _ y _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [h2] at h1
    exact Prod.ext h2 (by omega)
  have hdisj₁ : Disjoint (((range m ×ˢ range w).filter (fun x => F x.1 x.2)).image
      (fun x : ℕ × ℕ => (x.2, x.1))) ((range w).image (fun k : ℕ => (w - 1 - k, m + k))) := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp h2
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
    simp only [Prod.mk.injEq] at hk
    omega
  have hdisj₂ : Disjoint (((range m ×ˢ range w).filter (fun x => F x.1 x.2)).image
      (fun x : ℕ × ℕ => (x.2, x.1)) ∪ (range w).image (fun k : ℕ => (w - 1 - k, m + k)))
      ((range (m + w) ×ˢ range (P w m run)).image
        (fun x : ℕ × ℕ => (off K.nb w m run + x.1 * P w m run + x.2, x.1))) := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp h2
    rcases Finset.mem_union.mp h1 with h1 | h1
    · obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp h1
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
      simp only [Prod.mk.injEq] at hxy
      omega
    · obtain ⟨k, hk, hky⟩ := Finset.mem_image.mp h1
      simp only [Finset.mem_range] at hk
      simp only [Prod.mk.injEq] at hky
      omega
  rw [hrel, Finset.card_union_of_disjoint hdisj₂, Finset.card_union_of_disjoint hdisj₁,
    Finset.card_image_of_injOn hinj₁, Finset.card_image_of_injOn hinj₂,
    Finset.card_image_of_injOn hinj₃, card_closers]
  simp only [Finset.card_product, Finset.card_range]

/-- `N`: the family's tuples. -/
theorem card_N : (graph F K m).E.card = (m + w) * w * 2 + w * (m + w) * w + w * w * run +
    w * w * run * w + nBack K + ∑ a ∈ range m, (sub F w a).card + w +
    6 * ((m + w) * P w m run) := by
  change (E (rel F K m)).card = _
  rw [card_E]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  rw [card_rel0, card_rel1, card_rel2, card_rel3, card_rel4, card_rel5]
  ring

/-- The second family's default size: `N + w^2 = 11 w^6 + 3 w^5 + 9 w^4 + w^3 ceil(w/2) +
13 w^3 + 13 w`, so `N = 11 w^6 + O(w^5)`. -/
theorem half_card_N {T : ℕ → Finset ℕ}
    (hT : ∀ a < w ^ 3, T a ⊆ range w ∧ (T a).card = (w + 1) / 2) :
    (graph (fun a j => decide (j ∈ T a)) (subsetBack w (2 * w ^ 3)) (w ^ 3)).E.card + w ^ 2 =
      11 * w ^ 6 + 3 * w ^ 5 + 9 * w ^ 4 + w ^ 3 * ((w + 1) / 2) + 13 * w ^ 3 + 13 * w := by
  have hsum : ∑ a ∈ range (w ^ 3), (sub (fun a j => decide (j ∈ T a)) w a).card =
      w ^ 3 * ((w + 1) / 2) := by
    rw [Finset.sum_congr rfl (g := fun _ => (w + 1) / 2) (fun a ha => by
      have ha' := Finset.mem_range.mp ha
      have hs : sub (fun a j => decide (j ∈ T a)) w a = T a := by
        ext j
        simp only [sub, Finset.mem_filter, Finset.mem_range, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun h => ⟨Finset.mem_range.mp ((hT a ha').1 h), h⟩⟩
      rw [hs, (hT a ha').2]),
      Finset.sum_const, Finset.card_range, smul_eq_mul]
  rw [card_N, nBack_subset, hsum]
  obtain ⟨t, ht⟩ := Nat.even_mul_succ_self w
  have hs : w ^ 3 = w + 2 * ((w - 1) * t) := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · subst h0
      simp
    · obtain ⟨n, rfl⟩ : ∃ n, w = n + 1 := ⟨w - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      have e : (n + 1) ^ 3 = (n + 1) + n * ((n + 1) * (n + 1 + 1)) := by ring
      rw [e, ht]
      ring
  have hP : 2 * P w (w ^ 3) (2 * w ^ 3) + w = 3 * w ^ 3 + 4 := by
    unfold P
    omega
  zify at hP ⊢
  linear_combination (3 * ((w : ℤ) ^ 3 + w)) * hP

/-- `2 (ceil(w/2) - 1) / w` tends to `1`. -/
theorem tendsto_half_count :
    Tendsto (fun w : ℕ => ((2 * ((w + 1) / 2 - 1) : ℕ) : ℝ) / w) atTop (𝓝 1) := by
  have hx : Tendsto (fun w : ℕ => (1 : ℝ) / w) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hlo : Tendsto (fun w : ℕ => 1 - 2 * ((1 : ℝ) / w)) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := (2 : ℝ))).mul hx)
    rwa [mul_zero, sub_zero] at this
  have hhi : Tendsto (fun w : ℕ => 1 - (1 : ℝ) / w) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub hx
    rwa [sub_zero] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with w hw
    have hw0 : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
    have h : (w : ℝ) ≤ ((2 * ((w + 1) / 2 - 1) : ℕ) : ℝ) + 2 := by
      exact_mod_cast (show w ≤ 2 * ((w + 1) / 2 - 1) + 2 by omega)
    have e : (1 - 2 * ((1 : ℝ) / w)) * w = w - 2 := by field_simp
    rw [le_div_iff₀ hw0]
    linarith
  · filter_upwards [eventually_ge_atTop 2] with w hw
    have hw0 : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
    have h : ((2 * ((w + 1) / 2 - 1) : ℕ) : ℝ) + 1 ≤ w := by
      exact_mod_cast (show 2 * ((w + 1) / 2 - 1) + 1 ≤ w by omega)
    have e : (1 - (1 : ℝ) / w) * w = w - 1 := by field_simp
    rw [div_le_iff₀ hw0]
    linarith

/-- The closed form of the second family's `N`, over `w^6`, tends to `11`. -/
theorem tendsto_half_N : Tendsto (fun w : ℕ => ((11 * w ^ 6 + 3 * w ^ 5 + 9 * w ^ 4 +
    w ^ 3 * ((w + 1) / 2) + 13 * w ^ 3 + 13 * w - w ^ 2 : ℕ) : ℝ) / (w : ℝ) ^ 6) atTop
    (𝓝 11) := by
  have hx : Tendsto (fun w : ℕ => (1 : ℝ) / w) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hlo : Tendsto (fun w : ℕ => 11 + 3 * ((1 : ℝ) / w) + 9 * ((1 : ℝ) / w) ^ 2 +
      13 * ((1 : ℝ) / w) ^ 3 - ((1 : ℝ) / w) ^ 4 + 13 * ((1 : ℝ) / w) ^ 5) atTop (𝓝 11) := by
    have := (((((tendsto_const_nhds (x := (11 : ℝ))).add
      ((tendsto_const_nhds (x := (3 : ℝ))).mul hx)).add
      ((tendsto_const_nhds (x := (9 : ℝ))).mul (hx.pow 2))).add
      ((tendsto_const_nhds (x := (13 : ℝ))).mul (hx.pow 3))).sub (hx.pow 4)).add
      ((tendsto_const_nhds (x := (13 : ℝ))).mul (hx.pow 5))
    have hv : (11 + 3 * 0 + 9 * 0 ^ 2 + 13 * 0 ^ 3 - 0 ^ 4 + 13 * 0 ^ 5 : ℝ) = 11 := by norm_num
    rwa [hv] at this
  have hhi : Tendsto (fun w : ℕ => 11 + 3 * ((1 : ℝ) / w) + 9 * ((1 : ℝ) / w) ^ 2 +
      13 * ((1 : ℝ) / w) ^ 3 - ((1 : ℝ) / w) ^ 4 + 13 * ((1 : ℝ) / w) ^ 5 +
      ((1 : ℝ) / w) ^ 2) atTop (𝓝 11) := by
    have := hlo.add (hx.pow 2)
    rwa [show (11 : ℝ) + 0 ^ 2 = 11 by norm_num] at this
  have key : ∀ w : ℕ, 1 ≤ w → ((11 * w ^ 6 + 3 * w ^ 5 + 9 * w ^ 4 + w ^ 3 * ((w + 1) / 2) +
      13 * w ^ 3 + 13 * w - w ^ 2 : ℕ) : ℝ) / (w : ℝ) ^ 6 =
      11 + 3 * ((1 : ℝ) / w) + 9 * ((1 : ℝ) / w) ^ 2 + 13 * ((1 : ℝ) / w) ^ 3 -
        ((1 : ℝ) / w) ^ 4 + 13 * ((1 : ℝ) / w) ^ 5 + (((w + 1) / 2 : ℕ) : ℝ) / (w : ℝ) ^ 3 := by
    intro w hw
    have h24 : w ^ 2 ≤ w ^ 4 := Nat.pow_le_pow_right hw (by norm_num)
    have hle : w ^ 2 ≤ 11 * w ^ 6 + 3 * w ^ 5 + 9 * w ^ 4 + w ^ 3 * ((w + 1) / 2) +
        13 * w ^ 3 + 13 * w := by omega
    have hw0 : (w : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ w := by exact_mod_cast hw
      linarith
    rw [Nat.cast_sub hle]
    push_cast
    field_simp
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with w hw
    rw [key w hw]
    have : (0 : ℝ) ≤ (((w + 1) / 2 : ℕ) : ℝ) / (w : ℝ) ^ 3 := by positivity
    linarith
  · filter_upwards [eventually_ge_atTop 1] with w hw
    rw [key w hw]
    have hw' : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
    have hk : (((w + 1) / 2 : ℕ) : ℝ) ≤ w := by exact_mod_cast (show (w + 1) / 2 ≤ w by omega)
    have h1 : (((w + 1) / 2 : ℕ) : ℝ) / (w : ℝ) ^ 3 ≤ (w : ℝ) / (w : ℝ) ^ 3 := by gcongr
    have h2 : (w : ℝ) / (w : ℝ) ^ 3 = ((1 : ℝ) / w) ^ 2 := by field_simp
    linarith

/-- R8's second family at its default: the count `2 w^8 (ceil(w/2) - 1)` over `w W^2 N`, with
`W = w + 1` and `N` the closed form of `half_card_N`, tends to `1 / 11`: the count is about
`(w / 11) W^2 N`. -/
theorem tendsto_half_ratio : Tendsto (fun w : ℕ => ((2 * w ^ 8 * ((w + 1) / 2 - 1) : ℕ) : ℝ) /
    ((w : ℝ) * ((w : ℝ) + 1) ^ 2 * ((11 * w ^ 6 + 3 * w ^ 5 + 9 * w ^ 4 +
      w ^ 3 * ((w + 1) / 2) + 13 * w ^ 3 + 13 * w - w ^ 2 : ℕ) : ℝ))) atTop (𝓝 (1 / 11)) := by
  have hx : Tendsto (fun w : ℕ => (1 : ℝ) / w) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hsq : Tendsto (fun w : ℕ => (1 + (1 : ℝ) / w) ^ 2) atTop (𝓝 1) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).add hx).pow 2
    rwa [add_zero, one_pow] at this
  have h : Tendsto (fun w : ℕ => ((2 * ((w + 1) / 2 - 1) : ℕ) : ℝ) / w /
      ((1 + (1 : ℝ) / w) ^ 2 * (((11 * w ^ 6 + 3 * w ^ 5 + 9 * w ^ 4 + w ^ 3 * ((w + 1) / 2) +
        13 * w ^ 3 + 13 * w - w ^ 2 : ℕ) : ℝ) / (w : ℝ) ^ 6))) atTop (𝓝 (1 / 11)) := by
    have := tendsto_half_count.div (hsq.mul tendsto_half_N) (by norm_num)
    rwa [one_mul] at this
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with w hw
  have h24 : w ^ 2 ≤ w ^ 4 := Nat.pow_le_pow_right hw (by norm_num)
  have h6 : 1 ≤ w ^ 6 := Nat.one_le_pow _ _ hw
  have hn0 : ((11 * w ^ 6 + 3 * w ^ 5 + 9 * w ^ 4 + w ^ 3 * ((w + 1) / 2) + 13 * w ^ 3 +
      13 * w - w ^ 2 : ℕ) : ℝ) ≠ 0 := by
    have : 0 < 11 * w ^ 6 + 3 * w ^ 5 + 9 * w ^ 4 + w ^ 3 * ((w + 1) / 2) + 13 * w ^ 3 +
        13 * w - w ^ 2 := by omega
    exact_mod_cast this.ne'
  have hw0 : (w : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ w := by exact_mod_cast hw
    linarith
  have hw1 : (w : ℝ) + 1 ≠ 0 := by positivity
  have c1 : ((2 * ((w + 1) / 2 - 1) : ℕ) : ℝ) = 2 * (((w + 1) / 2 - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
  have c2 : ((2 * w ^ 8 * ((w + 1) / 2 - 1) : ℕ) : ℝ) =
      2 * (w : ℝ) ^ 8 * (((w + 1) / 2 - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [c1, c2]
  field_simp

/-- The subset family's default sizes for `w = 2` to `5`: `N` = 1080, 9903, 51433 and 188861. -/
theorem subset_default_N : [2, 3, 4, 5].map (fun w : ℕ =>
    (graph (feeds w) (subsetBack w (2 * w ^ 3)) (w ^ 3)).E.card) =
      [1080, 9903, 51433, 188861] := by
  simp only [List.map_cons, List.map_nil, card_N, nBack_subset]
  decide +kernel

/-- So the default counts are 0.0066, 0.015, 0.027 and 0.045 `W^2 N`, with `W = w + 1`, to two
figures. -/
theorem subset_default_ratios :
    (0.00655 : ℚ) ≤ 64 / (3 ^ 2 * 1080) ∧ (64 : ℚ) / (3 ^ 2 * 1080) < 0.00665 ∧
    (0.0145 : ℚ) ≤ 2430 / (4 ^ 2 * 9903) ∧ (2430 : ℚ) / (4 ^ 2 * 9903) < 0.0155 ∧
    (0.0265 : ℚ) ≤ 34816 / (5 ^ 2 * 51433) ∧ (34816 : ℚ) / (5 ^ 2 * 51433) < 0.0275 ∧
    (0.0445 : ℚ) ≤ 306250 / (6 ^ 2 * 188861) ∧ (306250 : ℚ) / (6 ^ 2 * 188861) < 0.0455 := by
  norm_num

end Size

end SubsetFamily

end BaseMonoidLattice
