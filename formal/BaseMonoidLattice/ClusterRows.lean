/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.OppositeRest
public import BaseMonoidLattice.SubsetClosers

/-!
# R9: the opposite-rest value's distinct B contents are not `O(w^2 N)`

`docs/MULTI_BASE_LATTICE.md`, refutation R9, on a cluster family in the manner of
`multi_base_hexagon_startkey.py cluster`, its chain cover stated directly in `2 k + 1` chains.
There are `2 k` chains of `R2` and segments. Holder `m < (2 k)^2` steps, in chain `m mod 2 k`, to
the band of values `y1 = m + c`, `c < 2 k`, so each `y1` serves up to `2 k` holders; `y1` joins
every two-step value of segment `y1 mod 2 k`, chain `y1 / 2 k`; the two-step value `(s, p)`,
`p < 2^k`, meets, in chain `b`, the meeting value `b (2 k) + s` for every `b` taking one chain of
each pair by the bits of `p`; meeting value `b (2 k) + s` joins `x4 = b X5 + x5` for every one of
the `X5` rest starts, chain `s`; that `x4` joins `x5` alone; and holder `m`'s `2 k` private rest
starts `m (2 k) + i` feed it and a dummy, chain `i`. Each holder is padded by one run of private
first steps past every other degree. Every holder then holds, at each of its rest starts and for
every segment and set, a B content of its own with `k` entries.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ClusterRows

open SixDomains SubsetClosers

/-- The holders. -/
def H (k : ℕ) : ℕ := 2 * k * (2 * k)

/-- The rest starts. -/
def X5 (k : ℕ) : ℕ := H k * (2 * k)

/-- The values `y1`, and the base of the padding. -/
def P0 (k : ℕ) : ℕ := H k + 2 * k

/-- A degree no value outside the holders' domain exceeds. -/
def top (k : ℕ) : ℕ := 2 ^ k + X5 k + 4 * k + 2

/-- A holder's padding run. -/
def pad (k : ℕ) : ℕ := top k + 1

/-- Relation `i` of the cluster family. -/
def rel (k : ℕ) : ℕ → Finset (ℕ × ℕ)
  | 0 => (range (H k) ×ˢ range (2 * k)).image (fun x => (x.1 * (2 * k + 1), x.1 + x.2)) ∪
      (range (H k) ×ˢ range (pad k)).image
        (fun x => (x.1 * (2 * k + 1), P0 k + x.1 * pad k + x.2))
  | 1 => (range (P0 k) ×ˢ range (2 ^ k)).image (fun x => (x.1, x.1 % (2 * k) * 2 ^ k + x.2))
  | 2 => ((range (2 * k) ×ˢ range (2 ^ k)) ×ˢ range k).image
      (fun x => (x.1.1 * 2 ^ k + x.1.2, closer x.1.2 x.2 * (2 * k) + x.1.1))
  | 3 => ((range (2 * k) ×ˢ range (2 * k)) ×ˢ range (X5 k)).image
      (fun x => (x.1.1 * (2 * k) + x.1.2, x.1.1 * X5 k + x.2))
  | 4 => (range (2 * k) ×ˢ range (X5 k)).image (fun x => (x.1 * X5 k + x.2, x.2))
  | 5 => (range (H k) ×ˢ range (2 * k)).image (fun x => (x.1 * (2 * k) + x.2, x.1 * (2 * k + 1))) ∪
      (range (H k) ×ˢ range (2 * k)).image
        (fun x => (x.1 * (2 * k) + x.2, x.1 * (2 * k + 1) + 1 + x.2))
  | _ => ∅

lemma mem_rel0 {k : ℕ} {t : ℕ × ℕ} : t ∈ rel k 0 ↔
    (∃ m c, (m < H k ∧ c < 2 * k) ∧ (m * (2 * k + 1), m + c) = t) ∨
    (∃ m p, (m < H k ∧ p < pad k) ∧ (m * (2 * k + 1), P0 k + m * pad k + p) = t) := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel1 {k : ℕ} {t : ℕ × ℕ} : t ∈ rel k 1 ↔
    ∃ y p, (y < P0 k ∧ p < 2 ^ k) ∧ (y, y % (2 * k) * 2 ^ k + p) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel2 {k : ℕ} {t : ℕ × ℕ} : t ∈ rel k 2 ↔
    ∃ s p i, ((s < 2 * k ∧ p < 2 ^ k) ∧ i < k) ∧
      (s * 2 ^ k + p, closer p i * (2 * k) + s) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel3 {k : ℕ} {t : ℕ × ℕ} : t ∈ rel k 3 ↔
    ∃ b s x, ((b < 2 * k ∧ s < 2 * k) ∧ x < X5 k) ∧ (b * (2 * k) + s, b * X5 k + x) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel4 {k : ℕ} {t : ℕ × ℕ} : t ∈ rel k 4 ↔
    ∃ b x, (b < 2 * k ∧ x < X5 k) ∧ (b * X5 k + x, x) = t := by
  simp only [rel, Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]

lemma mem_rel5 {k : ℕ} {t : ℕ × ℕ} : t ∈ rel k 5 ↔
    (∃ m i, (m < H k ∧ i < 2 * k) ∧ (m * (2 * k) + i, m * (2 * k + 1)) = t) ∨
    (∃ m i, (m < H k ∧ i < 2 * k) ∧ (m * (2 * k) + i, m * (2 * k + 1) + 1 + i) = t) := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

/-- The chains: a band tuple by its holder's residue, the padding in chain `2 k`, a `y1` tuple by
its lap, a two-step tuple by `b`, a meeting tuple by the segment, an `x4` tuple by `b`, and a
rest-start tuple by `i`. -/
def ch (k : ℕ) : ℕ → ℕ × ℕ → Fin (2 * k + 1)
  | 0, t => if t.2 < P0 k then ClosedWalker.fin (2 * k + 1) (t.1 / (2 * k + 1) % (2 * k))
      else ClosedWalker.fin (2 * k + 1) (2 * k)
  | 1, t => ClosedWalker.fin (2 * k + 1) (t.1 / (2 * k))
  | 2, t => ClosedWalker.fin (2 * k + 1) (t.2 / (2 * k))
  | 3, t => ClosedWalker.fin (2 * k + 1) (t.1 % (2 * k))
  | 4, t => ClosedWalker.fin (2 * k + 1) (t.1 / X5 k)
  | 5, t => ClosedWalker.fin (2 * k + 1) (t.1 % (2 * k))
  | _, _ => ClosedWalker.fin (2 * k + 1) 0

lemma ch0 {k m c : ℕ} (hm : m < H k) (hc : c < 2 * k) :
    ch k 0 (m * (2 * k + 1), m + c) = ClosedWalker.fin (2 * k + 1) (m % (2 * k)) := by
  have h1 : m + c < P0 k := by unfold P0; omega
  simp only [ch, h1, ↓reduceIte]
  rw [Nat.mul_div_cancel _ (by omega : 0 < 2 * k + 1)]

lemma ch0_pad {k m p : ℕ} :
    ch k 0 (m * (2 * k + 1), P0 k + m * pad k + p) = ClosedWalker.fin (2 * k + 1) (2 * k) := by
  have h1 : ¬ (P0 k + m * pad k + p < P0 k) := by omega
  simp only [ch, h1, ↓reduceIte]

lemma ch2 {k s p i : ℕ} (hs : s < 2 * k) :
    ch k 2 (s * 2 ^ k + p, closer p i * (2 * k) + s) =
      ClosedWalker.fin (2 * k + 1) (closer p i) := by
  simp only [ch]
  rw [radix_div hs]

lemma ch3 {k b s x : ℕ} (hs : s < 2 * k) :
    ch k 3 (b * (2 * k) + s, x) = ClosedWalker.fin (2 * k + 1) s := by
  simp only [ch]
  rw [radix_mod hs]

lemma ch4 {k b x : ℕ} (hx : x < X5 k) :
    ch k 4 (b * X5 k + x, x) = ClosedWalker.fin (2 * k + 1) b := by
  simp only [ch]
  rw [radix_div hx]

lemma ch5 {k m i y : ℕ} (hi : i < 2 * k) :
    ch k 5 (m * (2 * k) + i, y) = ClosedWalker.fin (2 * k + 1) i := by
  simp only [ch]
  rw [radix_mod hi]

/-- Two values with the same residue are a full period apart. -/
lemma add_le_of_mod_eq {a b n : ℕ} (h : a % n = b % n) (hab : a < b) :
    a + n ≤ b := by
  have ha := Nat.div_add_mod a n
  have hb := Nat.div_add_mod b n
  have hq : a / n + 1 ≤ b / n := by
    by_contra hc
    have : n * (b / n) ≤ n * (a / n) := Nat.mul_le_mul_left n (by omega)
    omega
  have := Nat.mul_le_mul_left n hq
  rw [Nat.mul_add, Nat.mul_one] at this
  omega

lemma ch_chain (k : ℕ) :
    ∀ i < 6, ∀ t ∈ rel k i, ∀ t' ∈ rel k i, ch k i t = ch k i t' → Comparable t t' := by
  intro i hi t ht t' ht' h
  unfold Comparable
  interval_cases i
  · rcases mem_rel0.mp ht with ⟨m, c, ⟨hm, hc⟩, rfl⟩ | ⟨m, p, ⟨hm, hp⟩, rfl⟩ <;>
      rcases mem_rel0.mp ht' with ⟨m', c', ⟨hm', hc'⟩, rfl⟩ | ⟨m', p', ⟨hm', hp'⟩, rfl⟩
    · rw [ch0 hm hc, ch0 hm' hc'] at h
      have hk : 0 < 2 * k := by omega
      have hmm := ClosedWalker.fin_inj (Nat.lt_succ_of_lt (Nat.mod_lt _ hk))
        (Nat.lt_succ_of_lt (Nat.mod_lt _ hk)) h
      dsimp only
      rcases lt_trichotomy m m' with h1 | rfl | h1
      · have h2 := add_le_of_mod_eq hmm h1
        have h3 : m * (2 * k + 1) < m' * (2 * k + 1) := Nat.mul_lt_mul_of_pos_right h1 (by omega)
        exact Or.inl ⟨h3.le, by omega⟩
      · omega
      · have h2 := add_le_of_mod_eq hmm.symm h1
        have h3 : m' * (2 * k + 1) < m * (2 * k + 1) := Nat.mul_lt_mul_of_pos_right h1 (by omega)
        exact Or.inr ⟨h3.le, by omega⟩
    · rw [ch0 hm hc, ch0_pad] at h
      have hk : 0 < 2 * k := by omega
      have := ClosedWalker.fin_inj (Nat.lt_succ_of_lt (Nat.mod_lt _ hk)) (by omega) h
      have := Nat.mod_lt m hk
      omega
    · rw [ch0_pad, ch0 hm' hc'] at h
      have hk : 0 < 2 * k := by omega
      have := ClosedWalker.fin_inj (by omega) (Nat.lt_succ_of_lt (Nat.mod_lt _ hk)) h
      have := Nat.mod_lt m' hk
      omega
    · dsimp only
      rcases lt_trichotomy m m' with h1 | rfl | h1
      · have h3 : m * (2 * k + 1) < m' * (2 * k + 1) := Nat.mul_lt_mul_of_pos_right h1 (by omega)
        exact Or.inl ⟨h3.le, by have := radix_lt (b' := p') hp h1; omega⟩
      · omega
      · have h3 : m' * (2 * k + 1) < m * (2 * k + 1) := Nat.mul_lt_mul_of_pos_right h1 (by omega)
        exact Or.inr ⟨h3.le, by have := radix_lt (b' := p) hp' h1; omega⟩
  · obtain ⟨y, p, ⟨hy, hp⟩, rfl⟩ := mem_rel1.mp ht
    obtain ⟨y', p', ⟨hy', hp'⟩, rfl⟩ := mem_rel1.mp ht'
    have hk : 0 < 2 * k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0
        unfold P0 H at hy
        omega
      · omega
    have h' : ClosedWalker.fin (2 * k + 1) (y / (2 * k)) =
        ClosedWalker.fin (2 * k + 1) (y' / (2 * k)) := h
    have hlap : ∀ x, x < P0 k → x / (2 * k) < 2 * k + 1 := by
      intro x hx
      rw [Nat.div_lt_iff_lt_mul hk]
      unfold P0 H at hx
      nlinarith
    have hq := ClosedWalker.fin_inj (hlap y hy) (hlap y' hy') h'
    have hy1 := Nat.div_add_mod y (2 * k)
    have hy2 := Nat.div_add_mod y' (2 * k)
    rw [hq] at hy1
    have hr1 := Nat.mod_lt y hk
    have hr2 := Nat.mod_lt y' hk
    dsimp only
    rcases lt_trichotomy y y' with h1 | rfl | h1
    · have h2 : y % (2 * k) < y' % (2 * k) := by omega
      exact Or.inl ⟨h1.le, (radix_lt (b' := p') hp h2).le⟩
    · rcases le_total p p' with h2 | h2
      · exact Or.inl ⟨le_refl _, by omega⟩
      · exact Or.inr ⟨le_refl _, by omega⟩
    · have h2 : y' % (2 * k) < y % (2 * k) := by omega
      exact Or.inr ⟨h1.le, (radix_lt (b' := p) hp' h2).le⟩
  · obtain ⟨s, p, i, ⟨⟨hs, hp⟩, hi⟩, rfl⟩ := mem_rel2.mp ht
    obtain ⟨s', p', i', ⟨⟨hs', hp'⟩, hi'⟩, rfl⟩ := mem_rel2.mp ht'
    rw [ch2 hs, ch2 hs'] at h
    have hb := ClosedWalker.fin_inj (Nat.lt_succ_of_lt (closer_lt hi))
      (Nat.lt_succ_of_lt (closer_lt hi')) h
    dsimp only
    rw [hb]
    rcases lt_trichotomy s s' with h1 | rfl | h1
    · exact Or.inl ⟨(radix_lt (b' := p') hp h1).le, by omega⟩
    · rcases le_total p p' with h2 | h2
      · exact Or.inl ⟨by omega, le_refl _⟩
      · exact Or.inr ⟨by omega, le_refl _⟩
    · exact Or.inr ⟨(radix_lt (b' := p) hp' h1).le, by omega⟩
  · obtain ⟨b, s, x, ⟨⟨hb, hs⟩, hx⟩, rfl⟩ := mem_rel3.mp ht
    obtain ⟨b', s', x', ⟨⟨hb', hs'⟩, hx'⟩, rfl⟩ := mem_rel3.mp ht'
    rw [ch3 hs, ch3 hs'] at h
    have hss := ClosedWalker.fin_inj (by omega) (by omega) h
    subst hss
    dsimp only
    rcases lt_trichotomy b b' with h1 | rfl | h1
    · have h3 : b * (2 * k) < b' * (2 * k) := Nat.mul_lt_mul_of_pos_right h1 (by omega)
      exact Or.inl ⟨by omega, (radix_lt (b' := x') hx h1).le⟩
    · rcases le_total x x' with h2 | h2
      · exact Or.inl ⟨le_refl _, by omega⟩
      · exact Or.inr ⟨le_refl _, by omega⟩
    · have h3 : b' * (2 * k) < b * (2 * k) := Nat.mul_lt_mul_of_pos_right h1 (by omega)
      exact Or.inr ⟨by omega, (radix_lt (b' := x) hx' h1).le⟩
  · obtain ⟨b, x, ⟨hb, hx⟩, rfl⟩ := mem_rel4.mp ht
    obtain ⟨b', x', ⟨hb', hx'⟩, rfl⟩ := mem_rel4.mp ht'
    rw [ch4 hx, ch4 hx'] at h
    have hbb := ClosedWalker.fin_inj (by omega) (by omega) h
    subst hbb
    dsimp only
    omega
  · have hform : ∀ s ∈ rel k 5, ∃ m i, (m < H k ∧ i < 2 * k) ∧ s.1 = m * (2 * k) + i ∧
        m * (2 * k + 1) ≤ s.2 ∧ s.2 ≤ m * (2 * k + 1) + 2 * k := by
      intro s hs
      rcases mem_rel5.mp hs with ⟨m, i, ⟨hm, hi⟩, rfl⟩ | ⟨m, i, ⟨hm, hi⟩, rfl⟩
      · exact ⟨m, i, ⟨hm, hi⟩, rfl, le_refl _, by omega⟩
      · exact ⟨m, i, ⟨hm, hi⟩, rfl, by omega, by omega⟩
    obtain ⟨m, i, ⟨hm, hi⟩, h1, h2, h3⟩ := hform t ht
    obtain ⟨m', i', ⟨hm', hi'⟩, h1', h2', h3'⟩ := hform t' ht'
    have h' : ClosedWalker.fin (2 * k + 1) (t.1 % (2 * k)) =
        ClosedWalker.fin (2 * k + 1) (t'.1 % (2 * k)) := h
    rw [h1, h1', radix_mod hi, radix_mod hi'] at h'
    have hii := ClosedWalker.fin_inj (by omega) (by omega) h'
    subst hii
    rcases lt_trichotomy m m' with h4 | rfl | h4
    · have h5 : m * (2 * k) < m' * (2 * k) := Nat.mul_lt_mul_of_pos_right h4 (by omega)
      have h6 : (m + 1) * (2 * k + 1) ≤ m' * (2 * k + 1) := Nat.mul_le_mul_right _ h4
      rw [Nat.add_mul, Nat.one_mul] at h6
      exact Or.inl ⟨by omega, by omega⟩
    · rcases le_total t.2 t'.2 with h5 | h5
      · exact Or.inl ⟨by omega, h5⟩
      · exact Or.inr ⟨by omega, h5⟩
    · have h5 : m' * (2 * k) < m * (2 * k) := Nat.mul_lt_mul_of_pos_right h4 (by omega)
      have h6 : (m' + 1) * (2 * k + 1) ≤ m * (2 * k + 1) := Nat.mul_le_mul_right _ h4
      rw [Nat.add_mul, Nat.one_mul] at h6
      exact Or.inr ⟨by omega, by omega⟩

/-- The cluster family as a chain graph with `2 k + 1` chains. -/
abbrev graph (k : ℕ) : ChainGraph ℕ ℕ (2 * k + 1) := SixDomains.graph (ch k) (ch_chain k)

variable {k : ℕ}

lemma t0 {m c : ℕ} (hm : m < H k) (hc : c < 2 * k) :
    (6 * (m * (2 * k + 1)), 6 * (m + c) + 1) ∈ (graph k).E := by
  change _ ∈ E (rel k)
  simpa using mem_E_of (R := rel k) (i := 0) (a := m * (2 * k + 1)) (b := m + c) (by norm_num)
    (mem_rel0.mpr (Or.inl ⟨m, c, ⟨hm, hc⟩, rfl⟩))

lemma t0p {m p : ℕ} (hm : m < H k) (hp : p < pad k) :
    (6 * (m * (2 * k + 1)), 6 * (P0 k + m * pad k + p) + 1) ∈ (graph k).E := by
  change _ ∈ E (rel k)
  simpa using mem_E_of (R := rel k) (i := 0) (a := m * (2 * k + 1)) (b := P0 k + m * pad k + p)
    (by norm_num) (mem_rel0.mpr (Or.inr ⟨m, p, ⟨hm, hp⟩, rfl⟩))

lemma t1 {y p : ℕ} (hy : y < P0 k) (hp : p < 2 ^ k) :
    (6 * y + 1, 6 * (y % (2 * k) * 2 ^ k + p) + 2) ∈ (graph k).E := by
  change _ ∈ E (rel k)
  simpa using mem_E_of (R := rel k) (i := 1) (a := y) (b := y % (2 * k) * 2 ^ k + p)
    (by norm_num) (mem_rel1.mpr ⟨y, p, ⟨hy, hp⟩, rfl⟩)

lemma t2 {s p i : ℕ} (hs : s < 2 * k) (hp : p < 2 ^ k) (hi : i < k) :
    (6 * (s * 2 ^ k + p) + 2, 6 * (closer p i * (2 * k) + s) + 3) ∈ (graph k).E := by
  change _ ∈ E (rel k)
  simpa using mem_E_of (R := rel k) (i := 2) (a := s * 2 ^ k + p)
    (b := closer p i * (2 * k) + s) (by norm_num) (mem_rel2.mpr ⟨s, p, i, ⟨⟨hs, hp⟩, hi⟩, rfl⟩)

lemma t3 {b s x : ℕ} (hb : b < 2 * k) (hs : s < 2 * k) (hx : x < X5 k) :
    (6 * (b * (2 * k) + s) + 3, 6 * (b * X5 k + x) + 4) ∈ (graph k).E := by
  change _ ∈ E (rel k)
  simpa using mem_E_of (R := rel k) (i := 3) (a := b * (2 * k) + s) (b := b * X5 k + x)
    (by norm_num) (mem_rel3.mpr ⟨b, s, x, ⟨⟨hb, hs⟩, hx⟩, rfl⟩)

lemma t4 {b x : ℕ} (hb : b < 2 * k) (hx : x < X5 k) :
    (6 * (b * X5 k + x) + 4, 6 * x + 5) ∈ (graph k).E := by
  change _ ∈ E (rel k)
  simpa using mem_E_of (R := rel k) (i := 4) (a := b * X5 k + x) (b := x) (by norm_num)
    (mem_rel4.mpr ⟨b, x, ⟨hb, hx⟩, rfl⟩)

lemma t5 {m i : ℕ} (hm : m < H k) (hi : i < 2 * k) :
    (6 * (m * (2 * k) + i) + 5, 6 * (m * (2 * k + 1))) ∈ (graph k).E := by
  change _ ∈ E (rel k)
  simpa using mem_E_of (R := rel k) (i := 5) (a := m * (2 * k) + i) (b := m * (2 * k + 1))
    (by norm_num) (mem_rel5.mpr (Or.inl ⟨m, i, ⟨hm, hi⟩, rfl⟩))

lemma t5d {m i : ℕ} (hm : m < H k) (hi : i < 2 * k) :
    (6 * (m * (2 * k) + i) + 5, 6 * (m * (2 * k + 1) + 1 + i)) ∈ (graph k).E := by
  change _ ∈ E (rel k)
  simpa using mem_E_of (R := rel k) (i := 5) (a := m * (2 * k) + i)
    (b := m * (2 * k + 1) + 1 + i) (by norm_num) (mem_rel5.mpr (Or.inr ⟨m, i, ⟨hm, hi⟩, rfl⟩))

lemma k0 {m c : ℕ} (hm : m < H k) (hc : c < 2 * k) :
    (graph k).chainOf (6 * (m * (2 * k + 1)), 6 * (m + c) + 1) =
      ClosedWalker.fin (2 * k + 1) (m % (2 * k)) := by
  rw [chainOf_eq]
  have h1 : 6 * (m * (2 * k + 1)) % 6 = 0 := by omega
  have h2 : 6 * (m * (2 * k + 1)) / 6 = m * (2 * k + 1) := by omega
  have h3 : (6 * (m + c) + 1) / 6 = m + c := by omega
  simp only [h1, h2, h3]
  exact ch0 hm hc

lemma k4 {b x : ℕ} (hx : x < X5 k) :
    (graph k).chainOf (6 * (b * X5 k + x) + 4, 6 * x + 5) = ClosedWalker.fin (2 * k + 1) b := by
  rw [chainOf_eq]
  have h1 : (6 * (b * X5 k + x) + 4) % 6 = 4 := by omega
  have h2 : (6 * (b * X5 k + x) + 4) / 6 = b * X5 k + x := by omega
  have h3 : (6 * x + 5) / 6 = x := by omega
  simp only [h1, h2, h3]
  exact ch4 hx

lemma k5 {m i y : ℕ} (hi : i < 2 * k) :
    (graph k).chainOf (6 * (m * (2 * k) + i) + 5, 6 * y) = ClosedWalker.fin (2 * k + 1) i := by
  rw [chainOf_eq]
  have h1 : (6 * (m * (2 * k) + i) + 5) % 6 = 5 := by omega
  have h2 : (6 * (m * (2 * k) + i) + 5) / 6 = m * (2 * k) + i := by omega
  have h3 : 6 * y / 6 = y := by omega
  simp only [h1, h2, h3]
  exact ch5 hi

lemma k5d {m i : ℕ} (hi : i < 2 * k) :
    (graph k).chainOf (6 * (m * (2 * k) + i) + 5, 6 * (m * (2 * k + 1) + 1 + i)) =
      ClosedWalker.fin (2 * k + 1) i := by
  rw [chainOf_eq]
  have h1 : (6 * (m * (2 * k) + i) + 5) % 6 = 5 := by omega
  have h2 : (6 * (m * (2 * k) + i) + 5) / 6 = m * (2 * k) + i := by omega
  have h3 : 6 * (m * (2 * k + 1) + 1 + i) / 6 = m * (2 * k + 1) + 1 + i := by omega
  simp only [h1, h2, h3]
  exact ch5 hi

section Degrees

lemma out1 (y : ℕ) : ((rel k 1).filter (fun t => t.1 = y)).card ≤ 2 ^ k := by
  have hsub : (rel k 1).filter (fun t => t.1 = y) ⊆
      (range (2 ^ k)).image (fun p => (y, y % (2 * k) * 2 ^ k + p)) := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨y', p, ⟨-, hp⟩, rfl⟩ := mem_rel1.mp ht
    dsimp only at h1
    subst h1
    exact Finset.mem_image.mpr ⟨p, Finset.mem_range.mpr hp, rfl⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_range _).le)

lemma in1 (y : ℕ) : ((rel k 0).filter (fun t => t.2 = y)).card ≤ 2 * k + 1 := by
  have hsub : (rel k 0).filter (fun t => t.2 = y) ⊆
      (range (2 * k)).image (fun c => ((y - c) * (2 * k + 1), y)) ∪
        {((y - P0 k) / pad k * (2 * k + 1), y)} := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    rcases mem_rel0.mp ht with ⟨m, c, ⟨-, hc⟩, rfl⟩ | ⟨m, p, ⟨-, hp⟩, rfl⟩
    · dsimp only at h1
      subst h1
      refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨c, Finset.mem_range.mpr hc, ?_⟩)
      refine Prod.ext ?_ rfl
      dsimp only
      rw [Nat.add_sub_cancel]
    · dsimp only at h1
      subst h1
      refine Finset.mem_union_right _ (Finset.mem_singleton.mpr (Prod.ext ?_ rfl))
      dsimp only
      have h2 : P0 k + m * pad k + p - P0 k = m * pad k + p := by omega
      rw [h2, radix_div hp]
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le ((range (2 * k)).image (fun c => ((y - c) * (2 * k + 1), y)))
    {((y - P0 k) / pad k * (2 * k + 1), y)}
  have h3 : ((range (2 * k)).image (fun c => ((y - c) * (2 * k + 1), y))).card ≤ 2 * k :=
    Finset.card_image_le.trans (Finset.card_range _).le
  rw [Finset.card_singleton] at h2
  omega

lemma out2 (y : ℕ) : ((rel k 2).filter (fun t => t.1 = y)).card ≤ k := by
  have hsub : (rel k 2).filter (fun t => t.1 = y) ⊆
      (range k).image (fun i => (y, closer (y % 2 ^ k) i * (2 * k) + y / 2 ^ k)) := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨s, p, i, ⟨⟨-, hp⟩, hi⟩, rfl⟩ := mem_rel2.mp ht
    dsimp only at h1
    subst h1
    refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, ?_⟩
    rw [radix_mod hp, radix_div hp]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_range _).le)

lemma in2 (y : ℕ) : ((rel k 1).filter (fun t => t.2 = y)).card ≤ 2 * k + 1 := by
  have hsub : (rel k 1).filter (fun t => t.2 = y) ⊆
      (range (2 * k + 1)).image (fun j => (j * (2 * k) + y / 2 ^ k, y)) := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨y1, p, ⟨hy1, hp⟩, rfl⟩ := mem_rel1.mp ht
    dsimp only at h1
    subst h1
    have hk : 0 < 2 * k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · subst h0
        unfold P0 H at hy1
        omega
      · omega
    have hlap : y1 / (2 * k) < 2 * k + 1 := by
      rw [Nat.div_lt_iff_lt_mul hk]
      unfold P0 H at hy1
      nlinarith
    refine Finset.mem_image.mpr ⟨y1 / (2 * k), Finset.mem_range.mpr hlap, Prod.ext ?_ rfl⟩
    dsimp only
    rw [radix_div hp, Nat.div_add_mod']
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_range _).le)

lemma out3 (z : ℕ) : ((rel k 3).filter (fun t => t.1 = z)).card ≤ X5 k := by
  have hsub : (rel k 3).filter (fun t => t.1 = z) ⊆
      (range (X5 k)).image (fun x => (z, z / (2 * k) * X5 k + x)) := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨b, s, x, ⟨⟨-, hs⟩, hx⟩, rfl⟩ := mem_rel3.mp ht
    dsimp only at h1
    subst h1
    refine Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr hx, ?_⟩
    rw [radix_div hs]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_range _).le)

lemma in3 (z : ℕ) : ((rel k 2).filter (fun t => t.2 = z)).card ≤ 2 ^ k := by
  have hsub : (rel k 2).filter (fun t => t.2 = z) ⊆
      (range (2 ^ k)).image (fun p => (z % (2 * k) * 2 ^ k + p, z)) := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨s, p, i, ⟨⟨hs, hp⟩, -⟩, rfl⟩ := mem_rel2.mp ht
    dsimp only at h1
    subst h1
    refine Finset.mem_image.mpr ⟨p, Finset.mem_range.mpr hp, ?_⟩
    rw [radix_mod hs]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_range _).le)

lemma out4 (q : ℕ) : ((rel k 4).filter (fun t => t.1 = q)).card ≤ 1 := by
  have hsub : (rel k 4).filter (fun t => t.1 = q) ⊆ {(q, q % X5 k)} := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨b, x, ⟨-, hx⟩, rfl⟩ := mem_rel4.mp ht
    dsimp only at h1
    subst h1
    refine Finset.mem_singleton.mpr (Prod.ext rfl ?_)
    dsimp only
    rw [radix_mod hx]
  exact (Finset.card_le_card hsub).trans (Finset.card_singleton _).le

lemma in4 (q : ℕ) : ((rel k 3).filter (fun t => t.2 = q)).card ≤ 2 * k := by
  have hsub : (rel k 3).filter (fun t => t.2 = q) ⊆
      (range (2 * k)).image (fun s => (q / X5 k * (2 * k) + s, q)) := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨b, s, x, ⟨⟨-, hs⟩, hx⟩, rfl⟩ := mem_rel3.mp ht
    dsimp only at h1
    subst h1
    refine Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs, ?_⟩
    rw [radix_div hx]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_range _).le)

lemma out5 (x : ℕ) : ((rel k 5).filter (fun t => t.1 = x)).card ≤ 2 := by
  have hsub : (rel k 5).filter (fun t => t.1 = x) ⊆
      {(x, x / (2 * k) * (2 * k + 1)), (x, x / (2 * k) * (2 * k + 1) + 1 + x % (2 * k))} := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    rcases mem_rel5.mp ht with ⟨m, i, ⟨-, hi⟩, rfl⟩ | ⟨m, i, ⟨-, hi⟩, rfl⟩
    · dsimp only at h1
      subst h1
      refine Finset.mem_insert.mpr (Or.inl ?_)
      rw [radix_div hi]
    · dsimp only at h1
      subst h1
      refine Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ?_))
      rw [radix_div hi, radix_mod hi]
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

lemma in5 (x : ℕ) : ((rel k 4).filter (fun t => t.2 = x)).card ≤ 2 * k := by
  have hsub : (rel k 4).filter (fun t => t.2 = x) ⊆
      (range (2 * k)).image (fun b => (b * X5 k + x, x)) := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨b, x', ⟨hb, -⟩, rfl⟩ := mem_rel4.mp ht
    dsimp only at h1
    subst h1
    exact Finset.mem_image.mpr ⟨b, Finset.mem_range.mpr hb, rfl⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_range _).le)

/-- Every value outside the holders' domain has degree at most `top`. -/
lemma deg_le {v : ℕ} (hv : v % 6 ≠ 0) : (graph k).deg v ≤ top k := by
  unfold ChainGraph.deg
  rw [outdeg_eq, indeg_eq]
  have h6 : v % 6 = 1 ∨ v % 6 = 2 ∨ v % 6 = 3 ∨ v % 6 = 4 ∨ v % 6 = 5 := by omega
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  unfold top
  rcases h6 with h | h | h | h | h <;> rw [h] <;> simp only [Nat.reduceAdd, Nat.reduceMod]
  · have h1 := out1 (k := k) (v / 6)
    have h2 := in1 (k := k) (v / 6)
    omega
  · have h1 := out2 (k := k) (v / 6)
    have h2 := in2 (k := k) (v / 6)
    omega
  · have h1 := out3 (k := k) (v / 6)
    have h2 := in3 (k := k) (v / 6)
    omega
  · have h1 := out4 (k := k) (v / 6)
    have h2 := in4 (k := k) (v / 6)
    omega
  · have h1 := out5 (k := k) (v / 6)
    have h2 := in5 (k := k) (v / 6)
    omega

/-- A holder's padding alone lifts its degree past `top`. -/
lemma deg_holder {m : ℕ} (hm : m < H k) : top k < (graph k).deg (6 * (m * (2 * k + 1))) := by
  have hsub : (range (pad k)).image (fun p => (m * (2 * k + 1), P0 k + m * pad k + p)) ⊆
      (rel k 0).filter (fun t => t.1 = m * (2 * k + 1)) := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_filter.mpr
      ⟨mem_rel0.mpr (Or.inr ⟨m, p, ⟨hm, Finset.mem_range.mp hp⟩, rfl⟩), rfl⟩
  have hinj : Function.Injective (fun p => (m * (2 * k + 1), P0 k + m * pad k + p)) := by
    intro p p' h
    simp only [Prod.mk.injEq] at h
    omega
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at h1
  unfold ChainGraph.deg
  rw [outdeg_eq]
  have h6 : 6 * (m * (2 * k + 1)) % 6 = 0 := by omega
  have h7 : 6 * (m * (2 * k + 1)) / 6 = m * (2 * k + 1) := by omega
  rw [h6, h7]
  unfold pad at h1
  omega

end Degrees

/-- Every segment `s` meets holder `m`'s band. -/
lemma exists_band (hk : 0 < k) {s : ℕ} (hs : s < 2 * k) (m : ℕ) :
    ∃ c < 2 * k, (m + c) % (2 * k) = s := by
  have hm := Nat.div_add_mod' m (2 * k)
  have hr := Nat.mod_lt m (by omega : 0 < 2 * k)
  by_cases hsr : m % (2 * k) ≤ s
  · refine ⟨s - m % (2 * k), by omega, ?_⟩
    have : m + (s - m % (2 * k)) = m / (2 * k) * (2 * k) + s := by omega
    rw [this, radix_mod hs]
  · refine ⟨s + 2 * k - m % (2 * k), by omega, ?_⟩
    have e : (m / (2 * k) + 1) * (2 * k) = m / (2 * k) * (2 * k) + 2 * k := by ring
    have : m + (s + 2 * k - m % (2 * k)) = (m / (2 * k) + 1) * (2 * k) + s := by omega
    rw [this, radix_mod hs]

section Holder

variable {pos : ℕ → ℕ}
  (hpos : ∀ u v, pos u < pos v → (graph k).deg v ≤ (graph k).deg u)

include hpos in
/-- In an order non-increasing in degree, at holder `m`'s turn every tuple with no other value of
the holders' domain is live. -/
lemma mem_live_holder {m : ℕ} (hm : m < H k) {e : ℕ × ℕ} (he : e ∈ (graph k).E)
    (h1 : e.1 = 6 * (m * (2 * k + 1)) ∨ e.1 % 6 ≠ 0)
    (h2 : e.2 = 6 * (m * (2 * k + 1)) ∨ e.2 % 6 ≠ 0) :
    e ∈ (graph k).liveAt pos (pos (6 * (m * (2 * k + 1)))) := by
  rw [ChainGraph.mem_liveAt]
  have hdom : ∀ u, pos u < pos (6 * (m * (2 * k + 1))) → u % 6 = 0 := by
    intro u hu
    by_contra hne
    have h3 := hpos u _ hu
    have h4 := deg_le (k := k) hne
    have h5 := deg_holder (k := k) hm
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

include hpos in
/-- Holder `m`'s private rest start `i` is a rest start at its turn. -/
lemma mem_restStarts_holder (hk : 0 < k) {m i : ℕ} (hm : m < H k) (hi : i < 2 * k) :
    6 * (m * (2 * k) + i) + 5 ∈
      (graph k).restStarts ((graph k).liveAt pos (pos (6 * (m * (2 * k + 1)))))
        (6 * (m * (2 * k + 1))) := by
  rw [(graph k).mem_restStarts]
  refine ⟨mem_live_holder hpos hm (t5 hm hi) (Or.inr (by omega)) (Or.inl rfl), ?_, ?_⟩
  · rintro ⟨e', he', h2, h1, hch⟩
    have hd := decode (R := rel k) (a := e'.1) (b := e'.2) he'
    rw [h2] at hd
    have h5 : e'.1 % 6 = 5 := by omega
    have h6 : 6 * (m * (2 * k + 1)) / 6 = m * (2 * k + 1) := by omega
    rw [h5, h6] at hd
    rcases mem_rel5.mp hd.1 with ⟨m', i', ⟨-, hi'⟩, h⟩ | ⟨m', i', ⟨-, hi'⟩, h⟩
    · have hmm : m' * (2 * k + 1) = m * (2 * k + 1) := congrArg Prod.snd h
      have hm' : m' = m := Nat.eq_of_mul_eq_mul_right (by omega) hmm
      have hx : m' * (2 * k) + i' = e'.1 / 6 := congrArg Prod.fst h
      subst hm'
      have he1 : e' = (6 * (m' * (2 * k) + i') + 5, 6 * (m' * (2 * k + 1))) :=
        Prod.ext (by omega) h2
      rw [he1, k5 hi', k5 hi] at hch
      have hii := ClosedWalker.fin_inj (by omega) (by omega) hch
      apply h1
      rw [he1, hii]
    · have hmm : m' * (2 * k + 1) + 1 + i' = m * (2 * k + 1) := congrArg Prod.snd h
      rcases lt_or_ge m' m with h3 | h3
      · have := Nat.mul_le_mul_right (2 * k + 1) (show m' + 1 ≤ m from h3)
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      · have := Nat.mul_le_mul_right (2 * k + 1) h3
        omega
  · refine ⟨(6 * (m * (2 * k) + i) + 5, 6 * (m * (2 * k + 1) + 1 + i)), t5d hm hi, rfl, ?_, ?_⟩
    · dsimp only
      omega
    · rw [k5d hi, k5 hi]

include hpos in
/-- Holder `m`'s band reaches every two-step value, through a tuple fat at the holder. -/
lemma mem_fwdTwo_holder (hk : 0 < k) {m s p : ℕ} (hm : m < H k) (hs : s < 2 * k)
    (hp : p < 2 ^ k) :
    6 * (s * 2 ^ k + p) + 2 ∈
      (graph k).fwdTwo ((graph k).liveAt pos (pos (6 * (m * (2 * k + 1)))))
        (6 * (m * (2 * k + 1))) := by
  obtain ⟨c, hc, hcs⟩ := exists_band hk hs m
  have hy : m + c < P0 k := by unfold P0; omega
  have e1 := t1 (k := k) hy hp
  rw [hcs] at e1
  have hc' : (if c = 0 then 1 else 0) < 2 * k := by split_ifs <;> omega
  refine (graph k).mem_fwdTwo (mem_live_holder hpos hm (t0 hm hc) (Or.inl rfl) (Or.inr (by omega)))
    ⟨(6 * (m * (2 * k + 1)), 6 * (m + (if c = 0 then 1 else 0)) + 1), t0 hm hc', rfl,
      by dsimp only; split_ifs <;> omega, by rw [k0 hm hc', k0 hm hc]⟩
    (mem_live_holder hpos hm e1 (Or.inr (by omega)) (Or.inr (by omega)))

include hpos in
/-- At holder `m`'s turn, every meeting value reaches each of its rest starts through the one
value of the fourth domain between them, joined thin there. -/
lemma mem_rIn_holder {m i b s : ℕ} (hm : m < H k) (hi : i < 2 * k) (hb : b < 2 * k)
    (hs : s < 2 * k) :
    6 * (b * X5 k + (m * (2 * k) + i)) + 4 ∈
      (graph k).rIn ((graph k).liveAt pos (pos (6 * (m * (2 * k + 1)))))
        (6 * (b * (2 * k) + s) + 3) (6 * (m * (2 * k) + i) + 5) := by
  have hx : m * (2 * k) + i < X5 k := by
    unfold X5
    have := Nat.mul_le_mul_right (2 * k) (show m + 1 ≤ H k from hm)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  refine (graph k).mem_rIn.mpr ⟨mem_live_holder hpos hm (t3 hb hs hx) (Or.inr (by omega))
    (Or.inr (by omega)), mem_live_holder hpos hm (t4 hb hx) (Or.inr (by omega))
    (Or.inr (by omega)), ?_⟩
  rintro ⟨e', he', h1, h2, -⟩
  have hd := decode (R := rel k) (a := e'.1) (b := e'.2) he'
  rw [h1] at hd
  have h4 : (6 * (b * X5 k + (m * (2 * k) + i)) + 4) % 6 = 4 := by omega
  have h5 : (6 * (b * X5 k + (m * (2 * k) + i)) + 4) / 6 = b * X5 k + (m * (2 * k) + i) := by
    omega
  rw [h4, h5] at hd
  obtain ⟨b', x', ⟨-, hx'⟩, h⟩ := mem_rel4.mp hd.1
  have h6 : b' * X5 k + x' = b * X5 k + (m * (2 * k) + i) := congrArg Prod.fst h
  have h7 : x' = e'.2 / 6 := congrArg Prod.snd h
  obtain ⟨-, h8⟩ := radix_inj hx' hx h6
  apply h2
  have h9 := hd.2
  omega

/-- The B content of holder `m`'s rest start `i` at the two-step value `(s, p)`. -/
noncomputable def Bc (pos : ℕ → ℕ) (k m i s p : ℕ) : Finset (ℕ × Finset ℕ) :=
  (graph k).bnode ((graph k).liveAt pos (pos (6 * (m * (2 * k + 1)))))
    (6 * (s * 2 ^ k + p) + 2) (6 * (m * (2 * k) + i) + 5)

include hpos in
/-- That B content holds one pair for each of the set's `k` chains. -/
lemma card_Bc {m i s p : ℕ} (hm : m < H k) (hi : i < 2 * k) (hs : s < 2 * k)
    (hp : p < 2 ^ k) : k ≤ (Bc pos k m i s p).card := by
  have hsub : (range k).image (fun j => (6 * (closer p j * (2 * k) + s) + 3,
      (graph k).rIn ((graph k).liveAt pos (pos (6 * (m * (2 * k + 1)))))
        (6 * (closer p j * (2 * k) + s) + 3) (6 * (m * (2 * k) + i) + 5))) ⊆ Bc pos k m i s p := by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
    have hj' := Finset.mem_range.mp hj
    exact (graph k).mem_bnode (mem_live_holder hpos hm (t2 hs hp hj') (Or.inr (by omega))
      (Or.inr (by omega))) ⟨_, mem_rIn_holder hpos hm hi (closer_lt hj') hs⟩
  have hinj : Function.Injective (fun j => (6 * (closer p j * (2 * k) + s) + 3,
      (graph k).rIn ((graph k).liveAt pos (pos (6 * (m * (2 * k + 1)))))
        (6 * (closer p j * (2 * k) + s) + 3) (6 * (m * (2 * k) + i) + 5))) := by
    intro j j' h
    simp only [Prod.mk.injEq] at h
    have h1 : closer p j * (2 * k) + s = closer p j' * (2 * k) + s := by omega
    obtain ⟨h2, -⟩ := radix_inj hs hs h1
    exact closer_inj h2
  have := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injective _ hinj, Finset.card_range] at this

end Holder

/-- Distinct holders, rest starts, segments and sets give distinct B contents. -/
lemma Bc_inj {pos : ℕ → ℕ} (hpos : ∀ u v, pos u < pos v → (graph k).deg v ≤ (graph k).deg u)
    (hk : 0 < k) {m i s p m' i' s' p' : ℕ} (hm : m < H k) (hi : i < 2 * k) (hs : s < 2 * k)
    (hp : p < 2 ^ k) (hi' : i' < 2 * k) (hs' : s' < 2 * k) (hp' : p' < 2 ^ k)
    (h : Bc pos k m i s p = Bc pos k m' i' s' p') : m = m' ∧ i = i' ∧ s = s' ∧ p = p' := by
  have hx : ∀ {m i : ℕ}, m < H k → i < 2 * k → m * (2 * k) + i < X5 k := by
    intro m i hm hi
    unfold X5
    have := Nat.mul_le_mul_right (2 * k) (show m + 1 ≤ H k from hm)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have key : ∀ j < k, s = s' ∧ m * (2 * k) + i = m' * (2 * k) + i' ∧
      p.testBit j = p'.testBit j := by
    intro j hj
    have hq : (6 * (closer p j * (2 * k) + s) + 3,
        (graph k).rIn ((graph k).liveAt pos (pos (6 * (m * (2 * k + 1)))))
          (6 * (closer p j * (2 * k) + s) + 3) (6 * (m * (2 * k) + i) + 5)) ∈
        Bc pos k m' i' s' p' := by
      rw [← h]
      exact (graph k).mem_bnode (mem_live_holder hpos hm (t2 hs hp hj) (Or.inr (by omega))
        (Or.inr (by omega))) ⟨_, mem_rIn_holder hpos hm hi (closer_lt hj) hs⟩
    obtain ⟨hq1, hq2⟩ := (graph k).of_mem_bnode hq
    dsimp only at hq1 hq2
    have hE1 : (6 * (s' * 2 ^ k + p') + 2, 6 * (closer p j * (2 * k) + s) + 3) ∈ (graph k).E :=
      ((graph k).mem_liveAt.mp hq1).1
    have hd := decode (R := rel k) hE1
    have h2 : (6 * (s' * 2 ^ k + p') + 2) % 6 = 2 := by omega
    have h3 : (6 * (s' * 2 ^ k + p') + 2) / 6 = s' * 2 ^ k + p' := by omega
    have h4 : (6 * (closer p j * (2 * k) + s) + 3) / 6 = closer p j * (2 * k) + s := by omega
    rw [h2, h3, h4] at hd
    obtain ⟨s'', p'', j'', ⟨⟨hs'', hp''⟩, hj''⟩, hh⟩ := mem_rel2.mp hd.1
    have hh1 : s'' * 2 ^ k + p'' = s' * 2 ^ k + p' := congrArg Prod.fst hh
    have hh2 : closer p'' j'' * (2 * k) + s'' = closer p j * (2 * k) + s := congrArg Prod.snd hh
    obtain ⟨rfl, rfl⟩ := radix_inj hp'' hp' hh1
    obtain ⟨hc, rfl⟩ := radix_inj hs'' hs hh2
    have hmem := mem_rIn_holder hpos hm hi (closer_lt (a := p) hj) hs
    rw [hq2] at hmem
    obtain ⟨-, hl, -⟩ := (graph k).mem_rIn.mp hmem
    have hE2 := ((graph k).mem_liveAt.mp hl).1
    have hd2 := decode (R := rel k) hE2
    have h5 : (6 * (closer p j * X5 k + (m * (2 * k) + i)) + 4) % 6 = 4 := by omega
    have h6 : (6 * (closer p j * X5 k + (m * (2 * k) + i)) + 4) / 6 =
        closer p j * X5 k + (m * (2 * k) + i) := by omega
    have h7 : (6 * (m' * (2 * k) + i') + 5) / 6 = m' * (2 * k) + i' := by omega
    rw [h5, h6, h7] at hd2
    obtain ⟨b, x, ⟨-, hxx⟩, hb⟩ := mem_rel4.mp hd2.1
    have hb1 : b * X5 k + x = closer p j * X5 k + (m * (2 * k) + i) := congrArg Prod.fst hb
    have hb2 : x = m' * (2 * k) + i' := congrArg Prod.snd hb
    obtain ⟨-, hx2⟩ := radix_inj hxx (hx hm hi) hb1
    refine ⟨rfl, by omega, ?_⟩
    have g1 := Bool.toNat_le (p.testBit j)
    have g2 := Bool.toNat_le (p''.testBit j'')
    unfold closer at hc
    have hjj : j'' = j := by omega
    subst hjj
    have g3 : (p''.testBit j'').toNat = (p.testBit j'').toNat := by omega
    cases ha1 : p.testBit j'' <;> cases ha2 : p''.testBit j'' <;> simp_all
  obtain ⟨hss, hxx, -⟩ := key 0 hk
  obtain ⟨hmm, hii⟩ := radix_inj hi hi' hxx
  refine ⟨hmm, hii, hss, ?_⟩
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < k
  · exact (key j hj).2.2
  · have hkj : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)]

/-- R9: in any order non-increasing in degree, every holder holds, at each of its `2 k` rest
starts and for each of the `2 k` segments and `2^k` sets, a B content of its own with `k`
entries: at least `(2 k)^2 (2 k) (2 k) 2^k k` entries in distinct B contents. -/
theorem bEntries_ge (hk : 0 < k) {pos : ℕ → ℕ}
    (hpos : ∀ u v, pos u < pos v → (graph k).deg v ≤ (graph k).deg u) :
    H k * (2 * k) * (2 * k) * 2 ^ k * k ≤ (graph k).bEntries pos := by
  classical
  set K := (((range (H k) ×ˢ range (2 * k)) ×ˢ range (2 * k)) ×ˢ range (2 ^ k)).image
    (fun x => Bc pos k x.1.1.1 x.1.1.2 x.1.2 x.2) with hKdef
  have hK : K ⊆ (graph k).support.biUnion ((graph k).bkeys pos) := by
    intro B hB
    obtain ⟨⟨⟨⟨m, i⟩, s⟩, p⟩, hx, rfl⟩ := Finset.mem_image.mp hB
    simp only [Finset.mem_product, Finset.mem_range] at hx
    obtain ⟨⟨⟨hm, hi⟩, hs⟩, hp⟩ := hx
    refine Finset.mem_biUnion.mpr ⟨6 * (m * (2 * k + 1)), ?_, ?_⟩
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨_, t0 (k := k) (c := 0) hm (by omega), rfl⟩)
    · refine (graph k).mem_bkeys (mem_fwdTwo_holder hpos hk hm hs hp)
        (mem_restStarts_holder hpos hk hm hi) ?_
      exact Finset.card_pos.mp (lt_of_lt_of_le hk (card_Bc hpos hm hi hs hp))
  have hinj : Set.InjOn (fun x : ((ℕ × ℕ) × ℕ) × ℕ => Bc pos k x.1.1.1 x.1.1.2 x.1.2 x.2)
      ↑(((range (H k) ×ˢ range (2 * k)) ×ˢ range (2 * k)) ×ˢ range (2 ^ k)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    obtain ⟨h1, h2, h3, h4⟩ := Bc_inj hpos hk hx.1.1.1 hx.1.1.2 hx.1.2 hx.2 hy.1.1.2
      hy.1.2 hy.2 hxy
    exact Prod.ext (Prod.ext (Prod.ext h1 h2) h3) h4
  have hsum := (graph k).sum_le_bEntries pos K hK
  rw [hKdef, Finset.sum_image hinj] at hsum
  have hlow : ∑ x ∈ ((range (H k) ×ˢ range (2 * k)) ×ˢ range (2 * k)) ×ˢ range (2 ^ k), k ≤
      ∑ x ∈ ((range (H k) ×ˢ range (2 * k)) ×ˢ range (2 * k)) ×ˢ range (2 ^ k),
        (Bc pos k x.1.1.1 x.1.1.2 x.1.2 x.2).card := by
    apply Finset.sum_le_sum
    intro x hx
    simp only [Finset.mem_product, Finset.mem_range] at hx
    exact card_Bc hpos hx.1.1.1 hx.1.1.2 hx.1.2 hx.2
  rw [Finset.sum_const, Finset.card_product, Finset.card_product, Finset.card_product,
    Finset.card_range, Finset.card_range, Finset.card_range, smul_eq_mul] at hlow
  exact le_trans hlow hsum

/-- `N`: the six relations' sizes summed, at most. -/
theorem card_N_le : (graph k).E.card ≤ H k * (2 * k) + H k * pad k + P0 k * 2 ^ k +
    2 * k * 2 ^ k * k + 2 * k * (2 * k) * X5 k + 2 * k * X5 k +
    (H k * (2 * k) + H k * (2 * k)) := by
  change (E (rel k)).card ≤ _
  rw [card_E]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  have c0 : (rel k 0).card ≤ H k * (2 * k) + H k * pad k := by
    simp only [rel]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · exact Finset.card_image_le.trans (by rw [Finset.card_product, Finset.card_range,
        Finset.card_range])
    · exact Finset.card_image_le.trans (by rw [Finset.card_product, Finset.card_range,
        Finset.card_range])
  have c1 : (rel k 1).card ≤ P0 k * 2 ^ k := by
    simp only [rel]
    exact Finset.card_image_le.trans (by rw [Finset.card_product, Finset.card_range,
      Finset.card_range])
  have c2 : (rel k 2).card ≤ 2 * k * 2 ^ k * k := by
    simp only [rel]
    exact Finset.card_image_le.trans (by rw [Finset.card_product, Finset.card_product,
      Finset.card_range, Finset.card_range, Finset.card_range])
  have c3 : (rel k 3).card ≤ 2 * k * (2 * k) * X5 k := by
    simp only [rel]
    exact Finset.card_image_le.trans (by rw [Finset.card_product, Finset.card_product,
      Finset.card_range, Finset.card_range])
  have c4 : (rel k 4).card ≤ 2 * k * X5 k := by
    simp only [rel]
    exact Finset.card_image_le.trans (by rw [Finset.card_product, Finset.card_range,
      Finset.card_range])
  have c5 : (rel k 5).card ≤ H k * (2 * k) + H k * (2 * k) := by
    simp only [rel]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · exact Finset.card_image_le.trans (by rw [Finset.card_product, Finset.card_range,
        Finset.card_range])
    · exact Finset.card_image_le.trans (by rw [Finset.card_product, Finset.card_range,
        Finset.card_range])
  omega

/-- `2^k` outgrows `256 k^3` from `k = 22`. -/
lemma pow_ge (hk : 22 ≤ k) : 256 * k ^ 3 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : (n + 1) ^ 3 ≤ 2 * n ^ 3 := by nlinarith [sq_nonneg n]
    calc 256 * (n + 1) ^ 3 ≤ 2 * (256 * n ^ 3) := by nlinarith
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (n + 1) := by ring

/-- R9 refuted: the opposite-rest value's entries in distinct B contents exceed
`C (2 k + 1)^2 N` for the cover's `2 k + 1` chains once `k ≥ 8 C + 22`, in any order
non-increasing in degree. -/
theorem bEntries_not_quadratic (C : ℕ) (hk : 8 * C + 22 ≤ k) {pos : ℕ → ℕ}
    (hpos : ∀ u v, pos u < pos v → (graph k).deg v ≤ (graph k).deg u) :
    C * (2 * k + 1) ^ 2 * (graph k).E.card < (graph k).bEntries pos := by
  have h1 := bEntries_ge (by omega) hpos
  have hN := card_N_le (k := k)
  have hX := pow_ge (k := k) (by omega)
  simp only [H] at h1
  simp only [pad, top, X5, P0, H] at hN
  generalize hXdef : 2 ^ k = X at h1 hN hX
  have hk1 : 1 ≤ k := by omega
  have h6 : 256 * (k * k * k) ≤ X := by
    have : k ^ 3 = k * k * k := by ring
    omega
  have h4 : k * k * (256 * (k * k * k)) ≤ k * k * X := Nat.mul_le_mul_left _ h6
  have h5 : k * (256 * (k * k * k)) ≤ k * X := Nat.mul_le_mul_left _ h6
  have h7 : k * X ≤ k * k * X := Nat.mul_le_mul_right X (Nat.le_mul_of_pos_left k (by omega))
  have h8 : X ≤ k * X := Nat.le_mul_of_pos_left X (by omega)
  have h9 : k * k ≤ k * k * k := Nat.le_mul_of_pos_right (k * k) (by omega)
  have hN13 : (graph k).E.card ≤ 13 * (k * k) * X := by
    calc (graph k).E.card ≤ _ := hN
      _ ≤ 13 * (k * k) * X := by nlinarith
  have hsq : (2 * k + 1) ^ 2 ≤ 9 * (k * k) := by nlinarith
  have hpos' : 0 < k * k * k * k * X := by
    have : 0 < X := hXdef ▸ Nat.two_pow_pos k
    positivity
  have hC : 117 * C < 16 * k := by omega
  calc C * (2 * k + 1) ^ 2 * (graph k).E.card ≤ C * (9 * (k * k)) * (13 * (k * k) * X) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left C hsq) hN13
    _ = 117 * C * (k * k * k * k * X) := by ring
    _ < 16 * k * (k * k * k * k * X) := (Nat.mul_lt_mul_right hpos').mpr hC
    _ = 2 * k * (2 * k) * (2 * k) * (2 * k) * X * k := by ring
    _ ≤ _ := h1

end ClusterRows

end BaseMonoidLattice
