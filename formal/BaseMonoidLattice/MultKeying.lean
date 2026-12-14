/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.ClusterRows

/-!
# The value keyed by multiplicity is not `O(w^2 N)`

`docs/MULTI_BASE_LATTICE.md`, the value keyed by multiplicity (mode 'mult' of `startkey_value` in
`tools/multi_base/multi_base_hexagon_startkey.py`). An opposite-rest pass first records, for each
rest start, the values holding it on a backward side that runs at their turn; the value then keys
a rest start start-wise when at most `L` values hold it, `L` the largest antichain of the six
relations (`dilworth_width`), and opposite-wise otherwise. `holders`, `multB` and `multEntries`
transcribe that pass and the B contents the value adds.

The family is R9's cluster family (`ClusterRows`) with `2 k + 1` idle values after each holder,
as `multi_base_hexagon_probe.py`'s `idle_holders_instance` adds them: each is joined to its
holder's `2 k` rest starts and runs fat into dead ends of its own, padded above the rest starts in
degree. Every rest start is then held by `2 k + 2` values, more than any antichain of the
`2 k + 1`-chain cover has (`antichain_card_le`), so the value keys every rest start opposite-wise,
and its B contents at the holders are R9's: more than `C (2 k + 1)^2 N` once `k ≥ 8 C + 22`
(`mult_not_quadratic`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

variable {V : Type*} [LinearOrder V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

/-- The values holding `x5` as a rest start at their turn on a backward side that runs, through an
out-tuple fat at the value: the holders the opposite-rest pass records. -/
noncomputable def holders (pos : V → ℕ) (x5 : V) : Finset V := by
  classical
  exact G.support.filter (fun v => x5 ∈ G.restStarts (G.liveAt pos (pos v)) v ∧
    ∃ y, (v, y) ∈ G.liveAt pos (pos v) ∧ G.FatOut (v, y))

lemma mem_holders {pos : V → ℕ} {x5 v : V} (hv : v ∈ G.support)
    (hx : x5 ∈ G.restStarts (G.liveAt pos (pos v)) v) {y : V}
    (hy : (v, y) ∈ G.liveAt pos (pos v)) (hf : G.FatOut (v, y)) : v ∈ G.holders pos x5 := by
  classical
  unfold holders
  exact Finset.mem_filter.mpr ⟨hv, hx, y, hy, hf⟩

/-- The B contents the value keyed by multiplicity adds at `v`'s turn: one per forward two-step
value and rest start held by more than `L` values, which it keys opposite-wise. -/
noncomputable def multB (pos : V → ℕ) (L : ℕ) (v : V) : Finset (Finset (V × Finset V)) := by
  classical
  exact ((G.fwdTwo (G.liveAt pos (pos v)) v ×ˢ
    (G.restStarts (G.liveAt pos (pos v)) v).filter (fun x5 => L < (G.holders pos x5).card)).image
      (fun p => G.bnode (G.liveAt pos (pos v)) p.1 p.2)).filter (fun B => B.Nonempty)

lemma mem_multB {pos : V → ℕ} {L : ℕ} {v y2 x5 : V} (hy : y2 ∈ G.fwdTwo (G.liveAt pos (pos v)) v)
    (hx : x5 ∈ G.restStarts (G.liveAt pos (pos v)) v) (hL : L < (G.holders pos x5).card)
    (hne : (G.bnode (G.liveAt pos (pos v)) y2 x5).Nonempty) :
    G.bnode (G.liveAt pos (pos v)) y2 x5 ∈ G.multB pos L v := by
  classical
  unfold multB
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(y2, x5), Finset.mem_product.mpr
    ⟨hy, Finset.mem_filter.mpr ⟨hx, hL⟩⟩, rfl⟩, hne⟩

/-- The entries of the distinct B contents the value keyed by multiplicity adds, over the values
processed in the order `pos`. -/
noncomputable def multEntries (pos : V → ℕ) (L : ℕ) : ℕ := by
  classical
  exact ∑ B ∈ G.support.biUnion (G.multB pos L), B.card

/-- Any set of B contents that values of the support add is counted. -/
lemma sum_le_multEntries (pos : V → ℕ) (L : ℕ) (K : Finset (Finset (V × Finset V)))
    (hK : K ⊆ G.support.biUnion (G.multB pos L)) : ∑ B ∈ K, B.card ≤ G.multEntries pos L := by
  classical
  unfold multEntries
  exact Finset.sum_le_sum_of_subset_of_nonneg hK (fun _ _ _ => Nat.zero_le _)

end ChainGraph

namespace IdleHolders

open SixDomains SubsetClosers ClusterRows

/-- The idle values after each holder. -/
def Ei (k : ℕ) : ℕ := 2 * k + 1

/-- An idle value's run of dead ends. -/
def Q (k : ℕ) : ℕ := Ei k + 3

/-- A holder's place with its dummies and idle values. -/
def stride (k : ℕ) : ℕ := 2 * k + 1 + Ei k

/-- A degree no value other than a holder exceeds. -/
def top (k : ℕ) : ℕ := 2 ^ k + X5 k + 6 * k + 6

/-- A holder's padding run. -/
def pad (k : ℕ) : ℕ := top k + 1

/-- A holder's padding followed by its idle values' dead ends. -/
def blk (k : ℕ) : ℕ := pad k + Ei k * Q k

/-- Relation `i` of the idle-holder family: R9's, with holder `m` at `m · stride`, its dummies
after it and then its idle values, each idle value joined to the holder's rest starts and running
into dead ends placed after the holder's padding. -/
def rel (k : ℕ) : ℕ → Finset (ℕ × ℕ)
  | 0 => ((range (H k) ×ˢ range (2 * k)).image (fun x => (x.1 * stride k, x.1 + x.2)) ∪
      (range (H k) ×ˢ range (pad k)).image
        (fun x => (x.1 * stride k, P0 k + x.1 * blk k + x.2))) ∪
      ((range (H k) ×ˢ range (Ei k)) ×ˢ range (Q k)).image
        (fun x => (x.1.1 * stride k + 2 * k + 1 + x.1.2,
          P0 k + x.1.1 * blk k + pad k + x.1.2 * Q k + x.2))
  | 5 => ((range (H k) ×ˢ range (2 * k)).image (fun x => (x.1 * (2 * k) + x.2, x.1 * stride k)) ∪
      (range (H k) ×ˢ range (2 * k)).image
        (fun x => (x.1 * (2 * k) + x.2, x.1 * stride k + 1 + x.2))) ∪
      ((range (H k) ×ˢ range (2 * k)) ×ˢ range (Ei k)).image
        (fun x => (x.1.1 * (2 * k) + x.1.2, x.1.1 * stride k + 2 * k + 1 + x.2))
  | i => ClusterRows.rel k i

lemma mem_rel0 {k : ℕ} {t : ℕ × ℕ} : t ∈ rel k 0 ↔
    ((∃ m c, (m < H k ∧ c < 2 * k) ∧ (m * stride k, m + c) = t) ∨
      (∃ m p, (m < H k ∧ p < pad k) ∧ (m * stride k, P0 k + m * blk k + p) = t)) ∨
    (∃ m j q, ((m < H k ∧ j < Ei k) ∧ q < Q k) ∧
      (m * stride k + 2 * k + 1 + j, P0 k + m * blk k + pad k + j * Q k + q) = t) := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_rel5 {k : ℕ} {t : ℕ × ℕ} : t ∈ rel k 5 ↔
    ((∃ m i, (m < H k ∧ i < 2 * k) ∧ (m * (2 * k) + i, m * stride k) = t) ∨
      (∃ m i, (m < H k ∧ i < 2 * k) ∧ (m * (2 * k) + i, m * stride k + 1 + i) = t)) ∨
    (∃ m i j, ((m < H k ∧ i < 2 * k) ∧ j < Ei k) ∧
      (m * (2 * k) + i, m * stride k + 2 * k + 1 + j) = t) := by
  simp only [rel, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

/-- The chains: a band tuple by its holder's residue, the padding and the idle runs in chain
`2 k`, a rest-start tuple by `i`, and R9's chains elsewhere. -/
def ch (k : ℕ) : ℕ → ℕ × ℕ → Fin (2 * k + 1)
  | 0, t => if t.2 < P0 k then ClosedWalker.fin (2 * k + 1) (t.1 / stride k % (2 * k))
      else ClosedWalker.fin (2 * k + 1) (2 * k)
  | 5, t => ClosedWalker.fin (2 * k + 1) (t.1 % (2 * k))
  | i, t => ClusterRows.ch k i t

lemma ch0 {k m c : ℕ} (hm : m < H k) (hc : c < 2 * k) :
    ch k 0 (m * stride k, m + c) = ClosedWalker.fin (2 * k + 1) (m % (2 * k)) := by
  have h1 : m + c < P0 k := by unfold P0; omega
  simp only [ch, h1, ↓reduceIte]
  rw [Nat.mul_div_cancel _ (by unfold stride Ei; omega : 0 < stride k)]

lemma ch0_hi {k : ℕ} {t : ℕ × ℕ} (ht : P0 k ≤ t.2) :
    ch k 0 t = ClosedWalker.fin (2 * k + 1) (2 * k) := by
  have h1 : ¬ (t.2 < P0 k) := by omega
  simp only [ch, h1, ↓reduceIte]

lemma ch5 {k m i y : ℕ} (hi : i < 2 * k) :
    ch k 5 (m * (2 * k) + i, y) = ClosedWalker.fin (2 * k + 1) i := by
  simp only [ch]
  rw [radix_mod hi]

/-- `a < b` puts `b c` a whole `c` past `a c`. -/
lemma mul_add_le_of_lt {a b c : ℕ} (h : a < b) : a * c + c ≤ b * c := by
  have := Nat.mul_le_mul_right c (show a + 1 ≤ b from h)
  rwa [Nat.add_mul, Nat.one_mul] at this

lemma ch_chain (k : ℕ) :
    ∀ i < 6, ∀ t ∈ rel k i, ∀ t' ∈ rel k i, ch k i t = ch k i t' → Comparable t t' := by
  intro i hi t ht t' ht' h
  interval_cases i
  · unfold Comparable
    have hk' : ∀ {t : ℕ × ℕ}, t ∈ rel k 0 → t.2 < P0 k → ∃ m c, (m < H k ∧ c < 2 * k) ∧
        (m * stride k, m + c) = t := by
      intro t ht h2
      rcases mem_rel0.mp ht with (h | ⟨m, p, -, rfl⟩) | ⟨m, j, q, -, rfl⟩
      · exact h
      · dsimp only at h2
        omega
      · dsimp only at h2
        omega
    have hst : 0 < stride k := by unfold stride Ei; omega
    by_cases h1 : t.2 < P0 k <;> by_cases h2 : t'.2 < P0 k
    · obtain ⟨m, c, ⟨hm, hc⟩, rfl⟩ := hk' ht h1
      obtain ⟨m', c', ⟨hm', hc'⟩, rfl⟩ := hk' ht' h2
      rw [ch0 hm hc, ch0 hm' hc'] at h
      have hk : 0 < 2 * k := by omega
      have hmm := ClosedWalker.fin_inj (Nat.lt_succ_of_lt (Nat.mod_lt _ hk))
        (Nat.lt_succ_of_lt (Nat.mod_lt _ hk)) h
      dsimp only
      rcases lt_trichotomy m m' with h3 | rfl | h3
      · have h4 := add_le_of_mod_eq hmm h3
        have h5 : m * stride k < m' * stride k := Nat.mul_lt_mul_of_pos_right h3 hst
        exact Or.inl ⟨h5.le, by omega⟩
      · omega
      · have h4 := add_le_of_mod_eq hmm.symm h3
        have h5 : m' * stride k < m * stride k := Nat.mul_lt_mul_of_pos_right h3 hst
        exact Or.inr ⟨h5.le, by omega⟩
    · obtain ⟨m, c, ⟨hm, hc⟩, rfl⟩ := hk' ht h1
      rw [ch0 hm hc, ch0_hi (by omega)] at h
      have hk : 0 < 2 * k := by omega
      have := ClosedWalker.fin_inj (Nat.lt_succ_of_lt (Nat.mod_lt _ hk)) (by omega) h
      have := Nat.mod_lt m hk
      omega
    · obtain ⟨m', c', ⟨hm', hc'⟩, rfl⟩ := hk' ht' h2
      rw [ch0_hi (by omega), ch0 hm' hc'] at h
      have hk : 0 < 2 * k := by omega
      have := ClosedWalker.fin_inj (by omega) (Nat.lt_succ_of_lt (Nat.mod_lt _ hk)) h
      have := Nat.mod_lt m' hk
      omega
    · have hhi : ∀ {t : ℕ × ℕ}, t ∈ rel k 0 → P0 k ≤ t.2 →
          (∃ m p, (m < H k ∧ p < pad k) ∧ (m * stride k, P0 k + m * blk k + p) = t) ∨
          (∃ m j q, ((m < H k ∧ j < Ei k) ∧ q < Q k) ∧
            (m * stride k + 2 * k + 1 + j, P0 k + m * blk k + pad k + j * Q k + q) = t) := by
        intro t ht h2
        rcases mem_rel0.mp ht with (⟨m, c, ⟨hm, hc⟩, rfl⟩ | h) | h
        · dsimp only at h2
          unfold P0 at h2
          omega
        · exact Or.inl h
        · exact Or.inr h
      have hEQ : ∀ {j : ℕ}, j < Ei k → j * Q k + Q k ≤ Ei k * Q k := mul_add_le_of_lt
      have hblk : blk k = pad k + Ei k * Q k := rfl
      have hstr : stride k = 2 * k + 1 + Ei k := rfl
      rcases hhi ht (by omega) with ⟨m, p, ⟨hm, hp⟩, rfl⟩ | ⟨m, j, q, ⟨⟨hm, hj⟩, hq⟩, rfl⟩ <;>
        rcases hhi ht' (by omega) with ⟨m', p', ⟨hm', hp'⟩, rfl⟩ |
          ⟨m', j', q', ⟨⟨hm', hj'⟩, hq'⟩, rfl⟩
      · dsimp only
        rcases lt_trichotomy m m' with h3 | rfl | h3
        · have := mul_add_le_of_lt (c := stride k) h3
          have := mul_add_le_of_lt (c := blk k) h3
          exact Or.inl ⟨by omega, by omega⟩
        · rcases le_total p p' with h4 | h4
          · exact Or.inl ⟨le_refl _, by omega⟩
          · exact Or.inr ⟨le_refl _, by omega⟩
        · have := mul_add_le_of_lt (c := stride k) h3
          have := mul_add_le_of_lt (c := blk k) h3
          exact Or.inr ⟨by omega, by omega⟩
      · dsimp only
        have := hEQ hj'
        rcases le_or_gt m m' with h3 | h3
        · have := Nat.mul_le_mul_right (stride k) h3
          have := Nat.mul_le_mul_right (blk k) h3
          exact Or.inl ⟨by omega, by omega⟩
        · have := mul_add_le_of_lt (c := stride k) h3
          have := mul_add_le_of_lt (c := blk k) h3
          exact Or.inr ⟨by omega, by omega⟩
      · dsimp only
        have := hEQ hj
        rcases le_or_gt m' m with h3 | h3
        · have := Nat.mul_le_mul_right (stride k) h3
          have := Nat.mul_le_mul_right (blk k) h3
          exact Or.inr ⟨by omega, by omega⟩
        · have := mul_add_le_of_lt (c := stride k) h3
          have := mul_add_le_of_lt (c := blk k) h3
          exact Or.inl ⟨by omega, by omega⟩
      · dsimp only
        have := hEQ hj
        have := hEQ hj'
        rcases lt_trichotomy m m' with h3 | rfl | h3
        · have := mul_add_le_of_lt (c := stride k) h3
          have := mul_add_le_of_lt (c := blk k) h3
          exact Or.inl ⟨by omega, by omega⟩
        · rcases lt_trichotomy j j' with h4 | rfl | h4
          · have := mul_add_le_of_lt (c := Q k) h4
            exact Or.inl ⟨by omega, by omega⟩
          · rcases le_total q q' with h5 | h5
            · exact Or.inl ⟨le_refl _, by omega⟩
            · exact Or.inr ⟨le_refl _, by omega⟩
          · have := mul_add_le_of_lt (c := Q k) h4
            exact Or.inr ⟨by omega, by omega⟩
        · have := mul_add_le_of_lt (c := stride k) h3
          have := mul_add_le_of_lt (c := blk k) h3
          exact Or.inr ⟨by omega, by omega⟩
  · exact ClusterRows.ch_chain k 1 (by norm_num) t ht t' ht' h
  · exact ClusterRows.ch_chain k 2 (by norm_num) t ht t' ht' h
  · exact ClusterRows.ch_chain k 3 (by norm_num) t ht t' ht' h
  · exact ClusterRows.ch_chain k 4 (by norm_num) t ht t' ht' h
  · unfold Comparable
    have hform : ∀ s ∈ rel k 5, ∃ m i, (m < H k ∧ i < 2 * k) ∧ s.1 = m * (2 * k) + i ∧
        m * stride k ≤ s.2 ∧ s.2 < m * stride k + stride k := by
      intro s hs
      have hstr : stride k = 2 * k + 1 + Ei k := rfl
      rcases mem_rel5.mp hs with (⟨m, i, ⟨hm, hi⟩, rfl⟩ | ⟨m, i, ⟨hm, hi⟩, rfl⟩) |
          ⟨m, i, j, ⟨⟨hm, hi⟩, hj⟩, rfl⟩
      · exact ⟨m, i, ⟨hm, hi⟩, rfl, le_refl _, by omega⟩
      · exact ⟨m, i, ⟨hm, hi⟩, rfl, by omega, by omega⟩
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
      have h6 : (m + 1) * stride k ≤ m' * stride k := Nat.mul_le_mul_right _ h4
      rw [Nat.add_mul, Nat.one_mul] at h6
      exact Or.inl ⟨by omega, by omega⟩
    · rcases le_total t.2 t'.2 with h5 | h5
      · exact Or.inl ⟨by omega, h5⟩
      · exact Or.inr ⟨by omega, h5⟩
    · have h5 : m' * (2 * k) < m * (2 * k) := Nat.mul_lt_mul_of_pos_right h4 (by omega)
      have h6 : (m' + 1) * stride k ≤ m * stride k := Nat.mul_le_mul_right _ h4
      rw [Nat.add_mul, Nat.one_mul] at h6
      exact Or.inr ⟨by omega, by omega⟩

/-- The idle-holder family as a chain graph with `2 k + 1` chains. -/
abbrev graph (k : ℕ) : ChainGraph ℕ ℕ (2 * k + 1) := SixDomains.graph (ch k) (ch_chain k)

variable {k : ℕ}

lemma stride_eq : stride k = 2 * k + 1 + Ei k := rfl

lemma blk_eq : blk k = pad k + Ei k * Q k := rfl

lemma t0 {m c : ℕ} (hm : m < H k) (hc : c < 2 * k) :
    (6 * (m * stride k), 6 * (m + c) + 1) ∈ (graph k).E := by
  change _ ∈ E (rel k)
  simpa using mem_E_of (R := rel k) (i := 0) (a := m * stride k) (b := m + c) (by norm_num)
    (mem_rel0.mpr (Or.inl (Or.inl ⟨m, c, ⟨hm, hc⟩, rfl⟩)))

lemma t0i {m j q : ℕ} (hm : m < H k) (hj : j < Ei k) (hq : q < Q k) :
    (6 * (m * stride k + 2 * k + 1 + j), 6 * (P0 k + m * blk k + pad k + j * Q k + q) + 1) ∈
      (graph k).E := by
  change _ ∈ E (rel k)
  simpa using mem_E_of (R := rel k) (i := 0) (a := m * stride k + 2 * k + 1 + j)
    (b := P0 k + m * blk k + pad k + j * Q k + q) (by norm_num)
    (mem_rel0.mpr (Or.inr ⟨m, j, q, ⟨⟨hm, hj⟩, hq⟩, rfl⟩))

lemma t1 {y p : ℕ} (hy : y < P0 k) (hp : p < 2 ^ k) :
    (6 * y + 1, 6 * (y % (2 * k) * 2 ^ k + p) + 2) ∈ (graph k).E := by
  change _ ∈ E (rel k)
  simpa using mem_E_of (R := rel k) (i := 1) (a := y) (b := y % (2 * k) * 2 ^ k + p)
    (by norm_num) (ClusterRows.mem_rel1.mpr ⟨y, p, ⟨hy, hp⟩, rfl⟩)

lemma t2 {s p i : ℕ} (hs : s < 2 * k) (hp : p < 2 ^ k) (hi : i < k) :
    (6 * (s * 2 ^ k + p) + 2, 6 * (closer p i * (2 * k) + s) + 3) ∈ (graph k).E := by
  change _ ∈ E (rel k)
  simpa using mem_E_of (R := rel k) (i := 2) (a := s * 2 ^ k + p)
    (b := closer p i * (2 * k) + s) (by norm_num)
    (ClusterRows.mem_rel2.mpr ⟨s, p, i, ⟨⟨hs, hp⟩, hi⟩, rfl⟩)

lemma t3 {b s x : ℕ} (hb : b < 2 * k) (hs : s < 2 * k) (hx : x < X5 k) :
    (6 * (b * (2 * k) + s) + 3, 6 * (b * X5 k + x) + 4) ∈ (graph k).E := by
  change _ ∈ E (rel k)
  simpa using mem_E_of (R := rel k) (i := 3) (a := b * (2 * k) + s) (b := b * X5 k + x)
    (by norm_num) (ClusterRows.mem_rel3.mpr ⟨b, s, x, ⟨⟨hb, hs⟩, hx⟩, rfl⟩)

lemma t4 {b x : ℕ} (hb : b < 2 * k) (hx : x < X5 k) :
    (6 * (b * X5 k + x) + 4, 6 * x + 5) ∈ (graph k).E := by
  change _ ∈ E (rel k)
  simpa using mem_E_of (R := rel k) (i := 4) (a := b * X5 k + x) (b := x) (by norm_num)
    (ClusterRows.mem_rel4.mpr ⟨b, x, ⟨hb, hx⟩, rfl⟩)

lemma t5 {m i : ℕ} (hm : m < H k) (hi : i < 2 * k) :
    (6 * (m * (2 * k) + i) + 5, 6 * (m * stride k)) ∈ (graph k).E := by
  change _ ∈ E (rel k)
  simpa using mem_E_of (R := rel k) (i := 5) (a := m * (2 * k) + i) (b := m * stride k)
    (by norm_num) (mem_rel5.mpr (Or.inl (Or.inl ⟨m, i, ⟨hm, hi⟩, rfl⟩)))

lemma t5d {m i : ℕ} (hm : m < H k) (hi : i < 2 * k) :
    (6 * (m * (2 * k) + i) + 5, 6 * (m * stride k + 1 + i)) ∈ (graph k).E := by
  change _ ∈ E (rel k)
  simpa using mem_E_of (R := rel k) (i := 5) (a := m * (2 * k) + i)
    (b := m * stride k + 1 + i) (by norm_num)
    (mem_rel5.mpr (Or.inl (Or.inr ⟨m, i, ⟨hm, hi⟩, rfl⟩)))

lemma t5i {m i j : ℕ} (hm : m < H k) (hi : i < 2 * k) (hj : j < Ei k) :
    (6 * (m * (2 * k) + i) + 5, 6 * (m * stride k + 2 * k + 1 + j)) ∈ (graph k).E := by
  change _ ∈ E (rel k)
  simpa using mem_E_of (R := rel k) (i := 5) (a := m * (2 * k) + i)
    (b := m * stride k + 2 * k + 1 + j) (by norm_num)
    (mem_rel5.mpr (Or.inr ⟨m, i, j, ⟨⟨hm, hi⟩, hj⟩, rfl⟩))

lemma k0 {m c : ℕ} (hm : m < H k) (hc : c < 2 * k) :
    (graph k).chainOf (6 * (m * stride k), 6 * (m + c) + 1) =
      ClosedWalker.fin (2 * k + 1) (m % (2 * k)) := by
  rw [chainOf_eq]
  have h1 : 6 * (m * stride k) % 6 = 0 := by omega
  have h2 : 6 * (m * stride k) / 6 = m * stride k := by omega
  have h3 : (6 * (m + c) + 1) / 6 = m + c := by omega
  simp only [h1, h2, h3]
  exact ch0 hm hc

lemma k0i {m j q : ℕ} :
    (graph k).chainOf (6 * (m * stride k + 2 * k + 1 + j),
      6 * (P0 k + m * blk k + pad k + j * Q k + q) + 1) = ClosedWalker.fin (2 * k + 1) (2 * k) := by
  rw [chainOf_eq]
  have h1 : 6 * (m * stride k + 2 * k + 1 + j) % 6 = 0 := by omega
  have h2 : 6 * (m * stride k + 2 * k + 1 + j) / 6 = m * stride k + 2 * k + 1 + j := by omega
  have h3 : (6 * (P0 k + m * blk k + pad k + j * Q k + q) + 1) / 6 =
      P0 k + m * blk k + pad k + j * Q k + q := by omega
  simp only [h1, h2, h3]
  exact ch0_hi (by dsimp only; omega)

lemma k4 {b x : ℕ} (hx : x < X5 k) :
    (graph k).chainOf (6 * (b * X5 k + x) + 4, 6 * x + 5) = ClosedWalker.fin (2 * k + 1) b := by
  rw [chainOf_eq]
  have h1 : (6 * (b * X5 k + x) + 4) % 6 = 4 := by omega
  have h2 : (6 * (b * X5 k + x) + 4) / 6 = b * X5 k + x := by omega
  have h3 : (6 * x + 5) / 6 = x := by omega
  simp only [h1, h2, h3]
  exact ClusterRows.ch4 hx

lemma k5 {m i y : ℕ} (hi : i < 2 * k) :
    (graph k).chainOf (6 * (m * (2 * k) + i) + 5, 6 * y) = ClosedWalker.fin (2 * k + 1) i := by
  rw [chainOf_eq]
  have h1 : (6 * (m * (2 * k) + i) + 5) % 6 = 5 := by omega
  have h2 : (6 * (m * (2 * k) + i) + 5) / 6 = m * (2 * k) + i := by omega
  have h3 : 6 * y / 6 = y := by omega
  simp only [h1, h2, h3]
  exact ch5 hi

/-- Holder `m`'s place and its idle values' places, read back. -/
lemma place_div {m r : ℕ} (hr : r < stride k) : (m * stride k + r) / stride k = m :=
  radix_div hr

section Degrees

/-- In `R0`, a value of `X1` at or past `P0` has one tuple into it: the runs of chain `2 k` do
not overlap. -/
lemma hi_unique {x x' y : ℕ} (h : (x, y) ∈ rel k 0) (h' : (x', y) ∈ rel k 0) (hy : P0 k ≤ y) :
    x = x' := by
  have hEQ : ∀ {j : ℕ}, j < Ei k → j * Q k + Q k ≤ Ei k * Q k := mul_add_le_of_lt
  have hblk := blk_eq (k := k)
  have hP : P0 k = H k + 2 * k := rfl
  have key : ∀ {x : ℕ}, (x, y) ∈ rel k 0 →
      (∃ m p, m < H k ∧ p < pad k ∧ x = m * stride k ∧ y = P0 k + (m * blk k + p)) ∨
      (∃ m j q, m < H k ∧ j < Ei k ∧ q < Q k ∧ x = m * stride k + 2 * k + 1 + j ∧
        y = P0 k + (m * blk k + (pad k + j * Q k + q))) := by
    intro x hx
    rcases mem_rel0.mp hx with (⟨m, c, ⟨hm, hc⟩, he⟩ | ⟨m, p, ⟨hm, hp⟩, he⟩) |
        ⟨m, j, q, ⟨⟨hm, hj⟩, hq⟩, he⟩
    · simp only [Prod.mk.injEq] at he
      omega
    · simp only [Prod.mk.injEq] at he
      exact Or.inl ⟨m, p, hm, hp, he.1.symm, by omega⟩
    · simp only [Prod.mk.injEq] at he
      exact Or.inr ⟨m, j, q, hm, hj, hq, he.1.symm, by omega⟩
  rcases key h with ⟨m, p, hm, hp, rfl, hy1⟩ | ⟨m, j, q, hm, hj, hq, rfl, hy1⟩
  · rcases key h' with ⟨m', p', hm', hp', rfl, hy2⟩ | ⟨m', j', q', hm', hj', hq', rfl, hy2⟩
    · obtain ⟨rfl, -⟩ := radix_inj (B := blk k) (show p < blk k by omega)
        (show p' < blk k by omega) (show m * blk k + p = m' * blk k + p' by omega)
      rfl
    · have := hEQ hj'
      obtain ⟨-, h2⟩ := radix_inj (B := blk k) (show p < blk k by omega)
        (show pad k + j' * Q k + q' < blk k by omega)
        (show m * blk k + p = m' * blk k + (pad k + j' * Q k + q') by omega)
      omega
  · rcases key h' with ⟨m', p', hm', hp', rfl, hy2⟩ | ⟨m', j', q', hm', hj', hq', rfl, hy2⟩
    · have := hEQ hj
      obtain ⟨-, h2⟩ := radix_inj (B := blk k) (show pad k + j * Q k + q < blk k by omega)
        (show p' < blk k by omega)
        (show m * blk k + (pad k + j * Q k + q) = m' * blk k + p' by omega)
      omega
    · have := hEQ hj
      have := hEQ hj'
      obtain ⟨rfl, h2⟩ := radix_inj (B := blk k) (show pad k + j * Q k + q < blk k by omega)
        (show pad k + j' * Q k + q' < blk k by omega)
        (show m * blk k + (pad k + j * Q k + q) = m' * blk k + (pad k + j' * Q k + q') by
          omega)
      obtain ⟨rfl, -⟩ := radix_inj (B := Q k) hq hq' (show j * Q k + q = j' * Q k + q' by omega)
      rfl

lemma in1 (y : ℕ) : ((rel k 0).filter (fun t => t.2 = y)).card ≤ 2 * k + 1 := by
  by_cases hy : y < P0 k
  · have hsub : (rel k 0).filter (fun t => t.2 = y) ⊆
        (range (2 * k)).image (fun c => ((y - c) * stride k, y)) := by
      intro t ht
      obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
      rcases mem_rel0.mp ht with (⟨m, c, ⟨-, hc⟩, rfl⟩ | ⟨m, p, -, rfl⟩) | ⟨m, j, q, -, rfl⟩
      · dsimp only at h1
        subst h1
        refine Finset.mem_image.mpr ⟨c, Finset.mem_range.mpr hc, Prod.ext ?_ rfl⟩
        dsimp only
        rw [Nat.add_sub_cancel]
      · dsimp only at h1
        omega
      · dsimp only at h1
        omega
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ (range (2 * k)).card := Finset.card_image_le
      _ ≤ 2 * k + 1 := by rw [Finset.card_range]; omega
  · have h1 : ((rel k 0).filter (fun t => t.2 = y)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      obtain ⟨ha, ha2⟩ := Finset.mem_filter.mp ha
      obtain ⟨hb, hb2⟩ := Finset.mem_filter.mp hb
      have ha' : (a.1, y) ∈ rel k 0 := by rw [← ha2]; exact ha
      have hb' : (b.1, y) ∈ rel k 0 := by rw [← hb2]; exact hb
      exact Prod.ext (hi_unique ha' hb' (by omega)) (ha2.trans hb2.symm)
    omega

/-- A value of the holders' domain that is not a holder leaves by one idle run at most. -/
lemma out0 {x : ℕ} (hx : ∀ m < H k, x ≠ m * stride k) :
    ((rel k 0).filter (fun t => t.1 = x)).card ≤ Q k := by
  have hsub : (rel k 0).filter (fun t => t.1 = x) ⊆ (range (Q k)).image
      (fun q => (x, P0 k + x / stride k * blk k + pad k +
        (x % stride k - (2 * k + 1)) * Q k + q)) := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    rcases mem_rel0.mp ht with (⟨m, c, ⟨hm, -⟩, rfl⟩ | ⟨m, p, ⟨hm, -⟩, rfl⟩) |
        ⟨m, j, q, ⟨⟨hm, hj⟩, hq⟩, rfl⟩
    · exact absurd h1.symm (hx m hm)
    · exact absurd h1.symm (hx m hm)
    · dsimp only at h1
      subst h1
      have hr : 2 * k + 1 + j < stride k := by rw [stride_eq]; omega
      have e1 : m * stride k + 2 * k + 1 + j = m * stride k + (2 * k + 1 + j) := by ring
      refine Finset.mem_image.mpr ⟨q, Finset.mem_range.mpr hq, ?_⟩
      rw [e1, radix_div hr, radix_mod hr, show 2 * k + 1 + j - (2 * k + 1) = j by omega]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_range _).le)

/-- A value of the holders' domain takes at most one tuple from each rest start of its holder. -/
lemma in0 (x : ℕ) : ((rel k 5).filter (fun t => t.2 = x)).card ≤ 2 * k := by
  have hsub : (rel k 5).filter (fun t => t.2 = x) ⊆
      (range (2 * k)).image (fun i => (x / stride k * (2 * k) + i, x)) := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    have hs := stride_eq (k := k)
    rcases mem_rel5.mp ht with (⟨m, i, ⟨-, hi⟩, rfl⟩ | ⟨m, i, ⟨-, hi⟩, rfl⟩) |
        ⟨m, i, j, ⟨⟨-, hi⟩, hj⟩, rfl⟩
    · dsimp only at h1
      subst h1
      refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, ?_⟩
      rw [Nat.mul_div_cancel _ (by omega : 0 < stride k)]
    · dsimp only at h1
      subst h1
      refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, ?_⟩
      rw [show m * stride k + 1 + i = m * stride k + (1 + i) by ring,
        radix_div (show 1 + i < stride k by omega)]
    · dsimp only at h1
      subst h1
      refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, ?_⟩
      rw [show m * stride k + 2 * k + 1 + j = m * stride k + (2 * k + 1 + j) by ring,
        radix_div (show 2 * k + 1 + j < stride k by omega)]
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_range _).le)

/-- A rest start feeds its holder, a dummy and the holder's idle values. -/
lemma out5 (x : ℕ) : ((rel k 5).filter (fun t => t.1 = x)).card ≤ 2 + Ei k := by
  have hsub : (rel k 5).filter (fun t => t.1 = x) ⊆
      ({(x, x / (2 * k) * stride k), (x, x / (2 * k) * stride k + 1 + x % (2 * k))} ∪
        (range (Ei k)).image (fun j => (x, x / (2 * k) * stride k + 2 * k + 1 + j))) := by
    intro t ht
    obtain ⟨ht, h1⟩ := Finset.mem_filter.mp ht
    rcases mem_rel5.mp ht with (⟨m, i, ⟨-, hi⟩, rfl⟩ | ⟨m, i, ⟨-, hi⟩, rfl⟩) |
        ⟨m, i, j, ⟨⟨-, hi⟩, hj⟩, rfl⟩
    · dsimp only at h1
      subst h1
      refine Finset.mem_union_left _ (Finset.mem_insert.mpr (Or.inl ?_))
      rw [radix_div hi]
    · dsimp only at h1
      subst h1
      refine Finset.mem_union_left _ (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ?_)))
      rw [radix_div hi, radix_mod hi]
    · dsimp only at h1
      subst h1
      refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, ?_⟩)
      rw [radix_div hi]
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  have h1 := Finset.card_le_two (a := (x, x / (2 * k) * stride k))
    (b := (x, x / (2 * k) * stride k + 1 + x % (2 * k)))
  have h2 : ((range (Ei k)).image (fun j => (x, x / (2 * k) * stride k + 2 * k + 1 + j))).card ≤
      Ei k := Finset.card_image_le.trans (Finset.card_range _).le
  omega

/-- Every value other than a holder has degree at most `top`. -/
lemma deg_le {v : ℕ} (hv : v % 6 ≠ 0 ∨ ∀ m < H k, v / 6 ≠ m * stride k) :
    (graph k).deg v ≤ top k := by
  unfold ChainGraph.deg
  rw [outdeg_eq, indeg_eq]
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hQ : Q k = 2 * k + 4 := by unfold Q Ei; ring
  unfold top
  rcases Nat.eq_zero_or_pos (v % 6) with h0 | h0
  · have hx : ∀ m < H k, v / 6 ≠ m * stride k := by
      rcases hv with h | h
      · exact absurd h0 h
      · exact h
    rw [h0]
    simp only [Nat.reduceMod, Nat.zero_add]
    have h1 := out0 (k := k) hx
    have h2 := in0 (k := k) (v / 6)
    omega
  · have h6 : v % 6 = 1 ∨ v % 6 = 2 ∨ v % 6 = 3 ∨ v % 6 = 4 ∨ v % 6 = 5 := by omega
    rcases h6 with h | h | h | h | h <;> rw [h] <;> simp only [Nat.reduceAdd, Nat.reduceMod]
    · have h1 : ((rel k 1).filter (fun t => t.1 = v / 6)).card ≤ 2 ^ k :=
        ClusterRows.out1 (v / 6)
      have h2 := in1 (k := k) (v / 6)
      omega
    · have h1 : ((rel k 2).filter (fun t => t.1 = v / 6)).card ≤ k := ClusterRows.out2 (v / 6)
      have h2 : ((rel k 1).filter (fun t => t.2 = v / 6)).card ≤ 2 * k + 1 :=
        ClusterRows.in2 (v / 6)
      omega
    · have h1 : ((rel k 3).filter (fun t => t.1 = v / 6)).card ≤ X5 k := ClusterRows.out3 (v / 6)
      have h2 : ((rel k 2).filter (fun t => t.2 = v / 6)).card ≤ 2 ^ k := ClusterRows.in3 (v / 6)
      omega
    · have h1 : ((rel k 4).filter (fun t => t.1 = v / 6)).card ≤ 1 := ClusterRows.out4 (v / 6)
      have h2 : ((rel k 3).filter (fun t => t.2 = v / 6)).card ≤ 2 * k := ClusterRows.in4 (v / 6)
      omega
    · have h1 := out5 (k := k) (v / 6)
      have h2 : ((rel k 4).filter (fun t => t.2 = v / 6)).card ≤ 2 * k := ClusterRows.in5 (v / 6)
      unfold Ei at h1
      omega

/-- A rest start's degree stays below an idle value's. -/
lemma deg_restStart (x : ℕ) : (graph k).deg (6 * x + 5) ≤ 4 * k + 3 := by
  unfold ChainGraph.deg
  rw [outdeg_eq, indeg_eq]
  have h1 : (6 * x + 5) % 6 = 5 := by omega
  have h2 : (6 * x + 5) / 6 = x := by omega
  rw [h1, h2]
  simp only [Nat.reduceAdd, Nat.reduceMod]
  have h3 := out5 (k := k) x
  have h4 : ((rel k 4).filter (fun t => t.2 = x)).card ≤ 2 * k := ClusterRows.in5 x
  unfold Ei at h3
  omega

/-- An idle value's run of dead ends and its holder's rest starts. -/
lemma deg_idle {m j : ℕ} (hm : m < H k) (hj : j < Ei k) :
    4 * k + 4 ≤ (graph k).deg (6 * (m * stride k + 2 * k + 1 + j)) := by
  have hout : (range (Q k)).image (fun q => (m * stride k + 2 * k + 1 + j,
      P0 k + m * blk k + pad k + j * Q k + q)) ⊆
      (rel k 0).filter (fun t => t.1 = m * stride k + 2 * k + 1 + j) := by
    intro t ht
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_filter.mpr
      ⟨mem_rel0.mpr (Or.inr ⟨m, j, q, ⟨⟨hm, hj⟩, Finset.mem_range.mp hq⟩, rfl⟩), rfl⟩
  have hin : (range (2 * k)).image (fun i => (m * (2 * k) + i, m * stride k + 2 * k + 1 + j)) ⊆
      (rel k 5).filter (fun t => t.2 = m * stride k + 2 * k + 1 + j) := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_filter.mpr
      ⟨mem_rel5.mpr (Or.inr ⟨m, i, j, ⟨⟨hm, Finset.mem_range.mp hi⟩, hj⟩, rfl⟩), rfl⟩
  have h1 := Finset.card_le_card hout
  have h2 := Finset.card_le_card hin
  rw [Finset.card_image_of_injective _ (fun q q' h => by simp only [Prod.mk.injEq] at h; omega),
    Finset.card_range] at h1
  rw [Finset.card_image_of_injective _ (fun i i' h => by simp only [Prod.mk.injEq] at h; omega),
    Finset.card_range] at h2
  unfold ChainGraph.deg
  rw [outdeg_eq, indeg_eq]
  have h3 : 6 * (m * stride k + 2 * k + 1 + j) % 6 = 0 := by omega
  have h4 : 6 * (m * stride k + 2 * k + 1 + j) / 6 = m * stride k + 2 * k + 1 + j := by omega
  rw [h3, h4]
  simp only [Nat.reduceMod, Nat.zero_add]
  have hQ : Q k = 2 * k + 4 := by unfold Q Ei; ring
  omega

/-- A holder's padding alone lifts its degree past `top`. -/
lemma deg_holder {m : ℕ} (hm : m < H k) : top k < (graph k).deg (6 * (m * stride k)) := by
  have hsub : (range (pad k)).image (fun p => (m * stride k, P0 k + m * blk k + p)) ⊆
      (rel k 0).filter (fun t => t.1 = m * stride k) := by
    intro t ht
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_filter.mpr
      ⟨mem_rel0.mpr (Or.inl (Or.inr ⟨m, p, ⟨hm, Finset.mem_range.mp hp⟩, rfl⟩)), rfl⟩
  have hinj : Function.Injective (fun p => (m * stride k, P0 k + m * blk k + p)) := by
    intro p p' h
    simp only [Prod.mk.injEq] at h
    omega
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at h1
  unfold ChainGraph.deg
  rw [outdeg_eq]
  have h6 : 6 * (m * stride k) % 6 = 0 := by omega
  have h7 : 6 * (m * stride k) / 6 = m * stride k := by omega
  rw [h6, h7]
  unfold pad at h1
  omega

end Degrees

section Holder

variable {pos : ℕ → ℕ}
  (hpos : ∀ u v, pos u < pos v → (graph k).deg v ≤ (graph k).deg u)

include hpos in
/-- In an order non-increasing in degree, only holders come before a holder. -/
lemma before_holder {m u : ℕ} (hm : m < H k) (hu : pos u < pos (6 * (m * stride k))) :
    u % 6 = 0 ∧ ∃ m' < H k, u / 6 = m' * stride k := by
  by_contra hne
  have h1 : u % 6 ≠ 0 ∨ ∀ m' < H k, u / 6 ≠ m' * stride k := by
    by_cases h0 : u % 6 = 0
    · exact Or.inr (fun m' hm' he => hne ⟨h0, m', hm', he⟩)
    · exact Or.inl h0
  have h3 := hpos u _ hu
  have h4 := deg_le (k := k) h1
  have h5 := deg_holder (k := k) hm
  omega

include hpos in
/-- At holder `m`'s turn every tuple with no other value of the holders' domain is live. -/
lemma mem_live_holder {m : ℕ} (hm : m < H k) {e : ℕ × ℕ} (he : e ∈ (graph k).E)
    (h1 : e.1 = 6 * (m * stride k) ∨ e.1 % 6 ≠ 0)
    (h2 : e.2 = 6 * (m * stride k) ∨ e.2 % 6 ≠ 0) :
    e ∈ (graph k).liveAt pos (pos (6 * (m * stride k))) := by
  rw [ChainGraph.mem_liveAt]
  have hdom : ∀ u, pos u < pos (6 * (m * stride k)) → u % 6 = 0 :=
    fun u hu => (before_holder hpos hm hu).1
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
lemma mem_restStarts_holder {m i : ℕ} (hm : m < H k) (hi : i < 2 * k) :
    6 * (m * (2 * k) + i) + 5 ∈
      (graph k).restStarts ((graph k).liveAt pos (pos (6 * (m * stride k))))
        (6 * (m * stride k)) := by
  rw [(graph k).mem_restStarts]
  have hs := stride_eq (k := k)
  refine ⟨mem_live_holder hpos hm (t5 hm hi) (Or.inr (by omega)) (Or.inl rfl), ?_, ?_⟩
  · rintro ⟨e', he', h2, h1, hch⟩
    have hd := decode (R := rel k) (a := e'.1) (b := e'.2) he'
    rw [h2] at hd
    have h5 : e'.1 % 6 = 5 := by omega
    have h6 : 6 * (m * stride k) / 6 = m * stride k := by omega
    rw [h5, h6] at hd
    rcases mem_rel5.mp hd.1 with (⟨m', i', ⟨-, hi'⟩, h⟩ | ⟨m', i', ⟨-, hi'⟩, h⟩) |
        ⟨m', i', j', ⟨⟨-, hi'⟩, hj'⟩, h⟩
    · have hmm : m' * stride k = m * stride k := congrArg Prod.snd h
      have hm' : m' = m := Nat.eq_of_mul_eq_mul_right (by omega) hmm
      have hx : m' * (2 * k) + i' = e'.1 / 6 := congrArg Prod.fst h
      subst hm'
      have he1 : e' = (6 * (m' * (2 * k) + i') + 5, 6 * (m' * stride k)) :=
        Prod.ext (by omega) h2
      rw [he1, k5 hi', k5 hi] at hch
      have hii := ClosedWalker.fin_inj (by omega) (by omega) hch
      apply h1
      rw [he1, hii]
    · have hmm : m' * stride k + 1 + i' = m * stride k := congrArg Prod.snd h
      rcases lt_or_ge m' m with h3 | h3
      · have := mul_add_le_of_lt (c := stride k) h3
        omega
      · have := Nat.mul_le_mul_right (stride k) h3
        omega
    · have hmm : m' * stride k + 2 * k + 1 + j' = m * stride k := congrArg Prod.snd h
      rcases lt_or_ge m' m with h3 | h3
      · have := mul_add_le_of_lt (c := stride k) h3
        omega
      · have := Nat.mul_le_mul_right (stride k) h3
        omega
  · refine ⟨(6 * (m * (2 * k) + i) + 5, 6 * (m * stride k + 1 + i)), t5d hm hi, rfl, ?_, ?_⟩
    · dsimp only
      omega
    · rw [k5 hi, k5 hi]

include hpos in
/-- Holder `m`'s band reaches every two-step value, through a tuple fat at the holder. -/
lemma mem_fwdTwo_holder (hk : 0 < k) {m s p : ℕ} (hm : m < H k) (hs : s < 2 * k)
    (hp : p < 2 ^ k) :
    6 * (s * 2 ^ k + p) + 2 ∈
      (graph k).fwdTwo ((graph k).liveAt pos (pos (6 * (m * stride k))))
        (6 * (m * stride k)) := by
  obtain ⟨c, hc, hcs⟩ := ClusterRows.exists_band hk hs m
  have hy : m + c < P0 k := by unfold P0; omega
  have e1 := t1 (k := k) hy hp
  rw [hcs] at e1
  have hc' : (if c = 0 then 1 else 0) < 2 * k := by split_ifs <;> omega
  refine (graph k).mem_fwdTwo
    (mem_live_holder hpos hm (t0 hm hc) (Or.inl rfl) (Or.inr (by omega)))
    ⟨(6 * (m * stride k), 6 * (m + (if c = 0 then 1 else 0)) + 1), t0 hm hc', rfl,
      by dsimp only; split_ifs <;> omega, by rw [k0 hm hc', k0 hm hc]⟩
    (mem_live_holder hpos hm e1 (Or.inr (by omega)) (Or.inr (by omega)))

include hpos in
/-- At holder `m`'s turn, every meeting value reaches each of its rest starts through the one
value of the fourth domain between them, joined thin there. -/
lemma mem_rIn_holder {m i b s : ℕ} (hm : m < H k) (hi : i < 2 * k) (hb : b < 2 * k)
    (hs : s < 2 * k) :
    6 * (b * X5 k + (m * (2 * k) + i)) + 4 ∈
      (graph k).rIn ((graph k).liveAt pos (pos (6 * (m * stride k))))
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
  obtain ⟨b', x', ⟨-, hx'⟩, h⟩ := ClusterRows.mem_rel4.mp hd.1
  have h6 : b' * X5 k + x' = b * X5 k + (m * (2 * k) + i) := congrArg Prod.fst h
  have h7 : x' = e'.2 / 6 := congrArg Prod.snd h
  obtain ⟨-, h8⟩ := radix_inj hx' hx h6
  apply h2
  have h9 := hd.2
  omega

/-- The B content of holder `m`'s rest start `i` at the two-step value `(s, p)`. -/
noncomputable def Bc (pos : ℕ → ℕ) (k m i s p : ℕ) : Finset (ℕ × Finset ℕ) :=
  (graph k).bnode ((graph k).liveAt pos (pos (6 * (m * stride k))))
    (6 * (s * 2 ^ k + p) + 2) (6 * (m * (2 * k) + i) + 5)

include hpos in
/-- That B content holds one pair for each of the set's `k` chains. -/
lemma card_Bc {m i s p : ℕ} (hm : m < H k) (hi : i < 2 * k) (hs : s < 2 * k)
    (hp : p < 2 ^ k) : k ≤ (Bc pos k m i s p).card := by
  have hsub : (range k).image (fun j => (6 * (closer p j * (2 * k) + s) + 3,
      (graph k).rIn ((graph k).liveAt pos (pos (6 * (m * stride k))))
        (6 * (closer p j * (2 * k) + s) + 3) (6 * (m * (2 * k) + i) + 5))) ⊆
      Bc pos k m i s p := by
    intro q hq
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
    have hj' := Finset.mem_range.mp hj
    exact (graph k).mem_bnode (mem_live_holder hpos hm (t2 hs hp hj') (Or.inr (by omega))
      (Or.inr (by omega))) ⟨_, mem_rIn_holder hpos hm hi (closer_lt hj') hs⟩
  have hinj : Function.Injective (fun j => (6 * (closer p j * (2 * k) + s) + 3,
      (graph k).rIn ((graph k).liveAt pos (pos (6 * (m * stride k))))
        (6 * (closer p j * (2 * k) + s) + 3) (6 * (m * (2 * k) + i) + 5))) := by
    intro j j' h
    simp only [Prod.mk.injEq] at h
    have h1 : closer p j * (2 * k) + s = closer p j' * (2 * k) + s := by omega
    obtain ⟨h2, -⟩ := radix_inj hs hs h1
    exact closer_inj h2
  have := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injective _ hinj, Finset.card_range] at this

include hpos in
/-- Distinct holders, rest starts, segments and sets give distinct B contents. -/
lemma Bc_inj (hk : 0 < k) {m i s p m' i' s' p' : ℕ} (hm : m < H k) (hi : i < 2 * k)
    (hs : s < 2 * k) (hp : p < 2 ^ k) (hi' : i' < 2 * k) (hs' : s' < 2 * k) (hp' : p' < 2 ^ k)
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
        (graph k).rIn ((graph k).liveAt pos (pos (6 * (m * stride k))))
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
    obtain ⟨s'', p'', j'', ⟨⟨hs'', hp''⟩, hj''⟩, hh⟩ := ClusterRows.mem_rel2.mp hd.1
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
    obtain ⟨b, x, ⟨-, hxx⟩, hb⟩ := ClusterRows.mem_rel4.mp hd2.1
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

include hpos in
/-- Holder `m` holds each of its rest starts on a backward side that runs. -/
lemma holder_mem_holders (hk : 0 < k) {m i : ℕ} (hm : m < H k) (hi : i < 2 * k) :
    6 * (m * stride k) ∈ (graph k).holders pos (6 * (m * (2 * k) + i) + 5) := by
  have h2k : 1 < 2 * k := by omega
  refine (graph k).mem_holders ?_ (mem_restStarts_holder hpos hm hi)
    (mem_live_holder hpos hm (t0 hm (show 0 < 2 * k by omega)) (Or.inl rfl) (Or.inr (by omega)))
    ⟨(6 * (m * stride k), 6 * (m + 1) + 1), t0 hm h2k, rfl, by dsimp only; omega,
      by rw [k0 hm h2k, k0 hm (show 0 < 2 * k by omega)]⟩
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, t0 (k := k) (c := 0) hm (by omega), rfl⟩)

include hpos in
/-- Each idle value of holder `m` holds the holder's rest starts at its turn: the rest starts come
after it in degree, the tuple from each is thin at it, and its run into dead ends is fat at it and
thin at the dead end. -/
lemma idle_mem_holders {m i j : ℕ} (hm : m < H k) (hi : i < 2 * k) (hj : j < Ei k) :
    6 * (m * stride k + 2 * k + 1 + j) ∈ (graph k).holders pos (6 * (m * (2 * k) + i) + 5) := by
  have hs := stride_eq (k := k)
  have hQ : 1 < Q k := by unfold Q; omega
  have hr : 2 * k + 1 + j < stride k := by omega
  have hx5 : ¬ pos (6 * (m * (2 * k) + i) + 5) < pos (6 * (m * stride k + 2 * k + 1 + j)) := by
    intro h
    have h1 := hpos _ _ h
    have h2 := deg_restStart (k := k) (m * (2 * k) + i)
    have h3 := deg_idle (k := k) hm hj
    omega
  have hthin :
      ¬ (graph k).FatIn (6 * (m * (2 * k) + i) + 5, 6 * (m * stride k + 2 * k + 1 + j)) := by
    rintro ⟨e', he', h2, h1, hch⟩
    have h2' : e'.2 = 6 * (m * stride k + 2 * k + 1 + j) := h2
    have hd := decode (R := rel k) (a := e'.1) (b := e'.2) he'
    rw [h2'] at hd
    have h5 : e'.1 % 6 = 5 := by omega
    have h6 : 6 * (m * stride k + 2 * k + 1 + j) / 6 = m * stride k + 2 * k + 1 + j := by omega
    rw [h5, h6] at hd
    rcases mem_rel5.mp hd.1 with (⟨m', i', ⟨-, hi'⟩, h⟩ | ⟨m', i', ⟨-, hi'⟩, h⟩) |
        ⟨m', i', j', ⟨⟨-, hi'⟩, hj'⟩, h⟩
    · have hmm : m' * stride k = m * stride k + 2 * k + 1 + j := congrArg Prod.snd h
      obtain ⟨-, h3⟩ := radix_inj (B := stride k) (show 0 < stride k by omega) hr
        (show m' * stride k + 0 = m * stride k + (2 * k + 1 + j) by omega)
      omega
    · have hmm : m' * stride k + 1 + i' = m * stride k + 2 * k + 1 + j := congrArg Prod.snd h
      obtain ⟨-, h3⟩ := radix_inj (B := stride k) (show 1 + i' < stride k by omega) hr
        (show m' * stride k + (1 + i') = m * stride k + (2 * k + 1 + j) by omega)
      omega
    · have hmm : m' * stride k + 2 * k + 1 + j' = m * stride k + 2 * k + 1 + j :=
        congrArg Prod.snd h
      obtain ⟨rfl, -⟩ := radix_inj (B := stride k) (show 2 * k + 1 + j' < stride k by omega) hr
        (show m' * stride k + (2 * k + 1 + j') = m * stride k + (2 * k + 1 + j) by omega)
      have hx : m' * (2 * k) + i' = e'.1 / 6 := congrArg Prod.fst h
      have he1 : e' = (6 * (m' * (2 * k) + i') + 5, 6 * (m' * stride k + 2 * k + 1 + j)) :=
        Prod.ext (by omega) h2'
      rw [he1, k5 hi', k5 hi] at hch
      have hii := ClosedWalker.fin_inj (by omega) (by omega) hch
      apply h1
      rw [he1, hii]
  have hl1 : (6 * (m * (2 * k) + i) + 5, 6 * (m * stride k + 2 * k + 1 + j)) ∈
      (graph k).liveAt pos (pos (6 * (m * stride k + 2 * k + 1 + j))) := by
    rw [ChainGraph.mem_liveAt]
    exact ⟨t5i hm hi hj, fun hp => hx5 hp.1, fun hp => lt_irrefl _ hp.1⟩
  have hy0 := t0i (k := k) (q := 0) hm hj (by omega)
  have hy1 := t0i (k := k) (q := 1) hm hj hQ
  have hl2 : (6 * (m * stride k + 2 * k + 1 + j),
      6 * (P0 k + m * blk k + pad k + j * Q k + 0) + 1) ∈
      (graph k).liveAt pos (pos (6 * (m * stride k + 2 * k + 1 + j))) := by
    rw [ChainGraph.mem_liveAt]
    refine ⟨hy0, fun hp => lt_irrefl _ hp.1, fun hp => ?_⟩
    obtain ⟨e', he', h2, h1, -⟩ := hp.2
    have h2' : e'.2 = 6 * (P0 k + m * blk k + pad k + j * Q k + 0) + 1 := h2
    have h1' : e'.1 ≠ 6 * (m * stride k + 2 * k + 1 + j) := h1
    have hd := decode (R := rel k) (a := e'.1) (b := e'.2) he'
    rw [h2'] at hd
    have h0 : e'.1 % 6 = 0 := by omega
    have h7 : (6 * (P0 k + m * blk k + pad k + j * Q k + 0) + 1) / 6 =
        P0 k + m * blk k + pad k + j * Q k + 0 := by omega
    rw [h0, h7] at hd
    have hmine : (m * stride k + 2 * k + 1 + j, P0 k + m * blk k + pad k + j * Q k + 0) ∈
        rel k 0 := mem_rel0.mpr (Or.inr ⟨m, j, 0, ⟨⟨hm, hj⟩, by omega⟩, rfl⟩)
    have := hi_unique hd.1 hmine (by omega)
    omega
  refine (graph k).mem_holders (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, hy0, rfl⟩))
    ((graph k).mem_restStarts.mpr ⟨hl1, hthin, ?_⟩) hl2
    ⟨(6 * (m * stride k + 2 * k + 1 + j), 6 * (P0 k + m * blk k + pad k + j * Q k + 1) + 1), hy1,
      rfl, by dsimp only; omega, by rw [k0i, k0i]⟩
  exact ⟨(6 * (m * (2 * k) + i) + 5, 6 * (m * stride k)), t5 hm hi, rfl, by dsimp only; omega,
    by rw [k5 hi, k5 hi]⟩

include hpos in
/-- Every rest start is held by its holder and the holder's `2 k + 1` idle values. -/
lemma card_holders (hk : 0 < k) {m i : ℕ} (hm : m < H k) (hi : i < 2 * k) :
    2 * k + 2 ≤ ((graph k).holders pos (6 * (m * (2 * k) + i) + 5)).card := by
  have hsub : insert (6 * (m * stride k))
      ((range (Ei k)).image (fun j => 6 * (m * stride k + 2 * k + 1 + j))) ⊆
      (graph k).holders pos (6 * (m * (2 * k) + i) + 5) := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact holder_mem_holders hpos hk hm hi
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
      exact idle_mem_holders hpos hm hi (Finset.mem_range.mp hj)
  have hinj : Function.Injective (fun j => 6 * (m * stride k + 2 * k + 1 + j)) := by
    intro j j' h
    have h' : 6 * (m * stride k + 2 * k + 1 + j) = 6 * (m * stride k + 2 * k + 1 + j') := h
    omega
  have hnot : 6 * (m * stride k) ∉
      (range (Ei k)).image (fun j => 6 * (m * stride k + 2 * k + 1 + j)) := by
    intro h
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp h
    omega
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinj,
    Finset.card_range] at h1
  unfold Ei at h1
  omega

include hpos in
/-- With a threshold of at most `2 k + 1`, the value keyed by multiplicity keys every rest start
opposite-wise and adds each holder's R9 B contents. -/
lemma mem_multB_holder (hk : 0 < k) {L m i s p : ℕ} (hL : L ≤ 2 * k + 1) (hm : m < H k)
    (hi : i < 2 * k) (hs : s < 2 * k) (hp : p < 2 ^ k) :
    Bc pos k m i s p ∈ (graph k).multB pos L (6 * (m * stride k)) := by
  refine (graph k).mem_multB (mem_fwdTwo_holder hpos hk hm hs hp)
    (mem_restStarts_holder hpos hm hi) ?_ ?_
  · have := card_holders hpos hk hm hi
    omega
  · exact Finset.card_pos.mp (lt_of_lt_of_le hk (card_Bc hpos hm hi hs hp))

end Holder

/-- No antichain of a relation of the family is larger than the cover's `2 k + 1` chains. -/
lemma antichain_card_le {i : ℕ} (hi : i < 6) {A : Finset (ℕ × ℕ)} (hA : A ⊆ rel k i)
    (hanti : ∀ t ∈ A, ∀ t' ∈ A, t ≠ t' → ¬ Comparable t t') : A.card ≤ 2 * k + 1 := by
  calc A.card ≤ (Finset.univ : Finset (Fin (2 * k + 1))).card :=
        Finset.card_le_card_of_injOn (ch k i) (fun _ _ => Finset.mem_univ _)
          (fun t ht t' ht' h => by
            by_contra hne
            exact hanti t ht t' ht' hne (ch_chain k i hi t (hA ht) t' (hA ht') h))
    _ = 2 * k + 1 := by rw [Finset.card_univ, Fintype.card_fin]

/-- With a threshold of at most `2 k + 1`, in any order non-increasing in degree, every holder
adds, at each of its `2 k` rest starts and for each of the `2 k` segments and `2^k` sets, a B
content of its own with `k` entries. -/
theorem multEntries_ge (hk : 0 < k) {pos : ℕ → ℕ}
    (hpos : ∀ u v, pos u < pos v → (graph k).deg v ≤ (graph k).deg u) {L : ℕ}
    (hL : L ≤ 2 * k + 1) :
    H k * (2 * k) * (2 * k) * 2 ^ k * k ≤ (graph k).multEntries pos L := by
  classical
  set K := (((range (H k) ×ˢ range (2 * k)) ×ˢ range (2 * k)) ×ˢ range (2 ^ k)).image
    (fun x => Bc pos k x.1.1.1 x.1.1.2 x.1.2 x.2) with hKdef
  have hK : K ⊆ (graph k).support.biUnion ((graph k).multB pos L) := by
    intro B hB
    obtain ⟨⟨⟨⟨m, i⟩, s⟩, p⟩, hx, rfl⟩ := Finset.mem_image.mp hB
    simp only [Finset.mem_product, Finset.mem_range] at hx
    obtain ⟨⟨⟨hm, hi⟩, hs⟩, hp⟩ := hx
    refine Finset.mem_biUnion.mpr ⟨6 * (m * stride k), ?_, mem_multB_holder hpos hk hL hm hi hs hp⟩
    exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨_, t0 (k := k) (c := 0) hm (by omega), rfl⟩)
  have hinj : Set.InjOn (fun x : ((ℕ × ℕ) × ℕ) × ℕ => Bc pos k x.1.1.1 x.1.1.2 x.1.2 x.2)
      ↑(((range (H k) ×ˢ range (2 * k)) ×ˢ range (2 * k)) ×ˢ range (2 ^ k)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    obtain ⟨h1, h2, h3, h4⟩ := Bc_inj hpos hk hx.1.1.1 hx.1.1.2 hx.1.2 hx.2 hy.1.1.2
      hy.1.2 hy.2 hxy
    exact Prod.ext (Prod.ext (Prod.ext h1 h2) h3) h4
  have hsum := (graph k).sum_le_multEntries pos L K hK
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
theorem card_N_le : (graph k).E.card ≤ (H k * (2 * k) + H k * pad k + H k * Ei k * Q k) +
    P0 k * 2 ^ k + 2 * k * 2 ^ k * k + 2 * k * (2 * k) * X5 k + 2 * k * X5 k +
    (H k * (2 * k) + H k * (2 * k) + H k * (2 * k) * Ei k) := by
  change (E (rel k)).card ≤ _
  rw [card_E]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.zero_add]
  have c0 : (rel k 0).card ≤ H k * (2 * k) + H k * pad k + H k * Ei k * Q k := by
    simp only [rel]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)) ?_)
    · exact Finset.card_image_le.trans (by rw [Finset.card_product, Finset.card_range,
        Finset.card_range])
    · exact Finset.card_image_le.trans (by rw [Finset.card_product, Finset.card_range,
        Finset.card_range])
    · exact Finset.card_image_le.trans (by rw [Finset.card_product, Finset.card_product,
        Finset.card_range, Finset.card_range, Finset.card_range])
  have c1 : (rel k 1).card ≤ P0 k * 2 ^ k := by
    simp only [rel, ClusterRows.rel]
    exact Finset.card_image_le.trans (by rw [Finset.card_product, Finset.card_range,
      Finset.card_range])
  have c2 : (rel k 2).card ≤ 2 * k * 2 ^ k * k := by
    simp only [rel, ClusterRows.rel]
    exact Finset.card_image_le.trans (by rw [Finset.card_product, Finset.card_product,
      Finset.card_range, Finset.card_range, Finset.card_range])
  have c3 : (rel k 3).card ≤ 2 * k * (2 * k) * X5 k := by
    simp only [rel, ClusterRows.rel]
    exact Finset.card_image_le.trans (by rw [Finset.card_product, Finset.card_product,
      Finset.card_range, Finset.card_range])
  have c4 : (rel k 4).card ≤ 2 * k * X5 k := by
    simp only [rel, ClusterRows.rel]
    exact Finset.card_image_le.trans (by rw [Finset.card_product, Finset.card_range,
      Finset.card_range])
  have c5 : (rel k 5).card ≤ H k * (2 * k) + H k * (2 * k) + H k * (2 * k) * Ei k := by
    simp only [rel]
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)) ?_)
    · exact Finset.card_image_le.trans (by rw [Finset.card_product, Finset.card_range,
        Finset.card_range])
    · exact Finset.card_image_le.trans (by rw [Finset.card_product, Finset.card_range,
        Finset.card_range])
    · exact Finset.card_image_le.trans (by rw [Finset.card_product, Finset.card_product,
        Finset.card_range, Finset.card_range, Finset.card_range])
  omega

/-- The value keyed by multiplicity is not `O(w^2 N)`: on the idle-holder family, in any order
non-increasing in degree, with its threshold the size of an antichain of one of the relations, as
`dilworth_width` returns, its entries in distinct B contents exceed `C (2 k + 1)^2 N` for the
cover's `2 k + 1` chains once `k ≥ 8 C + 22`. -/
theorem mult_not_quadratic (C : ℕ) (hk : 8 * C + 22 ≤ k) {pos : ℕ → ℕ}
    (hpos : ∀ u v, pos u < pos v → (graph k).deg v ≤ (graph k).deg u) {L : ℕ}
    (hL : ∃ i < 6, ∃ A ⊆ rel k i, (∀ t ∈ A, ∀ t' ∈ A, t ≠ t' → ¬ Comparable t t') ∧
      A.card = L) :
    C * (2 * k + 1) ^ 2 * (graph k).E.card < (graph k).multEntries pos L := by
  obtain ⟨i, hi, A, hA, hanti, rfl⟩ := hL
  have h1 := multEntries_ge (by omega) hpos (antichain_card_le hi hA hanti)
  have hN := card_N_le (k := k)
  have hX := ClusterRows.pow_ge (k := k) (by omega)
  simp only [H] at h1
  simp only [pad, top, X5, P0, H, Ei, Q] at hN
  generalize hXdef : 2 ^ k = X at h1 hN hX
  have hk1 : 22 ≤ k := by omega
  have h6 : 256 * (k * k * k) ≤ X := by
    have : k ^ 3 = k * k * k := by ring
    omega
  have hA : k * k * (256 * (k * k * k)) ≤ k * k * X := Nat.mul_le_mul_left _ h6
  have hB : k * (256 * (k * k * k)) ≤ k * X := Nat.mul_le_mul_left _ h6
  have hD : 22 * (k * X) ≤ k * k * X := by
    have := Nat.mul_le_mul_right (k * X) hk1
    nlinarith
  have hE : 22 * X ≤ k * X := Nat.mul_le_mul_right X hk1
  have hF : 22 * (k * k) ≤ k * k * k := by
    have := Nat.mul_le_mul_left (k * k) hk1
    nlinarith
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

end IdleHolders

end BaseMonoidLattice
