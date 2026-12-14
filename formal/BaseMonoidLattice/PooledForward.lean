/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.BipartiteWidth

/-!
# Pooled copies of R9's forward block

`docs/MULTI_BASE_LATTICE.md`, Lemma G's cost: the pooled case (c) design takes `m` copies of R9's
forward block (`pooled_forward` in `tools/multi_base/multi_base_hexagon_probe.py`). Copy `i` of a
value `x < M` sits at `i M + x` copy-major (`placeC`, `major`), or, interleaved in blocks of `s`
copies with the copy minor inside a block, at `((i / s) M + x) s + i % s` (`place`, `inter`); both
orders compare as the triples they encode (`placeC_le_iff`, `place_le_iff`).

R9's forward block's `R0` joins value `v_c = c (w + 1)`, `c < w^2`, to the `2 (w - 1)` first steps
from `c` (`r0`). Its tuples with one gap `d` between first step and `c` form a chain in either
order, and in an antichain the gap falls, by at least `2` per step copy-major: copy-major `R0` is
`w - 1` wide (`chainC0`, `width_major_r0`) and interleaved, from two copies on, `2 (w - 1)`
(`chainI0`, `width_inter_r0`): interleaving doubles it.

Its `R1` joins first step `k < w^2 + 2 w - 3` to block `k % band` of its `w (2^w - w - 1)` two-step
values, `band = 2 (w - 1)`, blocks of `part`, the two-step values over the band rounded up (`band`,
`kc`, `part`, `y1c`, `r1`, `mem_r1`). From `w = 3` the first steps fill `G = ⌈(w + 3) / 2⌉` runs of
the band, and a block holds `w` two-step values (`consts`). A run is a chain (`comparable_r1`),
and one first step per run, in descending blocks, an antichain (`anti_mem`): copy-major `R1` is `G`
wide (`chainC1`, `width_major_r1`). Interleaved in blocks of `s ≤ part` copies, a run's tuples in
the copies of one residue mod `s` stay a chain, while the `s` copies of a run's first step step
down within its block: `R1` is `s G` wide (`chainI1`, `width_inter_r1`), `s` times its own width.
For the probe's `w^2` copies in blocks of `w` (`probe_s`) that is `w G` (`pooled_widths`), and at
`w = 3, 4, 5` the probe's table: `R0` `2, 3, 4` against `4, 6, 8`, `R1` `3, 4, 4` against
`9, 16, 20` (`poolwidth_table`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace PooledForward

open FlatCycles

/-- Copy `i` of value `x`, copy-major, copies `M` apart. -/
def placeC (M x i : ℕ) : ℕ := i * M + x

/-- Copy `i` of value `x`, the copies interleaved in blocks of `s` with the copy minor inside a
block, blocks `M` apart. -/
def place (M s x i : ℕ) : ℕ := ((i / s) * M + x) * s + i % s

/-- `m` copies of `R`, copy-major. -/
def major (M m : ℕ) (R : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  (R ×ˢ range m).image (fun p => (placeC M p.1.1 p.2, placeC M p.1.2 p.2))

/-- `m` copies of `R`, interleaved in blocks of `s`. -/
def inter (M s m : ℕ) (R : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  (R ×ˢ range m).image (fun p => (place M s p.1.1 p.2, place M s p.1.2 p.2))

lemma radix_le_iff {B a a' b b' : ℕ} (hb : b < B) (hb' : b' < B) :
    a * B + b ≤ a' * B + b' ↔ a < a' ∨ (a = a' ∧ b ≤ b') := by
  constructor
  · intro h
    rcases lt_trichotomy a a' with h1 | rfl | h1
    · exact Or.inl h1
    · exact Or.inr ⟨rfl, by omega⟩
    · have := radix_lt (b' := b) hb' h1
      omega
  · rintro (h1 | ⟨rfl, h1⟩)
    · exact (radix_lt (b' := b') hb h1).le
    · omega

/-- Copy-major places compare as (copy, value). -/
lemma placeC_le_iff {M x x' i i' : ℕ} (hx : x < M) (hx' : x' < M) :
    placeC M x i ≤ placeC M x' i' ↔ i < i' ∨ (i = i' ∧ x ≤ x') :=
  radix_le_iff hx hx'

/-- Interleaved places compare as (block, value, copy within the block). -/
lemma place_le_iff {M s x x' i i' : ℕ} (hs : 0 < s) (hx : x < M) (hx' : x' < M) :
    place M s x i ≤ place M s x' i' ↔
      i / s < i' / s ∨ (i / s = i' / s ∧ (x < x' ∨ (x = x' ∧ i % s ≤ i' % s))) := by
  unfold place
  rw [radix_le_iff (Nat.mod_lt i hs) (Nat.mod_lt i' hs)]
  constructor
  · rintro (h | ⟨h, h'⟩)
    · rcases (Nat.lt_or_ge (i / s) (i' / s)) with h1 | h1
      · exact Or.inl h1
      · have h2 := (radix_le_iff (B := M) (a := i' / s) (a' := i / s) hx' hx).mpr
        rcases Nat.lt_or_ge (i' / s) (i / s) with h3 | h3
        · have := radix_lt (B := M) (b' := x) hx' h3
          omega
        · have h4 : i / s = i' / s := by omega
          rw [h4] at h
          exact Or.inr ⟨h4, Or.inl (by omega)⟩
    · have h4 := radix_inj hx hx' h
      exact Or.inr ⟨h4.1, Or.inr ⟨h4.2, h'⟩⟩
  · rintro (h | ⟨h, h' | ⟨h', h''⟩⟩)
    · exact Or.inl (radix_lt hx h)
    · rw [h]
      exact Or.inl (by omega)
    · rw [h, h']
      exact Or.inr ⟨rfl, h''⟩

/-- R9's forward block's `R0`: value `c (w + 1)` to the `2 (w - 1)` first steps from `c`. -/
def r0 (w : ℕ) : Finset (ℕ × ℕ) :=
  (range (w * w) ×ˢ range (2 * (w - 1))).image (fun p => (p.1 * (w + 1), p.1 + p.2))

lemma mem_r0 {w x y : ℕ} :
    (x, y) ∈ r0 w ↔ ∃ c < w * w, ∃ d < 2 * (w - 1), x = c * (w + 1) ∧ y = c + d := by
  unfold r0
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨c, d⟩, hx, h⟩
    simp only [Finset.mem_product, Finset.mem_range] at hx
    simp only [Prod.mk.injEq] at h
    exact ⟨c, hx.1, d, hx.2, h.1.symm, h.2.symm⟩
  · rintro ⟨c, hc, d, hd, rfl, rfl⟩
    exact ⟨(c, d), by simp [hc, hd], rfl⟩

/-- The values of `R0` stay below `w^2 (w + 1)`. -/
lemma r0_lt {w x y : ℕ} (hw : 2 ≤ w) (h : (x, y) ∈ r0 w) :
    x < w * w * (w + 1) ∧ y < w * w * (w + 1) := by
  obtain ⟨c, hc, d, hd, rfl, rfl⟩ := mem_r0.mp h
  have h1 : (c + 1) * (w + 1) ≤ w * w * (w + 1) := Nat.mul_le_mul_right _ hc
  have h2 : w * w + 2 * w ≤ w * w * (w + 1) := by nlinarith
  rw [Nat.add_mul, one_mul] at h1
  constructor <;> omega

lemma scale_le_iff {w c c' : ℕ} : c * (w + 1) ≤ c' * (w + 1) ↔ c ≤ c' :=
  Nat.mul_le_mul_right_iff (by omega)

lemma scale_lt_iff {w c c' : ℕ} : c * (w + 1) < c' * (w + 1) ↔ c < c' :=
  Nat.mul_lt_mul_right (by omega)

/-- Within the first block, interleaved places compare as (value, copy). -/
lemma place0_le_iff {M s x x' i i' : ℕ} (hi : i < s) (hi' : i' < s) (hx : x < M)
    (hx' : x' < M) : place M s x i ≤ place M s x' i' ↔ x < x' ∨ (x = x' ∧ i ≤ i') := by
  rw [place_le_iff (by omega) hx hx', Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hi',
    Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi']
  omega

/-- Copy-major `R0`'s chain `e`: the tuples with gap `2 e` or `2 e + 1`, in every copy. -/
def chainC0 (M w m : ℕ) (e : Fin (w - 1)) : Finset (ℕ × ℕ) :=
  ((range (w * w) ×ˢ range 2) ×ˢ range m).image
    (fun p => (placeC M (p.1.1 * (w + 1)) p.2, placeC M (p.1.1 + (2 * e.val + p.1.2)) p.2))

/-- Copy-major, R9's forward `R0` is exactly `w - 1` wide. -/
theorem width_major_r0 {M w m : ℕ} (hw : 2 ≤ w) (hm : 0 < m) (hM : w * w * (w + 1) ≤ M) :
    width (major M m (r0 w)) = w - 1 := by
  apply le_antisymm
  · refine width_le ⟨chainC0 M w m, fun p hp => ?_, fun e p hp q hq => ?_⟩
    · obtain ⟨⟨⟨x, y⟩, i⟩, hx, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hxy, hi⟩ := Finset.mem_product.mp hx
      obtain ⟨c, hc, d, hd, rfl, rfl⟩ := mem_r0.mp hxy
      refine Finset.mem_biUnion.mpr ⟨⟨d / 2, by omega⟩, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨((c, d % 2), i), ?_, ?_⟩⟩
      · simp only [Finset.mem_product, Finset.mem_range]
        exact ⟨⟨hc, Nat.mod_lt _ (by norm_num)⟩, Finset.mem_range.mp hi⟩
      · dsimp only
        congr 2
        omega
    · obtain ⟨⟨⟨c, t⟩, i⟩, hx, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨⟨⟨c', t'⟩, i'⟩, hx', rfl⟩ := Finset.mem_image.mp hq
      simp only [Finset.mem_product, Finset.mem_range] at hx hx'
      have he := e.isLt
      have v1 := r0_lt hw (mem_r0.mpr ⟨c, hx.1.1, 2 * e.val + t, by omega, rfl, rfl⟩)
      have v2 := r0_lt hw (mem_r0.mpr ⟨c', hx'.1.1, 2 * e.val + t', by omega, rfl, rfl⟩)
      unfold Comparable
      dsimp only
      rw [placeC_le_iff (by omega) (by omega), placeC_le_iff (by omega) (by omega),
        placeC_le_iff (by omega) (by omega), placeC_le_iff (by omega) (by omega),
        scale_le_iff, scale_le_iff]
      omega
  · have hL : w - 1 ≤ w * w := le_trans (Nat.sub_le w 1) (Nat.le_mul_self w)
    refine Bipartite.le_of_antichain (coveredBy_width _)
      (fun j : Fin (w - 1) => (placeC M (j.val * (w + 1)) 0,
        placeC M (j.val + (2 * (w - 1) - 1 - 2 * j.val)) 0))
      (fun j => Finset.mem_image.mpr ⟨((j.val * (w + 1), j.val + (2 * (w - 1) - 1 - 2 * j.val)),
        0), Finset.mem_product.mpr ⟨mem_r0.mpr ⟨j.val, by have := j.isLt; omega, _,
          by have := j.isLt; omega, rfl, rfl⟩, Finset.mem_range.mpr hm⟩, rfl⟩)
      (fun j j' h => ?_)
    have hj := j.isLt
    have hj' := j'.isLt
    unfold Comparable placeC at h
    dsimp only at h
    simp only [zero_mul, zero_add, scale_le_iff] at h
    apply Fin.ext
    omega

/-- Interleaved `R0`'s chain `d`: the tuples with gap `d`, in every copy. -/
def chainI0 (M s w m : ℕ) (d : Fin (2 * (w - 1))) : Finset (ℕ × ℕ) :=
  (range (w * w) ×ˢ range m).image
    (fun p => (place M s (p.1 * (w + 1)) p.2, place M s (p.1 + d.val) p.2))

/-- Interleaved, from two copies on, R9's forward `R0` is exactly `2 (w - 1)` wide: twice its
copy-major width. -/
theorem width_inter_r0 {M s w m : ℕ} (hw : 2 ≤ w) (hs : 2 ≤ s) (hm : 2 ≤ m)
    (hM : w * w * (w + 1) ≤ M) : width (inter M s m (r0 w)) = 2 * (w - 1) := by
  apply le_antisymm
  · refine width_le ⟨chainI0 M s w m, fun p hp => ?_, fun d p hp q hq => ?_⟩
    · obtain ⟨⟨⟨x, y⟩, i⟩, hx, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hxy, hi⟩ := Finset.mem_product.mp hx
      obtain ⟨c, hc, d, hd, rfl, rfl⟩ := mem_r0.mp hxy
      exact Finset.mem_biUnion.mpr ⟨⟨d, hd⟩, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨(c, i), Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr hc, hi⟩, rfl⟩⟩
    · obtain ⟨⟨c, i⟩, hx, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨⟨c', i'⟩, hx', rfl⟩ := Finset.mem_image.mp hq
      simp only [Finset.mem_product, Finset.mem_range] at hx hx'
      have hd := d.isLt
      have v1 := r0_lt hw (mem_r0.mpr ⟨c, hx.1, d.val, hd, rfl, rfl⟩)
      have v2 := r0_lt hw (mem_r0.mpr ⟨c', hx'.1, d.val, hd, rfl, rfl⟩)
      unfold Comparable
      dsimp only
      rw [place_le_iff (by omega) (by omega) (by omega), place_le_iff (by omega) (by omega)
        (by omega), place_le_iff (by omega) (by omega) (by omega),
        place_le_iff (by omega) (by omega) (by omega), scale_lt_iff, scale_lt_iff]
      have e1 : c * (w + 1) = c' * (w + 1) ↔ c = c' := Nat.mul_left_inj (by omega)
      rw [e1, show c' * (w + 1) = c * (w + 1) ↔ c' = c from Nat.mul_left_inj (by omega)]
      omega
  · have hL : 2 * (w - 1) ≤ 2 * (w * w) :=
      Nat.mul_le_mul_left 2 (le_trans (Nat.sub_le w 1) (Nat.le_mul_self w))
    refine Bipartite.le_of_antichain (coveredBy_width _)
      (fun j : Fin (2 * (w - 1)) => (place M s ((j.val / 2) * (w + 1)) (j.val % 2),
        place M s (j.val / 2 + (2 * (w - 1) - 1 - j.val)) (j.val % 2)))
      (fun j => Finset.mem_image.mpr ⟨(((j.val / 2) * (w + 1),
        j.val / 2 + (2 * (w - 1) - 1 - j.val)), j.val % 2), Finset.mem_product.mpr
          ⟨mem_r0.mpr ⟨j.val / 2, by have := j.isLt; omega, _, by have := j.isLt; omega,
            rfl, rfl⟩, Finset.mem_range.mpr (by omega)⟩, rfl⟩)
      (fun j j' h => ?_)
    have hj := j.isLt
    have hj' := j'.isLt
    have v1 := r0_lt hw (mem_r0.mpr ⟨j.val / 2, by omega, 2 * (w - 1) - 1 - j.val, by omega,
      rfl, rfl⟩)
    have v2 := r0_lt hw (mem_r0.mpr ⟨j'.val / 2, by omega, 2 * (w - 1) - 1 - j'.val, by omega,
      rfl, rfl⟩)
    unfold Comparable at h
    dsimp only at h v1 v2
    rw [place0_le_iff (by omega) (by omega) (by omega) (by omega),
      place0_le_iff (by omega) (by omega) (by omega) (by omega),
      place0_le_iff (by omega) (by omega) (by omega) (by omega),
      place0_le_iff (by omega) (by omega) (by omega) (by omega),
      scale_lt_iff, scale_lt_iff] at h
    have e1 : j.val / 2 * (w + 1) = j'.val / 2 * (w + 1) ↔ j.val / 2 = j'.val / 2 :=
      Nat.mul_left_inj (by omega)
    have e2 : j'.val / 2 * (w + 1) = j.val / 2 * (w + 1) ↔ j'.val / 2 = j.val / 2 :=
      Nat.mul_left_inj (by omega)
    rw [e1, e2] at h
    apply Fin.ext
    omega

/-- R9's band: each value's run has `2 (w - 1)` first steps. -/
def band (w : ℕ) : ℕ := 2 * (w - 1)

/-- R9's two-step values: `w` for each subset of `w` with two or more members. -/
def kc (w : ℕ) : ℕ := w * (2 ^ w - w - 1)

/-- The two-step values per block: `kc / band`, rounded up. -/
def part (w : ℕ) : ℕ := (kc w + band w - 1) / band w

/-- R9's first steps: `w^2 + 2 (w - 1) - 1`. -/
def y1c (w : ℕ) : ℕ := w * w + 2 * w - 3

/-- `⌈(w + 3) / 2⌉`: the first steps over the band, rounded up. -/
def G (w : ℕ) : ℕ := (w + 4) / 2

/-- R9's forward block's `R1`: first step `k` to block `k % band` of the two-step values. -/
def r1 (w : ℕ) : Finset (ℕ × ℕ) :=
  (range (y1c w) ×ˢ range (kc w)).filter
    (fun p => (p.1 % band w) * part w ≤ p.2 ∧ p.2 < (p.1 % band w + 1) * part w)

lemma mem_r1 {w k y : ℕ} : (k, y) ∈ r1 w ↔ k < y1c w ∧ y < kc w ∧
    (k % band w) * part w ≤ y ∧ y < (k % band w + 1) * part w := by
  unfold r1
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  tauto

/-- From `w = 3` on: the first steps fill `G` runs of the band and not `G - 1`, `G` stays below the
band, a block holds `w` two-step values, and `G` blocks fit among the two-step values. -/
lemma consts {w : ℕ} (hw : 3 ≤ w) : y1c w ≤ G w * band w ∧ (G w - 1) * band w < y1c w ∧
    G w + 1 ≤ band w ∧ w ≤ part w ∧ G w * part w ≤ kc w := by
  obtain ⟨n, rfl⟩ : ∃ n, w = n + 3 := ⟨w - 3, by omega⟩
  have hP : 8 * n + 8 ≤ 2 ^ (n + 3) := by
    have := Nat.lt_two_pow_self (n := n)
    rw [pow_add]
    norm_num
    omega
  set P := 2 ^ (n + 3) with hPdef
  have hK : kc (n + 3) + (n + 3) * (n + 4) = (n + 3) * P := by
    unfold kc
    rw [← hPdef, ← Nat.mul_add]
    congr 1
    omega
  set K := kc (n + 3) with hKdef
  have hband : band (n + 3) = 2 * n + 4 := by unfold band; omega
  have hy : y1c (n + 3) = n * n + 8 * n + 12 := by unfold y1c; ring_nf; omega
  set g := G (n + 3) with hgdef
  have hg : n + 6 ≤ 2 * g ∧ 2 * g ≤ n + 7 := by
    rw [hgdef]
    unfold G
    omega
  have hKlow : (n + 3) * (7 * n + 4) ≤ K := by nlinarith
  have hpart : part (n + 3) = (K + 2 * n + 3) / (2 * n + 4) := by
    unfold part
    rw [← hKdef, hband]
    congr 1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hy, hband]
    nlinarith
  · rw [hy, hband]
    obtain ⟨g', hg'⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    rw [hg', Nat.add_sub_cancel]
    nlinarith
  · rw [hband]
    omega
  · rw [hpart, Nat.le_div_iff_mul_le (by omega)]
    nlinarith
  · have hdiv : part (n + 3) * (2 * n + 4) ≤ K + 2 * n + 3 := by
      rw [hpart]
      exact Nat.div_mul_le_self _ _
    have hg2 : g * (2 * n + 3) ≤ K := by nlinarith
    obtain ⟨e, he⟩ : ∃ e, 2 * n + 4 = e + g := ⟨2 * n + 4 - g, by omega⟩
    have he1 : 1 ≤ e := by omega
    have key : g * part (n + 3) * (2 * n + 4) ≤ K * (2 * n + 4) := by
      calc g * part (n + 3) * (2 * n + 4) = g * (part (n + 3) * (2 * n + 4)) := by ring
        _ ≤ g * (K + 2 * n + 3) := Nat.mul_le_mul_left g hdiv
        _ ≤ K * (2 * n + 4) := by rw [he]; nlinarith
    exact Nat.le_of_mul_le_mul_right key (by omega)

/-- Two tuples of `R1` from the same run of the band are comparable: their blocks rise with the
first step. -/
lemma comparable_r1 {w k k' y y' : ℕ} (hw : 3 ≤ w) (h : (k, y) ∈ r1 w) (h' : (k', y') ∈ r1 w)
    (hg : k / band w = k' / band w) : Comparable (k, y) (k', y') := by
  have hb : 0 < band w := by unfold band; omega
  obtain ⟨-, -, h1, h2⟩ := mem_r1.mp h
  obtain ⟨-, -, h1', h2'⟩ := mem_r1.mp h'
  have e := Nat.div_add_mod k (band w)
  have e' := Nat.div_add_mod k' (band w)
  unfold Comparable
  dsimp only
  rcases lt_trichotomy k k' with hk | rfl | hk
  · have hr : k % band w + 1 ≤ k' % band w := by rw [hg] at e; omega
    have := Nat.mul_le_mul_right (part w) hr
    exact Or.inl ⟨hk.le, by omega⟩
  · rcases le_total y y' with hy | hy
    · exact Or.inl ⟨le_rfl, hy⟩
    · exact Or.inr ⟨le_rfl, hy⟩
  · have hr : k' % band w + 1 ≤ k % band w := by rw [hg] at e; omega
    have := Nat.mul_le_mul_right (part w) hr
    exact Or.inr ⟨hk.le, by omega⟩

/-- The `G` first steps of the antichain, one per run: `a band + (G - 1 - a)`, in block
`G - 1 - a`. -/
lemma anti_mem {w a i : ℕ} (hw : 3 ≤ w) (ha : a < G w) (hi : i < part w) :
    (a * band w + (G w - 1 - a), (G w - 1 - a) * part w + i) ∈ r1 w := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := consts hw
  have hb : 0 < band w := by omega
  have hmod : (a * band w + (G w - 1 - a)) % band w = G w - 1 - a := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  rw [mem_r1, hmod]
  refine ⟨?_, ?_, by omega, ?_⟩
  · have h1 : a * band w ≤ (G w - 1) * band w := Nat.mul_le_mul_right _ (by omega)
    have h2 : G w - 1 - a ≤ (G w - 1 - a) * band w := Nat.le_mul_of_pos_right _ hb
    have h3 : (G w - 1 - a) * band w + a * band w = (G w - 1) * band w := by
      rw [← Nat.add_mul]
      congr 1
      omega
    omega
  · have h1 : (G w - 1 - a + 1) * part w ≤ G w * part w := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, one_mul] at h1
    omega
  · rw [Nat.add_mul, one_mul]
    omega

/-- Copy-major `R1`'s chain `a`: the tuples of run `a` of the band, in every copy. -/
def chainC1 (M w m : ℕ) (a : Fin (G w)) : Finset (ℕ × ℕ) :=
  (((r1 w).filter (fun t => t.1 / band w = a.val)) ×ˢ range m).image
    (fun p => (placeC M p.1.1 p.2, placeC M p.1.2 p.2))

/-- Copy-major, R9's forward `R1` is exactly `⌈(w + 3) / 2⌉` wide. -/
theorem width_major_r1 {M w m : ℕ} (hw : 3 ≤ w) (hm : 0 < m) (hMy : y1c w ≤ M)
    (hMk : kc w ≤ M) : width (major M m (r1 w)) = G w := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := consts hw
  have hb : 0 < band w := by omega
  apply le_antisymm
  · refine width_le ⟨chainC1 M w m, fun p hp => ?_, fun a p hp q hq => ?_⟩
    · obtain ⟨⟨⟨k, y⟩, i⟩, hx, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hky, hi⟩ := Finset.mem_product.mp hx
      have hk := (mem_r1.mp hky).1
      have hka : k / band w < G w := by
        rw [Nat.div_lt_iff_lt_mul hb]
        omega
      exact Finset.mem_biUnion.mpr ⟨⟨k / band w, hka⟩, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨((k, y), i), Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨hky, rfl⟩, hi⟩, rfl⟩⟩
    · obtain ⟨⟨⟨k, y⟩, i⟩, hx, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨⟨⟨k', y'⟩, i'⟩, hx', rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hf, hi⟩ := Finset.mem_product.mp hx
      obtain ⟨hf', hi'⟩ := Finset.mem_product.mp hx'
      obtain ⟨hky, hka⟩ := Finset.mem_filter.mp hf
      obtain ⟨hky', hka'⟩ := Finset.mem_filter.mp hf'
      have m1 := mem_r1.mp hky
      have m2 := mem_r1.mp hky'
      have hc := comparable_r1 hw hky hky' (hka.trans hka'.symm)
      unfold Comparable at hc ⊢
      dsimp only at hc ⊢
      rw [placeC_le_iff (by omega) (by omega), placeC_le_iff (by omega) (by omega),
        placeC_le_iff (by omega) (by omega), placeC_le_iff (by omega) (by omega)]
      rcases lt_trichotomy i i' with h | rfl | h
      · exact Or.inl ⟨Or.inl h, Or.inl h⟩
      · rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨Or.inr ⟨rfl, h1⟩, Or.inr ⟨rfl, h2⟩⟩
        · exact Or.inr ⟨Or.inr ⟨rfl, h1⟩, Or.inr ⟨rfl, h2⟩⟩
      · exact Or.inr ⟨Or.inl h, Or.inl h⟩
  · refine Bipartite.le_of_antichain (coveredBy_width _)
      (fun a : Fin (G w) => (placeC M (a.val * band w + (G w - 1 - a.val)) 0,
        placeC M ((G w - 1 - a.val) * part w + 0) 0))
      (fun a => Finset.mem_image.mpr ⟨((a.val * band w + (G w - 1 - a.val),
        (G w - 1 - a.val) * part w + 0), 0), Finset.mem_product.mpr
          ⟨anti_mem hw a.isLt (by omega), Finset.mem_range.mpr hm⟩, rfl⟩)
      (fun a a' h => ?_)
    have ha := a.isLt
    have ha' := a'.isLt
    unfold Comparable placeC at h
    dsimp only at h
    simp only [zero_mul, zero_add, Nat.add_zero] at h
    apply Fin.ext
    rcases lt_trichotomy a.val a'.val with hlt | heq | hlt
    · have h1 : a.val * band w + band w ≤ a'.val * band w := by
        have := Nat.mul_le_mul_right (band w) (show a.val + 1 ≤ a'.val by omega)
        rwa [Nat.add_mul, one_mul] at this
      have h2 : (G w - 1 - a'.val + 1) * part w ≤ (G w - 1 - a.val) * part w :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at h2
      omega
    · exact heq
    · have h1 : a'.val * band w + band w ≤ a.val * band w := by
        have := Nat.mul_le_mul_right (band w) (show a'.val + 1 ≤ a.val by omega)
        rwa [Nat.add_mul, one_mul] at this
      have h2 : (G w - 1 - a.val + 1) * part w ≤ (G w - 1 - a'.val) * part w :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at h2
      omega

/-- Interleaved `R1`'s chain `(t, a)`: the tuples of run `a` of the band in the copies `i` with
`i % s = t`, one copy per block. -/
def chainI1 (M s w m : ℕ) (j : Fin (s * G w)) : Finset (ℕ × ℕ) :=
  (((r1 w).filter (fun t => t.1 / band w = (finProdFinEquiv.symm j).2.val)) ×ˢ
    (range m).filter (fun i => i % s = (finProdFinEquiv.symm j).1.val)).image
      (fun p => (place M s p.1.1 p.2, place M s p.1.2 p.2))

/-- Interleaved in blocks of `s` copies, `s ≤ part`, R9's forward `R1` is exactly `s` times as
wide: `s ⌈(w + 3) / 2⌉`. -/
theorem width_inter_r1 {M s w m : ℕ} (hw : 3 ≤ w) (hs : 1 ≤ s) (hsp : s ≤ part w) (hm : s ≤ m)
    (hMy : y1c w ≤ M) (hMk : kc w ≤ M) : width (inter M s m (r1 w)) = s * G w := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := consts hw
  have hb : 0 < band w := by omega
  apply le_antisymm
  · refine width_le ⟨chainI1 M s w m, fun p hp => ?_, fun j p hp q hq => ?_⟩
    · obtain ⟨⟨⟨k, y⟩, i⟩, hx, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hky, hi⟩ := Finset.mem_product.mp hx
      have hk := (mem_r1.mp hky).1
      have hka : k / band w < G w := by
        rw [Nat.div_lt_iff_lt_mul hb]
        omega
      refine Finset.mem_biUnion.mpr ⟨finProdFinEquiv (⟨i % s, Nat.mod_lt _ (by omega)⟩,
        ⟨k / band w, hka⟩), Finset.mem_univ _, ?_⟩
      unfold chainI1
      rw [Equiv.symm_apply_apply]
      exact Finset.mem_image.mpr ⟨((k, y), i), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨hky, rfl⟩, Finset.mem_filter.mpr ⟨hi, rfl⟩⟩, rfl⟩
    · unfold chainI1 at hp hq
      obtain ⟨⟨⟨k, y⟩, i⟩, hx, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨⟨⟨k', y'⟩, i'⟩, hx', rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hf, hi⟩ := Finset.mem_product.mp hx
      obtain ⟨hf', hi'⟩ := Finset.mem_product.mp hx'
      obtain ⟨hky, hka⟩ := Finset.mem_filter.mp hf
      obtain ⟨hky', hka'⟩ := Finset.mem_filter.mp hf'
      obtain ⟨-, ht⟩ := Finset.mem_filter.mp hi
      obtain ⟨-, ht'⟩ := Finset.mem_filter.mp hi'
      have m1 := mem_r1.mp hky
      have m2 := mem_r1.mp hky'
      have hc := comparable_r1 hw hky hky' (hka.trans hka'.symm)
      have hres : i % s = i' % s := ht.trans ht'.symm
      unfold Comparable at hc ⊢
      dsimp only at hc ⊢
      rw [place_le_iff (by omega) (by omega) (by omega),
        place_le_iff (by omega) (by omega) (by omega),
        place_le_iff (by omega) (by omega) (by omega),
        place_le_iff (by omega) (by omega) (by omega)]
      rcases lt_trichotomy (i / s) (i' / s) with h | h | h
      · exact Or.inl ⟨Or.inl h, Or.inl h⟩
      · rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨Or.inr ⟨h, by omega⟩, Or.inr ⟨h, by omega⟩⟩
        · exact Or.inr ⟨Or.inr ⟨h.symm, by omega⟩, Or.inr ⟨h.symm, by omega⟩⟩
      · exact Or.inr ⟨Or.inl h, Or.inl h⟩
  · rw [Nat.mul_comm]
    refine Bipartite.le_of_antichain (coveredBy_width _)
      (fun j : Fin (G w * s) => (place M s ((finProdFinEquiv.symm j).1.val * band w +
          (G w - 1 - (finProdFinEquiv.symm j).1.val)) (finProdFinEquiv.symm j).2.val,
        place M s ((G w - 1 - (finProdFinEquiv.symm j).1.val) * part w +
          (s - 1 - (finProdFinEquiv.symm j).2.val)) (finProdFinEquiv.symm j).2.val))
      (fun j => Finset.mem_image.mpr ⟨(((finProdFinEquiv.symm j).1.val * band w +
          (G w - 1 - (finProdFinEquiv.symm j).1.val), (G w - 1 - (finProdFinEquiv.symm j).1.val) *
          part w + (s - 1 - (finProdFinEquiv.symm j).2.val)), (finProdFinEquiv.symm j).2.val),
        Finset.mem_product.mpr ⟨anti_mem hw (finProdFinEquiv.symm j).1.isLt (by omega),
          Finset.mem_range.mpr (by have := (finProdFinEquiv.symm j).2.isLt; omega)⟩, rfl⟩)
      (fun j j' h => ?_)
    have key : ∀ (a a' : Fin (G w)) (i i' : Fin s),
        Comparable (place M s (a.val * band w + (G w - 1 - a.val)) i.val,
          place M s ((G w - 1 - a.val) * part w + (s - 1 - i.val)) i.val)
          (place M s (a'.val * band w + (G w - 1 - a'.val)) i'.val,
          place M s ((G w - 1 - a'.val) * part w + (s - 1 - i'.val)) i'.val) →
        a = a' ∧ i = i' := by
      intro a a' i i' hc
      have ha := a.isLt
      have ha' := a'.isLt
      have hi := i.isLt
      have hi' := i'.isLt
      have m1 := mem_r1.mp (anti_mem hw ha (show s - 1 - i.val < part w by omega))
      have m2 := mem_r1.mp (anti_mem hw ha' (show s - 1 - i'.val < part w by omega))
      unfold Comparable at hc
      dsimp only at hc
      rw [place0_le_iff (by omega) (by omega) (by omega) (by omega),
        place0_le_iff (by omega) (by omega) (by omega) (by omega),
        place0_le_iff (by omega) (by omega) (by omega) (by omega),
        place0_le_iff (by omega) (by omega) (by omega) (by omega)] at hc
      rcases lt_trichotomy a.val a'.val with hlt | heq | hlt
      · exfalso
        have h1 : a.val * band w + band w ≤ a'.val * band w := by
          have := Nat.mul_le_mul_right (band w) (show a.val + 1 ≤ a'.val by omega)
          rwa [Nat.add_mul, one_mul] at this
        have h2 : (G w - 1 - a'.val + 1) * part w ≤ (G w - 1 - a.val) * part w :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h2
        omega
      · have heq' : a = a' := Fin.ext heq
        subst heq'
        exact ⟨rfl, Fin.ext (by omega)⟩
      · exfalso
        have h1 : a'.val * band w + band w ≤ a.val * band w := by
          have := Nat.mul_le_mul_right (band w) (show a'.val + 1 ≤ a.val by omega)
          rwa [Nat.add_mul, one_mul] at this
        have h2 : (G w - 1 - a.val + 1) * part w ≤ (G w - 1 - a'.val) * part w :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h2
        omega
    have hk := key (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j').1
      (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j').2 h
    exact finProdFinEquiv.symm.injective (Prod.ext hk.1 hk.2)

/-- The probe's block size for `w^2` copies, `isqrt (w^2 - 1) + 1`, is `w`. -/
lemma probe_s {w : ℕ} (hw : 1 ≤ w) : Nat.sqrt (w * w - 1) + 1 = w := by
  have h : w - 1 = Nat.sqrt (w * w - 1) := by
    rw [Nat.eq_sqrt]
    constructor
    · have : (w - 1) * (w - 1) + 1 ≤ w * w := by
        obtain ⟨n, rfl⟩ : ∃ n, w = n + 1 := ⟨w - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        nlinarith
      omega
    · have : w - 1 + 1 = w := by omega
      rw [this]
      have : 1 ≤ w * w := Nat.one_le_iff_ne_zero.mpr (by positivity)
      omega
  omega

/-- The pooled design of `w^2` copies in blocks of `w`, `w ≥ 3`: `R0` is `w - 1` wide copy-major
and `2 (w - 1)` interleaved, `R1` is `⌈(w + 3) / 2⌉` wide copy-major and `w` times that
interleaved. -/
theorem pooled_widths {M w : ℕ} (hw : 3 ≤ w) (hM0 : w * w * (w + 1) ≤ M) (hMy : y1c w ≤ M)
    (hMk : kc w ≤ M) :
    width (major M (w * w) (r0 w)) = w - 1 ∧ width (inter M w (w * w) (r0 w)) = 2 * (w - 1) ∧
      width (major M (w * w) (r1 w)) = G w ∧ width (inter M w (w * w) (r1 w)) = w * G w := by
  have hww : w ≤ w * w := Nat.le_mul_self w
  exact ⟨width_major_r0 (by omega) (by positivity) hM0,
    width_inter_r0 (by omega) (by omega) (by omega) hM0,
    width_major_r1 hw (by positivity) hMy hMk,
    width_inter_r1 hw (by omega) (consts hw).2.2.2.1 hww hMy hMk⟩

/-- The probe's table (`poolwidth`, values `10^6` apart): at `w = 3, 4, 5`, `R0` is `2, 3, 4` wide
copy-major and `4, 6, 8` interleaved, `R1` is `3, 4, 4` wide copy-major and `9, 16, 20`
interleaved. -/
theorem poolwidth_table :
    (width (major (10 ^ 6) 9 (r0 3)) = 2 ∧ width (inter (10 ^ 6) 3 9 (r0 3)) = 4 ∧
      width (major (10 ^ 6) 9 (r1 3)) = 3 ∧ width (inter (10 ^ 6) 3 9 (r1 3)) = 9) ∧
    (width (major (10 ^ 6) 16 (r0 4)) = 3 ∧ width (inter (10 ^ 6) 4 16 (r0 4)) = 6 ∧
      width (major (10 ^ 6) 16 (r1 4)) = 4 ∧ width (inter (10 ^ 6) 4 16 (r1 4)) = 16) ∧
    (width (major (10 ^ 6) 25 (r0 5)) = 4 ∧ width (inter (10 ^ 6) 5 25 (r0 5)) = 8 ∧
      width (major (10 ^ 6) 25 (r1 5)) = 4 ∧ width (inter (10 ^ 6) 5 25 (r1 5)) = 20) := by
  have h3 := pooled_widths (M := 10 ^ 6) (w := 3) le_rfl (by norm_num)
    (by norm_num [y1c]) (by norm_num [kc])
  have h4 := pooled_widths (M := 10 ^ 6) (w := 4) (by norm_num) (by norm_num)
    (by norm_num [y1c]) (by norm_num [kc])
  have h5 := pooled_widths (M := 10 ^ 6) (w := 5) (by norm_num) (by norm_num)
    (by norm_num [y1c]) (by norm_num [kc])
  norm_num [G] at h3 h4 h5
  exact ⟨h3, h4, h5⟩

end PooledForward

end BaseMonoidLattice
