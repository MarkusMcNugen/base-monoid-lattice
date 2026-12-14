/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.ClusterRows
public import BaseMonoidLattice.LemmaT

/-!
# Lemma T is attained up to a constant

`docs/MULTI_BASE_LATTICE.md`, after Lemma T: the bound `|P| |Q| ≤ 2 w^2 (|Y1| + |Q|)` is attained
up to a constant, R9's family holding half of it and the held family nearly all as `|Q|` grows
like `w 2^w`. On R9's family as `ClusterRows.lean` states it, with `W = 2 k + 1` chains, all
`(2 k)^2` holders reach all `2 k 2^k` two-step values through first steps fat at the holder
(`cluster_frontier`), over the `(2 k)^2 + 2 k - 1` first steps of their bands (`cluster_Y1`,
`cluster_cards`), so `|P| |Q| / (2 W^2 (|Y1| + |Q|))` tends to `1 / 2` (`tendsto_cluster`). The
held family's first two relations (`held0`, `held1`, as `held_instance` builds them) keep width
`w`: a value's band of `2 (w - 1)` first steps lies on `w - 1` zig-zag chains beside the padding
chain, and `R1`'s `w` laps are chains (`held_chain0`, `held_chain1`). All its `2 w (w - 2)`
values reach all `w (2^w - w - 1)` two-step values through first steps fat at the value
(`held_frontier`), over `2 w (w - 2) + 2 (w - 1) - 1` first steps (`held_Y1`, `held_cards`), and
`|P| |Q| / (2 w^2 (|Y1| + |Q|))` tends to `1` (`tendsto_held`). Lemma T's bound holds on both
(`cluster_lemmaT`, `held_lemmaT`).
-/

@[expose] public section

open Finset Filter Topology

namespace BaseMonoidLattice

namespace LemmaTAttained

/-- Every residue modulo `b` meets every band of `b` consecutive values. -/
lemma exists_res {b s : ℕ} (hs : s < b) (m : ℕ) : ∃ d < b, (m + d) % b = s := by
  have hm := Nat.div_add_mod' m b
  have hr := Nat.mod_lt m (by omega : 0 < b)
  by_cases hsr : m % b ≤ s
  · refine ⟨s - m % b, by omega, ?_⟩
    have : m + (s - m % b) = m / b * b + s := by omega
    rw [this, radix_mod hs]
  · refine ⟨s + b - m % b, by omega, ?_⟩
    have e : (m / b + 1) * b = m / b * b + b := by ring
    have : m + (s + b - m % b) = (m / b + 1) * b + s := by omega
    rw [this, radix_mod hs]

/-- `n / 2^n` tends to `0`. -/
lemma tendsto_div_two_pow : Tendsto (fun n : ℕ => (n : ℝ) / 2 ^ n) atTop (𝓝 0) := by
  simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)

/-- `c n / 2^n` tends to `0`. -/
lemma tendsto_const_mul_div_two_pow (c : ℝ) :
    Tendsto (fun n : ℕ => c * ((n : ℝ) / 2 ^ n)) atTop (𝓝 0) := by
  simpa using tendsto_div_two_pow.const_mul c

/-- `1 / (2 n + 1)` tends to `0`. -/
lemma tendsto_inv_two_mul_add_one :
    Tendsto (fun n : ℕ => (1 : ℝ) / (2 * n + 1)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun n => ?_) (fun n => ?_)
  · dsimp only
    positivity
  · dsimp only
    apply one_div_le_one_div_of_le (by positivity)
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith

/-! ### R9's family -/

section Cluster

open ClusterRows

/-- R9's values sharing the two-step frontier: its holders. -/
def clusterP (k : ℕ) : Finset ℕ := (range (H k)).image (fun m => m * (2 * k + 1))

/-- A holder's first steps: its band. -/
def clusterY1v (k v : ℕ) : Finset ℕ := (range (2 * k)).image (fun c => v / (2 * k + 1) + c)

/-- The first steps of all bands. -/
def clusterY1 (k : ℕ) : Finset ℕ := range (H k + 2 * k - 1)

/-- The two-step values. -/
def clusterQ (k : ℕ) : Finset ℕ := range (2 * k * 2 ^ k)

/-- `R1`'s chain classes, by lap. -/
def clusterChains1 (k : ℕ) (i : Fin (2 * k + 1)) : Finset (ℕ × ℕ) :=
  (rel k 1).filter (fun t => ch k 1 t = i)

lemma cluster_chain0 (k : ℕ) (i : Fin (2 * k + 1)) :
    IsChain' ((rel k 0).filter (fun t => ch k 0 t = i)) := by
  intro t ht t' ht'
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ht
  obtain ⟨h1', h2'⟩ := Finset.mem_filter.mp ht'
  exact ch_chain k 0 (by norm_num) t h1 t' h1' (h2.trans h2'.symm)

lemma cluster_chain1 (k : ℕ) (i : Fin (2 * k + 1)) : IsChain' (clusterChains1 k i) := by
  intro t ht t' ht'
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ht
  obtain ⟨h1', h2'⟩ := Finset.mem_filter.mp ht'
  exact ch_chain k 1 (by norm_num) t h1 t' h1' (h2.trans h2'.symm)

lemma cluster_cover1 (k : ℕ) : rel k 1 ⊆ Finset.univ.biUnion (clusterChains1 k) := by
  intro t ht
  exact Finset.mem_biUnion.mpr ⟨ch k 1 t, Finset.mem_univ _, Finset.mem_filter.mpr ⟨ht, rfl⟩⟩

/-- R9's holders share their two-step frontier: every first step of a holder's band is fat at
the holder, every band lies among the first steps, and every holder reaches every two-step
value. -/
theorem cluster_frontier {k : ℕ} (hk : 1 ≤ k) :
    (∀ v ∈ clusterP k, ∀ y ∈ clusterY1v k v, (v, y) ∈ rel k 0 ∧
      ∃ y', y' ≠ y ∧ (v, y') ∈ rel k 0 ∧ ch k 0 (v, y') = ch k 0 (v, y)) ∧
    (∀ v ∈ clusterP k, clusterY1v k v ⊆ clusterY1 k) ∧
    (∀ v ∈ clusterP k, ∀ q ∈ clusterQ k, ∃ y ∈ clusterY1v k v, (y, q) ∈ rel k 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv y hy
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_range] at hm hc
    have hmd : m * (2 * k + 1) / (2 * k + 1) = m := Nat.mul_div_cancel _ (by omega)
    rw [hmd]
    have hc' : (if c = 0 then 1 else 0) < 2 * k := by split_ifs <;> omega
    refine ⟨mem_rel0.mpr (Or.inl ⟨m, c, ⟨hm, hc⟩, rfl⟩), m + (if c = 0 then 1 else 0),
      by split_ifs <;> omega, mem_rel0.mpr (Or.inl ⟨m, _, ⟨hm, hc'⟩, rfl⟩), ?_⟩
    rw [ch0 hm hc', ch0 hm hc]
  · intro v hv y hy
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_range] at hm hc
    have hmd : m * (2 * k + 1) / (2 * k + 1) = m := Nat.mul_div_cancel _ (by omega)
    rw [hmd, clusterY1, Finset.mem_range]
    omega
  · intro v hv q hq
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hv
    rw [Finset.mem_range] at hm
    rw [clusterQ, Finset.mem_range] at hq
    have hp2 : 0 < 2 ^ k := Nat.two_pow_pos k
    have hs : q / 2 ^ k < 2 * k := (Nat.div_lt_iff_lt_mul hp2).mpr hq
    obtain ⟨c, hc, hcs⟩ := exists_res hs m
    have hmd : m * (2 * k + 1) / (2 * k + 1) = m := Nat.mul_div_cancel _ (by omega)
    refine ⟨m + c, ?_, ?_⟩
    · rw [clusterY1v, hmd]
      exact Finset.mem_image.mpr ⟨c, Finset.mem_range.mpr hc, rfl⟩
    · refine mem_rel1.mpr ⟨m + c, q % 2 ^ k, ⟨by unfold P0; omega, Nat.mod_lt _ hp2⟩, ?_⟩
      rw [hcs, Nat.div_add_mod' q (2 ^ k)]

/-- The first steps are exactly the holders' bands. -/
theorem cluster_Y1 {k : ℕ} (hk : 1 ≤ k) : (clusterP k).biUnion (clusterY1v k) = clusterY1 k := by
  ext y
  rw [Finset.mem_biUnion, clusterY1, Finset.mem_range]
  have hH : 1 ≤ H k := by unfold H; nlinarith
  constructor
  · rintro ⟨v, hv, hy⟩
    have := (cluster_frontier hk).2.1 v hv hy
    rwa [clusterY1, Finset.mem_range] at this
  · intro hy
    refine ⟨min y (H k - 1) * (2 * k + 1), Finset.mem_image.mpr ⟨min y (H k - 1),
      Finset.mem_range.mpr (by omega), rfl⟩, ?_⟩
    have hmd : min y (H k - 1) * (2 * k + 1) / (2 * k + 1) = min y (H k - 1) :=
      Nat.mul_div_cancel _ (by omega)
    rw [clusterY1v, hmd]
    exact Finset.mem_image.mpr ⟨y - min y (H k - 1), Finset.mem_range.mpr (by omega),
      by omega⟩

/-- `|P| = (2 k)^2`, `|Q| = 2 k 2^k`, `|Y1| = (2 k)^2 + 2 k - 1`. -/
theorem cluster_cards (k : ℕ) :
    (clusterP k).card = 2 * k * (2 * k) ∧ (clusterQ k).card = 2 * k * 2 ^ k ∧
      (clusterY1 k).card = 2 * k * (2 * k) + 2 * k - 1 := by
  refine ⟨?_, by simp [clusterQ], by simp [clusterY1, H]⟩
  rw [clusterP, Finset.card_image_of_injective, Finset.card_range]
  · rfl
  · intro a b h
    exact Nat.eq_of_mul_eq_mul_right (by omega) h

/-- Lemma T's bound on R9's family, with its `W = 2 k + 1` chains. -/
theorem cluster_lemmaT {k : ℕ} (hk : 1 ≤ k) :
    (clusterP k).card * (clusterQ k).card ≤
      2 * (2 * k + 1) * ((2 * k + 1) * ((clusterY1 k).card + (clusterQ k).card - 1)) := by
  obtain ⟨hfat, hY1, hreach⟩ := cluster_frontier hk
  exact lemmaT (clusterP k) (clusterY1 k) (clusterQ k) (rel k 0) (ch k 0) (cluster_chain0 k)
    (rel k 1) (clusterChains1 k) (cluster_cover1 k) (cluster_chain1 k) (clusterY1v k) hfat
    hY1 hreach

/-- R9's holders hold half of Lemma T's bound in the limit: `|P| |Q| / (2 W^2 (|Y1| + |Q|))`
tends to `1 / 2`, `W = 2 k + 1`. -/
theorem tendsto_cluster :
    Tendsto (fun k : ℕ => (((clusterP k).card * (clusterQ k).card : ℕ) : ℝ) /
      (2 * ((2 * k + 1 : ℕ) : ℝ) ^ 2 * (((clusterY1 k).card + (clusterQ k).card : ℕ) : ℝ)))
      atTop (𝓝 (1 / 2)) := by
  have hA : Tendsto (fun k : ℕ => (2 * (k : ℝ) * (2 * k)) / (2 * (2 * k + 1) ^ 2)) atTop
      (𝓝 (1 / 2)) := by
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_two_mul_add_one).pow
      2).const_mul (1 / 2)
    simp only [sub_zero, one_pow, mul_one] at h
    refine h.congr' (Eventually.of_forall (fun k => ?_))
    have hk : (0 : ℝ) < 2 * k + 1 := by positivity
    field_simp
    ring
  have hB : Tendsto (fun k : ℕ => (2 * (k : ℝ) * 2 ^ k) /
      (2 * k * (2 * k) + 2 * k - 1 + 2 * k * 2 ^ k)) atTop (𝓝 1) := by
    have hv : Tendsto (fun k : ℕ => (2 * (k : ℝ) * (2 * k) + 2 * k - 1) / (2 * k * 2 ^ k))
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_const_mul_div_two_pow 3) ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with k hk
        have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
        exact div_nonneg (by nlinarith) (by positivity)
      · filter_upwards [eventually_ge_atTop 1] with k hk
        have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
        have ht : (0 : ℝ) < 2 ^ k := by positivity
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) ht]
        nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ 2 * k ^ 2 - 2 * k + 1) ht.le]
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).add hv).inv₀ (by norm_num)
    simp only [add_zero, inv_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hD : (0 : ℝ) < 2 * k * 2 ^ k := by positivity
    rw [one_add_div hD.ne', inv_div]
    ring
  have h := hA.mul hB
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  obtain ⟨h1, h2, h3⟩ := cluster_cards k
  rw [h1, h2, h3]
  push_cast [Nat.cast_sub (show 1 ≤ 2 * k * (2 * k) + 2 * k by omega)]
  rw [div_mul_div_comm]

end Cluster

/-! ### The held family's first two relations -/

section Held

/-- The band of first steps per value, `2 (w - 1)`. -/
def band (w : ℕ) : ℕ := 2 * (w - 1)

/-- The held family's values, `2 w (w - 2)`: `w - 2` super-groups of `2 w`. -/
def nVals (w : ℕ) : ℕ := 2 * w * (w - 2)

/-- Its first steps, `2 w (w - 2) + 2 (w - 1) - 1`. -/
def nY1 (w : ℕ) : ℕ := nVals w + band w - 1

/-- Its two-step values: `w` segments of the `2^w - w - 1` sets of two chains or more. -/
def nQ (w : ℕ) : ℕ := w * (2 ^ w - (w + 1))

/-- The two-step values a first step reaches: a block of `⌈|Q| / band⌉`. -/
def part (w : ℕ) : ℕ := (nQ w + band w - 1) / band w

/-- A value's padding run, as `held_instance` sets it. -/
def hpad (w : ℕ) : ℕ :=
  max (max (2 ^ (w - 1) - 1 + (w - 2) * w) (band w + part w)) (2 * w + w + 1) + 1 - band w - w

/-- The held family's `R0`: value `m`, at `m (w + 1)`, steps to its band `m, …, m + 2 w - 3`
and to its padding run above every first step. -/
def held0 (w : ℕ) : Finset (ℕ × ℕ) :=
  (range (nVals w) ×ˢ range (band w)).image (fun x => (x.1 * (w + 1), x.1 + x.2)) ∪
    (range (nVals w) ×ˢ range (hpad w)).image
      (fun x => (x.1 * (w + 1), nY1 w + x.1 * hpad w + x.2))

/-- The held family's `R1`: first step `y` joins block `y mod band` of the two-step values. -/
def held1 (w : ℕ) : Finset (ℕ × ℕ) :=
  ((range (nY1 w) ×ˢ range (part w)).filter
    (fun x => x.1 % band w * part w + x.2 < nQ w)).image
      (fun x => (x.1, x.1 % band w * part w + x.2))

/-- The held family's values sharing the two-step frontier: all of them. -/
def heldP (w : ℕ) : Finset ℕ := (range (nVals w)).image (fun m => m * (w + 1))

/-- A value's first steps: its band. -/
def heldY1v (w v : ℕ) : Finset ℕ := (range (band w)).image (fun d => v / (w + 1) + d)

/-- The first steps of all bands. -/
def heldY1 (w : ℕ) : Finset ℕ := range (nY1 w)

/-- The two-step values. -/
def heldQ (w : ℕ) : Finset ℕ := range (nQ w)

lemma mem_held0 {w : ℕ} {t : ℕ × ℕ} : t ∈ held0 w ↔
    (∃ m d, (m < nVals w ∧ d < band w) ∧ (m * (w + 1), m + d) = t) ∨
      ∃ m p, (m < nVals w ∧ p < hpad w) ∧ (m * (w + 1), nY1 w + m * hpad w + p) = t := by
  simp only [held0, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_held1 {w : ℕ} {t : ℕ × ℕ} : t ∈ held1 w ↔
    ∃ y j, ((y < nY1 w ∧ j < part w) ∧ y % band w * part w + j < nQ w) ∧
      (y, y % band w * part w + j) = t := by
  simp only [held1, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma band_pos {w : ℕ} (hw : 3 ≤ w) : 0 < band w := by
  unfold band
  omega

lemma nVals_pos {w : ℕ} (hw : 3 ≤ w) : 0 < nVals w := by
  unfold nVals
  have : 0 < w - 2 := by omega
  positivity

/-- From `w = 3` on, `2^w` is at least `2 w + 2`. -/
lemma two_pow_ge {w : ℕ} (hw : 3 ≤ w) : 2 * w + 2 ≤ 2 ^ w := by
  obtain ⟨n, rfl⟩ : ∃ n, w = n + 3 := ⟨w - 3, by omega⟩
  have h : n < 2 ^ n := Nat.lt_two_pow_self
  rw [pow_add]
  norm_num
  omega

lemma nQ_pos {w : ℕ} (hw : 3 ≤ w) : 0 < nQ w := by
  have h := two_pow_ge hw
  unfold nQ
  have : 0 < 2 ^ w - (w + 1) := by omega
  positivity

lemma part_pos {w : ℕ} (hw : 3 ≤ w) : 0 < part w := by
  have h1 := nQ_pos hw
  have h2 := band_pos hw
  unfold part
  exact Nat.div_pos (by omega) h2

/-- The blocks cover the two-step values. -/
lemma nQ_le {w : ℕ} (hw : 3 ≤ w) : nQ w ≤ band w * part w := by
  have h2 := band_pos hw
  have h := Nat.div_add_mod (nQ w + band w - 1) (band w)
  have hr := Nat.mod_lt (nQ w + band w - 1) h2
  unfold part
  omega

/-- The first steps fill `w` laps of the band. -/
lemma nY1_le {w : ℕ} (hw : 3 ≤ w) : nY1 w ≤ w * band w := by
  obtain ⟨n, rfl⟩ : ∃ n, w = n + 3 := ⟨w - 3, by omega⟩
  unfold nY1 nVals band
  have e1 : n + 3 - 2 = n + 1 := by omega
  have e2 : n + 3 - 1 = n + 2 := by omega
  rw [e1, e2]
  have e3 : 2 * (n + 3) * (n + 1) = 2 * (n * n) + 8 * n + 6 := by ring
  have e4 : (n + 3) * (2 * (n + 2)) = 2 * (n * n) + 10 * n + 12 := by ring
  omega

variable (w : ℕ) [NeZero w]

/-- `R0`'s chains: a band tuple by half its offset in the band, `w - 1` zig-zag chains, and the
padding in chain `w - 1`. -/
def heldCh0 (t : ℕ × ℕ) : Fin w :=
  if t.2 < nY1 w then ClosedWalker.fin w ((t.2 - t.1 / (w + 1)) / 2)
  else ClosedWalker.fin w (w - 1)

/-- `R1`'s chains, by lap. -/
def heldCh1 (t : ℕ × ℕ) : Fin w := ClosedWalker.fin w (t.1 / band w)

/-- `R1`'s chain classes. -/
def heldChains1 (i : Fin w) : Finset (ℕ × ℕ) := (held1 w).filter (fun t => heldCh1 w t = i)

lemma held_cover1 : held1 w ⊆ Finset.univ.biUnion (heldChains1 w) := by
  intro t ht
  exact Finset.mem_biUnion.mpr ⟨heldCh1 w t, Finset.mem_univ _, Finset.mem_filter.mpr ⟨ht, rfl⟩⟩

variable {w}

lemma heldCh0_band {m d : ℕ} (hm : m < nVals w) (hd : d < band w) :
    heldCh0 w (m * (w + 1), m + d) = ClosedWalker.fin w (d / 2) := by
  have h1 : m + d < nY1 w := by
    unfold nY1
    omega
  have h2 : m * (w + 1) / (w + 1) = m := Nat.mul_div_cancel _ (by omega)
  simp only [heldCh0, h1, ↓reduceIte, h2, Nat.add_sub_cancel_left]

lemma heldCh0_pad {m p : ℕ} :
    heldCh0 w (m * (w + 1), nY1 w + m * hpad w + p) = ClosedWalker.fin w (w - 1) := by
  have h1 : ¬ (nY1 w + m * hpad w + p < nY1 w) := by omega
  simp only [heldCh0, h1, ↓reduceIte]

/-- The held family's `R0` keeps width `w`: its zig-zag and padding classes are chains. -/
theorem held_chain0 (hw : 3 ≤ w) (i : Fin w) :
    IsChain' ((held0 w).filter (fun t => heldCh0 w t = i)) := by
  intro t ht t' ht'
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ht
  obtain ⟨h1', h2'⟩ := Finset.mem_filter.mp ht'
  have h := h2.trans h2'.symm
  have hb : band w = 2 * (w - 1) := rfl
  unfold Comparable
  rcases mem_held0.mp h1 with ⟨m, d, ⟨hm, hd⟩, rfl⟩ | ⟨m, p, ⟨hm, hp⟩, rfl⟩ <;>
    rcases mem_held0.mp h1' with ⟨m', d', ⟨hm', hd'⟩, rfl⟩ | ⟨m', p', ⟨hm', hp'⟩, rfl⟩
  · rw [heldCh0_band hm hd, heldCh0_band hm' hd'] at h
    have hdd := ClosedWalker.fin_inj (by omega) (by omega) h
    dsimp only
    rcases lt_trichotomy m m' with hlt | rfl | hlt
    · have := Nat.mul_le_mul_right (w + 1) hlt.le
      left
      constructor <;> omega
    · omega
    · have := Nat.mul_le_mul_right (w + 1) hlt.le
      right
      constructor <;> omega
  · rw [heldCh0_band hm hd, heldCh0_pad] at h
    have := ClosedWalker.fin_inj (by omega) (by omega) h
    omega
  · rw [heldCh0_pad, heldCh0_band hm' hd'] at h
    have := ClosedWalker.fin_inj (by omega) (by omega) h
    omega
  · dsimp only
    rcases lt_trichotomy m m' with hlt | rfl | hlt
    · have h3 : m * hpad w + p < m' * hpad w + p' := radix_lt hp hlt
      have := Nat.mul_le_mul_right (w + 1) hlt.le
      left
      constructor <;> omega
    · omega
    · have h3 : m' * hpad w + p' < m * hpad w + p := radix_lt hp' hlt
      have := Nat.mul_le_mul_right (w + 1) hlt.le
      right
      constructor <;> omega

/-- The held family's `R1` keeps width `w`: its `w` laps are chains. -/
theorem held_chain1 (hw : 3 ≤ w) (i : Fin w) : IsChain' (heldChains1 w i) := by
  intro t ht t' ht'
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ht
  obtain ⟨h1', h2'⟩ := Finset.mem_filter.mp ht'
  have h := h2.trans h2'.symm
  have hb := band_pos hw
  have hYb := nY1_le hw
  unfold Comparable
  obtain ⟨y, j, ⟨⟨hy, hj⟩, -⟩, rfl⟩ := mem_held1.mp h1
  obtain ⟨y', j', ⟨⟨hy', hj'⟩, -⟩, rfl⟩ := mem_held1.mp h1'
  have hl : y / band w < w := (Nat.div_lt_iff_lt_mul hb).mpr (by omega)
  have hl' : y' / band w < w := (Nat.div_lt_iff_lt_mul hb).mpr (by omega)
  simp only [heldCh1] at h
  have hq := ClosedWalker.fin_inj hl hl' h
  have ey := Nat.div_add_mod y (band w)
  have ey' := Nat.div_add_mod y' (band w)
  rw [hq] at ey
  dsimp only
  rcases lt_trichotomy y y' with hlt | rfl | hlt
  · have hr : y % band w + 1 ≤ y' % band w := by omega
    have h3 : (y % band w + 1) * part w ≤ y' % band w * part w := Nat.mul_le_mul_right _ hr
    rw [Nat.add_one_mul] at h3
    left
    constructor <;> omega
  · omega
  · have hr : y' % band w + 1 ≤ y % band w := by omega
    have h3 : (y' % band w + 1) * part w ≤ y % band w * part w := Nat.mul_le_mul_right _ hr
    rw [Nat.add_one_mul] at h3
    right
    constructor <;> omega

/-- The held family's values share their two-step frontier: every first step of a value's band
is fat at the value, every band lies among the first steps, and every value reaches every
two-step value. -/
theorem held_frontier (hw : 3 ≤ w) :
    (∀ v ∈ heldP w, ∀ y ∈ heldY1v w v, (v, y) ∈ held0 w ∧
      ∃ y', y' ≠ y ∧ (v, y') ∈ held0 w ∧ heldCh0 w (v, y') = heldCh0 w (v, y)) ∧
    (∀ v ∈ heldP w, heldY1v w v ⊆ heldY1 w) ∧
    (∀ v ∈ heldP w, ∀ q ∈ heldQ w, ∃ y ∈ heldY1v w v, (y, q) ∈ held1 w) := by
  have hb : band w = 2 * (w - 1) := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro v hv y hy
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_range] at hm hd
    have hmd : m * (w + 1) / (w + 1) = m := Nat.mul_div_cancel _ (by omega)
    rw [hmd]
    have hd' : (if d % 2 = 0 then d + 1 else d - 1) < band w := by split_ifs <;> omega
    refine ⟨mem_held0.mpr (Or.inl ⟨m, d, ⟨hm, hd⟩, rfl⟩),
      m + (if d % 2 = 0 then d + 1 else d - 1), by split_ifs <;> omega,
      mem_held0.mpr (Or.inl ⟨m, _, ⟨hm, hd'⟩, rfl⟩), ?_⟩
    rw [heldCh0_band hm hd', heldCh0_band hm hd]
    congr 1
    split_ifs <;> omega
  · intro v hv y hy
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_range] at hm hd
    have hmd : m * (w + 1) / (w + 1) = m := Nat.mul_div_cancel _ (by omega)
    rw [hmd, heldY1, Finset.mem_range]
    unfold nY1
    omega
  · intro v hv q hq
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hv
    rw [Finset.mem_range] at hm
    rw [heldQ, Finset.mem_range] at hq
    have hp := part_pos hw
    have hKb := nQ_le hw
    have hr : q / part w < band w := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
    obtain ⟨d, hd, hds⟩ := exists_res hr m
    have hmd : m * (w + 1) / (w + 1) = m := Nat.mul_div_cancel _ (by omega)
    have hq' : q / part w * part w + q % part w = q := Nat.div_add_mod' q (part w)
    refine ⟨m + d, ?_, ?_⟩
    · rw [heldY1v, hmd]
      exact Finset.mem_image.mpr ⟨d, Finset.mem_range.mpr hd, rfl⟩
    · refine mem_held1.mpr ⟨m + d, q % part w, ⟨⟨by unfold nY1; omega, Nat.mod_lt _ hp⟩, ?_⟩, ?_⟩
      · rw [hds]
        omega
      · rw [hds, hq']

/-- The first steps are exactly the values' bands. -/
theorem held_Y1 (hw : 3 ≤ w) : (heldP w).biUnion (heldY1v w) = heldY1 w := by
  ext y
  rw [Finset.mem_biUnion, heldY1, Finset.mem_range]
  have hgp := nVals_pos hw
  have hbp := band_pos hw
  constructor
  · rintro ⟨v, hv, hy⟩
    have := (held_frontier hw).2.1 v hv hy
    rwa [heldY1, Finset.mem_range] at this
  · intro hy
    refine ⟨min y (nVals w - 1) * (w + 1), Finset.mem_image.mpr ⟨min y (nVals w - 1),
      Finset.mem_range.mpr (by omega), rfl⟩, ?_⟩
    have hmd : min y (nVals w - 1) * (w + 1) / (w + 1) = min y (nVals w - 1) :=
      Nat.mul_div_cancel _ (by omega)
    rw [heldY1v, hmd]
    unfold nY1 at hy
    exact Finset.mem_image.mpr ⟨y - min y (nVals w - 1), Finset.mem_range.mpr (by omega),
      by omega⟩

/-- Lemma T's bound on the held family, with its `w` chains. -/
theorem held_lemmaT (hw : 3 ≤ w) :
    (heldP w).card * (heldQ w).card ≤
      2 * w * (w * ((heldY1 w).card + (heldQ w).card - 1)) := by
  obtain ⟨hfat, hY1, hreach⟩ := held_frontier hw
  exact lemmaT (heldP w) (heldY1 w) (heldQ w) (held0 w) (heldCh0 w) (held_chain0 hw) (held1 w)
    (heldChains1 w) (held_cover1 w) (held_chain1 hw) (heldY1v w) hfat hY1 hreach

omit [NeZero w] in
/-- `|P| = 2 w (w - 2)`, `|Q| = w (2^w - w - 1)`, `|Y1| = 2 w (w - 2) + 2 (w - 1) - 1`. -/
theorem held_cards :
    (heldP w).card = 2 * w * (w - 2) ∧ (heldQ w).card = w * (2 ^ w - (w + 1)) ∧
      (heldY1 w).card = 2 * w * (w - 2) + 2 * (w - 1) - 1 := by
  refine ⟨?_, by simp [heldQ, nQ], by simp [heldY1, nY1, nVals, band]⟩
  rw [heldP, Finset.card_image_of_injective, Finset.card_range]
  · rfl
  · intro a b h
    exact Nat.eq_of_mul_eq_mul_right (by omega) h

end Held

/-- The held family's values hold nearly all of Lemma T's bound in the limit:
`|P| |Q| / (2 w^2 (|Y1| + |Q|))` tends to `1`. -/
theorem tendsto_held :
    Tendsto (fun w : ℕ => (((heldP w).card * (heldQ w).card : ℕ) : ℝ) /
      (2 * (w : ℝ) ^ 2 * (((heldY1 w).card + (heldQ w).card : ℕ) : ℝ))) atTop (𝓝 1) := by
  have hA : Tendsto (fun w : ℕ => (2 * (w : ℝ) * (w - 2)) / (2 * w ^ 2)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat 2)
    simp only [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with w hw
    have hw' : (w : ℝ) ≠ 0 := by positivity
    field_simp
  have hB : Tendsto (fun w : ℕ => ((w : ℝ) * (2 ^ w - (w + 1))) /
      (2 * w * (w - 2) + 2 * (w - 1) - 1 + w * (2 ^ w - (w + 1)))) atTop (𝓝 1) := by
    have hv : Tendsto (fun w : ℕ => (2 * (w : ℝ) * (w - 2) + 2 * (w - 1) - 1) /
        (w * (2 ^ w - (w + 1)))) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_const_mul_div_two_pow 4) ?_ ?_
      · filter_upwards [eventually_ge_atTop 3] with w hw
        have ht' : (2 * (w : ℝ) + 2) ≤ 2 ^ w := by exact_mod_cast two_pow_ge hw
        have hw' : (3 : ℝ) ≤ w := by exact_mod_cast hw
        exact div_nonneg (by nlinarith) (by nlinarith)
      · filter_upwards [eventually_ge_atTop 3] with w hw
        have ht' : (2 * (w : ℝ) + 2) ≤ 2 ^ w := by exact_mod_cast two_pow_ge hw
        have hw' : (3 : ℝ) ≤ w := by exact_mod_cast hw
        have ht : (0 : ℝ) < 2 ^ w := by positivity
        rw [← mul_div_assoc, div_le_div_iff₀ (by nlinarith) ht]
        nlinarith [mul_le_mul_of_nonneg_left ht' (by positivity : (0 : ℝ) ≤ 2 * (w : ℝ) ^ 2),
          mul_le_mul_of_nonneg_left ht' (by positivity : (0 : ℝ) ≤ 2 * (w : ℝ) + 3)]
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).add hv).inv₀ (by norm_num)
    simp only [add_zero, inv_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with w hw
    have ht' : (2 * (w : ℝ) + 2) ≤ 2 ^ w := by exact_mod_cast two_pow_ge hw
    have hw' : (3 : ℝ) ≤ w := by exact_mod_cast hw
    have hD : (0 : ℝ) < w * (2 ^ w - (w + 1)) := by nlinarith
    rw [one_add_div hD.ne', inv_div]
    ring
  have h := hA.mul hB
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with w hw
  obtain ⟨h1, h2, h3⟩ := held_cards (w := w)
  rw [h1, h2, h3]
  have ht := two_pow_ge hw
  push_cast [Nat.cast_sub (show 2 ≤ w by omega), Nat.cast_sub (show 1 ≤ w by omega),
    Nat.cast_sub (show w + 1 ≤ 2 ^ w by omega),
    Nat.cast_sub (show 1 ≤ 2 * w * (w - 2) + 2 * (w - 1) by omega)]
  rw [div_mul_div_comm]

end LemmaTAttained

end BaseMonoidLattice
