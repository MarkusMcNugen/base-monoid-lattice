/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.PeelValue
public import BaseMonoidLattice.PeakChains
public import BaseMonoidLattice.CutFilter

/-!
# The three-valley top peel

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`. Values rank by degree, ties broken by value (`Below`), a strict order. A cycle
cut four times has its top at cut `0` when its values at cuts `1` and `3` rank below its value at
cut `0` (`topQ`). Keeping, of the center pairs from position `0`, those whose second value ranks
below their first, and of those from position `3`, those whose first value ranks below their second
(`topE`), leaves exactly the center cycles with their top at `0` (`cycles_topE`). So the four-cycle
peel of the kept pairs, always peeled from position `1`, stands for those center cycles
(`exp_topPeel`, `valid_topPeel`), and with the fibers substituted for the cycles with their top at
cut `0`, at size at most twice the peel's plus `2 k + 2` per arc set
(`exists_topPeel_cut_value`). Mirrored, keeping the pairs from position `0` whose first value ranks
below their second and those from position `1` whose second value ranks below their first (`topE1`)
leaves the center cycles with their top at cut `1` (`topQ1`, `cycles_topE1`), and the peel of them
always into position `0` stands for them (`exp_topPeel1`, `valid_topPeel1`,
`exists_topPeel1_cut_value`).

The peel's counts are charged by degree: center pairs out of a value that are tuples of the graph
number at most its degree (`card_outOf_le_deg`), and when the center pairs from a position are
tuples thin at their second value, the two-step paths from it number at most `w` per center pair
from the next position, since a chain and the second pair name the first
(`card_pathsFrom_le_of_thin`). A kept root pair's second value ranks below its first, so the root
pays the smaller degree of each pair, and Lemma A over the first window bounds the root's total by
`(16 w)^len` times four per tuple of the graph (`sum_root_le`); mirrored, the root pays the pairs
into its first value, at most that value's degree (`card_inTo_le_deg`, `sum_root1_le`). Counted
from their end, the arc sets
over a run number at most `T^(L-1)` times the tuples at its last position when earlier positions
have at most `T` tuples into each value (`card_arcsFrom_one_le_at`, `card_arcsFrom_le_last`), so the
center pairs from a window into one value number at most `T^(len - 1)` times the tuples into it at
the window's last position (`card_inTo_centerE_le`). Grouped by their closing pair `(z, x)`, kept
only when `z` ranks below `x`, the two-step paths from position `2` then number at most
`T^(len 2 - 1)` times `z`'s degree per pair, and Lemma A over the closing window bounds them by
`T^(len 2 - 1) (16 w)^(len 3)` times four per tuple (`card_pathsFrom_two_le`). A center pair over
a window of one position is a tuple at its cut (`mem_of_centerE_len_one`). A tuple not fat at its
second value alone is named by its second value, chain and run label, so the paths from a position
of such tuples number at most `16 w` per center pair from the next
(`card_pathsFrom_le_of_notInAlone`), and when the second window is one position of them the cycles
with their top at cut `0` have a value of size
`O(U w + (16 w)^(len 0) |E| + T^(len 2 - 1) (16 w)^(len 3) |E| + k U)`, `U` bounding the arc sets
over the windows (`exists_topPeel_value`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

variable {V : Type*} [LinearOrder V]

/-- `u` ranks below `v`: smaller degree, or equal degree and smaller value. -/
def Below (deg : V → ℕ) (u v : V) : Prop := deg u < deg v ∨ (deg u = deg v ∧ u < v)

instance (deg : V → ℕ) (u v : V) : Decidable (Below deg u v) := by
  unfold Below
  infer_instance

/-- A cycle cut four times has its top at cut `0`: its values at cuts `1` and `3` rank below its
value at cut `0`. -/
def topQ (deg : V → ℕ) (c : ZMod 4 → V) : Prop := Below deg (c 1) (c 0) ∧ Below deg (c 3) (c 0)

instance (deg : V → ℕ) : DecidablePred (topQ deg) := fun c => by
  unfold topQ
  infer_instance

/-- The center pairs below the top: from position `0` those whose second value ranks below their
first, from position `3` those whose first value ranks below their second, and all others. -/
def topE (E : Finset (V × V)) (κ : V → ZMod 4) (deg : V → ℕ) : Finset (V × V) :=
  E.filter (fun p => (κ p.1 = 0 → Below deg p.2 p.1) ∧ (κ p.1 = 3 → Below deg p.1 p.2))

variable {E : Finset (V × V)} {κ : V → ZMod 4} {deg : V → ℕ}

lemma topE_subset : topE E κ deg ⊆ E := Finset.filter_subset _ _

/-- The center cycles of the kept pairs are the center cycles with their top at `0`. -/
lemma cycles_topE [Fintype V] (hE : ∀ b ∈ E, κ b.2 = κ b.1 + 1) :
    cycles κ (topE E κ deg) = (cycles κ E).filter (topQ deg) := by
  have h4 : (3 : ZMod 4) + 1 = 0 := by decide
  ext c
  rw [Finset.mem_filter]
  constructor
  · intro hc
    obtain ⟨_, h0, hall⟩ := Finset.mem_filter.mp hc
    have hcE : c ∈ cycles κ E :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, fun i => topE_subset (hall i)⟩
    have hd := dom_of_mem_cycles hE hcE
    refine ⟨hcE, ?_, ?_⟩
    · have h := (Finset.mem_filter.mp (hall 0)).2.1 (hd 0)
      simpa using h
    · have h := (Finset.mem_filter.mp (hall 3)).2.2 (hd 3)
      simp only [h4] at h
      exact h
  · rintro ⟨hcE, h1, h3⟩
    obtain ⟨_, h0, hall⟩ := Finset.mem_filter.mp hcE
    have hd := dom_of_mem_cycles hE hcE
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, fun i =>
      Finset.mem_filter.mpr ⟨hall i, fun hi => ?_, fun hi => ?_⟩⟩
    · have hi0 : i = 0 := (hd i).symm.trans hi
      subst hi0
      simpa using h1
    · have hi3 : i = 3 := (hd i).symm.trans hi
      subst hi3
      simp only [h4]
      exact h3

/-- The peel of the kept pairs, always from position `1`, stands for the center cycles with their
top at `0`. -/
theorem exp_topPeel [Fintype V] (hE : ∀ b ∈ E, κ b.2 = κ b.1 + 1) :
    (peelVal (topE E κ deg) κ (fun _ => true)).exp =
      ((cycles κ E).filter (topQ deg)).image tupleSet := by
  rw [exp_peelVal, cycles_topE hE]

theorem valid_topPeel (hE : ∀ b ∈ E, κ b.2 = κ b.1 + 1) :
    (peelVal (topE E κ deg) κ (fun _ => true)).Valid (fun b : V × V => κ b.1) :=
  valid_peelVal (fun b hb => hE b (topE_subset hb)) _

/-- Center pairs out of `y` that are tuples of `G` number at most `y`'s degree. -/
lemma card_outOf_le_deg {k' w : ℕ} (G : ChainGraph V (ZMod k') w) {y : V}
    (hsub : ∀ q ∈ outOf E y, q ∈ G.E) : (outOf E y).card ≤ G.deg y := by
  classical
  calc (outOf E y).card ≤ (G.E.filter (fun e => e.1 = y)).card :=
        Finset.card_le_card (fun q hq => Finset.mem_filter.mpr ⟨hsub q hq, (mem_outOf.mp hq).2⟩)
    _ ≤ G.deg y := Nat.le_add_right _ _

/-- With every center pair from position `j` a tuple of `G` thin at its second value, the two-step
paths from `j` number at most `w` per center pair from `j + 1`: a chain and the second pair name
the first. -/
lemma card_pathsFrom_le_of_thin {k' w : ℕ} (G : ChainGraph V (ZMod k') w)
    (hE : ∀ b ∈ E, κ b.2 = κ b.1 + 1) {j : ZMod 4}
    (hthin : ∀ q ∈ E, κ q.1 = j → q ∈ G.E ∧ ¬ G.FatIn q) :
    (pathsFrom E κ j).card ≤ (E.filter (fun r => κ r.1 = j + 1)).card * w := by
  classical
  calc (pathsFrom E κ j).card
      ≤ ((E.filter (fun r => κ r.1 = j + 1)) ×ˢ (Finset.univ : Finset (Fin w))).card := by
        apply Finset.card_le_card_of_injOn (fun qr => (qr.2, G.chainOf qr.1))
        · intro qr hqr
          obtain ⟨hmem, h12, hj⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hqr)
          obtain ⟨hq, hr⟩ := Finset.mem_product.mp hmem
          refine Finset.mem_coe.mpr (Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨hr, ?_⟩, Finset.mem_univ _⟩)
          rw [← h12, hE _ hq, hj]
        · intro qr hqr qr' hqr' h
          obtain ⟨hmem, h12, hj⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hqr)
          obtain ⟨hmem', h12', hj'⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hqr')
          have hq := (Finset.mem_product.mp hmem).1
          have hq' := (Finset.mem_product.mp hmem').1
          have hr2 : qr.2 = qr'.2 := (Prod.mk.inj h).1
          have hc : G.chainOf qr'.1 = G.chainOf qr.1 := (Prod.mk.inj h).2.symm
          have h2 : qr'.1.2 = qr.1.2 := by rw [h12', h12, hr2]
          have hq1 : qr'.1 = qr.1 :=
            eq_of_not_fatIn (hthin _ hq hj).2 (hthin _ hq' hj').1 h2 hc
          exact Prod.ext hq1.symm hr2
    _ = (E.filter (fun r => κ r.1 = j + 1)).card * w := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]

/-- With every center pair from position `j` a tuple of `G` not fat at its second value alone, the
two-step paths from `j` number at most `16 w` per center pair from `j + 1`: a chain, a run label
and the second pair name the first. -/
lemma card_pathsFrom_le_of_notInAlone {k' w : ℕ} (G : ChainGraph V (ZMod k') w)
    (hE : ∀ b ∈ E, κ b.2 = κ b.1 + 1) {j : ZMod 4}
    (hnot : ∀ q ∈ E, κ q.1 = j → q ∈ G.E ∧ ¬ (G.FatIn q ∧ ¬ G.FatOut q)) :
    (pathsFrom E κ j).card ≤ (E.filter (fun r => κ r.1 = j + 1)).card * (w * 16) := by
  classical
  calc (pathsFrom E κ j).card
      ≤ ((E.filter (fun r => κ r.1 = j + 1)) ×ˢ
          (Finset.univ : Finset (Fin w × (Bool × Bool × Bool × Bool)))).card := by
        apply Finset.card_le_card_of_injOn
          (fun qr => (qr.2, (G.chainOf qr.1, runLabel G qr.1)))
        · intro qr hqr
          obtain ⟨hmem, h12, hj⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hqr)
          obtain ⟨hq, hr⟩ := Finset.mem_product.mp hmem
          refine Finset.mem_coe.mpr (Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨hr, ?_⟩, Finset.mem_univ _⟩)
          rw [← h12, hE _ hq, hj]
        · intro qr hqr qr' hqr' h
          obtain ⟨hmem, h12, hj⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hqr)
          obtain ⟨hmem', h12', hj'⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hqr')
          have hq := (Finset.mem_product.mp hmem).1
          have hq' := (Finset.mem_product.mp hmem').1
          have hr2 : qr.2 = qr'.2 := (Prod.mk.inj h).1
          have hcl := (Prod.mk.inj h).2
          have hc : G.chainOf qr'.1 = G.chainOf qr.1 := (Prod.mk.inj hcl).1.symm
          have hl : runLabel G qr'.1 = runLabel G qr.1 := (Prod.mk.inj hcl).2.symm
          have h2 : qr'.1.2 = qr.1.2 := by rw [h12', h12, hr2]
          have hq1 : qr'.1 = qr.1 := eq_of_runLabel_in (hnot _ hq hj).1 (hnot _ hq hj).2
            (hnot _ hq' hj').1 h2 hc hl
          exact Prod.ext hq1.symm hr2
    _ = (E.filter (fun r => κ r.1 = j + 1)).card * (w * 16) := by
        rw [Finset.card_product, Finset.card_univ]
        congr 1
        simp

/-- With every center pair from position `j + 1` a tuple of `G` not fat at its first value alone,
the two-step paths from `j` number at most `16 w` per center pair from `j`: a chain, a run label and
the first pair name the second. -/
lemma card_pathsFrom_le_of_notOutAlone {k' w : ℕ} (G : ChainGraph V (ZMod k') w)
    (hE : ∀ b ∈ E, κ b.2 = κ b.1 + 1) {j : ZMod 4}
    (hnot : ∀ r ∈ E, κ r.1 = j + 1 → r ∈ G.E ∧ ¬ (G.FatOut r ∧ ¬ G.FatIn r)) :
    (pathsFrom E κ j).card ≤ (E.filter (fun q => κ q.1 = j)).card * (w * 16) := by
  classical
  calc (pathsFrom E κ j).card
      ≤ ((E.filter (fun q => κ q.1 = j)) ×ˢ
          (Finset.univ : Finset (Fin w × (Bool × Bool × Bool × Bool)))).card := by
        apply Finset.card_le_card_of_injOn
          (fun qr => (qr.1, (G.chainOf qr.2, runLabel G qr.2)))
        · intro qr hqr
          obtain ⟨hmem, _, hj⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hqr)
          obtain ⟨hq, _⟩ := Finset.mem_product.mp hmem
          exact Finset.mem_coe.mpr (Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨hq, hj⟩, Finset.mem_univ _⟩)
        · intro qr hqr qr' hqr' h
          obtain ⟨hmem, h12, hj⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hqr)
          obtain ⟨hmem', h12', hj'⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hqr')
          obtain ⟨hq, hr⟩ := Finset.mem_product.mp hmem
          obtain ⟨hq', hr'⟩ := Finset.mem_product.mp hmem'
          have hq1 : qr.1 = qr'.1 := (Prod.mk.inj h).1
          have hcl := (Prod.mk.inj h).2
          have hc : G.chainOf qr'.2 = G.chainOf qr.2 := (Prod.mk.inj hcl).1.symm
          have hl : runLabel G qr'.2 = runLabel G qr.2 := (Prod.mk.inj hcl).2.symm
          have hr1 : κ qr.2.1 = j + 1 := by rw [← h12, hE _ hq, hj]
          have hr1' : κ qr'.2.1 = j + 1 := by rw [← h12', hE _ hq', hj']
          have h1 : qr'.2.1 = qr.2.1 := by rw [← h12', ← h12, hq1]
          have hr2 : qr'.2 = qr.2 := eq_of_runLabel_out (hnot _ hr hr1).1 (hnot _ hr hr1).2
            (hnot _ hr' hr1').1 h1 hc hl
          exact Prod.ext hq1 hr2.symm
    _ = (E.filter (fun q => κ q.1 = j)).card * (w * 16) := by
        rw [Finset.card_product, Finset.card_univ]
        congr 1
        simp

/-- The top peel's root pays at most `(16 w)^len` times four per tuple of the graph: a kept root
pair pays the pairs out of its second value, at most that value's degree, which ranks below its
first value's, and Lemma A over the first window bounds the smaller degrees. -/
theorem sum_root_le [Fintype V] {k w : ℕ} [NeZero k] {G : ChainGraph V (ZMod k) w}
    {dom : V → ZMod k} (P : CutPlan k 4) {A : Finset (V × V)}
    (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) (hAE : A ⊆ G.E) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    {s : ℕ} (hs : s < P.len 0)
    (hin : ∀ e ∈ A, ∀ r : ℕ, r < s → dom e.1 = P.c 0 + (r : ZMod k) →
      ¬ (G.FatIn e ∧ ¬ G.FatOut e))
    (hout : ∀ e ∈ A, ∀ r : ℕ, s < r → r < P.len 0 → dom e.1 = P.c 0 + (r : ZMod k) →
      ¬ (G.FatOut e ∧ ¬ G.FatIn e))
    (h1 : ∀ q ∈ centerE dom P A, cdom dom P q.1 = 1 → q ∈ G.E) :
    ∑ p ∈ (topE (centerE dom P A) (cdom dom P) G.deg).filter (fun p => cdom dom P p.1 = 0),
      (outOf (topE (centerE dom P A) (cdom dom P) G.deg) p.2).card ≤
        (16 * w) ^ P.len 0 * (4 * G.E.card) := by
  classical
  set C := (topE (centerE dom P A) (cdom dom P) G.deg).filter (fun p => cdom dom P p.1 = 0)
    with hCdef
  have hC : ∀ b ∈ C, (arcSets dom P A 0 b.1 b.2).Nonempty := by
    intro b hb
    obtain ⟨hbT, hb0⟩ := Finset.mem_filter.mp hb
    obtain ⟨t', X, hX⟩ := mem_centerE.mp (topE_subset hbT)
    have ht : cdom dom P b.1 = t' := cdom_eq (dom_of_isArcFrom hA (mem_arcSets.mp hX)).1.symm
    have ht0 : t' = 0 := ht.symm.trans hb0
    exact ⟨X, ht0 ▸ hX⟩
  have hterm : ∀ p ∈ C, (outOf (topE (centerE dom P A) (cdom dom P) G.deg) p.2).card ≤
      min (G.deg p.1) (G.deg p.2) := by
    intro p hp
    obtain ⟨hpT, hp0⟩ := Finset.mem_filter.mp hp
    have hbelow := (Finset.mem_filter.mp hpT).2.1 hp0
    have hp1 : cdom dom P p.2 = 1 := by
      rw [cdom_centerE hA (topE_subset hpT), hp0, zero_add]
    have hle : (outOf (topE (centerE dom P A) (cdom dom P) G.deg) p.2).card ≤ G.deg p.2 := by
      apply card_outOf_le_deg G
      intro q hq
      obtain ⟨hqT, hq1⟩ := mem_outOf.mp hq
      exact h1 q (topE_subset hqT) (by rw [hq1, hp1])
    have hdeg : G.deg p.2 ≤ G.deg p.1 := by
      rcases hbelow with h | ⟨h, _⟩
      · exact h.le
      · exact h.le
    exact le_min (hle.trans hdeg) hle
  have hmin := sum_min_le_of_peak hrel hAE hs hin hout C hC G.deg G.deg
  have himg1 : ∑ x ∈ C.image Prod.fst, G.deg x ≤ 2 * G.E.card := by
    rw [← G.sum_deg]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have himg2 : ∑ y ∈ C.image Prod.snd, G.deg y ≤ 2 * G.E.card := by
    rw [← G.sum_deg]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  calc ∑ p ∈ C, (outOf (topE (centerE dom P A) (cdom dom P) G.deg) p.2).card
      ≤ ∑ p ∈ C, min (G.deg p.1) (G.deg p.2) := Finset.sum_le_sum hterm
    _ ≤ (16 * w) ^ P.len 0 * (∑ x ∈ C.image Prod.fst, G.deg x +
          ∑ y ∈ C.image Prod.snd, G.deg y) := hmin
    _ ≤ (16 * w) ^ P.len 0 * (4 * G.E.card) := Nat.mul_le_mul_left _ (by omega)

/-- An arc set over a run of one position is a single tuple of `A` at that position. -/
lemma card_arcsFrom_one_le_at {k : ℕ} {dom : V → ZMod k} (A : Finset (V × V)) (i : ZMod k) :
    (arcsFrom dom A i 1).card ≤ (A.filter (fun e => dom e.1 = i)).card := by
  classical
  have hsub : arcsFrom dom A i 1 ⊆
      (A.filter (fun e => dom e.1 = i)).image (fun e => ({e} : Finset (V × V))) := by
    intro X hX
    have hXa := mem_arcsFrom.mp hX
    have hi : i ∈ run i 1 := mem_run.mpr ⟨0, by omega, by simp⟩
    obtain ⟨e, ⟨he, hei⟩, heu⟩ := hXa.2.1 i hi
    refine Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨hXa.1 he, hei⟩, ?_⟩
    ext f
    rw [Finset.mem_singleton]
    constructor
    · rintro rfl
      exact he
    · intro hf
      have hfr := hXa.2.2.1 f hf
      obtain ⟨r, hr, hri⟩ := mem_run.mp hfr
      have hr0 : r = 0 := by omega
      subst hr0
      exact heu f ⟨hf, by rw [← hri]; simp⟩
  calc (arcsFrom dom A i 1).card
      ≤ ((A.filter (fun e => dom e.1 = i)).image (fun e => ({e} : Finset (V × V)))).card :=
        Finset.card_le_card hsub
    _ ≤ (A.filter (fun e => dom e.1 = i)).card := Finset.card_image_le

/-- Counted from their end: when the tuples of `A` at every position before the last of a run of
`L ≥ 1` positions have at most `T` tuples into each value, the arc sets over the run number at most
`T^(L-1)` times the tuples of `A` at its last position. -/
theorem card_arcsFrom_le_last {k : ℕ} [NeZero k] {dom : V → ZMod k} (A : Finset (V × V))
    {T : ℕ} : ∀ (L : ℕ) (i : ZMod k), 1 ≤ L → L ≤ k →
      (∀ j : ℕ, j + 1 < L → ∀ v,
        (A.filter (fun e => dom e.1 = i + (j : ZMod k) ∧ e.2 = v)).card ≤ T) →
      (arcsFrom dom A i L).card ≤
        T ^ (L - 1) * (A.filter (fun e => dom e.1 = i + ((L - 1 : ℕ) : ZMod k))).card
  | 0, _, h1, _, _ => absurd h1 (by omega)
  | 1, i, _, _, _ => by simpa using card_arcsFrom_one_le_at A i
  | L + 2, i, _, hLk, hT => by
      have hstep := card_arcsFrom_succ_le A i (L := L + 1) (by omega) (by omega) (T := T)
        (fun v => by simpa using hT 0 (by omega) v)
      have hrec := card_arcsFrom_le_last A (L + 1) (i + 1) (by omega) (by omega)
        (fun j hj v => by
          have := hT (j + 1) (by omega) v
          rwa [show i + ((j + 1 : ℕ) : ZMod k) = i + 1 + (j : ZMod k) by push_cast; ring]
            at this)
      have hc : i + 1 + ((L + 1 - 1 : ℕ) : ZMod k) = i + ((L + 2 - 1 : ℕ) : ZMod k) := by
        rw [show L + 1 - 1 = L by omega, show L + 2 - 1 = L + 1 by omega]
        push_cast
        ring
      rw [hc] at hrec
      calc (arcsFrom dom A i (L + 2)).card ≤ T * (arcsFrom dom A (i + 1) (L + 1)).card := hstep
        _ ≤ T * (T ^ (L + 1 - 1) *
              (A.filter (fun e => dom e.1 = i + ((L + 2 - 1 : ℕ) : ZMod k))).card) :=
            Nat.mul_le_mul_left _ hrec
        _ = T ^ (L + 2 - 1) *
              (A.filter (fun e => dom e.1 = i + ((L + 2 - 1 : ℕ) : ZMod k))).card := by
            rw [show L + 1 - 1 = L by omega, show L + 2 - 1 = L + 1 by omega, pow_succ]
            ring

/-- Counted from their start: when the tuples of `A` at every position after the first of a run of
`L ≥ 1` positions have at most `T` tuples out of each value, the arc sets over the run number at
most `T^(L-1)` times the tuples of `A` at its first position. -/
theorem card_arcsFrom_le_first {k : ℕ} [NeZero k] {dom : V → ZMod k} (A : Finset (V × V))
    {T : ℕ} (i : ZMod k) : ∀ (L : ℕ), 1 ≤ L → L ≤ k →
      (∀ j : ℕ, 1 ≤ j → j < L → ∀ v,
        (A.filter (fun e => dom e.1 = i + (j : ZMod k) ∧ e.1 = v)).card ≤ T) →
      (arcsFrom dom A i L).card ≤ T ^ (L - 1) * (A.filter (fun e => dom e.1 = i)).card
  | 0, h1, _, _ => absurd h1 (by omega)
  | 1, _, _, _ => by simpa using card_arcsFrom_one_le_at A i
  | L + 2, _, hL, hT => by
      have hstep := card_arcsFrom_succ_le_fwd (dom := dom) A i (L := L + 1) (by omega) hL
        (T := T) (fun v => hT (L + 1) (by omega) (by omega) v)
      have hrec := card_arcsFrom_le_first A i (L + 1) (by omega) (by omega)
        (fun j hj1 hj v => hT j hj1 (by omega) v)
      calc (arcsFrom dom A i (L + 2)).card ≤ T * (arcsFrom dom A i (L + 1)).card := hstep
        _ ≤ T * (T ^ (L + 1 - 1) * (A.filter (fun e => dom e.1 = i)).card) :=
            Nat.mul_le_mul_left _ hrec
        _ = T ^ (L + 2 - 1) * (A.filter (fun e => dom e.1 = i)).card := by
            rw [show L + 1 - 1 = L by omega, show L + 2 - 1 = L + 1 by omega]
            ring

/-- The center pairs from window `t` out of `y` number at most `T^(len - 1)` times the tuples of
`A` out of `y` at the window's cut, when the window's later positions have at most `T` tuples out
of each value: each pair has an arc set over the window starting at `y`, and the arc sets name
their pairs. -/
theorem card_outOf_centerE_le [Fintype V] {k m : ℕ} [NeZero k] [NeZero m] {dom : V → ZMod k}
    (P : CutPlan k m) {A : Finset (V × V)} (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) (t : ZMod m)
    (y : V) {T : ℕ} (hlen : P.len t ≤ k)
    (hT : ∀ j : ℕ, 1 ≤ j → j < P.len t → ∀ v,
      (A.filter (fun e => dom e.1 = P.c t + (j : ZMod k) ∧ e.1 = v)).card ≤ T) :
    ((centerE dom P A).filter (fun q => cdom dom P q.1 = t ∧ q.1 = y)).card ≤
      T ^ (P.len t - 1) * (A.filter (fun e => dom e.1 = P.c t ∧ e.1 = y)).card := by
  classical
  set Ay := A.filter (fun e => dom e.1 = P.c t → e.1 = y) with hAy
  set f : V × V → Finset (V × V) := fun q =>
    if h : (arcSets dom P A t q.1 q.2).Nonempty then h.choose else ∅ with hf
  have hfmem : ∀ q ∈ (centerE dom P A).filter (fun q => cdom dom P q.1 = t ∧ q.1 = y),
      IsArcFrom dom P A t q.1 q.2 (f q) := by
    intro q hq
    obtain ⟨hqE, hqt, _⟩ := Finset.mem_filter.mp hq
    obtain ⟨t', X, hX⟩ := mem_centerE.mp hqE
    have ht : cdom dom P q.1 = t' := cdom_eq (dom_of_isArcFrom hA (mem_arcSets.mp hX)).1.symm
    have hne : (arcSets dom P A t q.1 q.2).Nonempty := ⟨X, (ht.symm.trans hqt) ▸ hX⟩
    simp only [hf, hne, ↓reduceDIte]
    exact mem_arcSets.mp hne.choose_spec
  have hcard : ((centerE dom P A).filter (fun q => cdom dom P q.1 = t ∧ q.1 = y)).card ≤
      (arcsFrom dom Ay (P.c t) (P.len t)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro q hq
      have hX := hfmem q (Finset.mem_coe.mp hq)
      obtain ⟨-, -, hqy⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨e₀, he₀, he₀d, he₀1⟩ := (first_last_of_isArcFrom hX).1
      refine Finset.mem_coe.mpr (mem_arcsFrom.mpr ⟨fun e he => Finset.mem_filter.mpr
        ⟨hX.1.1 he, fun hed => ?_⟩, hX.1.2.1, hX.1.2.2.1, hX.1.2.2.2⟩)
      have hd : dom e.1 = dom e₀.1 := by rw [hed, he₀d, Nat.cast_zero, add_zero]
      rw [injOn_dom_of_isArcSet hX.1 he he₀ hd, he₀1, hqy]
    · intro q hq q' hq' hqq
      have hX := hfmem q (Finset.mem_coe.mp hq)
      have hX' := hfmem q' (Finset.mem_coe.mp hq')
      rw [hqq] at hX
      obtain ⟨h1, h2⟩ := eq_of_isArcFrom hX hX'
      exact Prod.ext h1 h2
  have hfirst := card_arcsFrom_le_first Ay (P.c t) (P.len t) (P.len_pos t) hlen
    (fun j hj1 hj v => (Finset.card_le_card (fun e he => by
      obtain ⟨heAy, hed⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp heAy).1, hed⟩)).trans (hT j hj1 hj v))
  have hsub : (Ay.filter (fun e => dom e.1 = P.c t)).card ≤
      (A.filter (fun e => dom e.1 = P.c t ∧ e.1 = y)).card := by
    apply Finset.card_le_card
    intro e he
    obtain ⟨heAy, hed⟩ := Finset.mem_filter.mp he
    obtain ⟨heA, himp⟩ := Finset.mem_filter.mp heAy
    exact Finset.mem_filter.mpr ⟨heA, hed, himp hed⟩
  exact hcard.trans (hfirst.trans (Nat.mul_le_mul_left _ hsub))

/-- The center pairs from window `t` into `z` number at most `T^(len - 1)` times the tuples of `A`
into `z` at the window's last position, when the window's earlier positions have at most `T`
tuples into each value: each pair has an arc set over the window ending at `z`, the arc sets name
their pairs, and they are arc sets of the tuples whose last-position ones enter `z`. -/
theorem card_inTo_centerE_le [Fintype V] {k m : ℕ} [NeZero k] [NeZero m] {dom : V → ZMod k}
    (P : CutPlan k m) {A : Finset (V × V)} (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) (t : ZMod m)
    (z : V) {T : ℕ} (hlen : P.len t ≤ k)
    (hT : ∀ j : ℕ, j + 1 < P.len t → ∀ v,
      (A.filter (fun e => dom e.1 = P.c t + (j : ZMod k) ∧ e.2 = v)).card ≤ T) :
    ((centerE dom P A).filter (fun q => cdom dom P q.1 = t ∧ q.2 = z)).card ≤
      T ^ (P.len t - 1) *
        (A.filter (fun e => dom e.1 = P.c t + ((P.len t - 1 : ℕ) : ZMod k) ∧ e.2 = z)).card := by
  classical
  set Az := A.filter (fun e => dom e.1 = P.c t + ((P.len t - 1 : ℕ) : ZMod k) → e.2 = z)
    with hAz
  set f : V × V → Finset (V × V) := fun q =>
    if h : (arcSets dom P A t q.1 q.2).Nonempty then h.choose else ∅ with hf
  have hfmem : ∀ q ∈ (centerE dom P A).filter (fun q => cdom dom P q.1 = t ∧ q.2 = z),
      IsArcFrom dom P A t q.1 q.2 (f q) := by
    intro q hq
    obtain ⟨hqE, hqt, _⟩ := Finset.mem_filter.mp hq
    obtain ⟨t', X, hX⟩ := mem_centerE.mp hqE
    have ht : cdom dom P q.1 = t' := cdom_eq (dom_of_isArcFrom hA (mem_arcSets.mp hX)).1.symm
    have hne : (arcSets dom P A t q.1 q.2).Nonempty := ⟨X, (ht.symm.trans hqt) ▸ hX⟩
    simp only [hf, hne, ↓reduceDIte]
    exact mem_arcSets.mp hne.choose_spec
  have hcard : ((centerE dom P A).filter (fun q => cdom dom P q.1 = t ∧ q.2 = z)).card ≤
      (arcsFrom dom Az (P.c t) (P.len t)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro q hq
      have hX := hfmem q (Finset.mem_coe.mp hq)
      obtain ⟨-, -, hqz⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨e', he', he'd, he'2⟩ := (first_last_of_isArcFrom hX).2
      refine Finset.mem_coe.mpr (mem_arcsFrom.mpr ⟨fun e he => Finset.mem_filter.mpr
        ⟨hX.1.1 he, fun hed => ?_⟩, hX.1.2.1, hX.1.2.2.1, hX.1.2.2.2⟩)
      rw [injOn_dom_of_isArcSet hX.1 he he' (hed.trans he'd.symm), he'2, hqz]
    · intro q hq q' hq' hqq
      have hX := hfmem q (Finset.mem_coe.mp hq)
      have hX' := hfmem q' (Finset.mem_coe.mp hq')
      rw [hqq] at hX
      obtain ⟨h1, h2⟩ := eq_of_isArcFrom hX hX'
      exact Prod.ext h1 h2
  have hlast := card_arcsFrom_le_last Az (P.len t) (P.c t) (P.len_pos t) hlen
    (fun j hj v => (Finset.card_le_card (fun e he => by
      obtain ⟨heAz, hed⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp heAz).1, hed⟩)).trans (hT j hj v))
  have hsub : (Az.filter (fun e => dom e.1 = P.c t + ((P.len t - 1 : ℕ) : ZMod k))).card ≤
      (A.filter (fun e => dom e.1 = P.c t + ((P.len t - 1 : ℕ) : ZMod k) ∧ e.2 = z)).card := by
    apply Finset.card_le_card
    intro e he
    obtain ⟨heAz, hed⟩ := Finset.mem_filter.mp he
    obtain ⟨heA, himp⟩ := Finset.mem_filter.mp heAz
    exact Finset.mem_filter.mpr ⟨heA, hed, himp hed⟩
  exact hcard.trans (hlast.trans (Nat.mul_le_mul_left _ hsub))

/-- The top peel's two-step paths from position `2` number at most `T^(len 2 - 1) (16 w)^(len 3)`
times four per tuple of the graph: grouped by their closing pair `(z, x)`, kept only when `z` ranks
below `x`, each group is at most `T^(len 2 - 1)` times `z`'s degree, the smaller of the pair's, and
Lemma A over the closing window bounds the smaller degrees. -/
theorem card_pathsFrom_two_le [Fintype V] {k w : ℕ} [NeZero k] {G : ChainGraph V (ZMod k) w}
    {dom : V → ZMod k} (P : CutPlan k 4) {A : Finset (V × V)}
    (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) (hAE : A ⊆ G.E) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    {T : ℕ} (hlen2 : P.len 2 ≤ k)
    (hT : ∀ j : ℕ, j + 1 < P.len 2 → ∀ v,
      (A.filter (fun e => dom e.1 = P.c 2 + (j : ZMod k) ∧ e.2 = v)).card ≤ T)
    {s : ℕ} (hs : s < P.len 3)
    (hin : ∀ e ∈ A, ∀ r : ℕ, r < s → dom e.1 = P.c 3 + (r : ZMod k) →
      ¬ (G.FatIn e ∧ ¬ G.FatOut e))
    (hout : ∀ e ∈ A, ∀ r : ℕ, s < r → r < P.len 3 → dom e.1 = P.c 3 + (r : ZMod k) →
      ¬ (G.FatOut e ∧ ¬ G.FatIn e)) :
    (pathsFrom (topE (centerE dom P A) (cdom dom P) G.deg) (cdom dom P) 2).card ≤
      T ^ (P.len 2 - 1) * ((16 * w) ^ P.len 3 * (4 * G.E.card)) := by
  classical
  set E := centerE dom P A with hEdef
  set C := (topE E (cdom dom P) G.deg).filter (fun p => cdom dom P p.1 = 3) with hCdef
  set X : V × V → Finset (V × V) :=
    fun p => E.filter (fun q => cdom dom P q.1 = 2 ∧ q.2 = p.1) with hXdef
  have hgroup : (pathsFrom (topE E (cdom dom P) G.deg) (cdom dom P) 2).card ≤
      ∑ p ∈ C, (X p).card := by
    rw [← Finset.card_sigma]
    apply Finset.card_le_card_of_injOn (fun rs => (⟨rs.2, rs.1⟩ : Σ _ : V × V, V × V))
    · intro rs hrs
      obtain ⟨hmem, h12, h2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hrs)
      obtain ⟨hr, hs'⟩ := Finset.mem_product.mp hmem
      refine Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hs', ?_⟩,
        Finset.mem_filter.mpr ⟨topE_subset hr, h2, h12⟩⟩)
      rw [← h12, cdom_centerE hA (topE_subset hr), h2]
      rfl
    · intro rs _ rs' _ h
      have h1 : rs.2 = rs'.2 := congrArg Sigma.fst h
      have h2 : rs.1 = rs'.1 := eq_of_heq (Sigma.mk.inj h).2
      exact Prod.ext h2 h1
  have hC : ∀ b ∈ C, (arcSets dom P A 3 b.1 b.2).Nonempty := by
    intro b hb
    obtain ⟨hbT, hb3⟩ := Finset.mem_filter.mp hb
    obtain ⟨t', Y, hY⟩ := mem_centerE.mp (topE_subset hbT)
    have ht : cdom dom P b.1 = t' := cdom_eq (dom_of_isArcFrom hA (mem_arcSets.mp hY)).1.symm
    exact ⟨Y, (ht.symm.trans hb3) ▸ hY⟩
  have hterm : ∀ p ∈ C, (X p).card ≤ T ^ (P.len 2 - 1) * min (G.deg p.1) (G.deg p.2) := by
    intro p hp
    obtain ⟨hpT, hp3⟩ := Finset.mem_filter.mp hp
    have hbelow := (Finset.mem_filter.mp hpT).2.2 hp3
    have hdeg : G.deg p.1 ≤ G.deg p.2 := by
      rcases hbelow with h | ⟨h, _⟩
      · exact h.le
      · exact h.le
    have hcnt := card_inTo_centerE_le P hA 2 p.1 hlen2 hT
    have hin1 : (A.filter (fun e => dom e.1 = P.c 2 + ((P.len 2 - 1 : ℕ) : ZMod k) ∧
        e.2 = p.1)).card ≤ G.deg p.1 := by
      calc (A.filter (fun e => dom e.1 = P.c 2 + ((P.len 2 - 1 : ℕ) : ZMod k) ∧
            e.2 = p.1)).card ≤ (G.E.filter (fun e => e.2 = p.1)).card :=
            Finset.card_le_card (fun e he => Finset.mem_filter.mpr
              ⟨hAE (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2.2⟩)
        _ ≤ G.deg p.1 := Nat.le_add_left _ _
    calc (X p).card ≤ T ^ (P.len 2 - 1) * (A.filter (fun e =>
          dom e.1 = P.c 2 + ((P.len 2 - 1 : ℕ) : ZMod k) ∧ e.2 = p.1)).card := hcnt
      _ ≤ T ^ (P.len 2 - 1) * min (G.deg p.1) (G.deg p.2) :=
          Nat.mul_le_mul_left _ (le_min hin1 (hin1.trans hdeg))
  have hmin := sum_min_le_of_peak hrel hAE hs hin hout C hC G.deg G.deg
  have himg1 : ∑ x ∈ C.image Prod.fst, G.deg x ≤ 2 * G.E.card := by
    rw [← G.sum_deg]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have himg2 : ∑ y ∈ C.image Prod.snd, G.deg y ≤ 2 * G.E.card := by
    rw [← G.sum_deg]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  calc (pathsFrom (topE E (cdom dom P) G.deg) (cdom dom P) 2).card
      ≤ ∑ p ∈ C, (X p).card := hgroup
    _ ≤ ∑ p ∈ C, T ^ (P.len 2 - 1) * min (G.deg p.1) (G.deg p.2) := Finset.sum_le_sum hterm
    _ = T ^ (P.len 2 - 1) * ∑ p ∈ C, min (G.deg p.1) (G.deg p.2) := by rw [Finset.mul_sum]
    _ ≤ T ^ (P.len 2 - 1) * ((16 * w) ^ P.len 3 * (4 * G.E.card)) :=
        Nat.mul_le_mul_left _ (hmin.trans (Nat.mul_le_mul_left _ (by omega)))

/-- The cycles of `A` with their top at cut `0` of a four-cut plan have a value of size at most
twice the top peel's bound plus `2 k + 2` per arc set over the windows. -/
theorem exists_topPeel_cut_value [Fintype V] {k : ℕ} [NeZero k] {dom : V → ZMod k}
    (P : CutPlan k 4) {A : Finset (V × V)} (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1)
    (deg : V → ℕ) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom A).filter (fun x => topQ deg (fun s => x (P.c s)))).image tupleSet ∧
      t.size ≤ 2 * (4 * (topE (centerE dom P A) (cdom dom P) deg).card + 1 +
        3 * ∑ p ∈ (topE (centerE dom P A) (cdom dom P) deg).filter
          (fun p => cdom dom P p.1 = 0),
            (outOf (topE (centerE dom P A) (cdom dom P) deg) p.2).card +
        2 * ((pathsFrom (topE (centerE dom P A) (cdom dom P) deg) (cdom dom P) 1).card +
          (pathsFrom (topE (centerE dom P A) (cdom dom P) deg) (cdom dom P) 2).card)) +
        (2 * k + 2) * ∑ s, (arcsOver dom P A s).card := by
  have hE : ∀ b ∈ centerE dom P A, cdom dom P b.2 = cdom dom P b.1 + 1 :=
    fun b hb => cdom_centerE hA hb
  obtain ⟨t, hv, hex, hsz⟩ := exists_cut_value_filter P hA (valid_topPeel hE) (topQ deg)
    (exp_topPeel hE)
  refine ⟨t, hv, hex, hsz.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _)⟩
  have h := size_peelVal_le (E := topE (centerE dom P A) (cdom dom P) deg) (κ := cdom dom P)
    (fun b hb => hE b (topE_subset hb)) (fun _ => true)
  simpa only [cost, ↓reduceIte] using h

/-- A cycle cut four times has its top at cut `1`: its values at cuts `0` and `2` rank below its
value at cut `1`. -/
def topQ1 (deg : V → ℕ) (c : ZMod 4 → V) : Prop := Below deg (c 0) (c 1) ∧ Below deg (c 2) (c 1)

instance (deg : V → ℕ) : DecidablePred (topQ1 deg) := fun c => by
  unfold topQ1
  infer_instance

/-- The center pairs below the top at position `1`: from position `0` those whose first value
ranks below their second, from position `1` those whose second value ranks below their first, and
all others. -/
def topE1 (E : Finset (V × V)) (κ : V → ZMod 4) (deg : V → ℕ) : Finset (V × V) :=
  E.filter (fun p => (κ p.1 = 0 → Below deg p.1 p.2) ∧ (κ p.1 = 1 → Below deg p.2 p.1))

lemma topE1_subset : topE1 E κ deg ⊆ E := Finset.filter_subset _ _

/-- The center cycles of the pairs kept below position `1` are the center cycles with their top at
`1`. -/
lemma cycles_topE1 [Fintype V] (hE : ∀ b ∈ E, κ b.2 = κ b.1 + 1) :
    cycles κ (topE1 E κ deg) = (cycles κ E).filter (topQ1 deg) := by
  have h01 : (0 : ZMod 4) + 1 = 1 := by decide
  have h11 : (1 : ZMod 4) + 1 = 2 := by decide
  ext c
  rw [Finset.mem_filter]
  constructor
  · intro hc
    obtain ⟨_, h0, hall⟩ := Finset.mem_filter.mp hc
    have hcE : c ∈ cycles κ E :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, fun i => topE1_subset (hall i)⟩
    have hd := dom_of_mem_cycles hE hcE
    refine ⟨hcE, ?_, ?_⟩
    · have h := (Finset.mem_filter.mp (hall 0)).2.1 (hd 0)
      simp only [h01] at h
      exact h
    · have h := (Finset.mem_filter.mp (hall 1)).2.2 (hd 1)
      simp only [h11] at h
      exact h
  · rintro ⟨hcE, h1, h2⟩
    obtain ⟨_, h0, hall⟩ := Finset.mem_filter.mp hcE
    have hd := dom_of_mem_cycles hE hcE
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, fun i =>
      Finset.mem_filter.mpr ⟨hall i, fun hi => ?_, fun hi => ?_⟩⟩
    · have hi0 : i = 0 := (hd i).symm.trans hi
      subst hi0
      simp only [h01]
      exact h1
    · have hi1 : i = 1 := (hd i).symm.trans hi
      subst hi1
      simp only [h11]
      exact h2

/-- The peel of the pairs kept below position `1`, always into position `0`, stands for the center
cycles with their top at `1`. -/
theorem exp_topPeel1 [Fintype V] (hE : ∀ b ∈ E, κ b.2 = κ b.1 + 1) :
    (peelVal (topE1 E κ deg) κ (fun _ => false)).exp =
      ((cycles κ E).filter (topQ1 deg)).image tupleSet := by
  rw [exp_peelVal, cycles_topE1 hE]

theorem valid_topPeel1 (hE : ∀ b ∈ E, κ b.2 = κ b.1 + 1) :
    (peelVal (topE1 E κ deg) κ (fun _ => false)).Valid (fun b : V × V => κ b.1) :=
  valid_peelVal (fun b hb => hE b (topE1_subset hb)) _

/-- The cycles of `A` with their top at cut `1` of a four-cut plan have a value of size at most
twice the mirrored top peel's bound plus `2 k + 2` per arc set over the windows. -/
theorem exists_topPeel1_cut_value [Fintype V] {k : ℕ} [NeZero k] {dom : V → ZMod k}
    (P : CutPlan k 4) {A : Finset (V × V)} (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1)
    (deg : V → ℕ) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom A).filter (fun x => topQ1 deg (fun s => x (P.c s)))).image tupleSet ∧
      t.size ≤ 2 * (4 * (topE1 (centerE dom P A) (cdom dom P) deg).card + 1 +
        3 * ∑ p ∈ (topE1 (centerE dom P A) (cdom dom P) deg).filter
          (fun p => cdom dom P p.1 = 0),
            (inTo (topE1 (centerE dom P A) (cdom dom P) deg) p.1).card +
        2 * ((pathsFrom (topE1 (centerE dom P A) (cdom dom P) deg) (cdom dom P) 1).card +
          (pathsFrom (topE1 (centerE dom P A) (cdom dom P) deg) (cdom dom P) 2).card)) +
        (2 * k + 2) * ∑ s, (arcsOver dom P A s).card := by
  have hE : ∀ b ∈ centerE dom P A, cdom dom P b.2 = cdom dom P b.1 + 1 :=
    fun b hb => cdom_centerE hA hb
  obtain ⟨t, hv, hex, hsz⟩ := exists_cut_value_filter P hA (valid_topPeel1 hE) (topQ1 deg)
    (exp_topPeel1 hE)
  refine ⟨t, hv, hex, hsz.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ ?_) _)⟩
  have h := size_peelVal_le (E := topE1 (centerE dom P A) (cdom dom P) deg) (κ := cdom dom P)
    (fun b hb => hE b (topE1_subset hb)) (fun _ => false)
  simpa only [cost, Bool.false_eq_true, ↓reduceIte] using h

/-- The mirrored top peel's two-step paths from position `1` number at most
`T^(len 2 - 1) (16 w)^(len 1)` times four per tuple of the graph: grouped by their first pair
`(x, y)`, kept only when `y` ranks below `x`, each group is at most `T^(len 2 - 1)` times `y`'s
degree, the smaller of the pair's, and Lemma A over the second window bounds the smaller
degrees. -/
theorem card_pathsFrom_one_le [Fintype V] {k w : ℕ} [NeZero k] {G : ChainGraph V (ZMod k) w}
    {dom : V → ZMod k} (P : CutPlan k 4) {A : Finset (V × V)}
    (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) (hAE : A ⊆ G.E) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    {T : ℕ} (hlen2 : P.len 2 ≤ k)
    (hT : ∀ j : ℕ, 1 ≤ j → j < P.len 2 → ∀ v,
      (A.filter (fun e => dom e.1 = P.c 2 + (j : ZMod k) ∧ e.1 = v)).card ≤ T)
    {s : ℕ} (hs : s < P.len 1)
    (hin : ∀ e ∈ A, ∀ r : ℕ, r < s → dom e.1 = P.c 1 + (r : ZMod k) →
      ¬ (G.FatIn e ∧ ¬ G.FatOut e))
    (hout : ∀ e ∈ A, ∀ r : ℕ, s < r → r < P.len 1 → dom e.1 = P.c 1 + (r : ZMod k) →
      ¬ (G.FatOut e ∧ ¬ G.FatIn e)) :
    (pathsFrom (topE1 (centerE dom P A) (cdom dom P) G.deg) (cdom dom P) 1).card ≤
      T ^ (P.len 2 - 1) * ((16 * w) ^ P.len 1 * (4 * G.E.card)) := by
  classical
  set E := centerE dom P A with hEdef
  set C := (topE1 E (cdom dom P) G.deg).filter (fun p => cdom dom P p.1 = 1) with hCdef
  set X : V × V → Finset (V × V) :=
    fun p => E.filter (fun r => cdom dom P r.1 = 2 ∧ r.1 = p.2) with hXdef
  have hgroup : (pathsFrom (topE1 E (cdom dom P) G.deg) (cdom dom P) 1).card ≤
      ∑ p ∈ C, (X p).card := by
    rw [← Finset.card_sigma]
    apply Finset.card_le_card_of_injOn (fun qr => (⟨qr.1, qr.2⟩ : Σ _ : V × V, V × V))
    · intro qr hqr
      obtain ⟨hmem, h12, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hqr)
      obtain ⟨hq, hr⟩ := Finset.mem_product.mp hmem
      refine Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hq, h1⟩,
        Finset.mem_filter.mpr ⟨topE1_subset hr, ?_, h12.symm⟩⟩)
      rw [← h12, cdom_centerE hA (topE1_subset hq), h1]
      rfl
    · intro qr _ qr' _ h
      have h1 : qr.1 = qr'.1 := congrArg Sigma.fst h
      have h2 : qr.2 = qr'.2 := eq_of_heq (Sigma.mk.inj h).2
      exact Prod.ext h1 h2
  have hC : ∀ b ∈ C, (arcSets dom P A 1 b.1 b.2).Nonempty := by
    intro b hb
    obtain ⟨hbT, hb1⟩ := Finset.mem_filter.mp hb
    obtain ⟨t', Y, hY⟩ := mem_centerE.mp (topE1_subset hbT)
    have ht : cdom dom P b.1 = t' := cdom_eq (dom_of_isArcFrom hA (mem_arcSets.mp hY)).1.symm
    exact ⟨Y, (ht.symm.trans hb1) ▸ hY⟩
  have hterm : ∀ p ∈ C, (X p).card ≤ T ^ (P.len 2 - 1) * min (G.deg p.1) (G.deg p.2) := by
    intro p hp
    obtain ⟨hpT, hp1⟩ := Finset.mem_filter.mp hp
    have hbelow := (Finset.mem_filter.mp hpT).2.2 hp1
    have hdeg : G.deg p.2 ≤ G.deg p.1 := by
      rcases hbelow with h | ⟨h, _⟩
      · exact h.le
      · exact h.le
    have hcnt := card_outOf_centerE_le P hA 2 p.2 hlen2 hT
    have hout1 : (A.filter (fun e => dom e.1 = P.c 2 ∧ e.1 = p.2)).card ≤ G.deg p.2 := by
      calc (A.filter (fun e => dom e.1 = P.c 2 ∧ e.1 = p.2)).card
          ≤ (G.E.filter (fun e => e.1 = p.2)).card :=
            Finset.card_le_card (fun e he => Finset.mem_filter.mpr
              ⟨hAE (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2.2⟩)
        _ ≤ G.deg p.2 := Nat.le_add_right _ _
    calc (X p).card ≤ T ^ (P.len 2 - 1) *
          (A.filter (fun e => dom e.1 = P.c 2 ∧ e.1 = p.2)).card := hcnt
      _ ≤ T ^ (P.len 2 - 1) * min (G.deg p.1) (G.deg p.2) :=
          Nat.mul_le_mul_left _ (le_min (hout1.trans hdeg) hout1)
  have hmin := sum_min_le_of_peak hrel hAE hs hin hout C hC G.deg G.deg
  have himg1 : ∑ x ∈ C.image Prod.fst, G.deg x ≤ 2 * G.E.card := by
    rw [← G.sum_deg]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have himg2 : ∑ y ∈ C.image Prod.snd, G.deg y ≤ 2 * G.E.card := by
    rw [← G.sum_deg]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  calc (pathsFrom (topE1 E (cdom dom P) G.deg) (cdom dom P) 1).card
      ≤ ∑ p ∈ C, (X p).card := hgroup
    _ ≤ ∑ p ∈ C, T ^ (P.len 2 - 1) * min (G.deg p.1) (G.deg p.2) := Finset.sum_le_sum hterm
    _ = T ^ (P.len 2 - 1) * ∑ p ∈ C, min (G.deg p.1) (G.deg p.2) := by rw [Finset.mul_sum]
    _ ≤ T ^ (P.len 2 - 1) * ((16 * w) ^ P.len 1 * (4 * G.E.card)) :=
        Nat.mul_le_mul_left _ (hmin.trans (Nat.mul_le_mul_left _ (by omega)))

omit [LinearOrder V] in
/-- A center pair over a window of one position is a tuple of `A` at that window's cut. -/
lemma mem_of_centerE_len_one [Fintype V] {k m : ℕ} [NeZero k] [NeZero m] {dom : V → ZMod k}
    {P : CutPlan k m} {A : Finset (V × V)} (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) {t : ZMod m}
    (hlen : P.len t = 1) {q : V × V} (hq : q ∈ centerE dom P A) (hqt : cdom dom P q.1 = t) :
    q ∈ A ∧ dom q.1 = P.c t := by
  obtain ⟨t', X, hX⟩ := mem_centerE.mp hq
  have ht : cdom dom P q.1 = t' := cdom_eq (dom_of_isArcFrom hA (mem_arcSets.mp hX)).1.symm
  have hXa : IsArcFrom dom P A t q.1 q.2 X := (ht.symm.trans hqt) ▸ mem_arcSets.mp hX
  obtain ⟨⟨e, he, hed, he1⟩, ⟨e', he', he'd, he'2⟩⟩ := first_last_of_isArcFrom hXa
  rw [hlen] at he'd
  have hee : e' = e := injOn_dom_of_isArcSet hXa.1 he' he (he'd.trans hed.symm)
  have hqe : q = e := Prod.ext he1.symm (by rw [← he'2, hee])
  refine ⟨hqe ▸ hXa.1.1 he, ?_⟩
  rw [hqe, hed, Nat.cast_zero, add_zero]

/-- Center pairs into `z` that are tuples of `G` number at most `z`'s degree. -/
lemma card_inTo_le_deg {k' w : ℕ} (G : ChainGraph V (ZMod k') w) {z : V}
    (hsub : ∀ q ∈ inTo E z, q ∈ G.E) : (inTo E z).card ≤ G.deg z := by
  classical
  calc (inTo E z).card ≤ (G.E.filter (fun e => e.2 = z)).card :=
        Finset.card_le_card (fun q hq => Finset.mem_filter.mpr ⟨hsub q hq, (mem_inTo.mp hq).2⟩)
    _ ≤ G.deg z := Nat.le_add_left _ _

/-- The mirrored top peel's root pays at most `(16 w)^len` times four per tuple of the graph: a
kept root pair pays the pairs into its first value, single tuples at the last window, at most that
value's degree, which ranks below its second value's, and Lemma A over the first window bounds the
smaller degrees. -/
theorem sum_root1_le [Fintype V] {k w : ℕ} [NeZero k] {G : ChainGraph V (ZMod k) w}
    {dom : V → ZMod k} (P : CutPlan k 4) {A : Finset (V × V)}
    (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) (hAE : A ⊆ G.E) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    {s : ℕ} (hs : s < P.len 0)
    (hin : ∀ e ∈ A, ∀ r : ℕ, r < s → dom e.1 = P.c 0 + (r : ZMod k) →
      ¬ (G.FatIn e ∧ ¬ G.FatOut e))
    (hout : ∀ e ∈ A, ∀ r : ℕ, s < r → r < P.len 0 → dom e.1 = P.c 0 + (r : ZMod k) →
      ¬ (G.FatOut e ∧ ¬ G.FatIn e))
    (h3 : ∀ q ∈ centerE dom P A, cdom dom P q.1 = 3 → q ∈ G.E) :
    ∑ p ∈ (topE1 (centerE dom P A) (cdom dom P) G.deg).filter (fun p => cdom dom P p.1 = 0),
      (inTo (topE1 (centerE dom P A) (cdom dom P) G.deg) p.1).card ≤
        (16 * w) ^ P.len 0 * (4 * G.E.card) := by
  classical
  set C := (topE1 (centerE dom P A) (cdom dom P) G.deg).filter (fun p => cdom dom P p.1 = 0)
    with hCdef
  have hC : ∀ b ∈ C, (arcSets dom P A 0 b.1 b.2).Nonempty := by
    intro b hb
    obtain ⟨hbT, hb0⟩ := Finset.mem_filter.mp hb
    obtain ⟨t', X, hX⟩ := mem_centerE.mp (topE1_subset hbT)
    have ht : cdom dom P b.1 = t' := cdom_eq (dom_of_isArcFrom hA (mem_arcSets.mp hX)).1.symm
    have ht0 : t' = 0 := ht.symm.trans hb0
    exact ⟨X, ht0 ▸ hX⟩
  have hterm : ∀ p ∈ C, (inTo (topE1 (centerE dom P A) (cdom dom P) G.deg) p.1).card ≤
      min (G.deg p.1) (G.deg p.2) := by
    intro p hp
    obtain ⟨hpT, hp0⟩ := Finset.mem_filter.mp hp
    have hbelow := (Finset.mem_filter.mp hpT).2.1 hp0
    have hle : (inTo (topE1 (centerE dom P A) (cdom dom P) G.deg) p.1).card ≤ G.deg p.1 := by
      apply card_inTo_le_deg G
      intro q hq
      obtain ⟨hqT, hq2⟩ := mem_inTo.mp hq
      apply h3 q (topE1_subset hqT)
      have h := cdom_centerE hA (topE1_subset hqT)
      rw [hq2, hp0] at h
      generalize cdom dom P q.1 = a at h ⊢
      revert a
      decide
    have hdeg : G.deg p.1 ≤ G.deg p.2 := by
      rcases hbelow with h | ⟨h, _⟩
      · exact h.le
      · exact h.le
    exact le_min hle (hle.trans hdeg)
  have hmin := sum_min_le_of_peak hrel hAE hs hin hout C hC G.deg G.deg
  have himg1 : ∑ x ∈ C.image Prod.fst, G.deg x ≤ 2 * G.E.card := by
    rw [← G.sum_deg]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have himg2 : ∑ y ∈ C.image Prod.snd, G.deg y ≤ 2 * G.E.card := by
    rw [← G.sum_deg]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  calc ∑ p ∈ C, (inTo (topE1 (centerE dom P A) (cdom dom P) G.deg) p.1).card
      ≤ ∑ p ∈ C, min (G.deg p.1) (G.deg p.2) := Finset.sum_le_sum hterm
    _ ≤ (16 * w) ^ P.len 0 * (∑ x ∈ C.image Prod.fst, G.deg x +
          ∑ y ∈ C.image Prod.snd, G.deg y) := hmin
    _ ≤ (16 * w) ^ P.len 0 * (4 * G.E.card) := Nat.mul_le_mul_left _ (by omega)

/-- The cycles of `A` with their top at cut `0` of a four-cut plan whose second window is one
position, its tuples not fat at their second values alone, have a value of size at most
`2 (4 U + 1 + 3 (16 w)^(len 0) 4 |E| + 2 (16 U w + T^(len 2 - 1) (16 w)^(len 3) 4 |E|))` plus
`(2 k + 2) U`,
`U` bounding the arc sets over the windows and `T` the tuples into each value at the third window's
positions before its last. -/
theorem exists_topPeel_value [Fintype V] {k w : ℕ} [NeZero k] {G : ChainGraph V (ZMod k) w}
    {dom : V → ZMod k} (P : CutPlan k 4) {A : Finset (V × V)}
    (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) (hAE : A ⊆ G.E) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    {U : ℕ} (hU : ∑ s, (arcsOver dom P A s).card ≤ U)
    {s0 : ℕ} (hs0 : s0 < P.len 0)
    (hin0 : ∀ e ∈ A, ∀ r : ℕ, r < s0 → dom e.1 = P.c 0 + (r : ZMod k) →
      ¬ (G.FatIn e ∧ ¬ G.FatOut e))
    (hout0 : ∀ e ∈ A, ∀ r : ℕ, s0 < r → r < P.len 0 → dom e.1 = P.c 0 + (r : ZMod k) →
      ¬ (G.FatOut e ∧ ¬ G.FatIn e))
    (hlen1 : P.len 1 = 1)
    (hnot1 : ∀ e ∈ A, dom e.1 = P.c 1 → ¬ (G.FatIn e ∧ ¬ G.FatOut e))
    {T : ℕ} (hlen2 : P.len 2 ≤ k)
    (hT : ∀ j : ℕ, j + 1 < P.len 2 → ∀ v,
      (A.filter (fun e => dom e.1 = P.c 2 + (j : ZMod k) ∧ e.2 = v)).card ≤ T)
    {s3 : ℕ} (hs3 : s3 < P.len 3)
    (hin3 : ∀ e ∈ A, ∀ r : ℕ, r < s3 → dom e.1 = P.c 3 + (r : ZMod k) →
      ¬ (G.FatIn e ∧ ¬ G.FatOut e))
    (hout3 : ∀ e ∈ A, ∀ r : ℕ, s3 < r → r < P.len 3 → dom e.1 = P.c 3 + (r : ZMod k) →
      ¬ (G.FatOut e ∧ ¬ G.FatIn e)) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom A).filter (fun x => topQ G.deg (fun s => x (P.c s)))).image tupleSet ∧
      t.size ≤ 2 * (4 * U + 1 + 3 * ((16 * w) ^ P.len 0 * (4 * G.E.card)) +
        2 * (U * (w * 16) + T ^ (P.len 2 - 1) * ((16 * w) ^ P.len 3 * (4 * G.E.card)))) +
        (2 * k + 2) * U := by
  obtain ⟨t, hv, hex, hsz⟩ := exists_topPeel_cut_value P hA G.deg
  refine ⟨t, hv, hex, hsz.trans ?_⟩
  have hcE : (centerE dom P A).card ≤ U := (card_centerE_le P hA).trans hU
  have htopE : (topE (centerE dom P A) (cdom dom P) G.deg).card ≤ U :=
    (Finset.card_le_card topE_subset).trans hcE
  have h1 : ∀ q ∈ centerE dom P A, cdom dom P q.1 = 1 → q ∈ G.E :=
    fun q hq hq1 => hAE (mem_of_centerE_len_one hA hlen1 hq hq1).1
  have hroot := sum_root_le P hA hAE hrel hs0 hin0 hout0 h1
  have hp1 : (pathsFrom (topE (centerE dom P A) (cdom dom P) G.deg) (cdom dom P) 1).card ≤
      U * (w * 16) := by
    have h := card_pathsFrom_le_of_notInAlone (E := topE (centerE dom P A) (cdom dom P) G.deg) G
      (fun b hb => cdom_centerE hA (topE_subset hb)) (j := 1) (fun q hq hq1 => by
        obtain ⟨hqA, hqd⟩ := mem_of_centerE_len_one hA hlen1 (topE_subset hq) hq1
        exact ⟨hAE hqA, hnot1 q hqA hqd⟩)
    exact h.trans (Nat.mul_le_mul_right _
      ((Finset.card_le_card (Finset.filter_subset _ _)).trans htopE))
  have hp2 := card_pathsFrom_two_le P hA hAE hrel hlen2 hT hs3 hin3 hout3
  gcongr

/-- The cycles of `A` with their top at cut `1` of a four-cut plan whose last window is one
position, its tuples not fat at their first values alone, have a value of size at most
`2 (4 U + 1 + 3 (16 w)^(len 0) 4 |E| + 2 (T^(len 2 - 1) (16 w)^(len 1) 4 |E| + 16 U w))` plus
`(2 k + 2) U`, `U` bounding the arc sets over the windows and `T` the tuples out of each value at
the third window's positions after its first. -/
theorem exists_topPeel1_value [Fintype V] {k w : ℕ} [NeZero k] {G : ChainGraph V (ZMod k) w}
    {dom : V → ZMod k} (P : CutPlan k 4) {A : Finset (V × V)}
    (hA : ∀ e ∈ A, dom e.2 = dom e.1 + 1) (hAE : A ⊆ G.E) (hrel : ∀ e ∈ G.E, G.rel e = dom e.1)
    {U : ℕ} (hU : ∑ s, (arcsOver dom P A s).card ≤ U)
    {s0 : ℕ} (hs0 : s0 < P.len 0)
    (hin0 : ∀ e ∈ A, ∀ r : ℕ, r < s0 → dom e.1 = P.c 0 + (r : ZMod k) →
      ¬ (G.FatIn e ∧ ¬ G.FatOut e))
    (hout0 : ∀ e ∈ A, ∀ r : ℕ, s0 < r → r < P.len 0 → dom e.1 = P.c 0 + (r : ZMod k) →
      ¬ (G.FatOut e ∧ ¬ G.FatIn e))
    {s1 : ℕ} (hs1 : s1 < P.len 1)
    (hin1 : ∀ e ∈ A, ∀ r : ℕ, r < s1 → dom e.1 = P.c 1 + (r : ZMod k) →
      ¬ (G.FatIn e ∧ ¬ G.FatOut e))
    (hout1 : ∀ e ∈ A, ∀ r : ℕ, s1 < r → r < P.len 1 → dom e.1 = P.c 1 + (r : ZMod k) →
      ¬ (G.FatOut e ∧ ¬ G.FatIn e))
    {T : ℕ} (hlen2 : P.len 2 ≤ k)
    (hT : ∀ j : ℕ, 1 ≤ j → j < P.len 2 → ∀ v,
      (A.filter (fun e => dom e.1 = P.c 2 + (j : ZMod k) ∧ e.1 = v)).card ≤ T)
    (hlen3 : P.len 3 = 1)
    (hnot3 : ∀ e ∈ A, dom e.1 = P.c 3 → ¬ (G.FatOut e ∧ ¬ G.FatIn e)) :
    ∃ t : FVal (V × V), t.Valid (fun e : V × V => dom e.1) ∧
      t.exp = ((cycles dom A).filter (fun x => topQ1 G.deg (fun s => x (P.c s)))).image tupleSet ∧
      t.size ≤ 2 * (4 * U + 1 + 3 * ((16 * w) ^ P.len 0 * (4 * G.E.card)) +
        2 * (T ^ (P.len 2 - 1) * ((16 * w) ^ P.len 1 * (4 * G.E.card)) + U * (w * 16))) +
        (2 * k + 2) * U := by
  obtain ⟨t, hv, hex, hsz⟩ := exists_topPeel1_cut_value P hA G.deg
  refine ⟨t, hv, hex, hsz.trans ?_⟩
  have hcE : (centerE dom P A).card ≤ U := (card_centerE_le P hA).trans hU
  have htopE : (topE1 (centerE dom P A) (cdom dom P) G.deg).card ≤ U :=
    (Finset.card_le_card topE1_subset).trans hcE
  have h3 : ∀ q ∈ centerE dom P A, cdom dom P q.1 = 3 → q ∈ G.E :=
    fun q hq hq3 => hAE (mem_of_centerE_len_one hA hlen3 hq hq3).1
  have hroot := sum_root1_le P hA hAE hrel hs0 hin0 hout0 h3
  have hp1 := card_pathsFrom_one_le P hA hAE hrel hlen2 hT hs1 hin1 hout1
  have hp2 : (pathsFrom (topE1 (centerE dom P A) (cdom dom P) G.deg) (cdom dom P) 2).card ≤
      U * (w * 16) := by
    have h := card_pathsFrom_le_of_notOutAlone
      (E := topE1 (centerE dom P A) (cdom dom P) G.deg) G
      (fun b hb => cdom_centerE hA (topE1_subset hb)) (j := 2) (fun r hr hr3 => by
        obtain ⟨hrA, hrd⟩ := mem_of_centerE_len_one hA hlen3 (topE1_subset hr)
          (hr3.trans (by decide))
        exact ⟨hAE hrA, hnot3 r hrA hrd⟩)
    exact h.trans (Nat.mul_le_mul_right _
      ((Finset.card_le_card (Finset.filter_subset _ _)).trans htopE))
  gcongr

end CutValue

end BaseMonoidLattice
