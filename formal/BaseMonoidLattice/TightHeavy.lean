/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.CaseCPairs
public import BaseMonoidLattice.Tight

/-!
# The tight family's heavy pairs are not `O(w N)`

`docs/MULTI_BASE_LATTICE.md`, O4: the tight family (`Tight.lean`) read by the checker's
classification (`CaseCPairs.lean`) under its stated cover (`chT`, the cover `ch` of `w + 1`
chains), so its largest width is at most `w + 1` (`maxWidth_le`). Rest start `0` holds every alpha:
its tuple to the alpha is alone in chain `0` among the alpha's in-tuples, and shares that chain
with the other alphas' (`mem_holders_alpha`). Every alpha reaches every block value `zid g s`
through its block's forward hub (`witness_ne`), and every block value reaches rest start `0` through
its block's first backward hub, thin there (`reach_zid`). So every pair of an alpha and a block
value is heavy (`heavy_ge`): `w^3 w^2 (2 w^3) = 2 w^8` heavy pairs against `N` of about `11 w^6`,
`2 w / 11` of `W N` and rising, so they are not `O(w N)` (`heavy_not_linear`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace TightHeavy

open CaseCPairs Tight SixDomains

/-- The tight family's stated cover, chain numbers as naturals. -/
def chT (w i : ℕ) (t : ℕ × ℕ) : ℕ := (Tight.ch w i t).val

variable {w : ℕ}

lemma off_pos (hw : 1 ≤ w) : 0 < off w := by
  unfold off H L M
  positivity

/-- The tight family's largest width is at most `w + 1`. -/
theorem maxWidth_le (hw : 1 ≤ w) : maxWidth (rel w) ≤ w + 1 :=
  Finset.sup_le (fun j hj => FlatCycles.width_le ⟨fun c => (rel w j).filter (fun t => ch w j t = c),
    fun t ht => Finset.mem_biUnion.mpr ⟨ch w j t, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨ht, rfl⟩⟩,
    fun _ t ht t' ht' => ch_chain hw j (Finset.mem_range.mp hj) t (Finset.mem_filter.mp ht).1 t'
      (Finset.mem_filter.mp ht').1
      ((Finset.mem_filter.mp ht).2.trans (Finset.mem_filter.mp ht').2.symm)⟩)

lemma chT5_core (hw : 1 ≤ w) {v : ℕ} : chT w 5 (0, v) = 0 := by
  have hoff := off_pos hw
  simp only [chT, Tight.ch, Tight.craw]
  split_ifs <;> omega

lemma chT5_priv {v s : ℕ} : chT w 5 (yid w v s, v) = w := by
  simp only [chT, Tight.ch, Tight.craw]
  split_ifs with h
  · omega
  · exfalso
    unfold yid at h
    omega

lemma chT0_core {c v k : ℕ} (hc : c < w) (hv : v < M w) (hk : k < 2) :
    chT w 0 (v, xid w c v k) = c := by
  simp only [chT, Tight.ch]
  rw [craw0_core hc hv hk]
  omega

/-- Rest start `0` holds every alpha. -/
lemma mem_holders_alpha (hw : 2 ≤ w) {v : ℕ} (hv : v < M w) :
    v ∈ holders (rel w) (chT w) 0 := by
  have hM : 2 ≤ M w := by unfold M; nlinarith
  rw [mem_holders]
  refine ⟨mem_rel5.mpr (Or.inl ⟨v, hv, rfl⟩), ?_, ?_⟩
  · unfold inRun
    rw [Finset.card_eq_one]
    refine ⟨(0, v), Finset.ext (fun t => ?_)⟩
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨ht, h2, h3⟩
      rcases mem_rel5.mp ht with ⟨v', -, rfl⟩ | ⟨v', s, -, rfl⟩
      · dsimp only at h2
        rw [h2]
      · exfalso
        dsimp only at h2
        subst h2
        rw [chT5_priv, chT5_core (by omega)] at h3
        omega
    · rintro rfl
      exact ⟨mem_rel5.mpr (Or.inl ⟨v, hv, rfl⟩), rfl, rfl⟩
  · unfold outRun
    obtain ⟨v', hv', hne⟩ : ∃ v' < M w, v' ≠ v := by
      rcases Nat.eq_zero_or_pos v with rfl | hpos
      · exact ⟨1, by omega, by omega⟩
      · exact ⟨0, by omega, by omega⟩
    have hsub : ({(0, v), (0, v')} : Finset (ℕ × ℕ)) ⊆ (rel w 5).filter
        (fun t => t.1 = (0, v).1 ∧ chT w 5 t = chT w 5 (0, v)) := by
      intro t ht
      rw [Finset.mem_insert, Finset.mem_singleton] at ht
      rw [Finset.mem_filter]
      rcases ht with rfl | rfl
      · exact ⟨mem_rel5.mpr (Or.inl ⟨v, hv, rfl⟩), rfl, rfl⟩
      · exact ⟨mem_rel5.mpr (Or.inl ⟨v', hv', rfl⟩), rfl,
          by rw [chT5_core (by omega), chT5_core (by omega)]⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair (fun h => hne (Prod.mk.inj h).2.symm)] at hcard
    exact hcard

/-- Every alpha reaches every block value through its block's forward hub. -/
lemma witness_ne (hw : 1 ≤ w) {v g s : ℕ} (hv : v < M w) (hg : g < H w) (hs : s < L w) :
    (witness (rel w) (chT w) v (zid w g s)).Nonempty := by
  have hc : g / w < w := Nat.div_lt_of_lt_mul (by unfold H at hg; exact hg)
  have hc2 : g % w < w := Nat.mod_lt _ (by omega)
  have hhub : hid w (g / w) (g % w) = g := by
    unfold hid
    exact Nat.div_add_mod' g w
  refine ⟨hid w (g / w) (g % w), mem_witness.mpr ⟨xid w (g / w) v 0, ?_, ?_, ?_, ?_⟩⟩
  · exact mem_rel0.mpr (Or.inl ⟨g / w, v, 0, ⟨hc, hv, by norm_num⟩, rfl⟩)
  · unfold outRun
    have hsub : ({(v, xid w (g / w) v 0), (v, xid w (g / w) v 1)} : Finset (ℕ × ℕ)) ⊆
        (rel w 0).filter (fun t => t.1 = (v, xid w (g / w) v 0).1 ∧
          chT w 0 t = chT w 0 (v, xid w (g / w) v 0)) := by
      intro t ht
      rw [Finset.mem_insert, Finset.mem_singleton] at ht
      rw [Finset.mem_filter]
      rcases ht with rfl | rfl
      · exact ⟨mem_rel0.mpr (Or.inl ⟨g / w, v, 0, ⟨hc, hv, by norm_num⟩, rfl⟩), rfl, rfl⟩
      · refine ⟨mem_rel0.mpr (Or.inl ⟨g / w, v, 1, ⟨hc, hv, by norm_num⟩, rfl⟩), rfl, ?_⟩
        rw [chT0_core hc hv (by norm_num), chT0_core hc hv (by norm_num)]
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair (fun h => by simp only [Prod.mk.injEq, xid] at h; omega)] at hcard
    exact hcard
  · exact mem_rel1.mpr (Or.inl ⟨g / w, v, g % w, ⟨hc, hv, hc2⟩, rfl⟩)
  · rw [hhub]
    exact mem_rel2.mpr (Or.inl ⟨g, s, ⟨hg, hs⟩, rfl⟩)

/-- Every block value reaches rest start `0` through its block's first backward hub, whose tuple to
`0` is its only one. -/
lemma reach_zid (hw : 2 ≤ w) {g s : ℕ} (hg : g < H w) (hs : s < L w) :
    Reach (rel w) (chT w) (zid w g s) 0 := by
  have hoff := off_pos (w := w) (by omega)
  have hb : bid w g 0 < off w := by
    unfold bid off
    have : g * w + w ≤ H w * w := by
      have := Nat.mul_le_mul_right w (show g + 1 ≤ H w by omega)
      rwa [Nat.add_mul, one_mul] at this
    have hL : w ≤ L w := by unfold L M; nlinarith
    have : H w * w ≤ H w * L w := Nat.mul_le_mul_left _ hL
    omega
  refine ⟨⟨(bid w g 0, 0), mem_rel4.mpr (Or.inl ⟨g, 0, ⟨hg, by omega⟩, rfl⟩), rfl, ?_,
    mem_rel3.mpr (Or.inl ⟨g, s, 0, ⟨hg, hs, by omega⟩, rfl⟩)⟩,
    ⟨0, mem_holders_alpha hw (by unfold M; positivity)⟩⟩
  unfold outRun
  rw [Finset.card_eq_one]
  refine ⟨(bid w g 0, 0), Finset.ext (fun t => ?_)⟩
  rw [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨ht, h1, -⟩
    rcases mem_rel4.mp ht with ⟨g', c3, ⟨hg', hc3⟩, rfl⟩ | hd
    · dsimp only at h1
      unfold bid at h1
      have := radix_inj (B := w) hc3 (by omega) h1
      rw [this.1, this.2]
    · exfalso
      obtain ⟨v, s', -, rfl⟩ := mem_diag.mp hd
      dsimp only at h1
      unfold yid at h1
      omega
  · rintro rfl
    exact ⟨mem_rel4.mpr (Or.inl ⟨g, 0, ⟨hg, by omega⟩, rfl⟩), rfl, rfl⟩

/-- Every pair of an alpha and a block value is heavy: at least `w^3 w^2 (2 w^3)` heavy pairs. -/
theorem heavy_ge (hw : 2 ≤ w) :
    M w * (H w * L w) ≤ (heavyPairs (rel w) (chT w)).card := by
  have hM : 2 * (w + 1) < M w := by unfold M; nlinarith
  calc M w * (H w * L w) = (range (M w) ×ˢ (range (H w) ×ˢ range (L w))).card := by
        rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range,
          Finset.card_range]
    _ ≤ _ := Finset.card_le_card_of_injOn (fun x => (x.1, zid w x.2.1 x.2.2))
        (fun x hx => ?_) (fun x hx y hy hxy => ?_)
  · obtain ⟨hv, hg, hs⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hx) |>.imp_right
      Finset.mem_product.mp
    rw [Finset.mem_range] at hv hg hs
    have hU : range (M w) ⊆ users (rel w) (chT w) (zid w x.2.1 x.2.2) 0 := by
      intro v hv'
      rw [Finset.mem_range] at hv'
      exact mem_users.mpr ⟨mem_holders_alpha hw hv', witness_ne (by omega) hv' hg hs⟩
    have hcard := Finset.card_le_card hU
    rw [Finset.card_range] at hcard
    have h1 := maxWidth_le (w := w) (by omega)
    exact Finset.mem_coe.mpr (mem_heavyPairs.mpr ⟨0, reach_zid hw hg hs, by omega,
      hU (Finset.mem_range.mpr hv)⟩)
  · obtain ⟨-, -, hs⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hx) |>.imp_right
      Finset.mem_product.mp
    obtain ⟨-, -, hs'⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hy) |>.imp_right
      Finset.mem_product.mp
    rw [Finset.mem_range] at hs hs'
    simp only [Prod.mk.injEq] at hxy
    unfold zid at hxy
    obtain ⟨h1, h2⟩ := radix_inj hs hs' hxy.2
    exact Prod.ext hxy.1 (Prod.ext h1 h2)

/-- The tight family's heavy pairs are not `O(w N)`: for every `C`, at `w = 8 C + 8` they exceed
`C (w + 1) N`, `w + 1` bounding its largest width. -/
theorem heavy_not_linear (C : ℕ) : ∃ w, ∃ hw : 1 ≤ w, maxWidth (rel w) ≤ w + 1 ∧
    C * (w + 1) * (graph w hw).E.card < (heavyPairs (rel w) (chT w)).card := by
  set w := 8 * C + 8 with hwd
  have hw1 : 1 ≤ w := by omega
  refine ⟨w, hw1, maxWidth_le hw1, ?_⟩
  have hge := heavy_ge (w := w) (by omega)
  have hN := card_N (w := w) hw1
  have hP : P w ≤ 2 * w ^ 3 := by
    unfold P M
    have : 8 ≤ w * w * w := by nlinarith
    have h3 : w ^ 3 = w * w * w := by ring
    omega
  have hMP : M w * P w ≤ 2 * w ^ 6 := by
    have : M w = w ^ 3 := by unfold M; ring
    rw [this]
    calc w ^ 3 * P w ≤ w ^ 3 * (2 * w ^ 3) := Nat.mul_le_mul_left _ hP
      _ = 2 * w ^ 6 := by ring
  have hw7 : 7 ≤ w := by omega
  have a5 : w ^ 5 * 7 ≤ w ^ 6 := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hw7
  have a4 : w ^ 4 * 7 ≤ w ^ 5 := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hw7
  have a3 : w ^ 3 * 7 ≤ w ^ 4 := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hw7
  have hN15 : (graph w hw1).E.card ≤ 15 * w ^ 6 := by omega
  have hR : M w * (H w * L w) = 2 * w ^ 8 := by
    unfold L
    unfold M H
    ring
  rw [hR] at hge
  have hk : 15 * C * (w + 1) < 2 * (w * w) := by rw [hwd]; nlinarith
  have hpos : 0 < w ^ 6 := by positivity
  calc C * (w + 1) * (graph w hw1).E.card ≤ C * (w + 1) * (15 * w ^ 6) :=
        Nat.mul_le_mul_left _ hN15
    _ = 15 * C * (w + 1) * w ^ 6 := by ring
    _ < 2 * (w * w) * w ^ 6 := (Nat.mul_lt_mul_right hpos).mpr hk
    _ = 2 * w ^ 8 := by ring
    _ ≤ _ := hge

end TightHeavy

end BaseMonoidLattice
