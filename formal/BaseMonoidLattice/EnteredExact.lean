/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.EnteredWalker

/-!
# R13's meeting states, exactly

`docs/MULTI_BASE_LATTICE.md`, refutation R13, on the entered walker family (`EnteredWalker.lean`,
`n = w s` times per `y1`). A walker wedge `(i, b)` needs exactly the forward meeting states
`(t - 2 d, d)` of its times `t = b s + t'`, `t' < n`, and chains `d < w` with `2 d ≤ t`
(`needF_eq`): with `s ≥ 2 w`, `w n` of them when `b ≥ 1` (`card_needF_pos`) and `w n - w (w - 1)`
when `b = 0` (`card_needF_zero`), so `w (w n - w + 1)` per walker (`needF_walker_sum`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace EnteredWalker

open SixDomains

/-- The pairs `(t', d)` of a walker wedge's forward meeting states: time `b s + t'`, `t' < w s`,
chain `d < w`, `2 d ≤ b s + t'`. -/
def PT (w s b : ℕ) : Finset (ℕ × ℕ) :=
  (range (w * s) ×ˢ range w).filter (fun x => 2 * x.2 ≤ b * s + x.1)

/-- A walker wedge's forward meeting states. -/
def FS (w s b : ℕ) [NeZero w] : Finset (ℕ × Fin w) :=
  (PT w s b).image (fun x => (6 * (b * s + x.1 - 2 * x.2) + 3, ClosedWalker.fin w x.2))

variable {w k s : ℕ} [NeZero w] [NeZero s]

omit [NeZero s] in
lemma card_FS {b : ℕ} : (FS w s b).card = (PT w s b).card := by
  unfold FS
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  simp only [PT, Finset.coe_filter, Finset.mem_product, Finset.mem_range,
    Set.mem_ofPred_eq] at hx hy
  simp only [Prod.mk.injEq] at hxy
  have h1 := ClosedWalker.fin_inj hx.1.2 hy.1.2 hxy.2
  have h2 : b * s + x.1 - 2 * x.2 = b * s + y.1 - 2 * y.2 := by omega
  exact Prod.ext (by omega) h1

section Walks

variable {D : Finset (ℕ × Fin w × Fin w)} (hD : ∀ p ∈ D, p.1 % 6 = 0) {i b : ℕ}
  (hi : i < k) (hb : b < w)

include hi hb in
/-- A walker wedge's forward second level: its times `t = (b + c) s + u` at `y2 = t w + b`, in
the window's chain `c`. -/
lemma wf2_sub : (graph w k s).wf2 D (walkerWedge i b) ⊆ ((range w ×ˢ range s).image
    (fun x => (6 * (((b + x.1) * s + x.2) * w + b) + 2, ClosedWalker.fin w x.1))) := by
  rintro ⟨y, c⟩ ht
  unfold ChainGraph.wf2 at ht
  obtain ⟨s0, hs0, hE, hc, -⟩ := ChainGraph.mem_fstep.mp ht
  unfold ChainGraph.wf1 at hs0
  obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp hs0
  rw [outRun_walker hi hb, Finset.mem_singleton] at hy0
  subst hy0
  dsimp only at hE hc
  have hd := decode (R := rel w k s) hE
  have h1 : (6 * b + 1) % 6 = 1 := by omega
  have h2 : (6 * b + 1) / 6 = b := by omega
  rw [h1, h2] at hd
  obtain ⟨a, c', u, ⟨⟨ha, hc'⟩, hu⟩, h⟩ := mem_rel1.mp hd.1
  have h3 : a = b := congrArg Prod.fst h
  have h4 : ((a + c') * s + u) * w + a = y / 6 := congrArg Prod.snd h
  subst h3
  have hy : y = 6 * (((a + c') * s + u) * w + a) + 2 := by omega
  subst hy
  rw [k1 hb hu] at hc
  exact Finset.mem_image.mpr ⟨(c', u), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hc',
    Finset.mem_range.mpr hu⟩, by rw [hc]⟩

include hi hb in
/-- A walker wedge's forward meeting states lie among `FS`. -/
lemma wf3_sub : (graph w k s).wf3 D (walkerWedge i b) ⊆ FS w s b := by
  rintro ⟨z, c⟩ ht
  unfold ChainGraph.wf3 at ht
  obtain ⟨s1, hs1, hE, hc, -⟩ := ChainGraph.mem_fstep.mp ht
  obtain ⟨⟨c', u⟩, hx, rfl⟩ := Finset.mem_image.mp (wf2_sub hi hb hs1)
  simp only [Finset.mem_product, Finset.mem_range] at hx
  dsimp only at hE hc
  have hd := decode (R := rel w k s) hE
  have h1 : (6 * (((b + c') * s + u) * w + b) + 2) % 6 = 2 := by omega
  have h2 : (6 * (((b + c') * s + u) * w + b) + 2) / 6 = ((b + c') * s + u) * w + b := by omega
  rw [h1, h2] at hd
  obtain ⟨a, c2, u2, d, ⟨⟨⟨⟨ha, -⟩, hu2⟩, hd'⟩, h2d⟩, h⟩ := mem_rel2.mp hd.1
  have h3 : ((a + c2) * s + u2) * w + a = ((b + c') * s + u) * w + b := congrArg Prod.fst h
  have h4 : (a + c2) * s + u2 - 2 * d = z / 6 := congrArg Prod.snd h
  obtain ⟨h5, -⟩ := radix_inj ha hb h3
  rw [h5] at h2d h4
  have hz : z = 6 * ((b + c') * s + u - 2 * d) + 3 := by omega
  subst hz
  rw [k2 hb h2d] at hc
  have hT : (b + c') * s + u = b * s + (c' * s + u) := by ring
  have hlt : c' * s + u < w * s := by
    calc c' * s + u < c' * s + s := by omega
      _ = (c' + 1) * s := by ring
      _ ≤ w * s := Nat.mul_le_mul_right s hx.1
  refine Finset.mem_image.mpr ⟨(c' * s + u, d), Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hlt, Finset.mem_range.mpr hd'⟩, ?_⟩, ?_⟩
  · dsimp only
    omega
  · dsimp only
    rw [← hc]
    congr 2
    omega

include hD hi hb in
/-- A walker wedge needs exactly the forward meeting states `FS`. -/
theorem needF_eq : (graph w k s).needF D (walkerWedge i b) = FS w s b := by
  apply Finset.Subset.antisymm
  · exact fun x hx => wf3_sub hi hb (Finset.mem_filter.mp hx).1
  · intro st hst
    obtain ⟨⟨t', d⟩, hx, rfl⟩ := Finset.mem_image.mp hst
    obtain ⟨hx1, h2d⟩ := Finset.mem_filter.mp hx
    obtain ⟨ht', hd⟩ := Finset.mem_product.mp hx1
    rw [Finset.mem_range] at ht' hd
    dsimp only at h2d ⊢
    have hsp := NeZero.pos s
    have hc : t' / s < w := (Nat.div_lt_iff_lt_mul hsp).mpr ht'
    have hu : t' % s < s := Nat.mod_lt _ hsp
    have e : b * s + t' = (b + t' / s) * s + t' % s := by
      have := Nat.div_add_mod' t' s
      rw [Nat.add_mul]
      omega
    rw [e] at h2d ⊢
    exact walk_needF hD hi hb hc hu hd h2d

end Walks

omit [NeZero w] [NeZero s] in
/-- With `s ≥ 2 w` and `b ≥ 1`, every pair qualifies: `w n` forward meeting states. -/
theorem card_PT_pos (hs : 2 * w ≤ s) {b : ℕ} (hb : 1 ≤ b) : (PT w s b).card = w * s * w := by
  unfold PT
  rw [Finset.filter_true_of_mem, Finset.card_product, Finset.card_range, Finset.card_range]
  intro x hx
  obtain ⟨-, hd⟩ := Finset.mem_product.mp hx
  rw [Finset.mem_range] at hd
  have : s ≤ b * s := Nat.le_mul_of_pos_left s hb
  omega

omit [NeZero s] in
/-- With `s ≥ 2 w` and `b = 0`, the pairs with `2 d ≤ t'`: `w n - w (w - 1)`. -/
theorem card_PT_zero (hs : 2 * w ≤ s) : (PT w s 0).card = w * s * w - w * (w - 1) := by
  have hfib : ∀ d ∈ range w, ((PT w s 0).filter (fun x => x.2 = d)).card = w * s - 2 * d := by
    intro d hd
    rw [Finset.mem_range] at hd
    have e : (PT w s 0).filter (fun x => x.2 = d) =
        (Ico (2 * d) (w * s)).image (fun t => (t, d)) := by
      ext ⟨t', d'⟩
      simp only [PT, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image,
        Finset.mem_Ico, Prod.mk.injEq, zero_mul, zero_add]
      constructor
      · rintro ⟨⟨⟨ht, hd'⟩, h2⟩, he⟩
        exact ⟨t', ⟨by omega, ht⟩, rfl, he.symm⟩
      · rintro ⟨t, ⟨h1, h2⟩, he1, he2⟩
        exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
    rw [e, Finset.card_image_of_injective _ (fun a b h => by simpa using h), Nat.card_Ico]
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := range w) (fun x hx => by
    obtain ⟨hx1, -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
    exact Finset.mem_coe.mpr (Finset.mem_product.mp hx1).2)]
  rw [Finset.sum_congr rfl hfib]
  have hg := Finset.sum_range_id_mul_two w
  have hle : ∀ d ∈ range w, 2 * d ≤ w * s := by
    intro d hd
    rw [Finset.mem_range] at hd
    have : s ≤ w * s := Nat.le_mul_of_pos_left s (NeZero.pos w)
    omega
  rw [Finset.sum_tsub_distrib _ hle, Finset.sum_const, Finset.card_range, smul_eq_mul,
    ← Finset.mul_sum]
  have : 2 * ∑ i ∈ range w, i = w * (w - 1) := by rw [mul_comm]; exact hg
  rw [this]
  ring_nf

/-- Over its `w` wedges a walker needs `w (w n - w + 1)` forward meeting states. -/
theorem needF_walker_sum (hs : 2 * w ≤ s) {D : Finset (ℕ × Fin w × Fin w)}
    (hD : ∀ p ∈ D, p.1 % 6 = 0) {i : ℕ} (hi : i < k) :
    ∑ b ∈ range w, ((graph w k s).needF D (walkerWedge i b)).card =
      w * (w * (w * s) - w + 1) := by
  have hw := NeZero.pos w
  rw [Finset.sum_congr rfl (fun b hb => by
    rw [needF_eq hD hi (Finset.mem_range.mp hb), card_FS])]
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hw]
  rw [Finset.sum_congr rfl (fun b hb => card_PT_pos hs (Finset.mem_Ico.mp hb).1),
    Finset.sum_const, Nat.card_Ico, smul_eq_mul, card_PT_zero hs]
  have h1 : w * (w - 1) ≤ w * s * w := by
    have : w - 1 ≤ s * w := le_trans (Nat.sub_le w 1) (Nat.le_mul_of_pos_left w (NeZero.pos s))
    calc w * (w - 1) ≤ w * (s * w) := Nat.mul_le_mul_left _ this
      _ = w * s * w := by ring
  have hX : w ≤ w * (w * s) := Nat.le_mul_of_pos_right w (Nat.mul_pos hw (NeZero.pos s))
  have hw1 : 1 ≤ w := hw
  zify [h1, hX, hw1]
  ring

end EnteredWalker

end BaseMonoidLattice
