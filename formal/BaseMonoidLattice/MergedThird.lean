/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.MergedExact

/-!
# R12's products and third steps

`docs/MULTI_BASE_LATTICE.md`, refutation R12: its products equal its meeting states and its third
steps stay below `W^2 N`. On the merged walker family (`MergedExact.lean`) a walker wedge's
forward meeting states all lie in its out-chain `b` and its backward ones in chain `0`
(`wf3_chain`, `wb3_chain`), so its products are one per meeting value (`card_products_walker`).
Each meeting state has at most one predecessor either way (`fpreds_le_one`, `bpreds_le_one`),
so a walker wedge pays at most `2 w u` third steps (`third_walker_le`), at most `2 k w^2 u` over
the walker wedges (`third_in_order_le`), below `w^2 N` once `k = u = n` (`third_lt_doc`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace MergedExact

open SixDomains

section Walks

variable {w k u : ℕ} [NeZero w] {D : Finset (ℕ × Fin w × Fin w)} {i b : ℕ} (hi : i < k)
  (hb : b < w)

include hi hb in
/-- A walker wedge's forward second level: `y1 = b`'s values `y2`, each in its chain `c`. -/
lemma wf2_sub : (graph w k u).wf2 D (walkerWedge i b) ⊆ ((range w ×ˢ range u).image
    (fun x => (6 * ((x.1 * w + b) * u + x.2) + 2, ClosedWalker.fin w x.1))) := by
  rintro ⟨y, c⟩ ht
  unfold ChainGraph.wf2 at ht
  obtain ⟨s, hs, hE, hc, -⟩ := ChainGraph.mem_fstep.mp ht
  unfold ChainGraph.wf1 at hs
  obtain ⟨y0, hy0, rfl⟩ := Finset.mem_image.mp hs
  rw [outRun_walker hi hb, Finset.mem_singleton] at hy0
  subst hy0
  dsimp only at hE hc
  have hd := decode (R := rel w k u) hE
  have h1 : (6 * b + 1) % 6 = 1 := by omega
  have h2 : (6 * b + 1) / 6 = b := by omega
  rw [h1, h2] at hd
  obtain ⟨a, c', t, ⟨⟨ha, hc'⟩, ht'⟩, h⟩ := mem_rel1.mp hd.1
  have h3 : a = b := congrArg Prod.fst h
  have h4 : (c' * w + a) * u + t = y / 6 := congrArg Prod.snd h
  subst h3
  have hy : y = 6 * ((c' * w + a) * u + t) + 2 := by omega
  subst hy
  rw [k1 hb ht'] at hc
  exact Finset.mem_image.mpr ⟨(c', t), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hc',
    Finset.mem_range.mpr ht'⟩, by rw [hc]⟩

include hi hb in
/-- A walker wedge's forward meeting states lie in its out-chain `b`. -/
lemma wf3_chain : (graph w k u).wf3 D (walkerWedge i b) ⊆ ((range w ×ˢ range u).image
    (fun x => (6 * (x.1 * u + x.2) + 3, ClosedWalker.fin w b))) := by
  rintro ⟨y, c⟩ ht
  unfold ChainGraph.wf3 at ht
  obtain ⟨s, hs, hE, hc, -⟩ := ChainGraph.mem_fstep.mp ht
  obtain ⟨⟨c1, t⟩, hx, rfl⟩ := Finset.mem_image.mp (wf2_sub hi hb hs)
  simp only [Finset.mem_product, Finset.mem_range] at hx
  dsimp only at hE hc
  have hd := decode (R := rel w k u) hE
  have h1 : (6 * ((c1 * w + b) * u + t) + 2) % 6 = 2 := by omega
  have h2 : (6 * ((c1 * w + b) * u + t) + 2) / 6 = (c1 * w + b) * u + t := by omega
  rw [h1, h2] at hd
  obtain ⟨a, c2, t2, ⟨⟨ha, -⟩, ht2⟩, h⟩ := mem_rel2.mp hd.1
  have h3 : (c2 * w + a) * u + t2 = (c1 * w + b) * u + t := congrArg Prod.fst h
  have h4 : c2 * u + t2 = y / 6 := congrArg Prod.snd h
  obtain ⟨h5, h6⟩ := radix_inj ht2 hx.2 h3
  obtain ⟨h7, h8⟩ := radix_inj ha hb h5
  subst h7
  subst h8
  subst h6
  have hy : y = 6 * (c2 * u + t2) + 3 := by omega
  subst hy
  rw [k2 ha ht2] at hc
  exact Finset.mem_image.mpr ⟨(c2, t2), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hx.1,
    Finset.mem_range.mpr ht2⟩, by rw [hc]⟩

include hi in
/-- A walker wedge's backward second level: the `w` hubs `x4`. -/
lemma wb2_sub : (graph w k u).wb2 D (walkerWedge i b) ⊆
    (range w).image (fun cc => (6 * cc + 4, ClosedWalker.fin w cc)) := by
  rintro ⟨x, c⟩ ht
  unfold ChainGraph.wb2 at ht
  obtain ⟨s, hs, hE, hc, -⟩ := ChainGraph.mem_bstep.mp ht
  unfold ChainGraph.wb1 at hs
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hs
  rw [inRun_walker hi] at hy
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hy
  dsimp only at hE hc
  have hd := decode (R := rel w k u) hE
  have hx : x % 6 = 4 := by omega
  have h2 : (6 * (i * r k u + v) + 5) / 6 = i * r k u + v := by omega
  rw [hx, h2] at hd
  obtain ⟨a, b', ⟨ha, -⟩, h⟩ := mem_rel4.mp hd.1
  have h3 : a = x / 6 := congrArg Prod.fst h
  have hx' : x = 6 * a + 4 := by omega
  subst hx'
  rw [k4] at hc
  exact Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr ha, by rw [hc]⟩

include hi in
/-- A walker wedge's backward meeting states lie in chain `0`. -/
lemma wb3_chain : (graph w k u).wb3 D (walkerWedge i b) ⊆ ((range w ×ˢ range u).image
    (fun x => (6 * (x.1 * u + x.2) + 3, ClosedWalker.fin w 0))) := by
  rintro ⟨y, c⟩ ht
  unfold ChainGraph.wb3 at ht
  obtain ⟨s, hs, hE, hc, -⟩ := ChainGraph.mem_bstep.mp ht
  obtain ⟨cc, -, rfl⟩ := Finset.mem_image.mp (wb2_sub hi hs)
  dsimp only at hE hc
  have hd := decode (R := rel w k u) hE
  have hy : y % 6 = 3 := by omega
  have h2 : (6 * cc + 4) / 6 = cc := by omega
  rw [hy, h2] at hd
  obtain ⟨a, t, ⟨ha, htu⟩, h⟩ := mem_rel3.mp hd.1
  have h3 : a * u + t = y / 6 := congrArg Prod.fst h
  have hy6 : y = 6 * (a * u + t) + 3 := by omega
  subst hy6
  rw [k3] at hc
  exact Finset.mem_image.mpr ⟨(a, t), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha,
    Finset.mem_range.mpr htu⟩, by rw [hc]⟩

include hi hb in
/-- A walker wedge's products are one per meeting value: `(z, b, 0)`. -/
theorem card_products_walker :
    ((graph w k u).products D (walkerWedge i b)).card =
      ((graph w k u).meetVals D (walkerWedge i b)).card := by
  apply le_antisymm
  · have hsub : (graph w k u).products D (walkerWedge i b) ⊆
        ((graph w k u).meetVals D (walkerWedge i b)).image
          (fun z => (z, ClosedWalker.fin w b, ClosedWalker.fin w 0)) := by
      intro p hp
      have hp' := hp
      obtain ⟨⟨f, bk⟩, hfb, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hfb', hfb1, -⟩ := Finset.mem_filter.mp hfb
      obtain ⟨hf, hbk⟩ := Finset.mem_product.mp hfb'
      obtain ⟨x, -, hx⟩ := Finset.mem_image.mp (wf3_chain hi hb hf)
      obtain ⟨x', -, hx'⟩ := Finset.mem_image.mp (wb3_chain hi hbk)
      have e1 : f.2 = ClosedWalker.fin w b := by
        have := congrArg Prod.snd hx
        simpa using this.symm
      have e2 : bk.2 = ClosedWalker.fin w 0 := by
        have := congrArg Prod.snd hx'
        simpa using this.symm
      refine Finset.mem_image.mpr ⟨f.1, Finset.mem_image.mpr ⟨_, hp', rfl⟩, ?_⟩
      dsimp only
      rw [e1, e2]
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_image_le
  · exact Finset.card_image_le

include hi hb in
/-- A forward meeting state has at most one predecessor. -/
lemma fpreds_le_one {s : ℕ × Fin w} (hs : s ∈ (graph w k u).wf3 D (walkerWedge i b)) :
    (graph w k u).fpreds D ((graph w k u).wf2 D (walkerWedge i b)) s ≤ 1 := by
  obtain ⟨⟨c2, t2⟩, hx2, rfl⟩ := Finset.mem_image.mp (wf3_chain hi hb hs)
  simp only [Finset.mem_product, Finset.mem_range] at hx2
  unfold ChainGraph.fpreds
  rw [Finset.card_le_one]
  intro t ht t' ht'
  obtain ⟨htw, htE, -, -⟩ := Finset.mem_filter.mp ht
  obtain ⟨htw', htE', -, -⟩ := Finset.mem_filter.mp ht'
  obtain ⟨⟨c1, s1⟩, hx1, rfl⟩ := Finset.mem_image.mp (wf2_sub hi hb htw)
  obtain ⟨⟨c1', s1'⟩, hx1', rfl⟩ := Finset.mem_image.mp (wf2_sub hi hb htw')
  simp only [Finset.mem_product, Finset.mem_range] at hx1 hx1'
  dsimp only at htE htE'
  have key : ∀ {c s : ℕ}, c < w → s < u →
      (6 * ((c * w + b) * u + s) + 2, 6 * (c2 * u + t2) + 3) ∈ (graph w k u).E →
        c = c2 ∧ s = t2 := by
    intro c s hc hs' hE
    have hd := decode (R := rel w k u) hE
    have h1 : (6 * ((c * w + b) * u + s) + 2) % 6 = 2 := by omega
    have h2 : (6 * ((c * w + b) * u + s) + 2) / 6 = (c * w + b) * u + s := by omega
    have h3 : (6 * (c2 * u + t2) + 3) / 6 = c2 * u + t2 := by omega
    rw [h1, h2, h3] at hd
    obtain ⟨a, c3, t3, ⟨⟨ha, -⟩, ht3⟩, h⟩ := mem_rel2.mp hd.1
    have h4 : (c3 * w + a) * u + t3 = (c * w + b) * u + s := congrArg Prod.fst h
    have h5 : c3 * u + t3 = c2 * u + t2 := congrArg Prod.snd h
    obtain ⟨h6, h7⟩ := radix_inj ht3 hs' h4
    obtain ⟨h8, -⟩ := radix_inj ha hb h6
    obtain ⟨h9, h10⟩ := radix_inj ht3 hx2.2 h5
    exact ⟨h8.symm.trans h9, h7.symm.trans h10⟩
  obtain ⟨e1, e2⟩ := key hx1.1 hx1.2 htE
  obtain ⟨e3, e4⟩ := key hx1'.1 hx1'.2 htE'
  rw [e1, e2, e3, e4]

include hi in
/-- A backward meeting state has at most one predecessor. -/
lemma bpreds_le_one {s : ℕ × Fin w} (hs : s ∈ (graph w k u).wb3 D (walkerWedge i b)) :
    (graph w k u).bpreds D ((graph w k u).wb2 D (walkerWedge i b)) s ≤ 1 := by
  obtain ⟨⟨a, t⟩, hx, rfl⟩ := Finset.mem_image.mp (wb3_chain hi hs)
  simp only [Finset.mem_product, Finset.mem_range] at hx
  unfold ChainGraph.bpreds
  rw [Finset.card_le_one]
  intro x hx1 x' hx1'
  obtain ⟨hxw, hxE, -, -⟩ := Finset.mem_filter.mp hx1
  obtain ⟨hxw', hxE', -, -⟩ := Finset.mem_filter.mp hx1'
  obtain ⟨cc, -, rfl⟩ := Finset.mem_image.mp (wb2_sub hi hxw)
  obtain ⟨cc', -, rfl⟩ := Finset.mem_image.mp (wb2_sub hi hxw')
  dsimp only at hxE hxE'
  have key : ∀ {c : ℕ}, (6 * (a * u + t) + 3, 6 * c + 4) ∈ (graph w k u).E → c = a := by
    intro c hE
    have hd := decode (R := rel w k u) hE
    have h1 : (6 * (a * u + t) + 3) % 6 = 3 := by omega
    have h2 : (6 * (a * u + t) + 3) / 6 = a * u + t := by omega
    have h3 : (6 * c + 4) / 6 = c := by omega
    rw [h1, h2, h3] at hd
    obtain ⟨a', t', ⟨-, ht'⟩, h⟩ := mem_rel3.mp hd.1
    have h4 : a' * u + t' = a * u + t := congrArg Prod.fst h
    have h5 : a' = c := congrArg Prod.snd h
    obtain ⟨h6, -⟩ := radix_inj ht' hx.2 h4
    rw [← h5, h6]
  rw [key hxE, key hxE']

include hi hb in
/-- A walker wedge pays at most `2 w u` third steps. -/
theorem third_walker_le :
    (graph w k u).thirdSteps D (walkerWedge i b) ≤ 2 * (w * u) := by
  unfold ChainGraph.thirdSteps
  have hF : ∑ s ∈ (graph w k u).needF D (walkerWedge i b),
      (graph w k u).fpreds D ((graph w k u).wf2 D (walkerWedge i b)) s ≤ w * u := by
    calc _ ≤ ∑ _s ∈ (graph w k u).needF D (walkerWedge i b), 1 :=
          Finset.sum_le_sum (fun s hs => fpreds_le_one hi hb (Finset.mem_filter.mp hs).1)
      _ = ((graph w k u).needF D (walkerWedge i b)).card := by rw [Finset.card_eq_sum_ones]
      _ ≤ ((graph w k u).wf3 D (walkerWedge i b)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ _ := Finset.card_le_card (wf3_chain hi hb)
      _ ≤ (range w ×ˢ range u).card := Finset.card_image_le
      _ = w * u := by rw [Finset.card_product, Finset.card_range, Finset.card_range]
  have hB : ∑ s ∈ (graph w k u).needB D (walkerWedge i b),
      (graph w k u).bpreds D ((graph w k u).wb2 D (walkerWedge i b)) s ≤ w * u := by
    calc _ ≤ ∑ _s ∈ (graph w k u).needB D (walkerWedge i b), 1 :=
          Finset.sum_le_sum (fun s hs => bpreds_le_one hi (Finset.mem_filter.mp hs).1)
      _ = ((graph w k u).needB D (walkerWedge i b)).card := by rw [Finset.card_eq_sum_ones]
      _ ≤ ((graph w k u).wb3 D (walkerWedge i b)).card :=
          Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ _ := Finset.card_le_card (wb3_chain hi)
      _ ≤ (range w ×ˢ range u).card := Finset.card_image_le
      _ = w * u := by rw [Finset.card_product, Finset.card_range, Finset.card_range]
  omega

end Walks

/-- The walker wedges pay at most `2 k w^2 u` third steps, whatever was done before them. -/
theorem third_in_order_le {w k u : ℕ} [NeZero w]
    (D : ℕ × Fin w × Fin w → Finset (ℕ × Fin w × Fin w)) :
    ∑ q ∈ walkers w k, (graph w k u).thirdSteps (D q) q ≤ k * w * (2 * (w * u)) := by
  have hinj : Set.InjOn (fun x : ℕ × ℕ => walkerWedge (w := w) x.1 x.2)
      (range k ×ˢ range w : Finset (ℕ × ℕ)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [walkerWedge, Prod.mk.injEq] at hxy
    obtain ⟨h1, -, h3⟩ := hxy
    exact Prod.ext (by omega) (ClosedWalker.fin_inj hx.2 hy.2 h3)
  unfold walkers
  rw [Finset.sum_image hinj]
  calc _ ≤ ∑ _x ∈ range k ×ˢ range w, 2 * (w * u) := Finset.sum_le_sum (fun x hx => by
        simp only [Finset.mem_product, Finset.mem_range] at hx
        exact third_walker_le hx.1 hx.2)
    _ = k * w * (2 * (w * u)) := by
      rw [Finset.sum_const, Finset.card_product, Finset.card_range, Finset.card_range,
        smul_eq_mul]

/-- With `k = u = n ≥ 1`, the walker wedges' third steps stay below `w^2 N`. -/
theorem third_lt_doc {w n : ℕ} [NeZero w] (hn : 1 ≤ n)
    (D : ℕ × Fin w × Fin w → Finset (ℕ × Fin w × Fin w)) :
    ∑ q ∈ walkers w n, (graph w n n).thirdSteps (D q) q < w ^ 2 * (graph w n n).E.card := by
  have h := third_in_order_le (k := n) (u := n) D
  rw [doc_N]
  have hw := NeZero.pos w
  have e : n * w * (2 * (w * n)) = w ^ 2 * (2 * n ^ 2) := by ring
  have h2 : w ^ 2 * (2 * n ^ 2) < w ^ 2 * (2 * n ^ 2 + n * (2 * w ^ 2 + 3 * w + 1)) := by
    apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
    have : 0 < n * (2 * w ^ 2 + 3 * w + 1) := by positivity
    omega
  omega

end MergedExact

end BaseMonoidLattice
