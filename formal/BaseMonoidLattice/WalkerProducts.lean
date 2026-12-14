/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.FanWalker
public import BaseMonoidLattice.O1Popular

/-!
# A walker's products are at most `w^2 L`

`docs/MULTI_BASE_LATTICE.md`, O1, the shared wedge phase: a wedge's products are at most `w`
times its backward third steps (`ChainGraph.card_products_le`, `O1Popular.lean`), and for walkers
those run into the block's `x4`, at most `w` of them. On R11's fanned walkers (`FanWalker.lean`) a
walker wedge's backward second level is the `w` block hubs `x4` (`wb2_walker_sub`); its backward
meeting states are the meeting values of those blocks (`wb3_walker_sub`), each one step from its
own `x4` (`x4_of_mem`, `bpreds_walker_le`), so its backward third steps are at most `w k`
(`backThird_walker_le`), each `x4`'s in-run of `k` below the walker's local degree
`L = 2 k + 2`: at most `w^2 L` products per walker (`products_walker_le`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace FanWalker

open SixDomains

variable {w m : ℕ} [NeZero w] [NeZero m]

/-- A walker wedge's backward second level: the `w` block hubs `x4`. -/
lemma wb2_walker_sub {D : Finset (ℕ × Fin w × Fin w)} {i b : ℕ} (hi : i < n w m) :
    (graph w m).wb2 D (walkerWedge i b) ⊆
      (range w).image (fun cc => (6 * cc + 4, ClosedWalker.fin w cc)) := by
  rintro ⟨x, c⟩ ht
  unfold ChainGraph.wb2 at ht
  obtain ⟨s, hs, hE, hc, -⟩ := ChainGraph.mem_bstep.mp ht
  unfold ChainGraph.wb1 at hs
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hs
  rw [inRun_walker hi] at hy
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp hy
  dsimp only at hE hc
  have hd := decode (R := rel w m) hE
  have hx : x % 6 = 4 := by omega
  have h2 : (6 * (i * r w m + u) + 5) / 6 = i * r w m + u := by omega
  rw [hx, h2] at hd
  obtain ⟨a, b', ⟨ha, -⟩, h⟩ := mem_rel4.mp hd.1
  have h3 : a = x / 6 := congrArg Prod.fst h
  have hx' : x = 6 * a + 4 := by omega
  subst hx'
  rw [k4] at hc
  exact Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr ha, by rw [hc]⟩

/-- A meeting value of block `a` joins only the block's hub `x4 = a`. -/
lemma x4_of_mem {a z cc : ℕ} (hz : z < n w m)
    (hE : (6 * (a * n w m + z) + 3, 6 * cc + 4) ∈ (graph w m).E) : cc = a := by
  have hd := decode (R := rel w m) hE
  have h1 : (6 * (a * n w m + z) + 3) % 6 = 3 := by omega
  have h2 : (6 * (a * n w m + z) + 3) / 6 = a * n w m + z := by omega
  have h3 : (6 * cc + 4) / 6 = cc := by omega
  rw [h1, h2, h3] at hd
  obtain ⟨a', z', ⟨-, hz'⟩, h⟩ := mem_rel3.mp hd.1
  have h4 : a' * n w m + z' = a * n w m + z := congrArg Prod.fst h
  have h5 : a' = cc := congrArg Prod.snd h
  obtain ⟨h6, -⟩ := radix_inj hz' hz h4
  rw [← h5, h6]

/-- A walker wedge's backward meeting states: the meeting values of the hubs' blocks. -/
lemma wb3_walker_sub {D : Finset (ℕ × Fin w × Fin w)} {i b : ℕ} (hi : i < n w m) :
    (graph w m).wb3 D (walkerWedge i b) ⊆
      (range w ×ˢ range (n w m)).image
        (fun x => (6 * (x.1 * n w m + x.2) + 3, ClosedWalker.fin w 0)) := by
  rintro ⟨z, c⟩ ht
  unfold ChainGraph.wb3 at ht
  obtain ⟨s, hs, hE, hc, -⟩ := ChainGraph.mem_bstep.mp ht
  obtain ⟨cc, -, rfl⟩ := Finset.mem_image.mp (wb2_walker_sub hi hs)
  dsimp only at hE hc
  have hd := decode (R := rel w m) hE
  have hz : z % 6 = 3 := by omega
  have h2 : (6 * cc + 4) / 6 = cc := by omega
  rw [hz, h2] at hd
  obtain ⟨a, z', ⟨ha, hz'⟩, h⟩ := mem_rel3.mp hd.1
  have h3 : a * n w m + z' = z / 6 := congrArg Prod.fst h
  have hz6 : z = 6 * (a * n w m + z') + 3 := by omega
  subst hz6
  rw [k3] at hc
  exact Finset.mem_image.mpr ⟨(a, z'), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha,
    Finset.mem_range.mpr hz'⟩, by rw [hc]⟩

/-- Each backward meeting state of a walker wedge is one third step from its hub. -/
lemma bpreds_walker_le {D : Finset (ℕ × Fin w × Fin w)} {i b : ℕ} (hi : i < n w m)
    {st : ℕ × Fin w} (hst : st ∈ (graph w m).wb3 D (walkerWedge i b)) :
    (graph w m).bpreds D ((graph w m).wb2 D (walkerWedge i b)) st ≤ 1 := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (wb3_walker_sub hi hst)
  simp only [Finset.mem_product, Finset.mem_range] at hx
  unfold ChainGraph.bpreds
  rw [Finset.card_le_one]
  intro t ht t' ht'
  obtain ⟨htw, htE, -, -⟩ := Finset.mem_filter.mp ht
  obtain ⟨htw', htE', -, -⟩ := Finset.mem_filter.mp ht'
  obtain ⟨cc, -, rfl⟩ := Finset.mem_image.mp (wb2_walker_sub hi htw)
  obtain ⟨cc', -, rfl⟩ := Finset.mem_image.mp (wb2_walker_sub hi htw')
  dsimp only at htE htE'
  rw [x4_of_mem hx.2 htE, x4_of_mem hx.2 htE']

/-- A walker wedge's backward third steps are at most `w k`, one per meeting value of the `w`
blocks. -/
theorem backThird_walker_le {D : Finset (ℕ × Fin w × Fin w)} {i b : ℕ} (hi : i < n w m) :
    ∑ s ∈ (graph w m).wb3 D (walkerWedge i b),
      (graph w m).bpreds D ((graph w m).wb2 D (walkerWedge i b)) s ≤ w * n w m := by
  calc ∑ s ∈ (graph w m).wb3 D (walkerWedge i b),
        (graph w m).bpreds D ((graph w m).wb2 D (walkerWedge i b)) s
      ≤ ∑ _s ∈ (graph w m).wb3 D (walkerWedge i b), 1 :=
        Finset.sum_le_sum (fun s hs => bpreds_walker_le hi hs)
    _ = ((graph w m).wb3 D (walkerWedge i b)).card := by rw [Finset.card_eq_sum_ones]
    _ ≤ ((range w ×ˢ range (n w m)).image
          (fun x => (6 * (x.1 * n w m + x.2) + 3, ClosedWalker.fin w 0))).card :=
        Finset.card_le_card (wb3_walker_sub hi)
    _ ≤ (range w ×ˢ range (n w m)).card := Finset.card_image_le
    _ = w * n w m := by rw [Finset.card_product, Finset.card_range, Finset.card_range]

/-- At most `w^2 L` products per walker wedge, `L` its local degree. -/
theorem products_walker_le {D : Finset (ℕ × Fin w × Fin w)} {i b : ℕ} (hi : i < n w m)
    (hb : b < w) :
    ((graph w m).products D (walkerWedge i b)).card ≤
      w * w * (graph w m).localDeg (6 * i) (ClosedWalker.fin w 0) (ClosedWalker.fin w b) := by
  have h1 := (graph w m).card_products_le D (walkerWedge i b)
  have h2 := backThird_walker_le (D := D) (b := b) hi
  rw [localDeg_walker hi hb]
  have h3 : w * ∑ s ∈ (graph w m).wb3 D (walkerWedge i b),
      (graph w m).bpreds D ((graph w m).wb2 D (walkerWedge i b)) s ≤ w * (w * n w m) :=
    Nat.mul_le_mul_left _ h2
  have h4 : w * (w * n w m) ≤ w * w * (r w m + 1) := by
    have e : w * (w * n w m) = w * w * n w m := by ring
    rw [e]
    exact Nat.mul_le_mul_left _ (by unfold r; omega)
  omega

end FanWalker

end BaseMonoidLattice
