/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.ConveyorExact

/-!
# R14's order and the minimum cover

`docs/MULTI_BASE_LATTICE.md`, O1's core after R14. R14's relation 3 sends block `p w + j` of `r`
meeting values to hub `j`. Its anti-diagonal blocks `(q, w - 1 - q)` give `w` pairwise
incomparable tuples (`anti_mem`, `anti_incomparable`), so every chain cover of it has at least
`w` chains (`cover_ge`): its cover by the chains `p` is a minimum one, and in it hub `j` takes a
run of exactly `r` in each chain `p < w - j` and nothing in the others (`inRun_hub`,
`card_inRun_hub`, `card_inRun_hub_zero`). With each hub's in-tuples from consecutive meeting
values instead, block `j w + p` to hub `j`, the relation is a single chain (`consec_chain`), so its
minimum cover keeps hub 0's `w r` in-tuples (`card_consec_hub0`) in one in-run; walkers whose
in-runs out-degree that run, `P ≥ w r`, meet at most `w^2` times their in-runs' tuples summed
(`sum_back`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ConveyorWalker

open SixDomains

/-- The first tuple of anti-diagonal block `(q, w - 1 - q)`. -/
def anti (w r q : ℕ) : ℕ × ℕ := ((q * w + (w - 1 - q)) * r, w - 1 - q)

lemma anti_mem {w k r q : ℕ} (hr : 0 < r) (hq : q < w) : anti w r q ∈ rel w k r 3 := by
  rw [mem_rel3]
  exact ⟨q, w - 1 - q, 0, ⟨⟨⟨hq, by omega⟩, by omega⟩, hr⟩, by simp [anti]⟩

/-- The anti-diagonal tuples are pairwise incomparable. -/
lemma anti_incomparable {w r q q' : ℕ} (hr : 0 < r) (hq : q < w) (hq' : q' < w)
    (hne : q ≠ q') : ¬ Comparable (anti w r q) (anti w r q') := by
  have key : ∀ a b : ℕ, a < b → b < w →
      (a * w + (w - 1 - a)) * r < (b * w + (w - 1 - b)) * r := by
    intro a b hab hb
    apply Nat.mul_lt_mul_of_pos_right _ hr
    have h1 : (a + 1) * w ≤ b * w := Nat.mul_le_mul_right w hab
    have e : (a + 1) * w = a * w + w := by ring
    omega
  unfold Comparable anti
  dsimp only
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := key q q' h hq'
    omega
  · have := key q' q h hq
    omega

/-- Every chain cover of R14's relation 3 has at least `w` chains. -/
theorem cover_ge {w k r m : ℕ} (hr : 0 < r) (χ : ℕ × ℕ → Fin m)
    (hχ : ∀ t ∈ rel w k r 3, ∀ t' ∈ rel w k r 3, χ t = χ t' → Comparable t t') : w ≤ m := by
  have hinj : Set.InjOn (fun q => χ (anti w r q)) (range w : Finset ℕ) := by
    intro q hq q' hq' h
    simp only [Finset.coe_range, Set.mem_Iio] at hq hq'
    by_contra hne
    exact anti_incomparable hr hq hq' hne (hχ _ (anti_mem hr hq) _ (anti_mem hr hq') h)
  have := Finset.card_le_card_of_injOn (fun q => χ (anti w r q))
    (fun q _ => Finset.mem_univ _) hinj
  simpa using this

/-- With each hub's in-tuples from consecutive meeting values: block `j w + p` to hub `j`. -/
def consec (w r : ℕ) : Finset (ℕ × ℕ) :=
  (S w ×ˢ range r).image (fun x => ((x.1.2 * w + x.1.1) * r + x.2, x.1.2))

/-- With consecutive meeting values the relation is a single chain. -/
theorem consec_chain {w r : ℕ} : ∀ t ∈ consec w r, ∀ t' ∈ consec w r, Comparable t t' := by
  intro t ht t' ht'
  obtain ⟨⟨⟨p, j⟩, u⟩, hx, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨⟨⟨p', j'⟩, u'⟩, hx', rfl⟩ := Finset.mem_image.mp ht'
  simp only [S, Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hx hx'
  unfold Comparable
  dsimp only
  rcases lt_trichotomy j j' with h | rfl | h
  · have h1 : j * w + p < j' * w + p' := radix_lt (b' := p') hx.1.1.1 h
    exact Or.inl ⟨(radix_lt (b' := u') hx.2 h1).le, h.le⟩
  · rcases le_total ((j * w + p) * r + u) ((j * w + p') * r + u') with h | h
    · exact Or.inl ⟨h, le_refl _⟩
    · exact Or.inr ⟨h, le_refl _⟩
  · have h1 : j' * w + p' < j * w + p := radix_lt (b' := p) hx'.1.1.1 h
    exact Or.inr ⟨(radix_lt (b' := u) hx'.2 h1).le, h.le⟩

/-- With consecutive meeting values hub 0 takes `w r` in-tuples. -/
theorem card_consec_hub0 {w r : ℕ} : ((consec w r).filter (fun t => t.2 = 0)).card = w * r := by
  have heq : (consec w r).filter (fun t => t.2 = 0) =
      (range w ×ˢ range r).image (fun x => (x.1 * r + x.2, 0)) := by
    ext t
    simp only [consec, S, Finset.mem_filter, Finset.mem_image, Finset.mem_product,
      Finset.mem_range, Prod.exists]
    constructor
    · rintro ⟨⟨p, j, u, ⟨⟨⟨hp, -⟩, -⟩, hu⟩, rfl⟩, hj⟩
      dsimp only at hj
      subst hj
      exact ⟨p, u, ⟨hp, hu⟩, by simp⟩
    · rintro ⟨p, u, ⟨hp, hu⟩, rfl⟩
      exact ⟨⟨p, 0, u, ⟨⟨⟨hp, by omega⟩, by omega⟩, hu⟩, by simp⟩, rfl⟩
  rw [heq, Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
  intro x hx y hy hxy
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
  simp only [Prod.mk.injEq] at hxy
  obtain ⟨h1, h2⟩ := radix_inj (a := x.1) (a' := y.1) hx.2 hy.2 hxy.1
  exact Prod.ext h1 h2

/-- Walkers whose in-runs out-degree hub 0's run, `P ≥ w r`, meet at most `w^2` times their
in-runs' tuples: `k w T r ≤ w^2 k P`. -/
theorem sum_back {w k r P : ℕ} (hP : w * r ≤ P) :
    k * w * ((S w).card * r) ≤ w ^ 2 * (k * P) := by
  have hT := card_S_le w
  calc k * w * ((S w).card * r) ≤ k * w * (w * w * r) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right r hT)
    _ = w ^ 2 * (k * (w * r)) := by ring
    _ ≤ w ^ 2 * (k * P) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left k hP)

variable {w k r : ℕ} [NeZero w] [NeZero k] [NeZero r]

/-- Hub `j` takes in chain `p` the run of block `p w + j`, `r` values, when `p + j < w`, and
nothing otherwise. -/
theorem inRun_hub {j p : ℕ} (hj : j < w) (hp : p < w) :
    (graph w k r).inRun (6 * j + 4) (ClosedWalker.fin w p) =
      if p + j < w then (range r).image (fun u => 6 * ((p * w + j) * r + u) + 3) else ∅ := by
  ext z
  rw [(graph w k r).mem_inRun]
  constructor
  · rintro ⟨hE, hc⟩
    have hd := decode (R := rel w k r) hE
    have hz3 : z % 6 = 3 := by omega
    have h5 : (6 * j + 4) / 6 = j := by omega
    rw [hz3, h5] at hd
    obtain ⟨a, b, u, ⟨⟨⟨ha, hb⟩, hab⟩, hu⟩, h⟩ := mem_rel3.mp hd.1
    have h1 : (a * w + b) * r + u = z / 6 := congrArg Prod.fst h
    have h2 : b = j := congrArg Prod.snd h
    subst h2
    have hz : z = 6 * ((a * w + b) * r + u) + 3 := by omega
    rw [hz, k3 hb hu] at hc
    have hap : a = p := ClosedWalker.fin_inj ha hp hc
    subst hap
    simp only [hab, ↓reduceIte]
    exact Finset.mem_image.mpr ⟨u, Finset.mem_range.mpr hu, hz.symm⟩
  · intro hz
    split_ifs at hz with hpj
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
      exact ⟨t3 hp hj hpj (Finset.mem_range.mp hu), k3 hj (Finset.mem_range.mp hu)⟩
    · simp at hz

/-- In the minimum cover hub `j` takes a run of exactly `r` in each chain `p < w - j`. -/
theorem card_inRun_hub {j p : ℕ} (hj : j < w) (hp : p < w) (hpj : p + j < w) :
    ((graph w k r).inRun (6 * j + 4) (ClosedWalker.fin w p)).card = r := by
  rw [inRun_hub hj hp]
  simp only [hpj, ↓reduceIte]
  rw [Finset.card_image_of_injective _ (fun a b h => by
    have h' : 6 * ((p * w + j) * r + a) + 3 = 6 * ((p * w + j) * r + b) + 3 := h
    omega), Finset.card_range]

/-- ... and nothing in the chains `p ≥ w - j`. -/
theorem card_inRun_hub_zero {j p : ℕ} (hj : j < w) (hp : p < w) (hpj : w ≤ p + j) :
    ((graph w k r).inRun (6 * j + 4) (ClosedWalker.fin w p)).card = 0 := by
  have h : ¬ (p + j < w) := by omega
  rw [inRun_hub hj hp]
  simp only [h, ↓reduceIte, Finset.card_empty]

end ConveyorWalker

end BaseMonoidLattice
