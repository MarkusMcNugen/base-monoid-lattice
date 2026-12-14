/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.FunnelFamily
public import BaseMonoidLattice.LemmaS
public import BaseMonoidLattice.LowPass

/-!
# Proposition J's funnel: its size, its ratio, and Lemma S

`docs/MULTI_BASE_LATTICE.md`, after Lemma S. On the funnel with `M` alphas, blocks of `L` and
`P` private hexagons per alpha (`FunnelFamily.lean`), every alpha is processed first and takes
all its hexagons in its fat-forward product, so in every fat-thin order the size is exactly
`M (w^2 L (w + 7) + 16 P + 2 w^3 + 2 w^2 + 4 w + 3)` (`funnel_size`), about `w^3 M L`. So
`(w + 1)` times the size is at most `((w + 7) M + 6 (w + 1)) N` (`ratio_le_M`), and once
`M = L` six times the size is at most `(w^3 + 7 w^2 + 34) N` (`ratio_le_cube`). The funnel is
made of bicliques (`bicliques`); Lemma S where no wedge reaches `T` (`lemmaS_low`) keeps
`M + w` and `L + w` below `T (W + 1)` under any cover by `W` chains (`bicliques_low`), so
`(w + 1)` times the size is then at most `((w + 7) T (W + 1) + 6 (w + 1)) N`
(`ratio_le_of_low`), and at the checker's `T = 4 W` with `W = w + 1` the size is at most
`(4 (w + 7) (w + 2) + 6) N` (`ratio_quadratic_of_low`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

section LowWedges

variable {V : Type*} [LinearOrder V] {ι : Type*} [DecidableEq ι] {W : ℕ}
  (G : ChainGraph V ι W)

/-- Lemma S where no wedge is high: if `E` holds all of `P × Q`, every value of `P` has an
in-tuple and every value of `Q` an out-tuple, and no wedge reaches `T`, the two number fewer
than `T (W + 1)` together. -/
theorem lemmaS_low {T : ℕ} (hlow : G.highAt T = ∅) {P Q : Finset V} (hP : P.Nonempty)
    (hQ : Q.Nonempty) (hPQ : ∀ p ∈ P, ∀ q ∈ Q, (p, q) ∈ G.E)
    (hin : ∀ p ∈ P, ∃ u, (u, p) ∈ G.E) (hout : ∀ q ∈ Q, ∃ y, (q, y) ∈ G.E) :
    P.card + Q.card < T * (W + 1) := by
  obtain ⟨p0, hp0⟩ := hP
  obtain ⟨q0, hq0⟩ := hQ
  have hrel : ∀ p ∈ P, ∀ q ∈ Q, G.rel (p, q) = G.rel (p0, q0) := by
    intro p hp q hq
    rw [G.rel_out _ (hPQ p hp q hq) _ (hPQ p hp q0 hq0) rfl]
    exact G.rel_in _ (hPQ p hp q0 hq0) _ (hPQ p0 hp0 q0 hq0) rfl
  have hlowT : ∀ u x y, (u, x) ∈ G.E → (x, y) ∈ G.E →
      G.localDeg x (G.chainOf (u, x)) (G.chainOf (x, y)) < T := by
    intro u x y h1 h2
    by_contra hge
    have hm := ChainGraph.mem_highAt h1 h2 (Nat.not_lt.mp hge)
    rw [hlow] at hm
    exact Finset.notMem_empty _ hm
  refine lemmaS P Q ⟨p0, hp0⟩ ⟨q0, hq0⟩ G.chainOf ?_ ?_ ?_
  · rintro i ⟨p, q⟩ ht ⟨p', q'⟩ ht'
    obtain ⟨htPQ, hti⟩ := Finset.mem_filter.mp ht
    obtain ⟨ht'PQ, ht'i⟩ := Finset.mem_filter.mp ht'
    obtain ⟨hp, hq⟩ := Finset.mem_product.mp htPQ
    obtain ⟨hp', hq'⟩ := Finset.mem_product.mp ht'PQ
    exact G.isChain (G.rel (p0, q0)) i _
      (Finset.mem_filter.mpr ⟨hPQ p hp q hq, hrel p hp q hq, hti⟩) _
      (Finset.mem_filter.mpr ⟨hPQ p' hp' q' hq', hrel p' hp' q' hq', ht'i⟩)
  · intro p hp i
    obtain ⟨u, hu⟩ := hin p hp
    have hT := hlowT u p q0 hu (hPQ p hp q0 hq0)
    have hsub : Q.filter (fun q => G.chainOf (p, q) = i) ⊆ G.outRun p i := by
      intro q hq
      obtain ⟨hqQ, hqi⟩ := Finset.mem_filter.mp hq
      exact G.mem_outRun.mpr ⟨hPQ p hp q hqQ, hqi⟩
    refine lt_of_le_of_lt (Finset.card_le_card hsub) ?_
    rcases (G.outRun p i).eq_empty_or_nonempty with h | ⟨y, hy⟩
    · rw [h, Finset.card_empty]
      omega
    · obtain ⟨hpy, hyi⟩ := G.mem_outRun.mp hy
      have h1 := hlowT u p y hu hpy
      unfold ChainGraph.localDeg at h1
      rw [hyi] at h1
      omega
  · intro q hq i
    obtain ⟨y, hy⟩ := hout q hq
    have hT := hlowT p0 q y (hPQ p0 hp0 q hq) hy
    have hsub : P.filter (fun p => G.chainOf (p, q) = i) ⊆ G.inRun q i := by
      intro p hp
      obtain ⟨hpP, hpi⟩ := Finset.mem_filter.mp hp
      exact G.mem_inRun.mpr ⟨hPQ p hpP q hq, hpi⟩
    refine lt_of_le_of_lt (Finset.card_le_card hsub) ?_
    rcases (G.inRun q i).eq_empty_or_nonempty with h | ⟨u, hu⟩
    · rw [h, Finset.card_empty]
      omega
    · obtain ⟨huq, hui⟩ := G.mem_inRun.mp hu
      have h1 := hlowT u q y huq hy
      unfold ChainGraph.localDeg at h1
      rw [hui] at h1
      omega

end LowWedges

namespace Funnel

open SixDomains

namespace Shape

section Defs

variable (S : Shape)

/-- Alpha `a`'s forward starts: its runs and its private values. -/
def F0 (a : ℕ) : Finset ℕ :=
  (range S.w ×ˢ range 2).image (fun x => 6 * S.xid x.1 a x.2 + 1) ∪
    (range S.P).image (fun s => 6 * S.yid a s + 1)

/-- Alpha `a`'s two-step values forward: every forward hub, and its private values. -/
def F1 (a : ℕ) : Finset ℕ :=
  (range S.H).image (fun g => 6 * g + 2) ∪ (range S.P).image (fun s => 6 * S.yid a s + 2)

/-- Alpha `a`'s backward starts: value `0` of domain 5, and its private values. -/
def B0 (a : ℕ) : Finset ℕ := {5} ∪ (range S.P).image (fun s => 6 * S.yid a s + 5)

/-- Alpha `a`'s two-step values backward: every backward hub, and its private values. -/
def B1 (a : ℕ) : Finset ℕ :=
  (range S.H ×ˢ range S.w).image (fun x => 6 * S.bid x.1 x.2 + 4) ∪
    (range S.P).image (fun s => 6 * S.yid a s + 4)

/-- Alpha `a`'s meeting values: every block, and its private values. -/
def Z (a : ℕ) : Finset ℕ :=
  (range S.H ×ˢ range S.L).image (fun x => 6 * S.zid x.1 x.2 + 3) ∪
    (range S.P).image (fun s => 6 * S.yid a s + 3)

/-- The tuples out of `F0 a`. -/
def EF0 (a : ℕ) : Finset (ℕ × ℕ) :=
  (range S.w ×ˢ range S.w).image (fun x => (6 * S.xid x.1 a 0 + 1, 6 * S.hid x.1 x.2 + 2)) ∪
    (range S.P).image (fun s => (6 * S.yid a s + 1, 6 * S.yid a s + 2))

/-- The tuples into `B0 a`. -/
def EB0 (a : ℕ) : Finset (ℕ × ℕ) :=
  (range S.H ×ˢ range S.w).image (fun x => (6 * S.bid x.1 x.2 + 4, 5)) ∪
    (range S.P).image (fun s => (6 * S.yid a s + 4, 6 * S.yid a s + 5))

/-- The tuples from `F1 a` to `Z a`. -/
def EF1 (a : ℕ) : Finset (ℕ × ℕ) :=
  (range S.H ×ˢ range S.L).image (fun x => (6 * x.1 + 2, 6 * S.zid x.1 x.2 + 3)) ∪
    (range S.P).image (fun s => (6 * S.yid a s + 2, 6 * S.yid a s + 3))

/-- The tuples from `Z a` to `B1 a`. -/
def EZ (a : ℕ) : Finset (ℕ × ℕ) :=
  (range S.H ×ˢ range S.L ×ˢ range S.w).image
      (fun x => (6 * S.zid x.1 x.2.1 + 3, 6 * S.bid x.1 x.2.2 + 4)) ∪
    (range S.P).image (fun s => (6 * S.yid a s + 3, 6 * S.yid a s + 4))

/-- The checker's charge for one alpha's product. -/
def alphaSize : ℕ :=
  2 * (S.w * 2 + S.P) + (S.H + S.P) + (S.w * S.w + S.P) + 2 * (1 + S.P) +
    (S.H * S.w + S.P) + (S.H * S.w + S.P) + 6 * (S.H * S.L + S.P) + (S.H * S.L + S.P) +
    (S.H * (S.L * S.w) + S.P) + 1

end Defs

variable {S : Shape}

lemma alphaSize_eq : S.alphaSize =
    S.w ^ 2 * S.L * (S.w + 7) + 16 * S.P + 2 * S.w ^ 3 + 2 * S.w ^ 2 + 4 * S.w + 3 := by
  unfold alphaSize H
  ring

/-- `P = (M + L + w^3) / 2 + 2` lifts the alphas for every `w, M, L ≥ 1`. -/
lemma valid_lift {w M L : ℕ} (hw : 1 ≤ w) (hM : 1 ≤ M) (hL : 1 ≤ L) :
    (Shape.mk w M L ((M + L + w * w * w) / 2 + 2)).Valid :=
  ⟨hw, hM, hL, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩

/-- Proposition J's tight family has a valid shape: `M = w^3` alphas, blocks of `L = 2 w^3`, and
`Tight.lean`'s `P`. -/
lemma valid_tight {w : ℕ} (hw : 1 ≤ w) :
    (Shape.mk w (Tight.M w) (Tight.L w) (Tight.P w)).Valid := by
  have h := Tight.P_bounds w
  have hM := Tight.M_ge w
  have hL : Tight.L w = 2 * Tight.M w := rfl
  have hMw : Tight.M w = w * w * w := rfl
  exact ⟨hw, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
    by dsimp only; omega, by dsimp only; omega⟩

lemma hub_split {g : ℕ} (hg : g < S.H) : ∃ c c2, c < S.w ∧ c2 < S.w ∧ S.hid c c2 = g := by
  have hw := w_pos_of_lt_H hg
  refine ⟨g / S.w, g % S.w, ?_, Nat.mod_lt _ hw, ?_⟩
  · unfold H at hg
    exact Nat.div_lt_of_lt_mul hg
  · unfold hid
    rw [Nat.mul_comm]
    exact Nat.div_add_mod g S.w

/-- Alpha `a`'s out-neighbours: its runs and its private values. -/
lemma succ_alpha {a b : ℕ} (h : (6 * a, b) ∈ E S.rel) :
    (∃ c k, c < S.w ∧ k < 2 ∧ b = 6 * S.xid c a k + 1) ∨
      (∃ s < S.P, b = 6 * S.yid a s + 1) := by
  have hr := raw_mem h
  have hd := dom_step h
  have e1 : (6 * a) % 6 = 0 := by omega
  have e2 : (6 * a) / 6 = a := by omega
  rw [e1, e2] at hr
  rw [e1] at hd
  rcases mem_rel0.mp hr with ⟨c, v, k, ⟨hc, -, hk⟩, h'⟩ | ⟨v, s, ⟨-, hs⟩, h'⟩ <;>
    simp only [Prod.mk.injEq] at h' <;> obtain ⟨rfl, h2⟩ := h'
  · exact Or.inl ⟨c, k, hc, hk, by omega⟩
  · exact Or.inr ⟨s, hs, by omega⟩

/-- Alpha `a`'s in-neighbours: value `0` of domain 5 and its private values. -/
lemma pred_alpha {a x : ℕ} (h : (x, 6 * a) ∈ E S.rel) :
    x = 5 ∨ ∃ s < S.P, x = 6 * S.yid a s + 5 := by
  have hr := raw_mem h
  have hd := dom_step h
  have hx : x % 6 = 5 := by omega
  have e2 : (6 * a) / 6 = a := by omega
  rw [hx, e2] at hr
  rcases mem_rel5.mp hr with ⟨v, -, h'⟩ | ⟨v, s, ⟨-, hs⟩, h'⟩ <;>
    simp only [Prod.mk.injEq] at h'
  · exact Or.inl (by omega)
  · obtain ⟨h1, rfl⟩ := h'
    exact Or.inr ⟨s, hs, by omega⟩

/-- The first value of a run feeds the forward hubs of its chain; the second feeds nothing. -/
lemma succ_x1 {a b c k : ℕ} (hc : c < S.w) (ha : a < S.M) (hk : k < 2)
    (h : (6 * S.xid c a k + 1, b) ∈ E S.rel) :
    k = 0 ∧ ∃ c2 < S.w, b = 6 * S.hid c c2 + 2 := by
  have hr := raw_mem h
  have hd := dom_step h
  have e1 : (6 * S.xid c a k + 1) % 6 = 1 := by omega
  have e2 : (6 * S.xid c a k + 1) / 6 = S.xid c a k := by omega
  rw [e1, e2] at hr
  rw [e1] at hd
  rcases mem_rel1.mp hr with ⟨c', v', c2, ⟨-, hv', hc2⟩, h'⟩ | hdg
  · simp only [Prod.mk.injEq] at h'
    obtain ⟨e3, e4⟩ := h'
    obtain ⟨rfl, -, hk0⟩ := xid_inj hv' (by norm_num) ha hk e3
    exact ⟨hk0.symm, c2, hc2, by omega⟩
  · obtain ⟨v, s, -, h'⟩ := mem_diag.mp hdg
    simp only [Prod.mk.injEq] at h'
    have := xid_lt_off hc ha hk
    have := off_le_yid (S := S) v s
    omega

/-- A forward hub feeds its block. -/
lemma succ_hub {g b : ℕ} (hg : g < S.H) (h : (6 * g + 2, b) ∈ E S.rel) :
    ∃ s < S.L, b = 6 * S.zid g s + 3 := by
  have hr := raw_mem h
  have hd := dom_step h
  have e1 : (6 * g + 2) % 6 = 2 := by omega
  have e2 : (6 * g + 2) / 6 = g := by omega
  rw [e1, e2] at hr
  rw [e1] at hd
  rcases mem_rel2.mp hr with ⟨g', s, ⟨-, hs⟩, h'⟩ | hdg
  · simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, h2⟩ := h'
    exact ⟨s, hs, by omega⟩
  · obtain ⟨v, s, -, h'⟩ := mem_diag.mp hdg
    simp only [Prod.mk.injEq] at h'
    have := lt_off_of_lt_H hg
    have := off_le_yid (S := S) v s
    omega

/-- A value of block `g` feeds the backward hubs of `g`. -/
lemma succ_zid {g t b : ℕ} (hg : g < S.H) (ht : t < S.L)
    (h : (6 * S.zid g t + 3, b) ∈ E S.rel) : ∃ c3 < S.w, b = 6 * S.bid g c3 + 4 := by
  have hr := raw_mem h
  have hd := dom_step h
  have e1 : (6 * S.zid g t + 3) % 6 = 3 := by omega
  have e2 : (6 * S.zid g t + 3) / 6 = S.zid g t := by omega
  rw [e1, e2] at hr
  rw [e1] at hd
  rcases mem_rel3.mp hr with ⟨g', s, c3, ⟨-, hs, hc3⟩, h'⟩ | hdg
  · simp only [Prod.mk.injEq] at h'
    obtain ⟨e3, e4⟩ := h'
    obtain ⟨rfl, -⟩ := zid_inj hs ht e3
    exact ⟨c3, hc3, by omega⟩
  · obtain ⟨v, s, -, h'⟩ := mem_diag.mp hdg
    simp only [Prod.mk.injEq] at h'
    have := zid_lt_off hg ht
    have := off_le_yid (S := S) v s
    omega

/-- Value `0` of domain 5 is fed by every backward hub. -/
lemma pred_x5 {x : ℕ} (h : (x, 5) ∈ E S.rel) :
    ∃ g c3, g < S.H ∧ c3 < S.w ∧ x = 6 * S.bid g c3 + 4 := by
  have hr := raw_mem h
  have hd := dom_step h
  have hx : x % 6 = 4 := by omega
  rw [hx] at hr
  rcases mem_rel4.mp hr with ⟨g, c3, ⟨hg, hc3⟩, h'⟩ | hdg
  · simp only [Prod.mk.injEq] at h'
    exact ⟨g, c3, hg, hc3, by omega⟩
  · obtain ⟨v, s, -, h'⟩ := mem_diag.mp hdg
    simp only [Prod.mk.injEq] at h'
    have := one_le_off (S := S)
    have := off_le_yid (S := S) v s
    omega

/-- A backward hub of block `g` is fed by the block. -/
lemma pred_bid {g c3 x : ℕ} (hg : g < S.H) (hc3 : c3 < S.w)
    (h : (x, 6 * S.bid g c3 + 4) ∈ E S.rel) : ∃ t < S.L, x = 6 * S.zid g t + 3 := by
  have hr := raw_mem h
  have hd := dom_step h
  have hx : x % 6 = 3 := by omega
  have e2 : (6 * S.bid g c3 + 4) / 6 = S.bid g c3 := by omega
  rw [hx, e2] at hr
  rcases mem_rel3.mp hr with ⟨g', t, c3', ⟨-, ht, hc3'⟩, h'⟩ | hdg
  · simp only [Prod.mk.injEq] at h'
    obtain ⟨e3, e4⟩ := h'
    obtain ⟨rfl, -⟩ := bid_inj hc3' hc3 e4
    exact ⟨t, ht, by omega⟩
  · obtain ⟨v, s, -, h'⟩ := mem_diag.mp hdg
    simp only [Prod.mk.injEq] at h'
    have := bid_lt_off hg hc3
    have := off_le_yid (S := S) v s
    omega

/-- A private value of domains 1 to 4 feeds only itself, one domain on. -/
lemma succ_y {a s b i : ℕ} (hi1 : 1 ≤ i) (hi4 : i ≤ 4)
    (h : (6 * S.yid a s + i, b) ∈ E S.rel) : b = 6 * S.yid a s + (i + 1) := by
  have hr := raw_mem h
  have hd := dom_step h
  have e1 : (6 * S.yid a s + i) % 6 = i := by omega
  have e2 : (6 * S.yid a s + i) / 6 = S.yid a s := by omega
  rw [e1, e2] at hr
  rw [e1] at hd
  have hy := off_le_yid (S := S) a s
  interval_cases i
  · rcases mem_rel1.mp hr with ⟨c', v', c2, ⟨hc', hv', -⟩, h'⟩ | hdg
    · simp only [Prod.mk.injEq] at h'
      have := xid_lt_off hc' hv' (by norm_num : 0 < 2)
      omega
    · obtain ⟨v, s', -, h'⟩ := mem_diag.mp hdg
      simp only [Prod.mk.injEq] at h'
      omega
  · rcases mem_rel2.mp hr with ⟨g, t, ⟨hg, -⟩, h'⟩ | hdg
    · simp only [Prod.mk.injEq] at h'
      have := lt_off_of_lt_H hg
      omega
    · obtain ⟨v, s', -, h'⟩ := mem_diag.mp hdg
      simp only [Prod.mk.injEq] at h'
      omega
  · rcases mem_rel3.mp hr with ⟨g, t, c3, ⟨hg, ht, -⟩, h'⟩ | hdg
    · simp only [Prod.mk.injEq] at h'
      have := zid_lt_off hg ht
      omega
    · obtain ⟨v, s', -, h'⟩ := mem_diag.mp hdg
      simp only [Prod.mk.injEq] at h'
      omega
  · rcases mem_rel4.mp hr with ⟨g, c3, ⟨hg, hc3⟩, h'⟩ | hdg
    · simp only [Prod.mk.injEq] at h'
      have := bid_lt_off hg hc3
      omega
    · obtain ⟨v, s', -, h'⟩ := mem_diag.mp hdg
      simp only [Prod.mk.injEq] at h'
      omega

/-- A private value of domains 2 to 5 is fed only by itself, one domain back. -/
lemma pred_y {a s x i : ℕ} (hi1 : 1 ≤ i) (hi4 : i ≤ 4)
    (h : (x, 6 * S.yid a s + (i + 1)) ∈ E S.rel) : x = 6 * S.yid a s + i := by
  have hr := raw_mem h
  have hd := dom_step h
  have hx : x % 6 = i := by omega
  have e2 : (6 * S.yid a s + (i + 1)) / 6 = S.yid a s := by omega
  rw [hx, e2] at hr
  have hy := off_le_yid (S := S) a s
  interval_cases i
  · rcases mem_rel1.mp hr with ⟨c', v', c2, ⟨hc', -, hc2⟩, h'⟩ | hdg
    · simp only [Prod.mk.injEq] at h'
      have := lt_off_of_lt_H (hid_lt_H hc' hc2)
      omega
    · obtain ⟨v, s', -, h'⟩ := mem_diag.mp hdg
      simp only [Prod.mk.injEq] at h'
      omega
  · rcases mem_rel2.mp hr with ⟨g, t, ⟨hg, ht⟩, h'⟩ | hdg
    · simp only [Prod.mk.injEq] at h'
      have := zid_lt_off hg ht
      omega
    · obtain ⟨v, s', -, h'⟩ := mem_diag.mp hdg
      simp only [Prod.mk.injEq] at h'
      omega
  · rcases mem_rel3.mp hr with ⟨g, t, c3, ⟨hg, -, hc3⟩, h'⟩ | hdg
    · simp only [Prod.mk.injEq] at h'
      have := bid_lt_off hg hc3
      omega
    · obtain ⟨v, s', -, h'⟩ := mem_diag.mp hdg
      simp only [Prod.mk.injEq] at h'
      omega
  · rcases mem_rel4.mp hr with ⟨g, c3, -, h'⟩ | hdg
    · simp only [Prod.mk.injEq] at h'
      have := one_le_off (S := S)
      omega
    · obtain ⟨v, s', -, h'⟩ := mem_diag.mp hdg
      simp only [Prod.mk.injEq] at h'
      omega

lemma mE0c {a c k : ℕ} (hc : c < S.w) (ha : a < S.M) (hk : k < 2) :
    (6 * a, 6 * S.xid c a k + 1) ∈ E S.rel :=
  mem_E_of (i := 0) (by norm_num) (mem_rel0.mpr (Or.inl ⟨c, a, k, ⟨hc, ha, hk⟩, rfl⟩))

lemma mE0p {a s : ℕ} (ha : a < S.M) (hs : s < S.P) :
    (6 * a, 6 * S.yid a s + 1) ∈ E S.rel :=
  mem_E_of (i := 0) (by norm_num) (mem_rel0.mpr (Or.inr ⟨a, s, ⟨ha, hs⟩, rfl⟩))

lemma mE1c {c v c2 : ℕ} (hc : c < S.w) (hv : v < S.M) (hc2 : c2 < S.w) :
    (6 * S.xid c v 0 + 1, 6 * S.hid c c2 + 2) ∈ E S.rel :=
  mem_E_of (i := 1) (by norm_num) (mem_rel1.mpr (Or.inl ⟨c, v, c2, ⟨hc, hv, hc2⟩, rfl⟩))

lemma mEd {v s i : ℕ} (hv : v < S.M) (hs : s < S.P) (hi1 : 1 ≤ i) (hi4 : i ≤ 4) :
    (6 * S.yid v s + i, 6 * S.yid v s + (i + 1)) ∈ E S.rel := by
  have hd : (S.yid v s, S.yid v s) ∈ S.diag := mem_diag.mpr ⟨v, s, ⟨hv, hs⟩, rfl⟩
  have hmod : (i + 1) % 6 = i + 1 := Nat.mod_eq_of_lt (by omega)
  have hrel : (S.yid v s, S.yid v s) ∈ S.rel i := by
    interval_cases i
    · exact mem_rel1.mpr (Or.inr hd)
    · exact mem_rel2.mpr (Or.inr hd)
    · exact mem_rel3.mpr (Or.inr hd)
    · exact mem_rel4.mpr (Or.inr hd)
  have := mem_E_of (R := S.rel) (by omega : i < 6) hrel
  rw [hmod] at this
  exact this

lemma mE2c {g t : ℕ} (hg : g < S.H) (ht : t < S.L) :
    (6 * g + 2, 6 * S.zid g t + 3) ∈ E S.rel :=
  mem_E_of (i := 2) (by norm_num) (mem_rel2.mpr (Or.inl ⟨g, t, ⟨hg, ht⟩, rfl⟩))

lemma mE3c {g t c3 : ℕ} (hg : g < S.H) (ht : t < S.L) (hc3 : c3 < S.w) :
    (6 * S.zid g t + 3, 6 * S.bid g c3 + 4) ∈ E S.rel :=
  mem_E_of (i := 3) (by norm_num) (mem_rel3.mpr (Or.inl ⟨g, t, c3, ⟨hg, ht, hc3⟩, rfl⟩))

lemma mE4c {g c3 : ℕ} (hg : g < S.H) (hc3 : c3 < S.w) :
    (6 * S.bid g c3 + 4, 5) ∈ E S.rel :=
  mem_E_of (i := 4) (by norm_num) (mem_rel4.mpr (Or.inl ⟨g, c3, ⟨hg, hc3⟩, rfl⟩))

lemma mE5c {v : ℕ} (hv : v < S.M) : (5, 6 * v) ∈ E S.rel :=
  mem_E_of (i := 5) (a := 0) (by norm_num) (mem_rel5.mpr (Or.inl ⟨v, hv, rfl⟩))

lemma mE5p {v s : ℕ} (hv : v < S.M) (hs : s < S.P) :
    (6 * S.yid v s + 5, 6 * v) ∈ E S.rel :=
  mem_E_of (i := 5) (by norm_num) (mem_rel5.mpr (Or.inr ⟨v, s, ⟨hv, hs⟩, rfl⟩))

/-- When alpha `a` is processed, a tuple with no other alpha as an end is live. -/
lemma liveA (hS : S.Valid) {pos : ℕ → ℕ} (ho : S.IsOrder hS.w_pos pos) {a : ℕ}
    (ha : a < S.M) {x y : ℕ} (hxy : (x, y) ∈ E S.rel) (hx : x % 6 = 0 → x = 6 * a)
    (hy : y % 6 = 0 → y = 6 * a) : (x, y) ∈ (S.graph hS.w_pos).live pos (6 * a) :=
  live_at_alpha hS ho ⟨by omega, by omega⟩ hxy hx hy

lemma mem_F0 {a u : ℕ} : u ∈ S.F0 a ↔
    (∃ c k, (c < S.w ∧ k < 2) ∧ 6 * S.xid c a k + 1 = u) ∨
      ∃ s < S.P, 6 * S.yid a s + 1 = u := by
  simp only [F0, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_F1 {a u : ℕ} : u ∈ S.F1 a ↔
    (∃ g < S.H, 6 * g + 2 = u) ∨ ∃ s < S.P, 6 * S.yid a s + 2 = u := by
  simp only [F1, Finset.mem_union, Finset.mem_image, Finset.mem_range]

lemma mem_B0 {a u : ℕ} : u ∈ S.B0 a ↔ u = 5 ∨ ∃ s < S.P, 6 * S.yid a s + 5 = u := by
  simp only [B0, Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_range]

lemma mem_B1 {a u : ℕ} : u ∈ S.B1 a ↔
    (∃ g c3, (g < S.H ∧ c3 < S.w) ∧ 6 * S.bid g c3 + 4 = u) ∨
      ∃ s < S.P, 6 * S.yid a s + 4 = u := by
  simp only [B1, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_Z {a u : ℕ} : u ∈ S.Z a ↔
    (∃ g t, (g < S.H ∧ t < S.L) ∧ 6 * S.zid g t + 3 = u) ∨
      ∃ s < S.P, 6 * S.yid a s + 3 = u := by
  simp only [Z, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_EF0 {a : ℕ} {e : ℕ × ℕ} : e ∈ S.EF0 a ↔
    (∃ c c2, (c < S.w ∧ c2 < S.w) ∧ (6 * S.xid c a 0 + 1, 6 * S.hid c c2 + 2) = e) ∨
      ∃ s < S.P, (6 * S.yid a s + 1, 6 * S.yid a s + 2) = e := by
  simp only [EF0, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_EB0 {a : ℕ} {e : ℕ × ℕ} : e ∈ S.EB0 a ↔
    (∃ g c3, (g < S.H ∧ c3 < S.w) ∧ (6 * S.bid g c3 + 4, 5) = e) ∨
      ∃ s < S.P, (6 * S.yid a s + 4, 6 * S.yid a s + 5) = e := by
  simp only [EB0, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_EF1 {a : ℕ} {e : ℕ × ℕ} : e ∈ S.EF1 a ↔
    (∃ g t, (g < S.H ∧ t < S.L) ∧ (6 * g + 2, 6 * S.zid g t + 3) = e) ∨
      ∃ s < S.P, (6 * S.yid a s + 2, 6 * S.yid a s + 3) = e := by
  simp only [EF1, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma mem_EZ {a : ℕ} {e : ℕ × ℕ} : e ∈ S.EZ a ↔
    (∃ g t c3, (g < S.H ∧ t < S.L ∧ c3 < S.w) ∧
      (6 * S.zid g t + 3, 6 * S.bid g c3 + 4) = e) ∨
      ∃ s < S.P, (6 * S.yid a s + 3, 6 * S.yid a s + 4) = e := by
  simp only [EZ, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
    Prod.exists]

lemma card_F0 {a : ℕ} (ha : a < S.M) : (S.F0 a).card = S.w * 2 + S.P := by
  unfold F0
  rw [Grid.card_union_disj, Finset.card_image_of_injOn, Finset.card_image_of_injective,
    Finset.card_product, Finset.card_range, Finset.card_range, Finset.card_range]
  · intro s s' h
    simp only at h
    unfold yid at h
    omega
  · intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only at hxy
    obtain ⟨h1, -, h3⟩ := xid_inj (c := x.1) (c' := y.1) ha hx.2 ha hy.2 (by omega)
    exact Prod.ext h1 h3
  · intro u hu u' hu' he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hu'
    simp only [Finset.mem_product, Finset.mem_range] at hx
    have := xid_lt_off hx.1 ha hx.2
    have := off_le_yid (S := S) a s
    omega

lemma card_F1 (a : ℕ) : (S.F1 a).card = S.H + S.P := by
  unfold F1
  rw [Grid.card_union_disj, Finset.card_image_of_injective, Finset.card_image_of_injective,
    Finset.card_range, Finset.card_range]
  · intro s s' h
    simp only at h
    unfold yid at h
    omega
  · intro g g' h
    simp only at h
    omega
  · intro u hu u' hu' he
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hu'
    rw [Finset.mem_range] at hg
    have := lt_off_of_lt_H hg
    have := off_le_yid (S := S) a s
    omega

lemma card_B0 (a : ℕ) : (S.B0 a).card = 1 + S.P := by
  unfold B0
  rw [Grid.card_union_disj, Finset.card_singleton, Finset.card_image_of_injective,
    Finset.card_range]
  · intro s s' h
    simp only at h
    unfold yid at h
    omega
  · intro u hu u' hu' he
    rw [Finset.mem_singleton] at hu
    subst hu
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hu'
    have := one_le_off (S := S)
    have := off_le_yid (S := S) a s
    omega

lemma card_B1 (a : ℕ) : (S.B1 a).card = S.H * S.w + S.P := by
  unfold B1
  rw [Grid.card_union_disj, Finset.card_image_of_injOn, Finset.card_image_of_injective,
    Finset.card_product, Finset.card_range, Finset.card_range, Finset.card_range]
  · intro s s' h
    simp only at h
    unfold yid at h
    omega
  · intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only at hxy
    obtain ⟨h1, h2⟩ := bid_inj (g := x.1) (g' := y.1) hx.2 hy.2 (by omega)
    exact Prod.ext h1 h2
  · intro u hu u' hu' he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hu'
    simp only [Finset.mem_product, Finset.mem_range] at hx
    have := bid_lt_off hx.1 hx.2
    have := off_le_yid (S := S) a s
    omega

lemma card_Z (a : ℕ) : (S.Z a).card = S.H * S.L + S.P := by
  unfold Z
  rw [Grid.card_union_disj, Finset.card_image_of_injOn, Finset.card_image_of_injective,
    Finset.card_product, Finset.card_range, Finset.card_range, Finset.card_range]
  · intro s s' h
    simp only at h
    unfold yid at h
    omega
  · intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only at hxy
    obtain ⟨h1, h2⟩ := zid_inj (g := x.1) (g' := y.1) hx.2 hy.2 (by omega)
    exact Prod.ext h1 h2
  · intro u hu u' hu' he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hu'
    simp only [Finset.mem_product, Finset.mem_range] at hx
    have := zid_lt_off hx.1 hx.2
    have := off_le_yid (S := S) a s
    omega

lemma card_EF0 {a : ℕ} (ha : a < S.M) : (S.EF0 a).card = S.w * S.w + S.P := by
  unfold EF0
  rw [Grid.card_union_disj, Finset.card_image_of_injOn, Finset.card_image_of_injective,
    Finset.card_product, Finset.card_range, Finset.card_range]
  · intro s s' h
    simp only [Prod.mk.injEq] at h
    unfold yid at h
    omega
  · intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨h1, -, -⟩ := xid_inj (c := x.1) (c' := y.1) ha (by norm_num : 0 < 2) ha
      (by norm_num : 0 < 2) (by omega)
    obtain ⟨-, h2⟩ := hid_inj (c := x.1) (c' := y.1) hx.2 hy.2 (by omega)
    exact Prod.ext h1 h2
  · intro u hu u' hu' he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hu'
    simp only [Finset.mem_product, Finset.mem_range] at hx
    simp only [Prod.mk.injEq] at he
    have := xid_lt_off hx.1 ha (by norm_num : 0 < 2)
    have := off_le_yid (S := S) a s
    omega

lemma card_EB0 (a : ℕ) : (S.EB0 a).card = S.H * S.w + S.P := by
  unfold EB0
  rw [Grid.card_union_disj, Finset.card_image_of_injOn, Finset.card_image_of_injective,
    Finset.card_product, Finset.card_range, Finset.card_range, Finset.card_range]
  · intro s s' h
    simp only [Prod.mk.injEq] at h
    unfold yid at h
    omega
  · intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := bid_inj (g := x.1) (g' := y.1) hx.2 hy.2 (by omega)
    exact Prod.ext h1 h2
  · intro u hu u' hu' he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hu'
    simp only [Finset.mem_product, Finset.mem_range] at hx
    simp only [Prod.mk.injEq] at he
    have := bid_lt_off hx.1 hx.2
    have := off_le_yid (S := S) a s
    omega

lemma card_EF1 (a : ℕ) : (S.EF1 a).card = S.H * S.L + S.P := by
  unfold EF1
  rw [Grid.card_union_disj, Finset.card_image_of_injOn, Finset.card_image_of_injective,
    Finset.card_product, Finset.card_range, Finset.card_range, Finset.card_range]
  · intro s s' h
    simp only [Prod.mk.injEq] at h
    unfold yid at h
    omega
  · intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨-, h2⟩ := zid_inj (g := x.1) (g' := y.1) hx.2 hy.2 (by omega)
    exact Prod.ext (by omega) h2
  · intro u hu u' hu' he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hu'
    simp only [Finset.mem_product, Finset.mem_range] at hx
    simp only [Prod.mk.injEq] at he
    have := lt_off_of_lt_H hx.1
    have := off_le_yid (S := S) a s
    omega

lemma card_EZ (a : ℕ) : (S.EZ a).card = S.H * (S.L * S.w) + S.P := by
  unfold EZ
  rw [Grid.card_union_disj, Finset.card_image_of_injOn, Finset.card_image_of_injective,
    Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range,
    Finset.card_range, Finset.card_range]
  · intro s s' h
    simp only [Prod.mk.injEq] at h
    unfold yid at h
    omega
  · intro x hx y hy hxy
    simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨h1, h2⟩ := zid_inj (g := x.1) (g' := y.1) hx.2.1 hy.2.1 (by omega)
    obtain ⟨-, h3⟩ := bid_inj (g := x.1) (g' := y.1) hx.2.2 hy.2.2 (by omega)
    exact Prod.ext h1 (Prod.ext h2 h3)
  · intro u hu u' hu' he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hu'
    simp only [Finset.mem_product, Finset.mem_range] at hx
    simp only [Prod.mk.injEq] at he
    have := zid_lt_off hx.1 hx.2.1
    have := off_le_yid (S := S) a s
    omega

section Alpha

variable (hS : S.Valid) {pos : ℕ → ℕ} (ho : S.IsOrder hS.w_pos pos) {a : ℕ} (ha : a < S.M)
include hS ho ha

lemma eq_fatFwd : (S.graph hS.w_pos).fatFwd pos (6 * a) = S.F0 a := by
  ext y
  rw [(S.graph hS.w_pos).mem_fatFwd, mem_F0]
  constructor
  · rintro ⟨hl, -⟩
    rcases succ_alpha ((S.graph hS.w_pos).live_subset pos _ hl) with ⟨c, k, hc, hk, rfl⟩ |
        ⟨s, hs, rfl⟩
    · exact Or.inl ⟨c, k, ⟨hc, hk⟩, rfl⟩
    · exact Or.inr ⟨s, hs, rfl⟩
  · rintro (⟨c, k, ⟨hc, hk⟩, rfl⟩ | ⟨s, hs, rfl⟩)
    · have hm := mE0c hc ha hk
      exact ⟨liveA hS ho ha hm (fun _ => rfl) (by omega), (fat_alpha hS hm (by omega)).2⟩
    · have hm := mE0p (S := S) ha hs
      exact ⟨liveA hS ho ha hm (fun _ => rfl) (by omega), (fat_alpha hS hm (by omega)).2⟩

omit ho ha in
lemma eq_thinFwd : (S.graph hS.w_pos).thinFwd pos (6 * a) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro y hy
  obtain ⟨hl, hnf⟩ := (S.graph hS.w_pos).mem_thinFwd.mp hy
  exact hnf (fat_alpha hS ((S.graph hS.w_pos).live_subset pos _ hl) (by omega)).2

lemma eq_allBwd : (S.graph hS.w_pos).allBwd pos (6 * a) = S.B0 a := by
  ext x
  rw [(S.graph hS.w_pos).mem_allBwd, mem_B0]
  constructor
  · intro hl
    rcases pred_alpha ((S.graph hS.w_pos).live_subset pos _ hl) with rfl | ⟨s, hs, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨s, hs, rfl⟩
  · rintro (rfl | ⟨s, hs, rfl⟩)
    · exact liveA hS ho ha (mE5c ha) (by omega) (fun _ => rfl)
    · exact liveA hS ho ha (mE5p ha hs) (by omega) (fun _ => rfl)

lemma eq_F1 :
    ChainGraph.fwd1 ((S.graph hS.w_pos).live pos (6 * a)) (S.F0 a) = S.F1 a := by
  ext y
  rw [ChainGraph.mem_fwd1, mem_F1]
  constructor
  · rintro ⟨x, hx, hl⟩
    have hE := (S.graph hS.w_pos).live_subset pos _ hl
    rcases mem_F0.mp hx with ⟨c, k, ⟨hc, hk⟩, rfl⟩ | ⟨s, hs, rfl⟩
    · obtain ⟨-, c2, hc2, rfl⟩ := succ_x1 hc ha hk hE
      exact Or.inl ⟨S.hid c c2, hid_lt_H hc hc2, rfl⟩
    · have := succ_y (i := 1) le_rfl (by norm_num) hE
      exact Or.inr ⟨s, hs, this.symm⟩
  · rintro (⟨g, hg, rfl⟩ | ⟨s, hs, rfl⟩)
    · obtain ⟨c, c2, hc, hc2, rfl⟩ := hub_split hg
      exact ⟨6 * S.xid c a 0 + 1, mem_F0.mpr (Or.inl ⟨c, 0, ⟨hc, by norm_num⟩, rfl⟩),
        liveA hS ho ha (mE1c hc ha hc2) (by omega) (by omega)⟩
    · exact ⟨6 * S.yid a s + 1, mem_F0.mpr (Or.inr ⟨s, hs, rfl⟩),
        liveA hS ho ha (mEd (i := 1) ha hs le_rfl (by norm_num)) (by omega) (by omega)⟩

lemma eq_B1 :
    ChainGraph.bwd1 ((S.graph hS.w_pos).live pos (6 * a)) (S.B0 a) = S.B1 a := by
  ext x
  rw [ChainGraph.mem_bwd1, mem_B1]
  constructor
  · rintro ⟨y, hy, hl⟩
    have hE := (S.graph hS.w_pos).live_subset pos _ hl
    rcases mem_B0.mp hy with rfl | ⟨s, hs, rfl⟩
    · obtain ⟨g, c3, hg, hc3, rfl⟩ := pred_x5 hE
      exact Or.inl ⟨g, c3, ⟨hg, hc3⟩, rfl⟩
    · have := pred_y (i := 4) (by norm_num) le_rfl hE
      exact Or.inr ⟨s, hs, this.symm⟩
  · rintro (⟨g, c3, ⟨hg, hc3⟩, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact ⟨5, mem_B0.mpr (Or.inl rfl), liveA hS ho ha (mE4c hg hc3) (by omega) (by omega)⟩
    · exact ⟨6 * S.yid a s + 5, mem_B0.mpr (Or.inr ⟨s, hs, rfl⟩),
        liveA hS ho ha (mEd (i := 4) ha hs (by norm_num) le_rfl) (by omega) (by omega)⟩

lemma eq_Zf : ChainGraph.fwd1 ((S.graph hS.w_pos).live pos (6 * a)) (S.F1 a) = S.Z a := by
  ext y
  rw [ChainGraph.mem_fwd1, mem_Z]
  constructor
  · rintro ⟨x, hx, hl⟩
    have hE := (S.graph hS.w_pos).live_subset pos _ hl
    rcases mem_F1.mp hx with ⟨g, hg, rfl⟩ | ⟨s, hs, rfl⟩
    · obtain ⟨t, ht, rfl⟩ := succ_hub hg hE
      exact Or.inl ⟨g, t, ⟨hg, ht⟩, rfl⟩
    · have := succ_y (i := 2) (by norm_num) (by norm_num) hE
      exact Or.inr ⟨s, hs, this.symm⟩
  · rintro (⟨g, t, ⟨hg, ht⟩, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact ⟨6 * g + 2, mem_F1.mpr (Or.inl ⟨g, hg, rfl⟩),
        liveA hS ho ha (mE2c hg ht) (by omega) (by omega)⟩
    · exact ⟨6 * S.yid a s + 2, mem_F1.mpr (Or.inr ⟨s, hs, rfl⟩),
        liveA hS ho ha (mEd (i := 2) ha hs (by norm_num) (by norm_num)) (by omega)
          (by omega)⟩

lemma eq_Zb : ChainGraph.bwd1 ((S.graph hS.w_pos).live pos (6 * a)) (S.B1 a) = S.Z a := by
  ext x
  rw [ChainGraph.mem_bwd1, mem_Z]
  constructor
  · rintro ⟨y, hy, hl⟩
    have hE := (S.graph hS.w_pos).live_subset pos _ hl
    rcases mem_B1.mp hy with ⟨g, c3, ⟨hg, hc3⟩, rfl⟩ | ⟨s, hs, rfl⟩
    · obtain ⟨t, ht, rfl⟩ := pred_bid hg hc3 hE
      exact Or.inl ⟨g, t, ⟨hg, ht⟩, rfl⟩
    · have := pred_y (i := 3) (by norm_num) (by norm_num) hE
      exact Or.inr ⟨s, hs, this.symm⟩
  · rintro (⟨g, t, ⟨hg, ht⟩, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact ⟨6 * S.bid g 0 + 4, mem_B1.mpr (Or.inl ⟨g, 0, ⟨hg, hS.w_pos⟩, rfl⟩),
        liveA hS ho ha (mE3c hg ht hS.w_pos) (by omega) (by omega)⟩
    · exact ⟨6 * S.yid a s + 4, mem_B1.mpr (Or.inr ⟨s, hs, rfl⟩),
        liveA hS ho ha (mEd (i := 3) ha hs (by norm_num) (by norm_num)) (by omega)
          (by omega)⟩

lemma eq_EF0 :
    ((S.graph hS.w_pos).live pos (6 * a)).filter (fun e => e.1 ∈ S.F0 a) = S.EF0 a := by
  ext ⟨x, y⟩
  rw [Finset.mem_filter, mem_EF0]
  constructor
  · rintro ⟨hl, hx⟩
    have hE := (S.graph hS.w_pos).live_subset pos _ hl
    simp only at hx
    rcases mem_F0.mp hx with ⟨c, k, ⟨hc, hk⟩, rfl⟩ | ⟨s, hs, rfl⟩
    · obtain ⟨rfl, c2, hc2, rfl⟩ := succ_x1 hc ha hk hE
      exact Or.inl ⟨c, c2, ⟨hc, hc2⟩, rfl⟩
    · have := succ_y (i := 1) le_rfl (by norm_num) hE
      subst this
      exact Or.inr ⟨s, hs, rfl⟩
  · rintro (⟨c, c2, ⟨hc, hc2⟩, h⟩ | ⟨s, hs, h⟩) <;> simp only [Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h
    · exact ⟨liveA hS ho ha (mE1c hc ha hc2) (by omega) (by omega),
        mem_F0.mpr (Or.inl ⟨c, 0, ⟨hc, by norm_num⟩, rfl⟩)⟩
    · exact ⟨liveA hS ho ha (mEd (i := 1) ha hs le_rfl (by norm_num)) (by omega) (by omega),
        mem_F0.mpr (Or.inr ⟨s, hs, rfl⟩)⟩

lemma eq_EB0 :
    ((S.graph hS.w_pos).live pos (6 * a)).filter (fun e => e.2 ∈ S.B0 a) = S.EB0 a := by
  ext ⟨x, y⟩
  rw [Finset.mem_filter, mem_EB0]
  constructor
  · rintro ⟨hl, hy⟩
    have hE := (S.graph hS.w_pos).live_subset pos _ hl
    simp only at hy
    rcases mem_B0.mp hy with rfl | ⟨s, hs, rfl⟩
    · obtain ⟨g, c3, hg, hc3, rfl⟩ := pred_x5 hE
      exact Or.inl ⟨g, c3, ⟨hg, hc3⟩, rfl⟩
    · have := pred_y (i := 4) (by norm_num) le_rfl hE
      subst this
      exact Or.inr ⟨s, hs, rfl⟩
  · rintro (⟨g, c3, ⟨hg, hc3⟩, h⟩ | ⟨s, hs, h⟩) <;> simp only [Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h
    · exact ⟨liveA hS ho ha (mE4c hg hc3) (by omega) (by omega), mem_B0.mpr (Or.inl rfl)⟩
    · exact ⟨liveA hS ho ha (mEd (i := 4) ha hs (by norm_num) le_rfl) (by omega) (by omega),
        mem_B0.mpr (Or.inr ⟨s, hs, rfl⟩)⟩

lemma eq_EF1 : ((S.graph hS.w_pos).live pos (6 * a)).filter
    (fun e => e.1 ∈ S.F1 a ∧ e.2 ∈ S.Z a) = S.EF1 a := by
  ext ⟨x, y⟩
  rw [Finset.mem_filter, mem_EF1]
  constructor
  · rintro ⟨hl, hx, -⟩
    have hE := (S.graph hS.w_pos).live_subset pos _ hl
    simp only at hx
    rcases mem_F1.mp hx with ⟨g, hg, rfl⟩ | ⟨s, hs, rfl⟩
    · obtain ⟨t, ht, rfl⟩ := succ_hub hg hE
      exact Or.inl ⟨g, t, ⟨hg, ht⟩, rfl⟩
    · have := succ_y (i := 2) (by norm_num) (by norm_num) hE
      subst this
      exact Or.inr ⟨s, hs, rfl⟩
  · rintro (⟨g, t, ⟨hg, ht⟩, h⟩ | ⟨s, hs, h⟩) <;> simp only [Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h
    · exact ⟨liveA hS ho ha (mE2c hg ht) (by omega) (by omega),
        mem_F1.mpr (Or.inl ⟨g, hg, rfl⟩), mem_Z.mpr (Or.inl ⟨g, t, ⟨hg, ht⟩, rfl⟩)⟩
    · exact ⟨liveA hS ho ha (mEd (i := 2) ha hs (by norm_num) (by norm_num)) (by omega)
        (by omega), mem_F1.mpr (Or.inr ⟨s, hs, rfl⟩), mem_Z.mpr (Or.inr ⟨s, hs, rfl⟩)⟩

lemma eq_EZ : ((S.graph hS.w_pos).live pos (6 * a)).filter
    (fun e => e.1 ∈ S.Z a ∧ e.2 ∈ S.B1 a) = S.EZ a := by
  ext ⟨x, y⟩
  rw [Finset.mem_filter, mem_EZ]
  constructor
  · rintro ⟨hl, hx, -⟩
    have hE := (S.graph hS.w_pos).live_subset pos _ hl
    simp only at hx
    rcases mem_Z.mp hx with ⟨g, t, ⟨hg, ht⟩, rfl⟩ | ⟨s, hs, rfl⟩
    · obtain ⟨c3, hc3, rfl⟩ := succ_zid hg ht hE
      exact Or.inl ⟨g, t, c3, ⟨hg, ht, hc3⟩, rfl⟩
    · have := succ_y (i := 3) (by norm_num) (by norm_num) hE
      subst this
      exact Or.inr ⟨s, hs, rfl⟩
  · rintro (⟨g, t, c3, ⟨hg, ht, hc3⟩, h⟩ | ⟨s, hs, h⟩) <;> simp only [Prod.mk.injEq] at h <;>
      obtain ⟨rfl, rfl⟩ := h
    · exact ⟨liveA hS ho ha (mE3c hg ht hc3) (by omega) (by omega),
        mem_Z.mpr (Or.inl ⟨g, t, ⟨hg, ht⟩, rfl⟩), mem_B1.mpr (Or.inl ⟨g, c3, ⟨hg, hc3⟩, rfl⟩)⟩
    · exact ⟨liveA hS ho ha (mEd (i := 3) ha hs (by norm_num) (by norm_num)) (by omega)
        (by omega), mem_Z.mpr (Or.inr ⟨s, hs, rfl⟩), mem_B1.mpr (Or.inr ⟨s, hs, rfl⟩)⟩

end Alpha

/-- Every alpha takes all its hexagons in its fat-forward product, charged `alphaSize`. -/
theorem piece_alpha (hS : S.Valid) {pos : ℕ → ℕ} (ho : S.IsOrder hS.w_pos pos) {a : ℕ}
    (ha : a < S.M) : (S.graph hS.w_pos).pieceSize pos (6 * a) = S.alphaSize := by
  have hmeet : ChainGraph.meetZ ((S.graph hS.w_pos).live pos (6 * a)) (S.F0 a) (S.B0 a) =
      S.Z a := by
    unfold ChainGraph.meetZ
    rw [eq_F1 hS ho ha, eq_B1 hS ho ha, eq_Zf hS ho ha, eq_Zb hS ho ha, Finset.inter_self]
  have hne : S.Z a ≠ ∅ := by
    have hP := hS.P_two
    intro h
    have hm : 6 * S.yid a 0 + 3 ∈ S.Z a := mem_Z.mpr (Or.inr ⟨0, by omega, rfl⟩)
    rw [h] at hm
    exact Finset.notMem_empty _ hm
  have hthin : ChainGraph.productSize ((S.graph hS.w_pos).live pos (6 * a))
      ((S.graph hS.w_pos).thinFwd pos (6 * a)) ((S.graph hS.w_pos).fatBwd pos (6 * a)) =
        0 := by
    rw [eq_thinFwd hS]
    apply ChainGraph.productSize_of_empty
    unfold ChainGraph.meetZ ChainGraph.fwd1
    simp
  unfold ChainGraph.pieceSize
  rw [hthin, add_zero, eq_fatFwd hS ho ha, eq_allBwd hS ho ha,
    ChainGraph.productSize_of_ne (by rw [hmeet]; exact hne), hmeet, eq_F1 hS ho ha,
    eq_B1 hS ho ha, eq_EF0 hS ho ha, eq_EB0 hS ho ha, eq_EF1 hS ho ha, eq_EZ hS ho ha,
    card_F0 ha, card_F1, card_B0, card_B1, card_Z, card_EF0 ha, card_EB0, card_EF1,
    card_EZ]
  rfl

/-- After the alphas no value charges anything. -/
lemma piece_non_alpha (hS : S.Valid) {pos : ℕ → ℕ} (ho : S.IsOrder hS.w_pos pos) {v : ℕ}
    (hv : ¬ S.IsAlpha v) : (S.graph hS.w_pos).pieceSize pos v = 0 := by
  apply (S.graph hS.w_pos).pieceSize_eq_zero
  intro y1 y2 z x4 x5 h1 h2 h3 h4 h5 h6
  have hsub := (S.graph hS.w_pos).live_subset pos v
  obtain ⟨e, he, he0⟩ := SixDomains.closed_walk_dom_zero hsub h1 h2 h3 h4 h5 h6
  obtain ⟨ha6, hfat⟩ := fat_alpha hS (hsub he) he0
  exact (S.graph hS.w_pos).not_fat_of_live he (alpha_before hS ho ⟨he0, ha6⟩ hv)
    (Or.inl ⟨rfl, hfat⟩)

/-- The remainder holds no hexagon, so it charges nothing in any order. -/
lemma rest_zero (hS : S.Valid) (pos' : ℕ → ℕ) : (S.graph hS.w_pos).restSize pos' = 0 := by
  apply (S.graph hS.w_pos).restSize_eq_zero
  intro v y1 y2 z x4 x5 h1 h2 h3 h4 h5 h6
  have sub : (S.graph hS.w_pos).thinRest ⊆ E S.rel :=
    fun e he => ((S.graph hS.w_pos).mem_thinRest.mp he).1
  obtain ⟨e, he, he0⟩ := SixDomains.closed_walk_dom_zero sub h1 h2 h3 h4 h5 h6
  exact ((S.graph hS.w_pos).mem_thinRest.mp he).2.1 (fat_alpha hS (sub he) he0).2

/-- The checker's size: `M` alphas, each charged `alphaSize`. -/
theorem checker_eq (hS : S.Valid) {pos : ℕ → ℕ} (ho : S.IsOrder hS.w_pos pos)
    (pos' : ℕ → ℕ) : (S.graph hS.w_pos).checkerSize pos pos' = S.M * S.alphaSize := by
  unfold ChainGraph.checkerSize
  rw [rest_zero hS pos', add_zero]
  have hsub : (range S.M).image (fun a => 6 * a) ⊆ (S.graph hS.w_pos).support := by
    intro v hv
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
    unfold ChainGraph.support
    exact Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨_, mE0c (c := 0) (k := 0) hS.w_pos (Finset.mem_range.mp ha)
        (by norm_num), rfl⟩)
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun a _ b _ h => by omega)]
    rw [Finset.sum_congr rfl (fun a ha => piece_alpha hS ho (Finset.mem_range.mp ha))]
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  · intro v _ hv'
    have hna : ¬ S.IsAlpha v := by
      rintro ⟨h1, h2⟩
      exact hv' (Finset.mem_image.mpr ⟨v / 6, Finset.mem_range.mpr h2, by omega⟩)
    exact piece_non_alpha hS ho hna

/-- The funnel's fat-thin size, in every fat-thin order and any order of the remainder:
exactly `M (w^2 L (w + 7) + 16 P + 2 w^3 + 2 w^2 + 4 w + 3)`, against
`N = 6 M P + (w + 1)^2 M + w^2 (w + 1) L + w^3`. -/
theorem funnel_size (hS : S.Valid) {pos : ℕ → ℕ} (ho : S.IsOrder hS.w_pos pos)
    (pos' : ℕ → ℕ) :
    (S.graph hS.w_pos).checkerSize pos pos' =
        S.M * (S.w ^ 2 * S.L * (S.w + 7) + 16 * S.P + 2 * S.w ^ 3 + 2 * S.w ^ 2 + 4 * S.w +
          3) ∧
      (S.graph hS.w_pos).E.card =
        6 * (S.M * S.P) + (S.w + 1) ^ 2 * S.M + S.w ^ 2 * (S.w + 1) * S.L + S.w ^ 3 :=
  ⟨by rw [checker_eq hS ho pos', alphaSize_eq], card_N hS.w_pos⟩

/-! ### The ratio -/

/-- The arithmetic of `ratio_le_M`. -/
lemma ratio_M_arith {w M L P : ℕ} (h3 : w ^ 3 ≤ 2 * P + 2 * w) :
    (w + 1) * (M * (w ^ 2 * L * (w + 7) + 16 * P + 2 * w ^ 3 + 2 * w ^ 2 + 4 * w + 3)) ≤
      ((w + 7) * M + 6 * (w + 1)) *
        (6 * (M * P) + (w + 1) ^ 2 * M + w ^ 2 * (w + 1) * L + w ^ 3) := by
  have e : (w + 1) ^ 2 = w ^ 2 + 2 * w + 1 := by ring
  have hR : 16 * P + (2 * w ^ 3 + 2 * w ^ 2 + 4 * w + 3) ≤ 36 * P + 6 * (w + 1) ^ 2 := by
    omega
  have hkey : M * (16 * P + (2 * w ^ 3 + 2 * w ^ 2 + 4 * w + 3)) ≤
      6 * (6 * (M * P) + (w + 1) ^ 2 * M + w ^ 2 * (w + 1) * L + w ^ 3) := by
    calc M * (16 * P + (2 * w ^ 3 + 2 * w ^ 2 + 4 * w + 3))
        ≤ M * (36 * P + 6 * (w + 1) ^ 2) := Nat.mul_le_mul_left _ hR
      _ = 6 * (6 * (M * P) + (w + 1) ^ 2 * M) := by ring
      _ ≤ 6 * (6 * (M * P) + (w + 1) ^ 2 * M + w ^ 2 * (w + 1) * L + w ^ 3) := by omega
  calc (w + 1) * (M * (w ^ 2 * L * (w + 7) + 16 * P + 2 * w ^ 3 + 2 * w ^ 2 + 4 * w + 3))
      = (w + 7) * M * (w ^ 2 * (w + 1) * L) +
          (w + 1) * (M * (16 * P + (2 * w ^ 3 + 2 * w ^ 2 + 4 * w + 3))) := by ring
    _ ≤ (w + 7) * M * (6 * (M * P) + (w + 1) ^ 2 * M + w ^ 2 * (w + 1) * L + w ^ 3) +
          (w + 1) * (6 * (6 * (M * P) + (w + 1) ^ 2 * M + w ^ 2 * (w + 1) * L + w ^ 3)) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (Nat.mul_le_mul_left _ hkey)
    _ = ((w + 7) * M + 6 * (w + 1)) *
          (6 * (M * P) + (w + 1) ^ 2 * M + w ^ 2 * (w + 1) * L + w ^ 3) := by ring

/-- The arithmetic of `ratio_le_cube`. -/
lemma ratio_cube_arith {w M P : ℕ} (hMP : M ≤ P + w) :
    6 * (M * (w ^ 2 * M * (w + 7) + 16 * P + 2 * w ^ 3 + 2 * w ^ 2 + 4 * w + 3)) ≤
      (w ^ 3 + 7 * w ^ 2 + 34) *
        (6 * (M * P) + (w + 1) ^ 2 * M + w ^ 2 * (w + 1) * M + w ^ 3) := by
  have hw6 : 6 * w ≤ (w + 1) ^ 2 + w ^ 2 * (w + 1) := by
    rcases Nat.lt_or_ge w 2 with h | h
    · interval_cases w <;> norm_num
    · have h2 : 2 * w ≤ w ^ 2 := by nlinarith
      nlinarith [Nat.mul_le_mul_right (w + 1) h2]
  have hA : 6 * (M * M) ≤ 6 * (M * P) + (w + 1) ^ 2 * M + w ^ 2 * (w + 1) * M + w ^ 3 := by
    have h1 : M * M ≤ M * (P + w) := Nat.mul_le_mul_left _ hMP
    have h2 : M * (6 * w) ≤ M * ((w + 1) ^ 2 + w ^ 2 * (w + 1)) := Nat.mul_le_mul_left _ hw6
    have e1 : M * (P + w) = M * P + M * w := by ring
    have e2 : M * (6 * w) = 6 * (M * w) := by ring
    have e3 : M * ((w + 1) ^ 2 + w ^ 2 * (w + 1)) =
        (w + 1) ^ 2 * M + w ^ 2 * (w + 1) * M := by ring
    omega
  have hB : 6 * (16 * P + (2 * w ^ 3 + 2 * w ^ 2 + 4 * w + 3)) ≤
      204 * P + 34 * (w + 1) ^ 2 + 34 * (w ^ 2 * (w + 1)) := by
    have e : (w + 1) ^ 2 = w ^ 2 + 2 * w + 1 := by ring
    have e' : w ^ 2 * (w + 1) = w ^ 3 + w ^ 2 := by ring
    omega
  have hC : M * (204 * P + 34 * (w + 1) ^ 2 + 34 * (w ^ 2 * (w + 1))) ≤
      34 * (6 * (M * P) + (w + 1) ^ 2 * M + w ^ 2 * (w + 1) * M + w ^ 3) := by
    have e : M * (204 * P + 34 * (w + 1) ^ 2 + 34 * (w ^ 2 * (w + 1))) =
        34 * (6 * (M * P) + (w + 1) ^ 2 * M + w ^ 2 * (w + 1) * M) := by ring
    rw [e]
    omega
  calc 6 * (M * (w ^ 2 * M * (w + 7) + 16 * P + 2 * w ^ 3 + 2 * w ^ 2 + 4 * w + 3))
      = (w ^ 3 + 7 * w ^ 2) * (6 * (M * M)) +
          M * (6 * (16 * P + (2 * w ^ 3 + 2 * w ^ 2 + 4 * w + 3))) := by ring
    _ ≤ (w ^ 3 + 7 * w ^ 2) *
          (6 * (M * P) + (w + 1) ^ 2 * M + w ^ 2 * (w + 1) * M + w ^ 3) +
        34 * (6 * (M * P) + (w + 1) ^ 2 * M + w ^ 2 * (w + 1) * M + w ^ 3) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hA)
          (le_trans (Nat.mul_le_mul_left _ hB) hC)
    _ = (w ^ 3 + 7 * w ^ 2 + 34) *
          (6 * (M * P) + (w + 1) ^ 2 * M + w ^ 2 * (w + 1) * M + w ^ 3) := by ring

/-- At most about `M` per tuple: `(w + 1)` times the size is at most
`((w + 7) M + 6 (w + 1)) N`. -/
theorem ratio_le_M (hS : S.Valid) {pos : ℕ → ℕ} (ho : S.IsOrder hS.w_pos pos)
    (pos' : ℕ → ℕ) :
    (S.w + 1) * (S.graph hS.w_pos).checkerSize pos pos' ≤
      ((S.w + 7) * S.M + 6 * (S.w + 1)) * (S.graph hS.w_pos).E.card := by
  obtain ⟨h1, h2⟩ := funnel_size hS ho pos'
  rw [h1, h2]
  have h3 := hS.lift_x5
  have e : S.w ^ 3 = S.w * S.w * S.w := by ring
  exact ratio_M_arith (by omega)

/-- Once `M = L`, at most about `w^3 / 6` per tuple: six times the size is at most
`(w^3 + 7 w^2 + 34) N`. -/
theorem ratio_le_cube (hS : S.Valid) (hML : S.M = S.L) {pos : ℕ → ℕ}
    (ho : S.IsOrder hS.w_pos pos) (pos' : ℕ → ℕ) :
    6 * (S.graph hS.w_pos).checkerSize pos pos' ≤
      (S.w ^ 3 + 7 * S.w ^ 2 + 34) * (S.graph hS.w_pos).E.card := by
  obtain ⟨h1, h2⟩ := funnel_size hS ho pos'
  rw [h1, h2, ← hML]
  have := hS.lift_hub
  exact ratio_cube_arith (by omega)

/-! ### Lemma S on the funnel -/

/-- The funnel is made of bicliques: the first `x1` of every alpha in chain `c` feeds all `w`
forward hubs of `c` (`M` by `w` in `R1`), and each block feeds all `w` of its backward hubs
(`L` by `w` in `R3`). -/
theorem bicliques {c g : ℕ} (hc : c < S.w) (hg : g < S.H) :
    (∀ v < S.M, ∀ c2 < S.w, (6 * S.xid c v 0 + 1, 6 * S.hid c c2 + 2) ∈ E S.rel) ∧
      ∀ s < S.L, ∀ c3 < S.w, (6 * S.zid g s + 3, 6 * S.bid g c3 + 4) ∈ E S.rel :=
  ⟨fun _ hv _ hc2 => mE1c hc hv hc2, fun _ hs _ hc3 => mE3c hg hs hc3⟩

/-- Under any cover of the funnel's tuples by `W` chains in which no wedge reaches `T`, Lemma S
keeps both bicliques below `T (W + 1)`: `M + w` in `R1` and `L + w` in `R3`. -/
theorem bicliques_low (hS : S.Valid) {ι : Type*} [DecidableEq ι] {W T : ℕ}
    (G : ChainGraph ℕ ι W) (hE : G.E = E S.rel) (hlow : G.highAt T = ∅) :
    S.M + S.w < T * (W + 1) ∧ S.L + S.w < T * (W + 1) := by
  have hw := hS.w_pos
  have hH : 0 < S.H := Nat.mul_pos hw hw
  constructor
  · have hcP : ((range S.M).image (fun v => 6 * S.xid 0 v 0 + 1)).card = S.M := by
      rw [Finset.card_image_of_injective, Finset.card_range]
      intro v v' he
      simp only [xid] at he
      omega
    have hcQ : ((range S.w).image (fun c2 => 6 * S.hid 0 c2 + 2)).card = S.w := by
      rw [Finset.card_image_of_injective, Finset.card_range]
      intro c2 c2' he
      simp only [hid] at he
      omega
    have hPQ : ∀ p ∈ (range S.M).image (fun v => 6 * S.xid 0 v 0 + 1),
        ∀ q ∈ (range S.w).image (fun c2 => 6 * S.hid 0 c2 + 2), (p, q) ∈ G.E := by
      intro p hp q hq
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨c2, hc2, rfl⟩ := Finset.mem_image.mp hq
      rw [hE]
      exact mE1c hw (Finset.mem_range.mp hv) (Finset.mem_range.mp hc2)
    have hin : ∀ p ∈ (range S.M).image (fun v => 6 * S.xid 0 v 0 + 1),
        ∃ u, (u, p) ∈ G.E := by
      intro p hp
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨6 * v, by rw [hE]; exact mE0c hw (Finset.mem_range.mp hv) (by norm_num)⟩
    have hout : ∀ q ∈ (range S.w).image (fun c2 => 6 * S.hid 0 c2 + 2),
        ∃ y, (q, y) ∈ G.E := by
      intro q hq
      obtain ⟨c2, hc2, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨6 * S.zid (S.hid 0 c2) 0 + 3, by
        rw [hE]; exact mE2c (hid_lt_H hw (Finset.mem_range.mp hc2)) hS.L_pos⟩
    have h := lemmaS_low G hlow
      ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hS.M_pos)⟩
      ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hw)⟩ hPQ hin hout
    rwa [hcP, hcQ] at h
  · have hcP : ((range S.L).image (fun s => 6 * S.zid 0 s + 3)).card = S.L := by
      rw [Finset.card_image_of_injective, Finset.card_range]
      intro s s' he
      simp only [zid] at he
      omega
    have hcQ : ((range S.w).image (fun c3 => 6 * S.bid 0 c3 + 4)).card = S.w := by
      rw [Finset.card_image_of_injective, Finset.card_range]
      intro c3 c3' he
      simp only [bid] at he
      omega
    have hPQ : ∀ p ∈ (range S.L).image (fun s => 6 * S.zid 0 s + 3),
        ∀ q ∈ (range S.w).image (fun c3 => 6 * S.bid 0 c3 + 4), (p, q) ∈ G.E := by
      intro p hp q hq
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨c3, hc3, rfl⟩ := Finset.mem_image.mp hq
      rw [hE]
      exact mE3c hH (Finset.mem_range.mp hs) (Finset.mem_range.mp hc3)
    have hin : ∀ p ∈ (range S.L).image (fun s => 6 * S.zid 0 s + 3), ∃ u, (u, p) ∈ G.E := by
      intro p hp
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨6 * 0 + 2, by rw [hE]; exact mE2c hH (Finset.mem_range.mp hs)⟩
    have hout : ∀ q ∈ (range S.w).image (fun c3 => 6 * S.bid 0 c3 + 4),
        ∃ y, (q, y) ∈ G.E := by
      intro q hq
      obtain ⟨c3, hc3, rfl⟩ := Finset.mem_image.mp hq
      exact ⟨5, by rw [hE]; exact mE4c hH (Finset.mem_range.mp hc3)⟩
    have h := lemmaS_low G hlow
      ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hS.L_pos)⟩
      ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr hw)⟩ hPQ hin hout
    rwa [hcP, hcQ] at h

/-- With no wedge reaching `T` under some cover of the funnel's tuples by `W` chains, `(w + 1)`
times the size is at most `((w + 7) T (W + 1) + 6 (w + 1)) N`. -/
theorem ratio_le_of_low (hS : S.Valid) {pos : ℕ → ℕ} (ho : S.IsOrder hS.w_pos pos)
    (pos' : ℕ → ℕ) {ι : Type*} [DecidableEq ι] {W T : ℕ} (G : ChainGraph ℕ ι W)
    (hE : G.E = E S.rel) (hlow : G.highAt T = ∅) :
    (S.w + 1) * (S.graph hS.w_pos).checkerSize pos pos' ≤
      ((S.w + 7) * (T * (W + 1)) + 6 * (S.w + 1)) * (S.graph hS.w_pos).E.card := by
  have h1 := ratio_le_M hS ho pos'
  have h2 := (bicliques_low hS G hE hlow).1
  refine le_trans h1 (Nat.mul_le_mul_right _ ?_)
  have h3 : (S.w + 7) * S.M ≤ (S.w + 7) * (T * (W + 1)) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- At the checker's threshold `4 W` with the funnel's `W = w + 1` chains, a cover with no high
wedge holds the size to `(4 (w + 7) (w + 2) + 6) N`: `O(w^2)` per tuple. -/
theorem ratio_quadratic_of_low (hS : S.Valid) {pos : ℕ → ℕ} (ho : S.IsOrder hS.w_pos pos)
    (pos' : ℕ → ℕ) {ι : Type*} [DecidableEq ι] (G : ChainGraph ℕ ι (S.w + 1))
    (hE : G.E = E S.rel) (hlow : G.highAt (4 * (S.w + 1)) = ∅) :
    (S.graph hS.w_pos).checkerSize pos pos' ≤
      (4 * (S.w + 7) * (S.w + 2) + 6) * (S.graph hS.w_pos).E.card := by
  have h := ratio_le_of_low hS ho pos' G hE hlow
  have e : ((S.w + 7) * (4 * (S.w + 1) * (S.w + 1 + 1)) + 6 * (S.w + 1)) *
      (S.graph hS.w_pos).E.card =
        (S.w + 1) * ((4 * (S.w + 7) * (S.w + 2) + 6) * (S.graph hS.w_pos).E.card) := by
    ring
  rw [e] at h
  exact Nat.le_of_mul_le_mul_left h (by omega)

end Shape

end Funnel

end BaseMonoidLattice
