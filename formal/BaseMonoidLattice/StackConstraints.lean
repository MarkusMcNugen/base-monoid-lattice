/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.StaggeredShift
public import BaseMonoidLattice.ClusterRows
public import BaseMonoidLattice.ShiftFatThin

/-!
# Stacking R9 on R16's staggered variant meets two constraints

`docs/MULTI_BASE_LATTICE.md`, where the values stand: why R18 stacks R8's subset closers on R9
rather than R9 on R16's staggered variant. Opposite-rest keys its B contents by two-step value and
rest start, so where every key is shared by `k` holders the keys number at most a `k`-th of the
holders' incidences (`keys_mul_le`), and the staggered variant shares each rest start among
exactly `w^2` holders (`staggered_holders`). R9's meeting values each meet half of a segment's
`2^k` chain sets (`cluster_meeting_ge`), so values taken before them in degree order are padded
past `2^(k-1)`. R16's mechanism gives a holder at most `w^4 s` backward meeting edges, its rest
starts' and their `x4`'s in-degrees multiplied (`holder_meet_le`), about `3 w^5` at `s = 3 w - 3`,
so once holders are padded to `w^3 / 2` it pays at most `2 w s` per unit of degree
(`holder_meet_le_deg`). A value whose wedges stay below `T` has every out-run below `T`, so
out-degree below `T` per chain (`outdeg_lt_of_low`), and a hub of out-degree at least `T` per
chain has a high wedge (`high_wedge_of_outdeg`). With `w` chains at the checker's `T = 4 w`, a
hub of out-degree `w^3 / 2` has one from `w = 8` on (`past_eight`, `hub_high_past_eight`), and
below `8` the out-degree stays below `4 w^2` (`below_eight`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace StackConstraints

/-- Where every key of the incidences is shared by at least `k` of them, the keys number at most
a `k`-th of the incidences. -/
theorem keys_mul_le {α β : Type*} [DecidableEq β] (I : Finset (α × β)) {k : ℕ}
    (h : ∀ y ∈ I.image Prod.snd, k ≤ (I.filter (fun e => e.2 = y)).card) :
    (I.image Prod.snd).card * k ≤ I.card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := I.image Prod.snd)
    (fun e he => Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp he)))]
  calc (I.image Prod.snd).card * k = ∑ _y ∈ I.image Prod.snd, k := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ _ := Finset.sum_le_sum h

/-! ### The staggered variant's rest starts -/

/-- The staggered variant shares each rest start `w^2 + q`, `w ≤ q`, `(q + 1) w ≤ n`, among
exactly `w^2` holders: for each chain `a` the holders at places `p` of run
`q - a - [w ≤ p + a]`. -/
theorem staggered_holders {w n s q : ℕ} (hw : 1 ≤ w) (hq : w ≤ q) (hn : (q + 1) * w ≤ n) :
    ((StaggeredShift.rel w n s 5).filter (fun t => t.1 = w * w + q)).card = w * w := by
  have hstart : ∀ a p, a < w → p < w → StaggeredShift.start w
      ((q - a - (if w ≤ p + a then 1 else 0)) * w + p) a = w * w + q := by
    intro a p ha hp
    unfold StaggeredShift.start
    rw [radix_div hp, radix_mod hp]
    split_ifs <;> omega
  have heq : (StaggeredShift.rel w n s 5).filter (fun t => t.1 = w * w + q) =
      (range w ×ˢ range w).image (fun x => (w * w + q,
        (q - x.1 - (if w ≤ x.2 + x.1 then 1 else 0)) * w + x.2)) := by
    ext ⟨x5, i⟩
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨ht, h1⟩
      obtain ⟨i', a, ⟨hi, ha⟩, he⟩ := StaggeredShift.mem_rel5.mp ht
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      dsimp only at h1
      have key : q - a - (if w ≤ i' % w + a then 1 else 0) = i' / w := by
        unfold StaggeredShift.start at h1
        split_ifs at h1 ⊢ <;> omega
      refine ⟨(a, i' % w), Finset.mem_product.mpr ⟨Finset.mem_range.mpr ha,
        Finset.mem_range.mpr (Nat.mod_lt _ (by omega))⟩, ?_⟩
      dsimp only
      rw [key, Nat.div_add_mod', h1]
    · rintro ⟨⟨a, p⟩, hx, he⟩
      simp only [Finset.mem_product, Finset.mem_range] at hx
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hc : (if w ≤ p + a then 1 else 0) ≤ 1 := by split_ifs <;> omega
      have hst := hstart a p hx.1 hx.2
      generalize (if w ≤ p + a then 1 else 0) = c at hc hst ⊢
      have hle : (q - a - c) * w ≤ q * w := Nat.mul_le_mul_right _ (by omega)
      have hqw : (q + 1) * w = q * w + w := Nat.add_one_mul q w
      refine ⟨StaggeredShift.mem_rel5.mpr ⟨(q - a - c) * w + p, a, ⟨by omega, hx.1⟩, ?_⟩, rfl⟩
      rw [hst]
  rw [heq, Finset.card_image_of_injOn, Finset.card_product, Finset.card_range]
  rintro ⟨a, p⟩ hx ⟨a', p'⟩ hx' h
  rw [Finset.mem_coe] at hx hx'
  simp only [Finset.mem_product, Finset.mem_range] at hx hx'
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := radix_inj hx.2 hx'.2 h.2
  have haa : a = a' := by split_ifs at h1 <;> omega
  rw [haa]

/-! ### R9's meeting values -/

/-- A meeting value of R9's cluster family meets half of its segment's `2^k` chain sets: at
least `2^(k-1)` two-step values reach it, those whose bit `b / 2` picks chain `b`. -/
theorem cluster_meeting_ge {k b s : ℕ} (hb : b < 2 * k) (hs : s < 2 * k) :
    2 ^ (k - 1) ≤ ((ClusterRows.rel k 2).filter (fun t => t.2 = b * (2 * k) + s)).card := by
  have hik : b / 2 < k := by omega
  have hA : 0 < 2 ^ (b / 2) := Nat.two_pow_pos _
  have hk1 : 2 ^ (k - 1) = 2 ^ (b / 2) * 2 ^ (k - 1 - b / 2) := by
    rw [← pow_add]
    congr 1
    omega
  have hk : 2 ^ k = 2 * 2 ^ (b / 2) * 2 ^ (k - 1 - b / 2) := by
    have e : k = b / 2 + 1 + (k - 1 - b / 2) := by omega
    conv_lhs => rw [e]
    rw [pow_add, pow_succ]
    ring
  have hdiv : ∀ q, (q % 2 ^ (b / 2) + 2 ^ (b / 2) * (b % 2 + 2 * (q / 2 ^ (b / 2)))) /
      2 ^ (b / 2) = b % 2 + 2 * (q / 2 ^ (b / 2)) := by
    intro q
    rw [Nat.add_mul_div_left _ _ hA, Nat.div_eq_of_lt (Nat.mod_lt _ hA), zero_add]
  have hb2 : (decide (b % 2 = 1)).toNat = b % 2 := by
    rcases Nat.mod_two_eq_zero_or_one b with h | h <;> rw [h] <;> rfl
  have hcloser : ∀ q, SubsetClosers.closer
      (q % 2 ^ (b / 2) + 2 ^ (b / 2) * (b % 2 + 2 * (q / 2 ^ (b / 2)))) (b / 2) = b := by
    intro q
    unfold SubsetClosers.closer
    rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
    have hd : decide ((b % 2 + 2 * (q / 2 ^ (b / 2))) % 2 = 1) = decide (b % 2 = 1) := by
      simp only [decide_eq_decide]
      omega
    rw [hd, hb2]
    omega
  have hlt : ∀ q < 2 ^ (k - 1),
      q % 2 ^ (b / 2) + 2 ^ (b / 2) * (b % 2 + 2 * (q / 2 ^ (b / 2))) < 2 ^ k := by
    intro q hq
    rw [hk1] at hq
    have h1 := Nat.mod_lt q hA
    have h2 : q / 2 ^ (b / 2) < 2 ^ (k - 1 - b / 2) := by
      rw [Nat.div_lt_iff_lt_mul hA]
      rw [mul_comm] at hq
      exact hq
    have h3 : 2 ^ (b / 2) * (b % 2 + 2 * (q / 2 ^ (b / 2)) + 1) ≤
        2 ^ (b / 2) * (2 * 2 ^ (k - 1 - b / 2)) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [hk]
    nlinarith [h3]
  have hinj : ∀ q q', q % 2 ^ (b / 2) + 2 ^ (b / 2) * (b % 2 + 2 * (q / 2 ^ (b / 2))) =
      q' % 2 ^ (b / 2) + 2 ^ (b / 2) * (b % 2 + 2 * (q' / 2 ^ (b / 2))) → q = q' := by
    intro q q' h
    have e1 := hdiv q
    have e2 := hdiv q'
    rw [h] at e1
    have hq : q / 2 ^ (b / 2) = q' / 2 ^ (b / 2) := by omega
    have hm : (q % 2 ^ (b / 2) + 2 ^ (b / 2) * (b % 2 + 2 * (q / 2 ^ (b / 2)))) % 2 ^ (b / 2) =
        (q' % 2 ^ (b / 2) + 2 ^ (b / 2) * (b % 2 + 2 * (q' / 2 ^ (b / 2)))) % 2 ^ (b / 2) := by
      rw [h]
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.mod_mod] at hm
    calc q = q / 2 ^ (b / 2) * 2 ^ (b / 2) + q % 2 ^ (b / 2) := (Nat.div_add_mod' _ _).symm
      _ = q' / 2 ^ (b / 2) * 2 ^ (b / 2) + q' % 2 ^ (b / 2) := by rw [hq, hm]
      _ = q' := Nat.div_add_mod' _ _
  calc 2 ^ (k - 1) = (range (2 ^ (k - 1))).card := (Finset.card_range _).symm
    _ ≤ _ := Finset.card_le_card_of_injOn (fun q => (s * 2 ^ k +
          (q % 2 ^ (b / 2) + 2 ^ (b / 2) * (b % 2 + 2 * (q / 2 ^ (b / 2)))), b * (2 * k) + s))
        (fun q hq => by
          have hq' := Finset.mem_range.mp (Finset.mem_coe.mp hq)
          refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨ClusterRows.mem_rel2.mpr
            ⟨s, _, b / 2, ⟨⟨hs, hlt q hq'⟩, hik⟩, ?_⟩, rfl⟩)
          rw [hcloser q])
        (fun q _ q' _ h => by
          simp only [Prod.mk.injEq] at h
          exact hinj q q' (by omega))

/-! ### R16's mechanism per holder -/

open ShiftLattice SixDomains in
/-- R16's mechanism gives a holder at most `w^4 s` backward meeting edges: they end at the `x4`
behind its rest starts, at most `w` rest starts of in-degree `w^2` each, each `x4` of in-degree
`w s`. -/
theorem holder_meet_le {w n s : ℕ} (pos : ℕ → ℕ) (i : ℕ) :
    (((graph w n s).live pos (6 * i)).filter (fun e =>
      e.1 ∈ ChainGraph.meetZ ((graph w n s).live pos (6 * i))
        ((graph w n s).fatFwd pos (6 * i)) ((graph w n s).allBwd pos (6 * i)) ∧
      e.2 ∈ ChainGraph.bwd1 ((graph w n s).live pos (6 * i))
        ((graph w n s).allBwd pos (6 * i)))).card ≤ w * (w * w) * (w * s) := by
  set L := (graph w n s).live pos (6 * i) with hLd
  set B0 := (graph w n s).allBwd pos (6 * i) with hB0d
  set X := ChainGraph.bwd1 L B0 with hXd
  have hL : L ⊆ (graph w n s).E := (graph w n s).live_subset pos (6 * i)
  have hin : ∀ v, ((graph w n s).E.filter (fun e => e.2 = v)).card =
      ((rel w n s ((v % 6 + 5) % 6)).filter (fun t => t.2 = v / 6)).card :=
    fun v => indeg_eq v
  have hdom5 : ∀ v ∈ B0, v % 6 = 5 := by
    intro v hv
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨heL, he2⟩ := Finset.mem_filter.mp he
    have := dom_step (R := rel w n s) (a := e.1) (b := e.2) (hL heL)
    rw [he2] at this
    omega
  have hdom4 : ∀ x ∈ X, x % 6 = 4 := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨heL, he2⟩ := Finset.mem_filter.mp he
    have h5 := hdom5 _ he2
    have := dom_step (R := rel w n s) (a := e.1) (b := e.2) (hL heL)
    omega
  have hcount : ∀ (A : Finset ℕ), (L.filter (fun e => e.2 ∈ A)).card ≤
      ∑ v ∈ A, ((graph w n s).E.filter (fun e => e.2 = v)).card := by
    intro A
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := A)
      (fun e he => Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2)]
    exact Finset.sum_le_sum (fun v _ => Finset.card_le_card (fun e he => by
      obtain ⟨he1, he2⟩ := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨hL (Finset.mem_filter.mp he1).1, he2⟩))
  have hB0 : B0.card ≤ w := by
    calc B0.card ≤ (L.filter (fun e => e.2 = 6 * i)).card := Finset.card_image_le
      _ ≤ ((graph w n s).E.filter (fun e => e.2 = 6 * i)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ hL)
      _ = ((rel w n s 5).filter (fun t => t.2 = i)).card := by
          rw [hin, show (6 * i % 6 + 5) % 6 = 5 by omega, show 6 * i / 6 = i by omega]
      _ ≤ w := in0_le i
  have hX : X.card ≤ w * (w * w) := by
    calc X.card ≤ (L.filter (fun e => e.2 ∈ B0)).card := Finset.card_image_le
      _ ≤ ∑ v ∈ B0, ((graph w n s).E.filter (fun e => e.2 = v)).card := hcount B0
      _ ≤ ∑ _v ∈ B0, w * w := Finset.sum_le_sum (fun v hv => by
          rw [hin, show (v % 6 + 5) % 6 = 4 by have := hdom5 v hv; omega]
          exact in5 (v / 6))
      _ = B0.card * (w * w) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ w * (w * w) := Nat.mul_le_mul_right _ hB0
  calc (L.filter _).card ≤ (L.filter (fun e => e.2 ∈ X)).card :=
        Finset.card_le_card (fun e he => by
          obtain ⟨he1, -, he2⟩ := Finset.mem_filter.mp he
          exact Finset.mem_filter.mpr ⟨he1, he2⟩)
    _ ≤ ∑ x ∈ X, ((graph w n s).E.filter (fun e => e.2 = x)).card := hcount X
    _ ≤ ∑ _x ∈ X, w * s := Finset.sum_le_sum (fun x hx => by
        rw [hin, show (x % 6 + 5) % 6 = 3 by have := hdom4 x hx; omega]
        exact in4 (x / 6))
    _ = X.card * (w * s) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ w * (w * w) * (w * s) := Nat.mul_le_mul_right _ hX

/-- Once holders are padded to degree `d ≥ w^3 / 2`, R16's mechanism pays at most `2 w s` per
unit of degree. -/
theorem holder_meet_le_deg {w s d E : ℕ} (hE : E ≤ w * (w * w) * (w * s)) (hd : w ^ 3 ≤ 2 * d) :
    E ≤ 2 * w * s * d := by
  calc E ≤ w * (w * w) * (w * s) := hE
    _ = w ^ 3 * (w * s) := by ring
    _ ≤ 2 * d * (w * s) := Nat.mul_le_mul_right _ hd
    _ = 2 * w * s * d := by ring

/-! ### Low wedges cap a hub's out-degree -/

section Wedges

variable {V : Type*} [LinearOrder V] {ι : Type*} [DecidableEq ι] {w : ℕ}
  (G : ChainGraph V ι w)

/-- A value with an in-tuple whose wedges all stay below `T` has every out-run below `T`, so
out-degree below `T` per chain. -/
theorem outdeg_lt_of_low {T : ℕ} (hT : 1 ≤ T) {u x : V} (hux : (u, x) ∈ G.E)
    (hlow : ∀ y, (x, y) ∈ G.E → G.localDeg x (G.chainOf (u, x)) (G.chainOf (x, y)) < T) :
    G.outdeg x < w * T := by
  have hin : 1 ≤ (G.inRun x (G.chainOf (u, x))).card :=
    Finset.card_pos.mpr ⟨u, G.mem_inRun.mpr ⟨hux, rfl⟩⟩
  have hb : ∀ b : Fin w, (G.outRun x b).card < T := by
    intro b
    rcases (G.outRun x b).eq_empty_or_nonempty with h | ⟨y, hy⟩
    · rw [h, Finset.card_empty]
      omega
    · obtain ⟨hxy, hc⟩ := G.mem_outRun.mp hy
      have h1 := hlow y hxy
      unfold ChainGraph.localDeg at h1
      rw [hc] at h1
      omega
  rw [← G.sum_card_outRun]
  calc ∑ b, (G.outRun x b).card < ∑ _b : Fin w, T :=
        Finset.sum_lt_sum_of_nonempty ⟨G.chainOf (u, x), Finset.mem_univ _⟩ (fun b _ => hb b)
    _ = w * T := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- A hub with an in-tuple and out-degree at least `T` per chain has a high wedge. -/
theorem high_wedge_of_outdeg {T : ℕ} (hT : 1 ≤ T) {u x : V} (hux : (u, x) ∈ G.E)
    (hdeg : w * T ≤ G.outdeg x) :
    ∃ y, (x, y) ∈ G.E ∧ (x, G.chainOf (u, x), G.chainOf (x, y)) ∈ G.highAt T := by
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  have h := outdeg_lt_of_low G hT hux (fun y hy => by
    by_contra hge
    exact hcon y hy (ChainGraph.mem_highAt hux hy (Nat.not_lt.mp hge)))
  omega

end Wedges

/-- From `w = 8` on, `w^3 / 2` reaches `4 w^2`, the out-degree `w` chains at `T = 4 w` allow a
hub whose wedges stay low. -/
theorem past_eight {w : ℕ} (hw : 8 ≤ w) : 2 * (w * (4 * w)) ≤ w ^ 3 := by
  have h := Nat.mul_le_mul_right (w * w) hw
  nlinarith [h]

/-- Below `8` it does not. -/
theorem below_eight {w : ℕ} (hw1 : 1 ≤ w) (hw : w ≤ 7) : w ^ 3 < 2 * (w * (4 * w)) := by
  interval_cases w <;> norm_num

/-- With `w` chains at the checker's `T = 4 w`, from `w = 8` on a hub with an in-tuple padded to
out-degree `w^3 / 2` has a high wedge. -/
theorem hub_high_past_eight {V : Type*} [LinearOrder V] {ι : Type*} [DecidableEq ι] {w : ℕ}
    (G : ChainGraph V ι w) (hw : 8 ≤ w) {u x : V} (hux : (u, x) ∈ G.E)
    (hdeg : w ^ 3 ≤ 2 * G.outdeg x) :
    ∃ y, (x, y) ∈ G.E ∧ (x, G.chainOf (u, x), G.chainOf (x, y)) ∈ G.highAt (4 * w) :=
  high_wedge_of_outdeg G (by omega) hux (by have := past_eight hw; omega)

end StackConstraints

end BaseMonoidLattice
