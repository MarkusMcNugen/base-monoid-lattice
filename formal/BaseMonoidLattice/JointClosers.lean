/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.SubsetClosers

/-!
# R17: the joint value is not `O(w^2 N)`

`docs/MULTI_BASE_LATTICE.md`, refutation R17, on R8's subset closers family. The joint value keeps
no rest start apart: at a value `v`, its node `U(z)` holds each `x4` after `z` that reaches one of
`v`'s starts, with the node `P(x4)` of the starts it reaches (`jointU`). On the family every value
of the fourth domain reaches every closer, and alpha `a`'s starts are its closers, one of each
pair, so at alpha `a` each of a meeting value's `2 k` values `x4` comes with `a`'s closer set
(`startsFrom_alpha`, `mem_jointU_alpha`, `jointU_snd`): a different content for every alpha and
meeting value, with `2 k` entries. So the joint value's distinct U contents hold at least
`2 k (2 k)^2 r M` entries (`joint_ge`), more than `C (2 k + 1)^2 N` once `k ≥ 12 C + 25`
(`joint_not_quadratic`), in any order non-increasing in degree.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

variable {V : Type*} [LinearOrder V]

/-- The starts of `v` that `x4` reaches over `A`: the joint value's `P(x4)` at `v`. -/
noncomputable def startsFrom (A : Finset (V × V)) (v x4 : V) : Finset V := by
  classical
  exact (A.filter (fun e => e.1 = x4 ∧ (e.2, v) ∈ A)).image Prod.snd

lemma mem_startsFrom {A : Finset (V × V)} {v x4 x5 : V} :
    x5 ∈ startsFrom A v x4 ↔ (x4, x5) ∈ A ∧ (x5, v) ∈ A := by
  classical
  unfold startsFrom
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨e, ⟨he, h1, h2⟩, rfl⟩
    have h : (x4, e.2) = e := Prod.ext h1.symm rfl
    rw [← h] at he
    exact ⟨he, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(x4, x5), ⟨h1, rfl, h2⟩, rfl⟩

/-- The joint value's `U(z)` at `v` over `A`: each `x4` after `z` that reaches a start of `v`,
with the starts it reaches. -/
noncomputable def jointU (A : Finset (V × V)) (v z : V) : Finset (V × Finset V) := by
  classical
  exact (((A.filter (fun e => e.1 = z)).image Prod.snd).filter
    (fun x4 => (startsFrom A v x4).Nonempty)).image (fun x4 => (x4, startsFrom A v x4))

variable {ι : Type*} [DecidableEq ι] {w : ℕ} (G : ChainGraph V ι w)

/-- The joint value's U contents over the turns: at each value, each meeting value of its walk
with its `U` content. -/
noncomputable def jointContents (pos : V → ℕ) : Finset (V × Finset (V × Finset V)) := by
  classical
  exact G.support.biUnion (fun v => (G.fwdMeet (G.liveAt pos (pos v)) v).image
    (fun z => (z, jointU (G.liveAt pos (pos v)) v z)))

/-- The joint value's entries in its distinct U contents. -/
noncomputable def jointDistinct (pos : V → ℕ) : ℕ := ∑ c ∈ G.jointContents pos, c.2.card

end ChainGraph

namespace SubsetClosers

open ChainGraph SixDomains

variable {k M r : ℕ}

/-- At alpha `a`'s turn every value reaches only starts of `a` among `a`'s closers. -/
lemma startsFrom_sub {pos : ℕ → ℕ} {a x4 : ℕ} (ha : a < M) :
    startsFrom ((graph k M r).liveAt pos (pos (6 * a))) (6 * a) x4 ⊆ S k a := by
  intro x5 hx5
  obtain ⟨-, h2⟩ := mem_startsFrom.mp hx5
  have hE : (x5, 6 * a) ∈ (graph k M r).E := ((graph k M r).mem_liveAt.mp h2).1
  have hd := decode (R := rel k M r) hE
  have h5 : x5 % 6 = 5 := by omega
  have h6 : 6 * a / 6 = a := by omega
  rw [h5, h6] at hd
  rcases mem_rel5.mp hd.1 with ⟨a', i, ⟨-, hi⟩, h⟩ | ⟨j, -, h⟩
  · have haa : a' = a := congrArg Prod.snd h
    have hx : closer a' i = x5 / 6 := congrArg Prod.fst h
    subst haa
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, by omega⟩
  · have : M + j = a := congrArg Prod.snd h
    omega

lemma q_lt {h c : ℕ} (hh : h < 2 * k * (2 * k)) (hc : c < 2 * k) :
    h * (2 * k) + c < 2 * k * (2 * k) * (2 * k) := by
  have := Nat.mul_le_mul_right (2 * k) (Nat.succ_le_of_lt hh)
  rw [Nat.succ_mul] at this
  omega

section Alpha

variable {pos : ℕ → ℕ}
  (hpos : ∀ u v, pos u < pos v → (graph k M r).deg v ≤ (graph k M r).deg u)

include hpos in
/-- At its turn a value of the fourth domain reaches exactly alpha `a`'s closers. -/
lemma startsFrom_alpha (hk : 0 < k) {a q : ℕ} (ha : a < M)
    (hq : q < 2 * k * (2 * k) * (2 * k)) :
    startsFrom ((graph k M r).liveAt pos (pos (6 * a))) (6 * a) (6 * q + 4) = S k a := by
  apply Finset.Subset.antisymm (startsFrom_sub ha)
  intro x5 hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
  have hi' := Finset.mem_range.mp hi
  have hc := closer_lt (a := a) hi'
  exact mem_startsFrom.mpr ⟨mem_live_alpha hpos hk ha (t4 hq hc) (Or.inr (by omega))
    (Or.inr (by omega)), mem_live_alpha hpos hk ha (t5 ha hi') (Or.inr (by omega)) (Or.inl rfl)⟩

include hpos in
/-- At its turn alpha `a`'s joint `U` at a meeting value holds each of its `2 k` values of the
fourth domain with `a`'s closers. -/
lemma mem_jointU_alpha (hk : 0 < k) {a h u c : ℕ} (ha : a < M) (hh : h < 2 * k * (2 * k))
    (hu : u < r) (hc : c < 2 * k) :
    (6 * (h * (2 * k) + c) + 4, S k a) ∈
      jointU ((graph k M r).liveAt pos (pos (6 * a))) (6 * a) (6 * (h * r + u) + 3) := by
  classical
  have hS := startsFrom_alpha hpos hk ha (q_lt hh hc)
  have hne : (startsFrom ((graph k M r).liveAt pos (pos (6 * a))) (6 * a)
      (6 * (h * (2 * k) + c) + 4)).Nonempty := by
    rw [hS]
    exact ⟨_, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hk, rfl⟩⟩
  rw [← hS]
  unfold jointU
  refine Finset.mem_image.mpr ⟨6 * (h * (2 * k) + c) + 4, Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨(6 * (h * r + u) + 3, 6 * (h * (2 * k) + c) + 4),
      Finset.mem_filter.mpr ⟨mem_live_alpha hpos hk ha (t3 hh hu hc) (Or.inr (by omega))
        (Or.inr (by omega)), rfl⟩, rfl⟩, hne⟩, rfl⟩

include hpos in
/-- Every entry of alpha `a`'s joint `U` at a meeting value comes with `a`'s closers. -/
lemma jointU_snd (hk : 0 < k) {a z : ℕ} (ha : a < M) (hz : z % 6 = 3) {p : ℕ × Finset ℕ}
    (hp : p ∈ jointU ((graph k M r).liveAt pos (pos (6 * a))) (6 * a) z) : p.2 = S k a := by
  classical
  unfold jointU at hp
  obtain ⟨x4, hx4, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨hx4z, -⟩ := Finset.mem_filter.mp hx4
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx4z
  obtain ⟨heA, he1⟩ := Finset.mem_filter.mp he
  have hE : (e.1, e.2) ∈ (graph k M r).E := ((graph k M r).mem_liveAt.mp heA).1
  have hd := decode (R := rel k M r) hE
  rw [he1, hz] at hd
  obtain ⟨h, u, c, ⟨⟨hh, hu⟩, hc⟩, hq⟩ := mem_rel3.mp hd.1
  have hq2 : h * (2 * k) + c = e.2 / 6 := congrArg Prod.snd hq
  have he2 : e.2 = 6 * (h * (2 * k) + c) + 4 := by omega
  change startsFrom _ _ e.2 = S k a
  rw [he2]
  exact startsFrom_alpha hpos hk ha (q_lt hh hc)

include hpos in
lemma card_jointU_alpha (hk : 0 < k) {a h u : ℕ} (ha : a < M) (hh : h < 2 * k * (2 * k))
    (hu : u < r) :
    2 * k ≤ (jointU ((graph k M r).liveAt pos (pos (6 * a))) (6 * a)
      (6 * (h * r + u) + 3)).card := by
  classical
  calc 2 * k = ((range (2 * k)).image (fun c => (6 * (h * (2 * k) + c) + 4, S k a))).card := by
        rw [Finset.card_image_of_injective _ (fun c c' hcc => by
          have := congrArg Prod.fst hcc
          dsimp only at this
          omega), Finset.card_range]
    _ ≤ _ := by
        apply Finset.card_le_card
        intro p hp
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hp
        exact mem_jointU_alpha hpos hk ha hh hu (Finset.mem_range.mp hc)

include hpos in
/-- R17: in any order non-increasing in degree, with `M ≤ 2^k` alphas, every meeting value carries
`M` distinct joint U contents of `2 k` entries each, so the joint value's distinct U contents hold
at least `2 k (2 k)^2 r M` entries. -/
theorem joint_ge (hk : 0 < k) (hM : M ≤ 2 ^ k) :
    2 * k * (2 * k * (2 * k) * r * M) ≤ (graph k M r).jointDistinct pos := by
  classical
  set f : (ℕ × ℕ) × ℕ → ℕ × Finset (ℕ × Finset ℕ) := fun x =>
    (6 * (x.1.1 * r + x.1.2) + 3, jointU ((graph k M r).liveAt pos (pos (6 * x.2))) (6 * x.2)
      (6 * (x.1.1 * r + x.1.2) + 3)) with hf
  set D := (range (2 * k * (2 * k)) ×ˢ range r) ×ˢ range M with hD
  have hK : D.image f ⊆ (graph k M r).jointContents pos := by
    intro p hp
    obtain ⟨⟨⟨h, u⟩, a⟩, hx, rfl⟩ := Finset.mem_image.mp hp
    simp only [hD, Finset.mem_product, Finset.mem_range] at hx
    obtain ⟨⟨hh, hu⟩, ha⟩ := hx
    unfold jointContents
    refine Finset.mem_biUnion.mpr ⟨6 * a, ?_, Finset.mem_image.mpr
      ⟨_, mem_fwdMeet_alpha hpos hk ha hh hu, rfl⟩⟩
    exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨_, t0 (r := r) (e := 0) ha (by omega : 0 < 2 * k) (by norm_num), rfl⟩)
  have hinj : Set.InjOn f ↑D := by
    intro x hx y hy hxy
    simp only [hD, Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    have h1 : 6 * (x.1.1 * r + x.1.2) + 3 = 6 * (y.1.1 * r + y.1.2) + 3 := congrArg Prod.fst hxy
    have h3 : x.1.1 * r + x.1.2 = y.1.1 * r + y.1.2 := by omega
    obtain ⟨h4, h5⟩ := radix_inj hx.1.2 hy.1.2 h3
    have h2 := congrArg Prod.snd hxy
    simp only [hf] at h2
    have hm := mem_jointU_alpha (c := 0) hpos hk hx.2 hx.1.1 hx.1.2 (by omega)
    rw [h2] at hm
    have hs := jointU_snd hpos hk hy.2 (by omega) hm
    have h6 := S_inj (k := k) (by omega) (by omega) hs.symm
    exact Prod.ext (Prod.ext h4 h5) h6.symm
  have hsum : ∑ c ∈ D.image f, c.2.card ≤ (graph k M r).jointDistinct pos :=
    Finset.sum_le_sum_of_subset hK
  rw [Finset.sum_image hinj] at hsum
  calc 2 * k * (2 * k * (2 * k) * r * M) = ∑ _x ∈ D, 2 * k := by
        rw [Finset.sum_const, hD, Finset.card_product, Finset.card_product, Finset.card_range,
          Finset.card_range, Finset.card_range, smul_eq_mul]
        ring
    _ ≤ ∑ x ∈ D, (f x).2.card := by
        apply Finset.sum_le_sum
        intro x hx
        simp only [hD, Finset.mem_product, Finset.mem_range] at hx
        exact card_jointU_alpha hpos hk hx.2 hx.1.1 hx.1.2
    _ ≤ _ := hsum

end Alpha

/-- R17 refuted: with `2^k` alphas and `2^k` meeting values per hub, the joint value's distinct U
contents hold more than `C (2 k + 1)^2 N` entries for the cover's `2 k + 1` chains once
`k ≥ 12 C + 25`, in any order non-increasing in degree. -/
theorem joint_not_quadratic (C : ℕ) (hk : 12 * C + 25 ≤ k) {pos : ℕ → ℕ}
    (hpos : ∀ u v, pos u < pos v →
      (graph k (2 ^ k) (2 ^ k)).deg v ≤ (graph k (2 ^ k) (2 ^ k)).deg u) :
    C * (2 * k + 1) ^ 2 * (graph k (2 ^ k) (2 ^ k)).E.card <
      (graph k (2 ^ k) (2 ^ k)).jointDistinct pos := by
  have h1 := joint_ge (r := 2 ^ k) hpos (by omega) (le_refl _)
  have hN := card_N_le (k := k) (M := 2 ^ k) (r := 2 ^ k)
  have hX := pow_ge (k := k) (by omega)
  generalize hXdef : 2 ^ k = X at h1 hN hX
  have hk1 : 1 ≤ k := by omega
  have hk3 : 37 * (k * k * k) ≤ X := by nlinarith [pow_pos (by omega : 0 < k) 4]
  have hk4 : 16 * (k * k * k * k) + 2 * k ≤ X := by nlinarith [pow_pos (by omega : 0 < k) 4]
  have hX1 : 1 ≤ X := by nlinarith
  have hN5 : (graph k X X).E.card ≤ 5 * (X * X) := by
    have e1 : X * (2 * k) * 2 + X * pad k X X + 2 * k * X * 2 * (2 * k) + 2 * k * (2 * k) * X +
        2 * k * (2 * k) * X * (2 * k) + 2 * k * (2 * k) * (2 * k) * (2 * k) + (X * k + 2 * k) =
        3 * (X * X) + X * (16 * (k * k * k) + 12 * (k * k) + 7 * k + 2) +
          (16 * (k * k * k * k) + 2 * k) := by
      unfold pad top
      ring
    have e2 : X * (16 * (k * k * k) + 12 * (k * k) + 7 * k + 2) ≤ X * X := by
      apply Nat.mul_le_mul_left
      nlinarith
    have e3 : 16 * (k * k * k * k) + 2 * k ≤ X * X := le_trans hk4 (Nat.le_mul_self X)
    omega
  have hsq : (2 * k + 1) ^ 2 ≤ 9 * (k * k) := by nlinarith
  have hpos' : 0 < k * k * (X * X) := by positivity
  have hC : 45 * C < 8 * k := by omega
  calc C * (2 * k + 1) ^ 2 * (graph k X X).E.card ≤ C * (9 * (k * k)) * (5 * (X * X)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left C hsq) hN5
    _ = 45 * C * (k * k * (X * X)) := by ring
    _ < 8 * k * (k * k * (X * X)) := (Nat.mul_lt_mul_right hpos').mpr hC
    _ = 2 * k * (2 * k * (2 * k) * X * X) := by ring
    _ ≤ _ := h1

end SubsetClosers

end BaseMonoidLattice
