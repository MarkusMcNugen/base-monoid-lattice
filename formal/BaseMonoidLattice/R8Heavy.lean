/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.CaseCPairs
public import BaseMonoidLattice.SubsetClosers

/-!
# R8's heavy pairs are not `O(w N)`

`docs/MULTI_BASE_LATTICE.md`, O4: R8's subset closers family (`SubsetClosers.lean`) read by the
checker's classification (`CaseCPairs.lean`) under its stated cover (`chS`, `2 k + 1` chains), so
its largest width is at most `2 k + 1` (`maxWidth_le`). Alpha `a` is held by its closer of each
pair (`mem_holders_closer`), every alpha reaches every meeting value through its hub
(`witness_ne`), and every meeting value reaches every closer thin through the complete `R4`
(`reach_closer`). With `M = 2^k` alphas the `2^(k-1)` sharing a bit use each pair
(`users_ge`), more than `2 (2 k + 1)` from `k = 20` (`pow_ge`), so every pair of an alpha and a
meeting value is heavy (`heavy_ge`), and at `k = 3 C + 20`, `r = 2^k` they exceed `C (2 k + 1) N`
(`heavy_not_linear`): not `O(w N)`.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace R8Heavy

open CaseCPairs SubsetClosers SixDomains

/-- R8's stated cover, chain numbers as naturals. -/
def chS (k M r j : ℕ) (t : ℕ × ℕ) : ℕ := (SubsetClosers.ch k M r j t).val

variable {k M r : ℕ}

/-- R8's largest width is at most `2 k + 1`. -/
theorem maxWidth_le : maxWidth (rel k M r) ≤ 2 * k + 1 :=
  Finset.sup_le (fun j hj => FlatCycles.width_le
    ⟨fun c => (rel k M r j).filter (fun t => SubsetClosers.ch k M r j t = c),
      fun t ht => Finset.mem_biUnion.mpr ⟨SubsetClosers.ch k M r j t, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨ht, rfl⟩⟩,
      fun _ t ht t' ht' => ch_chain k M r j (Finset.mem_range.mp hj) t
        (Finset.mem_filter.mp ht).1 t' (Finset.mem_filter.mp ht').1
        ((Finset.mem_filter.mp ht).2.trans (Finset.mem_filter.mp ht').2.symm)⟩)

lemma chS5 {j x : ℕ} (hj : j < 2 * k + 1) : chS k M r 5 (j, x) = j := by
  simp only [chS, SubsetClosers.ch, ClosedWalker.fin]
  exact Nat.mod_eq_of_lt hj

lemma chS4 {q j : ℕ} (hj : j < 2 * k + 1) : chS k M r 4 (q, j) = j := by
  simp only [chS, SubsetClosers.ch, ClosedWalker.fin]
  exact Nat.mod_eq_of_lt hj

lemma chS0 {a c e : ℕ} (ha : a < M) (hc : c < 2 * k) (he : e < 2) :
    chS k M r 0 (a, 2 * (c * M + a) + e) = c := by
  unfold chS
  rw [ch0 ha hc he]
  simp only [ClosedWalker.fin]
  exact Nat.mod_eq_of_lt (by omega)

/-- Alpha `a` is held by its closer of pair `i`. -/
lemma mem_holders_closer {a i : ℕ} (ha : a < M) (hi : i < k) :
    a ∈ holders (rel k M r) (chS k M r) (closer a i) := by
  have hc := closer_lt (a := a) hi
  rw [mem_holders]
  refine ⟨mem_rel5.mpr (Or.inl ⟨a, i, ⟨ha, hi⟩, rfl⟩), ?_, ?_⟩
  · unfold inRun
    rw [Finset.card_eq_one]
    refine ⟨(closer a i, a), Finset.ext (fun t => ?_)⟩
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨ht, h2, h3⟩
      rcases mem_rel5.mp ht with ⟨a', i', ⟨ha', hi'⟩, rfl⟩ | ⟨j, hj, rfl⟩
      · dsimp only at h2
        subst h2
        rw [chS5 (by have := closer_lt (a := a') hi'; omega), chS5 (by omega)] at h3
        rw [closer_inj h3]
      · exfalso
        dsimp only at h2
        omega
    · rintro rfl
      exact ⟨mem_rel5.mpr (Or.inl ⟨a, i, ⟨ha, hi⟩, rfl⟩), rfl, rfl⟩
  · unfold outRun
    have hsub : ({(closer a i, a), (closer a i, M + closer a i)} : Finset (ℕ × ℕ)) ⊆
        (rel k M r 5).filter (fun t => t.1 = (closer a i, a).1 ∧
          chS k M r 5 t = chS k M r 5 (closer a i, a)) := by
      intro t ht
      rw [Finset.mem_insert, Finset.mem_singleton] at ht
      rw [Finset.mem_filter]
      rcases ht with rfl | rfl
      · exact ⟨mem_rel5.mpr (Or.inl ⟨a, i, ⟨ha, hi⟩, rfl⟩), rfl, rfl⟩
      · exact ⟨mem_rel5.mpr (Or.inr ⟨closer a i, hc, rfl⟩), rfl,
          by rw [chS5 (by omega), chS5 (by omega)]⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair (fun h => by simp only [Prod.mk.injEq] at h; omega)] at hcard
    exact hcard

/-- Every alpha reaches every meeting value `h r + u` through hub `h`. -/
lemma witness_ne (hk : 0 < k) {a h u : ℕ} (ha : a < M) (hh : h < 2 * k * (2 * k)) (hu : u < r) :
    (witness (rel k M r) (chS k M r) a (h * r + u)).Nonempty := by
  have hc : h / (2 * k) < 2 * k := Nat.div_lt_of_lt_mul hh
  have hc2 : h % (2 * k) < 2 * k := Nat.mod_lt _ (by omega)
  have hhub : h / (2 * k) * (2 * k) + h % (2 * k) = h := Nat.div_add_mod' h (2 * k)
  refine ⟨h, mem_witness.mpr ⟨2 * (h / (2 * k) * M + a) + 0, ?_, ?_, ?_, ?_⟩⟩
  · exact mem_rel0.mpr (Or.inl ⟨a, h / (2 * k), 0, ⟨⟨ha, hc⟩, by norm_num⟩, rfl⟩)
  · unfold outRun
    have hsub : ({(a, 2 * (h / (2 * k) * M + a) + 0), (a, 2 * (h / (2 * k) * M + a) + 1)} :
        Finset (ℕ × ℕ)) ⊆ (rel k M r 0).filter
          (fun t => t.1 = (a, 2 * (h / (2 * k) * M + a) + 0).1 ∧
            chS k M r 0 t = chS k M r 0 (a, 2 * (h / (2 * k) * M + a) + 0)) := by
      intro t ht
      rw [Finset.mem_insert, Finset.mem_singleton] at ht
      rw [Finset.mem_filter]
      rcases ht with rfl | rfl
      · exact ⟨mem_rel0.mpr (Or.inl ⟨a, h / (2 * k), 0, ⟨⟨ha, hc⟩, by norm_num⟩, rfl⟩), rfl, rfl⟩
      · refine ⟨mem_rel0.mpr (Or.inl ⟨a, h / (2 * k), 1, ⟨⟨ha, hc⟩, by norm_num⟩, rfl⟩), rfl, ?_⟩
        rw [chS0 ha hc (by norm_num), chS0 ha hc (by norm_num)]
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair (fun e => by simp only [Prod.mk.injEq] at e; omega)] at hcard
    exact hcard
  · refine mem_rel1.mpr ⟨h / (2 * k), a, 0, h % (2 * k), ⟨⟨⟨hc, ha⟩, by norm_num⟩, hc2⟩, ?_⟩
    rw [hhub]
  · exact mem_rel2.mpr ⟨h, u, ⟨hh, hu⟩, rfl⟩

/-- Every meeting value `h r + u` reaches every closer `j` through `x4 = h (2 k)`, whose tuple to
`j` is alone in its chain. -/
lemma reach_closer (hk : 0 < k) {h u j : ℕ} (hh : h < 2 * k * (2 * k)) (hu : u < r)
    (hj : j < 2 * k) (hne : (holders (rel k M r) (chS k M r) j).Nonempty) :
    Reach (rel k M r) (chS k M r) (h * r + u) j := by
  have hx4 : h * (2 * k) + 0 < 2 * k * (2 * k) * (2 * k) := by
    have := Nat.mul_lt_mul_of_pos_right hh (show 0 < 2 * k by omega)
    omega
  refine ⟨⟨(h * (2 * k) + 0, j), mem_rel4.mpr ⟨hx4, hj⟩, rfl, ?_,
    mem_rel3.mpr ⟨h, u, 0, ⟨⟨hh, hu⟩, by omega⟩, rfl⟩⟩, hne⟩
  unfold outRun
  rw [Finset.card_eq_one]
  refine ⟨(h * (2 * k) + 0, j), Finset.ext (fun t => ?_)⟩
  rw [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨ht, h1, h2⟩
    obtain ⟨t1, t2⟩ := t
    have ht' := mem_rel4.mp ht
    dsimp only at h1 ht'
    rw [chS4 (by omega), chS4 (by omega)] at h2
    rw [h1, h2]
  · rintro rfl
    exact ⟨mem_rel4.mpr ⟨hx4, hj⟩, rfl, rfl⟩

/-- `2^k` outgrows `16 k^3 + 12 k^2 + 7 k + 2` from `k = 20`. -/
lemma pow_ge (n : ℕ) :
    16 * (n + 20) ^ 3 + 12 * (n + 20) ^ 2 + 7 * (n + 20) + 2 ≤ 2 ^ (n + 20) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show n + 1 + 20 = (n + 20) + 1 by ring, pow_succ 2 (n + 20)]
    have hm : 20 ≤ n + 20 := by omega
    nlinarith [ih, hm, Nat.mul_le_mul_right ((n + 20) ^ 2) hm, Nat.mul_le_mul_right (n + 20) hm]

/-- With `M = 2^k`, the alphas sharing bit `0` with `a` use `(z, closer a 0)`: `2^(k-1)` of
them. -/
lemma users_ge (hk : 1 ≤ k) {a h u : ℕ} (hh : h < 2 * k * (2 * k)) (hu : u < r) :
    2 ^ (k - 1) ≤ (users (rel k (2 ^ k) r) (chS k (2 ^ k) r) (h * r + u) (closer a 0)).card := by
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  calc 2 ^ (k - 1) = (range (2 ^ (k - 1))).card := (Finset.card_range _).symm
    _ ≤ _ := Finset.card_le_card_of_injOn (fun b => 2 * b + a % 2) (fun b hb => ?_)
        (fun b _ b' _ e => by simp only at e; omega)
  have hb' := Finset.mem_range.mp (Finset.mem_coe.mp hb)
  have hlt : 2 * b + a % 2 < 2 ^ k := by
    have := Nat.mod_lt a (show 0 < 2 by norm_num)
    omega
  have hcl : closer (2 * b + a % 2) 0 = closer a 0 := by
    unfold closer
    rw [Nat.testBit_zero, Nat.testBit_zero, show (2 * b + a % 2) % 2 = a % 2 by omega]
  rw [Finset.mem_coe, ← hcl]
  exact mem_users.mpr ⟨mem_holders_closer hlt hk, witness_ne (by omega) hlt hh hu⟩

/-- With `M = 2^k` alphas, `k ≥ 20`, every pair of an alpha and a meeting value is heavy:
`2^k (2 k)^2 r` heavy pairs. -/
theorem heavy_ge (hk : 20 ≤ k) :
    2 ^ k * (2 * k * (2 * k) * r) ≤ (heavyPairs (rel k (2 ^ k) r) (chS k (2 ^ k) r)).card := by
  have hP := pow_ge (k - 20)
  rw [show k - 20 + 20 = k by omega] at hP
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hbig : 2 * (2 * k + 1) < 2 ^ (k - 1) := by nlinarith
  calc 2 ^ k * (2 * k * (2 * k) * r) =
        (range (2 ^ k) ×ˢ (range (2 * k * (2 * k)) ×ˢ range r)).card := by
        rw [Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range,
          Finset.card_range]
    _ ≤ _ := Finset.card_le_card_of_injOn (fun x => (x.1, x.2.1 * r + x.2.2))
        (fun x hx => ?_) (fun x hx y hy e => ?_)
  · obtain ⟨ha, hh, hu⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hx) |>.imp_right
      Finset.mem_product.mp
    rw [Finset.mem_range] at ha hh hu
    have hU := users_ge (a := x.1) (by omega) hh hu
    have hW := maxWidth_le (k := k) (M := 2 ^ k) (r := r)
    have hmem : x.1 ∈ users (rel k (2 ^ k) r) (chS k (2 ^ k) r) (x.2.1 * r + x.2.2)
        (closer x.1 0) := mem_users.mpr ⟨mem_holders_closer ha (by omega),
          witness_ne (by omega) ha hh hu⟩
    exact Finset.mem_coe.mpr (mem_heavyPairs.mpr ⟨closer x.1 0, reach_closer (by omega) hh hu
      (closer_lt (by omega)) ⟨_, (mem_users.mp hmem).1⟩, by omega, hmem⟩)
  · obtain ⟨-, -, hu⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hx) |>.imp_right
      Finset.mem_product.mp
    obtain ⟨-, -, hu'⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hy) |>.imp_right
      Finset.mem_product.mp
    rw [Finset.mem_range] at hu hu'
    simp only [Prod.mk.injEq] at e
    obtain ⟨h1, h2⟩ := radix_inj hu hu' e.2
    exact Prod.ext e.1 (Prod.ext h1 h2)

/-- R8's heavy pairs are not `O(w N)`: for every `C`, at `k = 3 C + 20` with `M = r = 2^k` they
exceed `C (2 k + 1) N`, `2 k + 1` bounding its largest width. -/
theorem heavy_not_linear (C : ℕ) : ∃ k M r, maxWidth (rel k M r) ≤ 2 * k + 1 ∧
    C * (2 * k + 1) * (graph k M r).E.card < (heavyPairs (rel k M r) (chS k M r)).card := by
  set k := 3 * C + 20 with hkd
  refine ⟨k, 2 ^ k, 2 ^ k, maxWidth_le, ?_⟩
  have hge := heavy_ge (k := k) (r := 2 ^ k) (by omega)
  have hN := card_N_le (k := k) (M := 2 ^ k) (r := 2 ^ k)
  have hP := pow_ge (3 * C)
  set M := 2 ^ k with hMd
  have e1 : M * (2 * k) * 2 + M * pad k M M + 2 * k * M * 2 * (2 * k) + 2 * k * (2 * k) * M +
      2 * k * (2 * k) * M * (2 * k) + 2 * k * (2 * k) * (2 * k) * (2 * k) + (M * k + 2 * k) =
      3 * (M * M) + M * (16 * k ^ 3 + 12 * k ^ 2 + 7 * k + 2) + (16 * k ^ 4 + 2 * k) := by
    unfold pad top
    ring
  have hQ : 16 * k ^ 3 + 12 * k ^ 2 + 7 * k + 2 ≤ M := hP
  have hkM : k ≤ M := by nlinarith
  have hMQ : M * (16 * k ^ 3 + 12 * k ^ 2 + 7 * k + 2) ≤ M * M := Nat.mul_le_mul_left _ hQ
  have hk4 : 16 * k ^ 4 + 2 * k ≤ M * M := by
    have : k * (16 * k ^ 3 + 12 * k ^ 2 + 7 * k + 2) ≤ M * M := Nat.mul_le_mul hkM hQ
    nlinarith
  have hN5 : (graph k M M).E.card ≤ 5 * (M * M) := by omega
  have hR : M * (2 * k * (2 * k) * M) = 4 * (k * k) * (M * M) := by ring
  rw [hR] at hge
  have hc : 5 * C * (2 * k + 1) < 4 * (k * k) := by rw [hkd]; nlinarith
  have hpos : 0 < M * M := by positivity
  calc C * (2 * k + 1) * (graph k M M).E.card ≤ C * (2 * k + 1) * (5 * (M * M)) :=
        Nat.mul_le_mul_left _ hN5
    _ = 5 * C * (2 * k + 1) * (M * M) := by ring
    _ < 4 * (k * k) * (M * M) := (Nat.mul_lt_mul_right hpos).mpr hc
    _ ≤ _ := hge

end R8Heavy

end BaseMonoidLattice
