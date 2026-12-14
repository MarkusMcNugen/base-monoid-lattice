/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.CaseCPairs
public import BaseMonoidLattice.SixDomains
public import BaseMonoidLattice.GreedyCover

/-!
# The band family's case (c) pairs are not `O(w N)`

`docs/MULTI_BASE_LATTICE.md`, O4, case (c): the band family of
`tools/multi_base/multi_base_hexagon_probe.py` (`band_casec_instance`) read by the checker's
classification (`CaseCPairs.lean`). A `Shape` names its parameters. Meeting value `j < n` joins
the `K` consecutive two-step values from `st j = floor (j (K - W) / (W - 1))` (`r2`). A class
(`cls`) is a window of `P K` two-step values and a color, the position mod `K`. Each of the
`m = B b` rest starts owns every two-step value through one holder per class (`hold`, `r5`); the
holders of a class from the `σ` rest starts of one group share its first step (`step`, slot `1`),
which joins every two-step value of the class (`r1`), and each holder also steps to a dead end
before it (even place in its group) or after it (odd; `r0`). Every meeting value joins the `B`
values `x4` (`r3`), `x4 = β` thin to the `b` rest starts of block `β` (`r4`).

The design's cover (`ch`) takes `R0` by block and pair of places in the group (`B σ / 2`
chains), and `R4` and `R5` by place in the block (`b` chains). Within the design's constraints
(`Valid`) every relation is covered by at most `W` chains (`maxWidth_le`): `R1` by place in its
period (`P` chains), `R2` by the length of the antichain ending at each tuple (`W` chains,
`coveredBy_r2`), `R3` by `x4`, and `R4` is one chain.

Every holder of a rest start holds it (`mem_holders_hold`) and reaches a meeting value exactly
through the two-step value of its class in the meeting value's window (`mem_witness_hold`), and
every meeting value reaches every rest start through its block's `x4` (`reach`). So every pair
of a meeting value and a rest start is in case (c), reached by `K > 2 W` users through distinct
two-step values (`card_users`, `witness_disjoint`, `caseC`), and the case (c) pairs are exactly
`m n K` (`card_sepPairs`) against `N = 3 m C + G L + n K + n B + m` (`card_N`). For every shape
within the constraints they are at most `W sqrt (K / 2) N` (`sqrt_upper`); at the doc's scaling
(`doc`: `W = 4 t^2`, `σ = 2 t`, `B = 4 t`, `b = P = W`) they are at least `sqrt(W) W N / 4`
(`sqrt_lower`), so they exceed `C W N` for every `C` (`casec_not_linear`). The checker's greedy
cover makes `R4` one chain, so no `x4` is thin and it sees no case (c) pair and no heavy pair
(`greedy_none`, `greedy_heavy_none`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace BandCaseC

open CaseCPairs FlatCycles Greedy

/-- A band family's shape. -/
structure Shape where
  /-- The width the design's cover keeps. -/
  W : ℕ
  /-- The two-step values joined to each meeting value. -/
  K : ℕ
  /-- The periods in a class's window. -/
  P : ℕ
  /-- The blocks, one `x4` value each. -/
  B : ℕ
  /-- The rest starts of a group. -/
  σ : ℕ
  /-- The rest starts of a block. -/
  b : ℕ
  /-- The meeting values. -/
  n : ℕ

namespace Shape

variable (S : Shape)

/-- Meeting value `j`'s first two-step value, `floor (j (K - W) / (W - 1))`. -/
def st (j : ℕ) : ℕ := j * (S.K - S.W) / (S.W - 1)

/-- The two-step values, through the last meeting value's window. -/
def L : ℕ := S.st (S.n - 1) + S.K

/-- The class of two-step value `y`: its window of `P K` positions and its color, the position
mod `K`. -/
def cls (y : ℕ) : ℕ := y / (S.P * S.K) * S.K + y % S.K

/-- The classes: `K` for each full window and the colors of the last. -/
def C : ℕ := S.L / (S.P * S.K) * S.K + min (S.L % (S.P * S.K)) S.K

/-- The rest starts. -/
def m : ℕ := S.B * S.b

/-- The groups of `σ` rest starts. -/
def G : ℕ := S.m / S.σ

/-- The holder of rest start `k` for class `c`, the holders in the order of block, class and
rest start. -/
def hold (k c : ℕ) : ℕ := k / S.b * (S.b * S.C) + (c * S.b + k % S.b)

/-- Slot `e` of class `c` and group `g`: the first step at `1`, the dead ends at `0` and `2`. -/
def step (c g e : ℕ) : ℕ := (c * S.G + g) * 3 + e

/-- Rest start `k`'s dead end: before its first step at an even place in its group, after it at
an odd one. -/
def dead (k : ℕ) : ℕ := if k % S.σ % 2 = 0 then 0 else 2

/-- The slot of a holder's tuple `e`: the first step for `e = 0`, the dead end for `e = 1`. -/
def slot (k e : ℕ) : ℕ := if e = 0 then 1 else S.dead k

/-- `R0`: each holder to its class's first step for its group and to its dead end. -/
def r0 : Finset (ℕ × ℕ) := ((range S.m ×ˢ range S.C) ×ˢ range 2).image
  (fun x => (S.hold x.1.1 x.1.2, S.step x.1.2 (x.1.1 / S.σ) (S.slot x.1.1 x.2)))

/-- `R1`: each first step to the two-step values of its class. -/
def r1 : Finset (ℕ × ℕ) :=
  (range S.G ×ˢ range S.L).image (fun x => (S.step (S.cls x.2) x.1 1, x.2))

/-- `R2`: the band, meeting value `j` joined from the `K` two-step values from `st j`. -/
def r2 : Finset (ℕ × ℕ) := (range S.n ×ˢ range S.K).image (fun x => (S.st x.1 + x.2, x.1))

/-- `R3`: every meeting value to every `x4`. -/
def r3 : Finset (ℕ × ℕ) := range S.n ×ˢ range S.B

/-- `R4`: `x4 = β` to the `b` rest starts of block `β`. -/
def r4 : Finset (ℕ × ℕ) := (range S.B ×ˢ range S.b).image (fun x => (x.1, x.1 * S.b + x.2))

/-- `R5`: each rest start to its holders. -/
def r5 : Finset (ℕ × ℕ) := (range S.m ×ˢ range S.C).image (fun x => (x.1, S.hold x.1 x.2))

/-- The six relations. -/
def rel : ℕ → Finset (ℕ × ℕ)
  | 0 => S.r0
  | 1 => S.r1
  | 2 => S.r2
  | 3 => S.r3
  | 4 => S.r4
  | 5 => S.r5
  | _ => ∅

/-- The design's cover: `R0` by block and pair of places in the group, `R4` and `R5` by place in
the block. -/
def ch : ℕ → ℕ × ℕ → ℕ
  | 0, t => t.1 / (S.b * S.C) * (S.σ / 2) + t.1 % S.b % S.σ / 2
  | 4, t => t.2 % S.b
  | 5, t => t.1 % S.b
  | _, _ => 0

/-- The checker's greedy cover. -/
def greedyCh (j : ℕ) (t : ℕ × ℕ) : ℕ := chainIn (sortedList (S.rel j)) t

/-- The family's size. -/
def N : ℕ := ∑ j ∈ range 6, (S.rel j).card

/-- The design's constraints: the band more than `2 W` wide, at most `W` periods, `σ` even and
dividing `b`, and `R0`'s and `R5`'s covers within `W` chains. -/
structure Valid (S : Shape) : Prop where
  two_le_W : 2 ≤ S.W
  W_lt_K : 2 * S.W < S.K
  P_pos : 0 < S.P
  P_le : S.P ≤ S.W
  two_le_σ : 2 ≤ S.σ
  σ_even : S.σ % 2 = 0
  σ_dvd : S.σ ∣ S.b
  B_le : S.B * (S.σ / 2) ≤ S.W
  b_pos : 0 < S.b
  b_le : S.b ≤ S.W
  n_pos : 0 < S.n

variable {S}

lemma Valid.K_pos (hS : S.Valid) : 0 < S.K := by
  have := hS.W_lt_K
  omega

lemma Valid.B_le_W (hS : S.Valid) : S.B ≤ S.W :=
  (Nat.le_mul_of_pos_right _ (by have := hS.two_le_σ; omega)).trans hS.B_le

/-! ### Names -/

lemma st_mono {j j' : ℕ} (h : j ≤ j') : S.st j ≤ S.st j' :=
  Nat.div_le_div_right (Nat.mul_le_mul_right _ h)

/-- Over `W` meeting values the band's start rises by at least `K - W`. -/
lemma st_add (hW : 2 ≤ S.W) (j : ℕ) : S.st j + (S.K - S.W) ≤ S.st (j + S.W) := by
  unfold Shape.st
  have h1 : S.K - S.W ≤ S.W * (S.K - S.W) / (S.W - 1) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    calc (S.K - S.W) * (S.W - 1) ≤ (S.K - S.W) * S.W := Nat.mul_le_mul_left _ (by omega)
      _ = S.W * (S.K - S.W) := mul_comm _ _
  calc j * (S.K - S.W) / (S.W - 1) + (S.K - S.W)
      ≤ j * (S.K - S.W) / (S.W - 1) + S.W * (S.K - S.W) / (S.W - 1) := by omega
    _ ≤ (j * (S.K - S.W) + S.W * (S.K - S.W)) / (S.W - 1) := Nat.div_add_div_le_add_div
    _ = (j + S.W) * (S.K - S.W) / (S.W - 1) := by rw [Nat.add_mul]

lemma st_add_le (hW : 2 ≤ S.W) {j i : ℕ} (hi : S.W ≤ i) :
    S.st j + (S.K - S.W) ≤ S.st (j + i) :=
  (st_add hW j).trans (st_mono (by omega))

/-- A band at least `2 W - 1` wide starts each meeting value's window at or after it. -/
lemma le_st (hW : 2 ≤ S.W) (hK : 2 * S.W ≤ S.K + 1) (j : ℕ) : j ≤ S.st j := by
  unfold Shape.st
  rw [Nat.le_div_iff_mul_le (by omega)]
  exact Nat.mul_le_mul_left _ (by omega)

lemma lt_L {j y : ℕ} (hj : j < S.n) (hy : y < S.st j + S.K) : y < S.L := by
  have := st_mono (S := S) (show j ≤ S.n - 1 by omega)
  unfold Shape.L
  omega

lemma mod_K (y : ℕ) : y % (S.P * S.K) % S.K = y % S.K :=
  Nat.mod_mod_of_dvd y (dvd_mul_left S.K S.P)

/-- A two-step value by window, place in its period and color. -/
lemma decomp (y : ℕ) :
    y = (y / (S.P * S.K) * S.P + y % (S.P * S.K) / S.K) * S.K + y % S.K := by
  have h1 := Nat.div_add_mod' y (S.P * S.K)
  have h2 := Nat.div_add_mod' (y % (S.P * S.K)) S.K
  rw [mod_K] at h2
  have e : (y / (S.P * S.K) * S.P + y % (S.P * S.K) / S.K) * S.K =
      y / (S.P * S.K) * (S.P * S.K) + y % (S.P * S.K) / S.K * S.K := by ring
  omega

lemma cls_lt (hK : 0 < S.K) {y : ℕ} (hy : y < S.L) : S.cls y < S.C := by
  unfold Shape.cls Shape.C
  have h1 := Nat.div_add_mod' y (S.P * S.K)
  have h2 := Nat.div_add_mod' S.L (S.P * S.K)
  have hyK : y % S.K < S.K := Nat.mod_lt _ hK
  have hle : y % S.K ≤ y % (S.P * S.K) := by
    rw [← mod_K]
    exact Nat.mod_le _ _
  have hq : y / (S.P * S.K) ≤ S.L / (S.P * S.K) := Nat.div_le_div_right hy.le
  rcases Nat.lt_or_eq_of_le hq with hq | hq
  · have h3 : (y / (S.P * S.K) + 1) * S.K ≤ S.L / (S.P * S.K) * S.K :=
      Nat.mul_le_mul_right _ hq
    rw [Nat.add_one_mul] at h3
    omega
  · rw [hq] at h1 ⊢
    have h4 : y % (S.P * S.K) < S.L % (S.P * S.K) := by omega
    omega

/-- Two two-step values of one window of `K` with one class are one. -/
lemma cls_inj (hK : 0 < S.K) {a y y' : ℕ} (hy : a ≤ y ∧ y < a + S.K)
    (hy' : a ≤ y' ∧ y' < a + S.K) (h : S.cls y = S.cls y') : y = y' := by
  unfold Shape.cls at h
  obtain ⟨-, hm⟩ := radix_inj (Nat.mod_lt y hK) (Nat.mod_lt y' hK) h
  have h1 := Nat.div_add_mod' y S.K
  have h2 := Nat.div_add_mod' y' S.K
  rcases lt_trichotomy (y / S.K) (y' / S.K) with hl | hl | hl
  · have h3 : (y / S.K + 1) * S.K ≤ y' / S.K * S.K := Nat.mul_le_mul_right _ hl
    rw [Nat.add_one_mul] at h3
    omega
  · rw [hl] at h1
    omega
  · have h3 : (y' / S.K + 1) * S.K ≤ y / S.K * S.K := Nat.mul_le_mul_right _ hl
    rw [Nat.add_one_mul] at h3
    omega

/-- At one place in the period, the order of the classes is the order of the two-step
values. -/
lemma le_of_cls_le (hP : 0 < S.P) (hK : 0 < S.K) {y y' : ℕ}
    (hp : y % (S.P * S.K) / S.K = y' % (S.P * S.K) / S.K) (h : S.cls y ≤ S.cls y') :
    y ≤ y' := by
  have d := S.decomp y
  have d' := S.decomp y'
  rw [hp] at d
  unfold Shape.cls at h
  have hr := Nat.mod_lt y hK
  have hr' := Nat.mod_lt y' hK
  rcases lt_trichotomy (y / (S.P * S.K)) (y' / (S.P * S.K)) with hq | hq | hq
  · have h1 : (y / (S.P * S.K) + 1) * S.P ≤ y' / (S.P * S.K) * S.P :=
      Nat.mul_le_mul_right _ hq
    rw [Nat.add_one_mul] at h1
    have h2 : (y / (S.P * S.K) * S.P + y' % (S.P * S.K) / S.K + 1) * S.K ≤
        (y' / (S.P * S.K) * S.P + y' % (S.P * S.K) / S.K) * S.K :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_one_mul] at h2
    omega
  · rw [hq] at d h
    omega
  · have h1 : (y' / (S.P * S.K) + 1) * S.K ≤ y / (S.P * S.K) * S.K :=
      Nat.mul_le_mul_right _ hq
    rw [Nat.add_one_mul] at h1
    omega

lemma inner_lt (hb : 0 < S.b) {k c : ℕ} (hc : c < S.C) : c * S.b + k % S.b < S.b * S.C := by
  have h1 := Nat.mod_lt k hb
  have h2 : (c + 1) * S.b ≤ S.C * S.b := Nat.mul_le_mul_right _ hc
  rw [Nat.add_one_mul] at h2
  rw [mul_comm S.b S.C]
  omega

lemma hold_inj (hb : 0 < S.b) {k k' c c' : ℕ} (hc : c < S.C) (hc' : c' < S.C)
    (h : S.hold k c = S.hold k' c') : k = k' ∧ c = c' := by
  unfold Shape.hold at h
  obtain ⟨h1, h2⟩ := radix_inj (inner_lt (k := k) hb hc) (inner_lt (k := k') hb hc') h
  obtain ⟨h3, h4⟩ := radix_inj (Nat.mod_lt k hb) (Nat.mod_lt k' hb) h2
  refine ⟨?_, h3⟩
  calc k = k / S.b * S.b + k % S.b := (Nat.div_add_mod' k S.b).symm
    _ = k' / S.b * S.b + k' % S.b := by rw [h1, h4]
    _ = k' := Nat.div_add_mod' k' S.b

lemma hold_div (hb : 0 < S.b) {k c : ℕ} (hc : c < S.C) : S.hold k c / (S.b * S.C) = k / S.b :=
  radix_div (inner_lt hb hc)

lemma hold_mod (hb : 0 < S.b) {k c : ℕ} : S.hold k c % S.b = k % S.b := by
  unfold Shape.hold
  have e : k / S.b * (S.b * S.C) + (c * S.b + k % S.b) = (k / S.b * S.C + c) * S.b + k % S.b := by
    ring
  rw [e, radix_mod (Nat.mod_lt k hb)]

lemma hold_lt (hb : 0 < S.b) {k k' c c' : ℕ} (hc : c < S.C) (h : k / S.b < k' / S.b) :
    S.hold k c < S.hold k' c' :=
  radix_lt (inner_lt hb hc) h

lemma step_lt {c c' g g' e e' : ℕ} (hg : g < S.G) (he : e < 3)
    (h : c < c' ∨ (c = c' ∧ g < g')) : S.step c g e < S.step c' g' e' := by
  unfold Shape.step
  apply radix_lt he
  rcases h with h | ⟨rfl, h⟩
  · exact radix_lt hg h
  · omega

lemma step_inj {c c' g g' e e' : ℕ} (hg : g < S.G) (hg' : g' < S.G) (he : e < 3)
    (he' : e' < 3) (h : S.step c g e = S.step c' g' e') : c = c' ∧ g = g' ∧ e = e' := by
  unfold Shape.step at h
  obtain ⟨h1, h2⟩ := radix_inj he he' h
  obtain ⟨h3, h4⟩ := radix_inj hg hg' h1
  exact ⟨h3, h4, h2⟩

lemma dead_ne {k : ℕ} : S.dead k ≠ 1 := by
  unfold Shape.dead
  split_ifs <;> omega

lemma slot_lt {k e : ℕ} : S.slot k e < 3 := by
  unfold Shape.slot Shape.dead
  split_ifs <;> omega

lemma slot_zero {k : ℕ} : S.slot k 0 = 1 := by
  simp [Shape.slot]

lemma slot_one_ne {k : ℕ} : S.slot k 1 ≠ 1 := by
  simpa [Shape.slot] using S.dead_ne (k := k)

lemma group_lt (hS : S.Valid) {k : ℕ} (hk : k < S.m) : k / S.σ < S.G :=
  Nat.div_lt_div_of_lt_of_dvd (Dvd.dvd.mul_left hS.σ_dvd S.B) hk

/-! ### Membership -/

lemma mem_r0 {t : ℕ × ℕ} : t ∈ S.r0 ↔ ∃ k < S.m, ∃ c < S.C, ∃ e < 2,
    t = (S.hold k c, S.step c (k / S.σ) (S.slot k e)) := by
  unfold Shape.r0
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨k, c⟩, e⟩, hx, rfl⟩
    simp only [Finset.mem_product, Finset.mem_range] at hx
    exact ⟨k, hx.1.1, c, hx.1.2, e, hx.2, rfl⟩
  · rintro ⟨k, hk, c, hc, e, he, rfl⟩
    exact ⟨((k, c), e), Finset.mem_product.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hk, Finset.mem_range.mpr hc⟩, Finset.mem_range.mpr he⟩, rfl⟩

lemma mem_r1 {t : ℕ × ℕ} : t ∈ S.r1 ↔ ∃ g < S.G, ∃ y < S.L, t = (S.step (S.cls y) g 1, y) := by
  unfold Shape.r1
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨g, y⟩, hx, rfl⟩
    simp only [Finset.mem_product, Finset.mem_range] at hx
    exact ⟨g, hx.1, y, hx.2, rfl⟩
  · rintro ⟨g, hg, y, hy, rfl⟩
    exact ⟨(g, y), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hg, Finset.mem_range.mpr hy⟩,
      rfl⟩

lemma mem_r2 {y j : ℕ} : (y, j) ∈ S.r2 ↔ j < S.n ∧ S.st j ≤ y ∧ y < S.st j + S.K := by
  unfold Shape.r2
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨j', o⟩, hx, he⟩
    simp only [Finset.mem_product, Finset.mem_range] at hx
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨hx.1, by omega, by omega⟩
  · rintro ⟨hj, h1, h2⟩
    exact ⟨(j, y - S.st j), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hj,
      Finset.mem_range.mpr (by omega)⟩, Prod.ext (by dsimp only; omega) rfl⟩

lemma mem_r3 {z x : ℕ} : (z, x) ∈ S.r3 ↔ z < S.n ∧ x < S.B := by
  unfold Shape.r3
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]

lemma mem_r4 {t : ℕ × ℕ} : t ∈ S.r4 ↔ ∃ β < S.B, ∃ c < S.b, t = (β, β * S.b + c) := by
  unfold Shape.r4
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨β, c⟩, hx, rfl⟩
    simp only [Finset.mem_product, Finset.mem_range] at hx
    exact ⟨β, hx.1, c, hx.2, rfl⟩
  · rintro ⟨β, hβ, c, hc, rfl⟩
    exact ⟨(β, c), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hβ, Finset.mem_range.mpr hc⟩,
      rfl⟩

lemma mem_r5 {t : ℕ × ℕ} : t ∈ S.r5 ↔ ∃ k < S.m, ∃ c < S.C, t = (k, S.hold k c) := by
  unfold Shape.r5
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨k, c⟩, hx, rfl⟩
    simp only [Finset.mem_product, Finset.mem_range] at hx
    exact ⟨k, hx.1, c, hx.2, rfl⟩
  · rintro ⟨k, hk, c, hc, rfl⟩
    exact ⟨(k, c), Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk, Finset.mem_range.mpr hc⟩,
      rfl⟩

/-! ### Widths -/

/-- A relation whose tuples a map sends below `w`, tuples with one image comparable, is covered
by `w` chains. -/
lemma coveredBy_fn {R : Finset (ℕ × ℕ)} {w : ℕ} (f : ℕ × ℕ → ℕ) (hlt : ∀ t ∈ R, f t < w)
    (hc : ∀ t ∈ R, ∀ t' ∈ R, f t = f t' → Comparable t t') : CoveredBy R w :=
  ⟨fun i => R.filter (fun t => f t = i.val), fun t ht => Finset.mem_biUnion.mpr
    ⟨⟨f t, hlt t ht⟩, Finset.mem_univ _, Finset.mem_filter.mpr ⟨ht, rfl⟩⟩,
    fun _ t ht t' ht' => hc t (Finset.mem_filter.mp ht).1 t' (Finset.mem_filter.mp ht').1
      ((Finset.mem_filter.mp ht).2.trans (Finset.mem_filter.mp ht').2.symm)⟩

lemma comparable_of_mono {t t' : ℕ × ℕ} (h : t.1 < t'.1 → t.2 ≤ t'.2)
    (h' : t'.1 < t.1 → t'.2 ≤ t.2) : Comparable t t' := by
  unfold Comparable
  rcases lt_trichotomy t.1 t'.1 with hl | hl | hl
  · exact Or.inl ⟨hl.le, h hl⟩
  · rcases le_total t.2 t'.2 with h2 | h2
    · exact Or.inl ⟨hl.le, h2⟩
    · exact Or.inr ⟨hl.ge, h2⟩
  · exact Or.inr ⟨hl.le, h' hl⟩

lemma ch0_hold (hS : S.Valid) {k c : ℕ} (hc : c < S.C) (y : ℕ) :
    S.ch 0 (S.hold k c, y) = k / S.b * (S.σ / 2) + k % S.σ / 2 := by
  simp only [Shape.ch, hold_div hS.b_pos hc, hold_mod hS.b_pos, Nat.mod_mod_of_dvd _ hS.σ_dvd]

/-- In one chain of `R0`'s cover a later holder steps no lower. -/
lemma r0_mono (hS : S.Valid) {t t' : ℕ × ℕ} (ht : t ∈ S.r0) (ht' : t' ∈ S.r0)
    (hch : S.ch 0 t = S.ch 0 t') (hlt : t.1 < t'.1) : t.2 ≤ t'.2 := by
  obtain ⟨k, hk, c, hc, e, he, rfl⟩ := S.mem_r0.mp ht
  obtain ⟨k', hk', c', hc', e', he', rfl⟩ := S.mem_r0.mp ht'
  have hb := hS.b_pos
  dsimp only at hlt ⊢
  rw [ch0_hold hS hc, ch0_hold hS hc'] at hch
  have hσ := hS.σ_even
  have hm1 : k % S.σ < S.σ := Nat.mod_lt _ (by have := hS.two_le_σ; omega)
  have hm2 : k' % S.σ < S.σ := Nat.mod_lt _ (by have := hS.two_le_σ; omega)
  obtain ⟨hblk, hpair⟩ := radix_inj (B := S.σ / 2) (by omega) (by omega) hch
  have hin : c * S.b + k % S.b < c' * S.b + k' % S.b := by
    unfold Shape.hold at hlt
    rw [hblk] at hlt
    omega
  have hg := group_lt hS hk
  rcases lt_trichotomy c c' with hcc | rfl | hcc
  · exact (S.step_lt hg slot_lt (Or.inl hcc)).le
  · have hkb : k % S.b < k' % S.b := by omega
    have hkk : k < k' := by
      have h1 := Nat.div_add_mod' k S.b
      have h2 := Nat.div_add_mod' k' S.b
      rw [hblk] at h1
      omega
    rcases Nat.lt_or_ge (k / S.σ) (k' / S.σ) with hgg | hgg
    · exact (S.step_lt hg slot_lt (Or.inr ⟨rfl, hgg⟩)).le
    · have hgeq : k / S.σ = k' / S.σ := le_antisymm (Nat.div_le_div_right hkk.le) hgg
      have h1 := Nat.div_add_mod' k S.σ
      have h2 := Nat.div_add_mod' k' S.σ
      rw [hgeq] at h1
      have hlt2 : k % S.σ < k' % S.σ := by omega
      have hd : S.dead k = 0 := by
        unfold Shape.dead
        split_ifs <;> omega
      have hd' : S.dead k' = 2 := by
        unfold Shape.dead
        split_ifs <;> omega
      have hs : S.slot k e ≤ 1 := by
        unfold Shape.slot
        split_ifs <;> omega
      have hs' : 1 ≤ S.slot k' e' := by
        unfold Shape.slot
        split_ifs <;> omega
      unfold Shape.step
      rw [hgeq]
      omega
  · exfalso
    have h1 : (c' + 1) * S.b ≤ c * S.b := Nat.mul_le_mul_right _ hcc
    have h2 := Nat.mod_lt k' hb
    rw [Nat.add_one_mul] at h1
    omega

lemma ch0_lt (hS : S.Valid) {t : ℕ × ℕ} (ht : t ∈ S.r0) : S.ch 0 t < S.B * (S.σ / 2) := by
  obtain ⟨k, hk, c, hc, e, he, rfl⟩ := S.mem_r0.mp ht
  have hb := hS.b_pos
  rw [ch0_hold hS hc]
  have hkB : k / S.b < S.B := (Nat.div_lt_iff_lt_mul hb).mpr hk
  have h1 : (k / S.b + 1) * (S.σ / 2) ≤ S.B * (S.σ / 2) := Nat.mul_le_mul_right _ hkB
  have h2 : k % S.σ < S.σ := Nat.mod_lt _ (by have := hS.two_le_σ; omega)
  have h3 := hS.σ_even
  rw [Nat.add_one_mul] at h1
  omega

lemma coveredBy_r0 (hS : S.Valid) : CoveredBy S.r0 (S.B * (S.σ / 2)) :=
  coveredBy_fn (S.ch 0) (fun _ ht => ch0_lt hS ht) (fun _ ht _ ht' h =>
    comparable_of_mono (r0_mono hS ht ht' h) (r0_mono hS ht' ht h.symm))

lemma cls_le_of_step {y y' g g' : ℕ} (hg' : g' < S.G)
    (h : S.step (S.cls y) g 1 < S.step (S.cls y') g' 1) : S.cls y ≤ S.cls y' := by
  by_contra hcon
  have := S.step_lt (g' := g) (e := 1) (e' := 1) hg' (by norm_num) (Or.inl (Nat.lt_of_not_le hcon))
  omega

/-- In one chain of `R1`'s cover, one place in the period, a later first step joins no lower
two-step value. -/
lemma r1_mono (hS : S.Valid) {t t' : ℕ × ℕ} (ht : t ∈ S.r1) (ht' : t' ∈ S.r1)
    (hch : t.2 % (S.P * S.K) / S.K = t'.2 % (S.P * S.K) / S.K) (hlt : t.1 < t'.1) :
    t.2 ≤ t'.2 := by
  obtain ⟨g, hg, y, hy, rfl⟩ := S.mem_r1.mp ht
  obtain ⟨g', hg', y', hy', rfl⟩ := S.mem_r1.mp ht'
  exact le_of_cls_le hS.P_pos hS.K_pos hch (cls_le_of_step hg' hlt)

lemma coveredBy_r1 (hS : S.Valid) : CoveredBy S.r1 S.P :=
  coveredBy_fn (fun t => t.2 % (S.P * S.K) / S.K)
    (fun _ _ => (Nat.div_lt_iff_lt_mul hS.K_pos).mpr
      (Nat.mod_lt _ (Nat.mul_pos hS.P_pos hS.K_pos)))
    (fun _ ht _ ht' h => comparable_of_mono (r1_mono hS ht ht' h) (r1_mono hS ht' ht h.symm))

variable (S) in
/-- `R2`'s cover: the steps `i ≥ 1` of the antichain `(y - i, j + i)` below `(y, j)`. -/
def a2 (t : ℕ × ℕ) : ℕ :=
  ((range S.n).filter (fun i => 1 ≤ i ∧ t.2 + i < S.n ∧ S.st (t.2 + i) + i ≤ t.1)).card

lemma a2_lt (hS : S.Valid) {t : ℕ × ℕ} (ht : t ∈ S.r2) : S.a2 t < S.W := by
  obtain ⟨y, j⟩ := t
  obtain ⟨-, h1, h2⟩ := S.mem_r2.mp ht
  have hW := hS.two_le_W
  have hK := hS.W_lt_K
  have hsub : (range S.n).filter (fun i => 1 ≤ i ∧ j + i < S.n ∧ S.st (j + i) + i ≤ y) ⊆
      (range S.W).erase 0 := by
    intro i hi
    obtain ⟨-, hi1, -, hi3⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr ?_⟩
    by_contra hcon
    have := st_add_le (S := S) hW (j := j) (Nat.le_of_not_lt hcon)
    omega
  calc S.a2 (y, j) ≤ ((range S.W).erase 0).card := Finset.card_le_card hsub
    _ = S.W - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]
    _ < S.W := by omega

/-- Below and to the right of a tuple of `R2`, the antichain is one step longer. -/
lemma a2_lt_a2 {y j y' j' : ℕ} (ht : (y, j) ∈ S.r2) (hj : j' < j) (hy : y < y') :
    S.a2 (y, j) < S.a2 (y', j') := by
  obtain ⟨hjn, h1, -⟩ := S.mem_r2.mp ht
  unfold Shape.a2
  dsimp only
  set A := (range S.n).filter (fun i => 1 ≤ i ∧ j + i < S.n ∧ S.st (j + i) + i ≤ y) with hA
  set A' := (range S.n).filter (fun i => 1 ≤ i ∧ j' + i < S.n ∧ S.st (j' + i) + i ≤ y')
    with hA'
  have hsub : insert 1 (A.image (· + 1)) ⊆ A' := by
    intro i hi
    rw [Finset.mem_insert, Finset.mem_image] at hi
    rw [hA', Finset.mem_filter, Finset.mem_range]
    rcases hi with rfl | ⟨i0, hi0, rfl⟩
    · have := st_mono (S := S) (show j' + 1 ≤ j by omega)
      exact ⟨by omega, le_refl _, by omega, by omega⟩
    · rw [hA, Finset.mem_filter, Finset.mem_range] at hi0
      obtain ⟨hi0n, hi01, hi0j, hi0y⟩ := hi0
      have := st_mono (S := S) (show j' + (i0 + 1) ≤ j + i0 by omega)
      exact ⟨by omega, by omega, by omega, by omega⟩
  have hnot : (1 : ℕ) ∉ A.image (· + 1) := by
    rw [Finset.mem_image]
    rintro ⟨i0, hi0, h⟩
    rw [hA, Finset.mem_filter] at hi0
    omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ (add_left_injective 1)]
    at hcard
  omega

lemma comparable_r2 {t t' : ℕ × ℕ} (ht : t ∈ S.r2) (ht' : t' ∈ S.r2) (h : S.a2 t = S.a2 t') :
    Comparable t t' := by
  obtain ⟨y, j⟩ := t
  obtain ⟨y', j'⟩ := t'
  unfold Comparable
  dsimp only
  rcases lt_trichotomy y y' with hy | rfl | hy
  · rcases le_or_gt j j' with hj | hj
    · exact Or.inl ⟨hy.le, hj⟩
    · exact absurd h (a2_lt_a2 ht hj hy).ne
  · rcases le_total j j' with hj | hj
    · exact Or.inl ⟨le_refl _, hj⟩
    · exact Or.inr ⟨le_refl _, hj⟩
  · rcases le_or_gt j' j with hj | hj
    · exact Or.inr ⟨hy.le, hj⟩
    · exact absurd h (a2_lt_a2 ht' hj hy).ne'

lemma coveredBy_r2 (hS : S.Valid) : CoveredBy S.r2 S.W :=
  coveredBy_fn S.a2 (fun _ ht => a2_lt hS ht) (fun _ ht _ ht' h => comparable_r2 ht ht' h)

lemma coveredBy_r3 : CoveredBy S.r3 S.B :=
  coveredBy_fn Prod.snd (fun _ ht => Finset.mem_range.mp (Finset.mem_product.mp ht).2)
    (fun _ _ _ _ h => comparable_of_mono (fun _ => h.le) (fun _ => h.ge))

/-- `R4` is one chain. -/
lemma r4_mono {t t' : ℕ × ℕ} (ht : t ∈ S.r4) (ht' : t' ∈ S.r4) (h : t.1 < t'.1) :
    t.2 < t'.2 := by
  obtain ⟨β, hβ, c, hc, rfl⟩ := S.mem_r4.mp ht
  obtain ⟨β', hβ', c', hc', rfl⟩ := S.mem_r4.mp ht'
  exact radix_lt hc h

lemma coveredBy_r4 : CoveredBy S.r4 1 :=
  coveredBy_fn (fun _ => 0) (fun _ _ => Nat.one_pos) (fun _ ht _ ht' _ =>
    comparable_of_mono (fun h => (r4_mono ht ht' h).le) (fun h => (r4_mono ht' ht h).le))

/-- In one chain of `R5`'s cover a later rest start's holders come later. -/
lemma r5_mono (hS : S.Valid) {t t' : ℕ × ℕ} (ht : t ∈ S.r5) (ht' : t' ∈ S.r5)
    (hch : t.1 % S.b = t'.1 % S.b) (h : t.1 < t'.1) : t.2 ≤ t'.2 := by
  obtain ⟨k, hk, c, hc, rfl⟩ := S.mem_r5.mp ht
  obtain ⟨k', hk', c', hc', rfl⟩ := S.mem_r5.mp ht'
  dsimp only at hch h ⊢
  have hb := hS.b_pos
  have hdiv : k / S.b < k' / S.b := by
    have h1 := Nat.div_add_mod' k S.b
    have h2 := Nat.div_add_mod' k' S.b
    by_contra hcon
    have h3 : k' / S.b * S.b ≤ k / S.b * S.b := Nat.mul_le_mul_right _ (Nat.le_of_not_lt hcon)
    omega
  exact (hold_lt hb hc hdiv).le

lemma coveredBy_r5 (hS : S.Valid) : CoveredBy S.r5 S.b :=
  coveredBy_fn (fun t => t.1 % S.b) (fun _ _ => Nat.mod_lt _ hS.b_pos)
    (fun _ ht _ ht' h => comparable_of_mono (r5_mono hS ht ht' h) (r5_mono hS ht' ht h.symm))

/-- Under the design's constraints every relation is covered by at most `W` chains. -/
theorem maxWidth_le (hS : S.Valid) : maxWidth S.rel ≤ S.W := by
  refine Finset.sup_le (fun j hj => ?_)
  have hj6 := Finset.mem_range.mp hj
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (width_le (coveredBy_r0 hS)).trans hS.B_le
  · exact (width_le (coveredBy_r1 hS)).trans hS.P_le
  · exact width_le (coveredBy_r2 hS)
  · exact (width_le coveredBy_r3).trans hS.B_le_W
  · exact (width_le coveredBy_r4).trans (by have := hS.two_le_W; omega)
  · exact (width_le (coveredBy_r5 hS)).trans hS.b_le

/-! ### Case (c) under the design's cover -/

lemma K_le_C (hS : S.Valid) : S.K ≤ S.C := by
  unfold Shape.C
  have hK := hS.K_pos
  have hPK : 0 < S.P * S.K := Nat.mul_pos hS.P_pos hK
  have hL : S.K ≤ S.L := by
    unfold Shape.L
    omega
  rcases Nat.lt_or_ge S.L (S.P * S.K) with h | h
  · rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    omega
  · have h1 : 1 ≤ S.L / (S.P * S.K) := (Nat.one_le_div_iff hPK).mpr h
    have h2 : 1 * S.K ≤ S.L / (S.P * S.K) * S.K := Nat.mul_le_mul_right _ h1
    omega

/-- Every holder of rest start `k` holds it: thin at the holder, fat at `k`. -/
lemma mem_holders_hold (hS : S.Valid) {k c : ℕ} (hk : k < S.m) (hc : c < S.C) :
    S.hold k c ∈ holders S.rel S.ch k := by
  have hb := hS.b_pos
  have hC := K_le_C hS
  have hK := hS.W_lt_K
  have hW := hS.two_le_W
  have h5 : ∀ c' < S.C, (k, S.hold k c') ∈ S.rel 5 :=
    fun c' hc' => S.mem_r5.mpr ⟨k, hk, c', hc', rfl⟩
  rw [mem_holders]
  refine ⟨h5 c hc, ?_, ?_⟩
  · unfold inRun
    rw [Finset.card_eq_one]
    refine ⟨(k, S.hold k c), Finset.ext (fun t => ?_)⟩
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨ht, h2, -⟩
      obtain ⟨k', -, c', hc', rfl⟩ := S.mem_r5.mp ht
      dsimp only at h2
      obtain ⟨rfl, rfl⟩ := hold_inj hb hc' hc h2
      rfl
    · rintro rfl
      exact ⟨h5 c hc, rfl, rfl⟩
  · unfold outRun
    have hsub : ({(k, S.hold k 0), (k, S.hold k 1)} : Finset (ℕ × ℕ)) ⊆
        (S.rel 5).filter (fun t => t.1 = (k, S.hold k c).1 ∧
          S.ch 5 t = S.ch 5 (k, S.hold k c)) := by
      intro t ht
      rw [Finset.mem_insert, Finset.mem_singleton] at ht
      rw [Finset.mem_filter]
      rcases ht with rfl | rfl
      · exact ⟨h5 0 (by omega), rfl, rfl⟩
      · exact ⟨h5 1 (by omega), rfl, rfl⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair (fun h => by
      have := (hold_inj hb (by omega) (by omega) (Prod.mk.inj h).2).2
      omega)] at hcard
    exact hcard

lemma r0_of_hold (hS : S.Valid) {k c y1 : ℕ} (hc : c < S.C) (h : (S.hold k c, y1) ∈ S.r0) :
    y1 = S.step c (k / S.σ) (S.slot k 0) ∨ y1 = S.step c (k / S.σ) (S.slot k 1) := by
  obtain ⟨k', -, c', hc', e, he, h'⟩ := S.mem_r0.mp h
  obtain ⟨h1, rfl⟩ := Prod.mk.inj h'
  obtain ⟨rfl, rfl⟩ := hold_inj hS.b_pos hc hc' h1
  rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma r1_of_step {c g e y : ℕ} (hg : g < S.G) (he : e < 3) (h : (S.step c g e, y) ∈ S.r1) :
    e = 1 ∧ S.cls y = c := by
  obtain ⟨g', hg', y', -, h'⟩ := S.mem_r1.mp h
  obtain ⟨h1, rfl⟩ := Prod.mk.inj h'
  obtain ⟨hc, -, he'⟩ := step_inj hg hg' he (by norm_num) h1
  exact ⟨he', hc.symm⟩

/-- Each holder's first tuple is fat: its dead end shares its chain. -/
lemma fat0 {k c : ℕ} (hk : k < S.m) (hc : c < S.C) :
    2 ≤ outRun S.rel S.ch 0 (S.hold k c, S.step c (k / S.σ) 1) := by
  unfold outRun
  have h0 : ∀ e < 2, (S.hold k c, S.step c (k / S.σ) (S.slot k e)) ∈ S.rel 0 :=
    fun e he => S.mem_r0.mpr ⟨k, hk, c, hc, e, he, rfl⟩
  have hsub : ({(S.hold k c, S.step c (k / S.σ) (S.slot k 0)),
      (S.hold k c, S.step c (k / S.σ) (S.slot k 1))} : Finset (ℕ × ℕ)) ⊆
      (S.rel 0).filter (fun t => t.1 = (S.hold k c, S.step c (k / S.σ) 1).1 ∧
        S.ch 0 t = S.ch 0 (S.hold k c, S.step c (k / S.σ) 1)) := by
    intro t ht
    rw [Finset.mem_insert, Finset.mem_singleton] at ht
    rw [Finset.mem_filter]
    rcases ht with rfl | rfl
    · exact ⟨h0 0 (by norm_num), rfl, rfl⟩
    · exact ⟨h0 1 (by norm_num), rfl, rfl⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair (fun h => by
    have h2 := (Prod.mk.inj h).2
    unfold Shape.step at h2
    rw [slot_zero] at h2
    have := S.slot_one_ne (k := k)
    omega)] at hcard
  exact hcard

/-- Holder `hold k c` reaches meeting value `j` exactly through the two-step value of class `c`
in `j`'s window. -/
lemma mem_witness_hold (hS : S.Valid) {k c j y : ℕ} (hk : k < S.m) (hc : c < S.C) :
    y ∈ witness S.rel S.ch (S.hold k c) j ↔ S.cls y = c ∧ (y, j) ∈ S.r2 := by
  have hg := group_lt hS hk
  rw [mem_witness]
  constructor
  · rintro ⟨y1, h0, -, h1, h2⟩
    rcases r0_of_hold hS hc h0 with rfl | rfl
    · exact ⟨(r1_of_step hg slot_lt h1).2, h2⟩
    · exact absurd (r1_of_step hg slot_lt h1).1 slot_one_ne
  · rintro ⟨hcls, h2⟩
    obtain ⟨hj, -, h22⟩ := S.mem_r2.mp h2
    refine ⟨S.step c (k / S.σ) 1, ?_, fat0 hk hc, ?_, h2⟩
    · exact S.mem_r0.mpr ⟨k, hk, c, hc, 0, by norm_num, by rw [slot_zero]⟩
    · rw [← hcls]
      exact S.mem_r1.mpr ⟨k / S.σ, hg, y, lt_L hj h22, rfl⟩

/-- Every meeting value reaches every rest start through its block's `x4`, alone in its chain. -/
lemma reach (hS : S.Valid) {j k : ℕ} (hj : j < S.n) (hk : k < S.m) : Reach S.rel S.ch j k := by
  have hb := hS.b_pos
  have hkB : k / S.b < S.B := (Nat.div_lt_iff_lt_mul hb).mpr hk
  have hk4 : (k / S.b, k) ∈ S.rel 4 :=
    S.mem_r4.mpr ⟨k / S.b, hkB, k % S.b, Nat.mod_lt _ hb, by rw [Nat.div_add_mod']⟩
  have hC := K_le_C hS
  have hK := hS.K_pos
  refine ⟨⟨(k / S.b, k), hk4, rfl, ?_, S.mem_r3.mpr ⟨hj, hkB⟩⟩,
    ⟨_, mem_holders_hold hS hk (c := 0) (by omega)⟩⟩
  unfold outRun
  rw [Finset.card_eq_one]
  refine ⟨(k / S.b, k), Finset.ext (fun t => ?_)⟩
  rw [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨ht, h1, h2⟩
    obtain ⟨β, -, c, hc, rfl⟩ := S.mem_r4.mp ht
    simp only [Shape.ch] at h2
    dsimp only at h1
    rw [radix_mod hc] at h2
    subst h1
    rw [h2, Nat.div_add_mod']
  · rintro rfl
    exact ⟨hk4, rfl, rfl⟩

/-- The users of `(j, k)`: the holders of `k` for the classes of `j`'s window. -/
lemma mem_users_iff (hS : S.Valid) {j k v : ℕ} (hk : k < S.m) :
    v ∈ users S.rel S.ch j k ↔ ∃ y, (y, j) ∈ S.r2 ∧ v = S.hold k (S.cls y) := by
  rw [mem_users]
  constructor
  · rintro ⟨hv, y, hy⟩
    obtain ⟨hv5, -, -⟩ := mem_holders.mp hv
    obtain ⟨k', -, c, hc, he⟩ := S.mem_r5.mp hv5
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨hcls, h2⟩ := (mem_witness_hold hS hk hc).mp hy
    exact ⟨y, h2, by rw [hcls]⟩
  · rintro ⟨y, h2, rfl⟩
    obtain ⟨hj, -, h22⟩ := S.mem_r2.mp h2
    have hcl := cls_lt hS.K_pos (lt_L hj h22)
    exact ⟨mem_holders_hold hS hk hcl, y, (mem_witness_hold hS hk hcl).mpr ⟨rfl, h2⟩⟩

lemma users_eq (hS : S.Valid) {j k : ℕ} (hj : j < S.n) (hk : k < S.m) :
    users S.rel S.ch j k = (range S.K).image (fun o => S.hold k (S.cls (S.st j + o))) := by
  ext v
  rw [mem_users_iff hS hk, Finset.mem_image]
  constructor
  · rintro ⟨y, h2, rfl⟩
    obtain ⟨-, h21, h22⟩ := S.mem_r2.mp h2
    exact ⟨y - S.st j, Finset.mem_range.mpr (by omega), by rw [Nat.add_sub_cancel' h21]⟩
  · rintro ⟨o, ho, rfl⟩
    rw [Finset.mem_range] at ho
    exact ⟨S.st j + o, S.mem_r2.mpr ⟨hj, by omega, by omega⟩, rfl⟩

/-- Each pair of a meeting value and a rest start has `K` users. -/
lemma card_users (hS : S.Valid) {j k : ℕ} (hj : j < S.n) (hk : k < S.m) :
    (users S.rel S.ch j k).card = S.K := by
  have hK := hS.K_pos
  rw [users_eq hS hj hk, Finset.card_image_of_injOn, Finset.card_range]
  intro o ho o' ho' h
  rw [Finset.mem_coe, Finset.mem_range] at ho ho'
  have hc := cls_lt hK (lt_L hj (show S.st j + o < S.st j + S.K by omega))
  have hc' := cls_lt hK (lt_L hj (show S.st j + o' < S.st j + S.K by omega))
  have h2 := (hold_inj hS.b_pos hc hc' h).2
  have := cls_inj hK (a := S.st j) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h2
  omega

/-- Distinct users reach the meeting value through distinct two-step values. -/
lemma witness_disjoint (hS : S.Valid) {j k v v' : ℕ} (hk : k < S.m)
    (hv : v ∈ users S.rel S.ch j k) (hv' : v' ∈ users S.rel S.ch j k) (hne : v ≠ v') :
    Disjoint (witness S.rel S.ch v j) (witness S.rel S.ch v' j) := by
  obtain ⟨y, h2, rfl⟩ := (mem_users_iff hS hk).mp hv
  obtain ⟨y', h2', rfl⟩ := (mem_users_iff hS hk).mp hv'
  obtain ⟨hj, -, h22⟩ := S.mem_r2.mp h2
  obtain ⟨-, -, h22'⟩ := S.mem_r2.mp h2'
  have hc := cls_lt hS.K_pos (lt_L hj h22)
  have hc' := cls_lt hS.K_pos (lt_L hj h22')
  rw [Finset.disjoint_left]
  intro x hx hx'
  have e1 := ((mem_witness_hold hS hk hc).mp hx).1
  have e2 := ((mem_witness_hold hS hk hc').mp hx').1
  exact hne (by rw [← e1, e2])

/-- Every pair of a meeting value and a rest start is in case (c). -/
theorem caseC (hS : S.Valid) {j k : ℕ} (hj : j < S.n) (hk : k < S.m) :
    CaseC S.rel S.ch j k := by
  refine ⟨reach hS hj hk, ?_, ?_⟩
  · rw [card_users hS hj hk]
    have := maxWidth_le hS
    have := hS.W_lt_K
    omega
  · exact (Finset.card_biUnion (fun v hv v' hv' hne => witness_disjoint hS hk hv hv' hne)).symm

/-- The separated pairs: each rest start's holder for each class of each window, with its
meeting value. -/
theorem sepPairs_eq (hS : S.Valid) : sepPairs S.rel S.ch =
    ((range S.m ×ˢ range S.n) ×ˢ range S.K).image
      (fun x => (S.hold x.1.1 (S.cls (S.st x.1.2 + x.2)), x.1.2)) := by
  ext ⟨v, z⟩
  rw [mem_sepPairs, Finset.mem_image]
  constructor
  · rintro ⟨x5, hc, hu⟩
    obtain ⟨⟨t, -, -, -, hz⟩, -⟩ := hc.1
    have hzn : z < S.n := (S.mem_r3.mp hz).1
    obtain ⟨hv5, -, -⟩ := mem_holders.mp (mem_users.mp hu).1
    obtain ⟨k', hk', c, -, he⟩ := S.mem_r5.mp hv5
    obtain ⟨rfl, -⟩ := Prod.mk.inj he
    obtain ⟨y, h2, rfl⟩ := (mem_users_iff hS hk').mp hu
    obtain ⟨-, h21, h22⟩ := S.mem_r2.mp h2
    refine ⟨((x5, z), y - S.st z), ?_, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      exact ⟨⟨hk', hzn⟩, by omega⟩
    · dsimp only
      rw [Nat.add_sub_cancel' h21]
  · rintro ⟨⟨⟨k, j⟩, o⟩, hx, he⟩
    simp only [Finset.mem_product, Finset.mem_range] at hx
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨k, caseC hS hx.1.2 hx.1.1, (mem_users_iff hS hx.1.1).mpr
      ⟨S.st j + o, S.mem_r2.mpr ⟨hx.1.2, by omega, by omega⟩, rfl⟩⟩

/-- The case (c) pairs number exactly `m n K`. -/
theorem card_sepPairs (hS : S.Valid) : (sepPairs S.rel S.ch).card = S.m * S.n * S.K := by
  rw [sepPairs_eq hS, Finset.card_image_of_injOn, Finset.card_product, Finset.card_product,
    Finset.card_range, Finset.card_range, Finset.card_range]
  rintro ⟨⟨k, j⟩, o⟩ hx ⟨⟨k', j'⟩, o'⟩ hx' h
  rw [Finset.mem_coe] at hx hx'
  simp only [Finset.mem_product, Finset.mem_range] at hx hx'
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  have hK := hS.K_pos
  have hc := cls_lt hK (lt_L hx.1.2 (show S.st j + o < S.st j + S.K by omega))
  have hc' := cls_lt hK (lt_L hx.1.2 (show S.st j + o' < S.st j + S.K by omega))
  obtain ⟨rfl, h3⟩ := hold_inj hS.b_pos hc hc' h1
  have := cls_inj hK (a := S.st j) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ h3
  have ho : o = o' := by omega
  rw [ho]

/-! ### Size -/

lemma card_r0 (hS : S.Valid) : S.r0.card = S.m * S.C * 2 := by
  unfold Shape.r0
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_product, Finset.card_range,
    Finset.card_range, Finset.card_range]
  rintro ⟨⟨k, c⟩, e⟩ hx ⟨⟨k', c'⟩, e'⟩ hx' h
  rw [Finset.mem_coe] at hx hx'
  simp only [Finset.mem_product, Finset.mem_range] at hx hx'
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨rfl, rfl⟩ := hold_inj hS.b_pos hx.1.2 hx'.1.2 h1
  unfold Shape.step at h2
  have hs : S.slot k e = S.slot k e' := by omega
  have he : e = e' := by
    have h3 := S.dead_ne (k := k)
    unfold Shape.slot at hs
    split_ifs at hs <;> omega
  rw [he]

lemma card_r1 : S.r1.card = S.G * S.L := by
  unfold Shape.r1
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
  rintro ⟨g, y⟩ hx ⟨g', y'⟩ hx' h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  unfold Shape.step at h1
  have hg : g = g' := by omega
  rw [hg]

lemma card_r2 : S.r2.card = S.n * S.K := by
  unfold Shape.r2
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
  rintro ⟨j, o⟩ hx ⟨j', o'⟩ hx' h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  have ho : o = o' := by omega
  rw [ho]

lemma card_r3 : S.r3.card = S.n * S.B := by
  unfold Shape.r3
  rw [Finset.card_product, Finset.card_range, Finset.card_range]

lemma card_r4 : S.r4.card = S.B * S.b := by
  unfold Shape.r4
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
  rintro ⟨β, c⟩ hx ⟨β', c'⟩ hx' h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, h2⟩ := h
  have hc : c = c' := by omega
  rw [hc]

lemma card_r5 (hS : S.Valid) : S.r5.card = S.m * S.C := by
  unfold Shape.r5
  rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
  rintro ⟨k, c⟩ hx ⟨k', c'⟩ hx' h
  rw [Finset.mem_coe] at hx hx'
  simp only [Finset.mem_product, Finset.mem_range] at hx hx'
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, h2⟩ := h
  obtain ⟨-, rfl⟩ := hold_inj hS.b_pos hx.2 hx'.2 h2
  rfl

/-- The family's size: `N = 3 m C + G L + n K + n B + B b`. -/
theorem card_N (hS : S.Valid) : S.N = S.m * S.C * 2 + S.G * S.L + S.n * S.K + S.n * S.B +
    S.B * S.b + S.m * S.C := by
  unfold Shape.N
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  change S.r0.card + S.r1.card + S.r2.card + S.r3.card + S.r4.card + S.r5.card = _
  rw [card_r0 hS, card_r1, card_r2, card_r3, card_r4, card_r5 hS]

/-! ### Growth -/

lemma P_mul_C_le : S.P * S.C ≤ S.L + S.P * S.K := by
  unfold Shape.C
  have h1 := Nat.div_mul_le_self S.L (S.P * S.K)
  have h2 : S.P * (S.L / (S.P * S.K) * S.K) = S.L / (S.P * S.K) * (S.P * S.K) := by ring
  have h3 : S.P * min (S.L % (S.P * S.K)) S.K ≤ S.P * S.K :=
    Nat.mul_le_mul_left _ (min_le_right _ _)
  rw [Nat.mul_add, h2]
  omega

lemma n_le_L (hS : S.Valid) : S.n ≤ S.L := by
  have h1 := le_st (S := S) hS.two_le_W (by have := hS.W_lt_K; omega) (S.n - 1)
  have hK := hS.K_pos
  unfold Shape.L
  omega

lemma st_le_two_mul (hW : 3 ≤ S.W) (hK : S.K ≤ 2 * S.W + 1) (j : ℕ) : S.st j ≤ 2 * j := by
  unfold Shape.st
  apply Nat.div_le_of_le_mul
  calc j * (S.K - S.W) ≤ j * (2 * (S.W - 1)) := Nat.mul_le_mul_left _ (by omega)
    _ = (S.W - 1) * (2 * j) := by ring

lemma L_le (hW : 3 ≤ S.W) (hK : S.K ≤ 2 * S.W + 1) : S.L ≤ 2 * S.n + S.K := by
  have := st_le_two_mul hW hK (S.n - 1)
  unfold Shape.L
  omega

lemma G_mul_σ (hS : S.Valid) : S.G * S.σ = S.m :=
  Nat.div_mul_cancel (Dvd.dvd.mul_left hS.σ_dvd S.B)

/-- Within the design's constraints, `m σ ≤ 2 W^2`. -/
lemma m_mul_σ_le (hS : S.Valid) : S.m * S.σ ≤ 2 * S.W ^ 2 := by
  have hσ : S.σ = 2 * (S.σ / 2) := by
    have := hS.σ_even
    omega
  have h1 : S.B * S.σ ≤ 2 * S.W := by
    rw [hσ]
    have := hS.B_le
    nlinarith
  calc S.m * S.σ = S.B * S.σ * S.b := by unfold Shape.m; ring
    _ ≤ 2 * S.W * S.W := Nat.mul_le_mul h1 hS.b_le
    _ = 2 * S.W ^ 2 := by ring

/-- Within the design's constraints the case (c) pairs are at most `W sqrt (K / 2) N`. -/
theorem sqrt_upper (hS : S.Valid) :
    2 * (sepPairs S.rel S.ch).card ^ 2 ≤ S.W ^ 2 * S.K * S.N ^ 2 := by
  rw [card_sepPairs hS]
  have hN : S.n * (S.G + S.K) ≤ S.N := by
    rw [card_N hS]
    have h1 : S.G * S.n ≤ S.G * S.L := Nat.mul_le_mul_left _ (n_le_L hS)
    nlinarith
  have h1 : (S.m * S.n * S.K) ^ 2 = S.n ^ 2 * S.K ^ 2 * S.G * (S.m * S.σ) := by
    rw [← G_mul_σ hS]
    ring
  have h2 : 4 * (S.G * S.K) ≤ (S.G + S.K) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((S.G : ℤ) - S.K)]
  have hmσ := m_mul_σ_le hS
  calc 2 * (S.m * S.n * S.K) ^ 2 = 2 * (S.n ^ 2 * S.K ^ 2 * S.G * (S.m * S.σ)) := by rw [h1]
    _ ≤ 2 * (S.n ^ 2 * S.K ^ 2 * S.G * (2 * S.W ^ 2)) := by gcongr
    _ = S.W ^ 2 * S.K * (S.n ^ 2 * (4 * (S.G * S.K))) := by ring
    _ ≤ S.W ^ 2 * S.K * (S.n ^ 2 * (S.G + S.K) ^ 2) := by gcongr
    _ = S.W ^ 2 * S.K * (S.n * (S.G + S.K)) ^ 2 := by ring
    _ ≤ S.W ^ 2 * S.K * S.N ^ 2 := by gcongr

/-- With `P = W` and the band at most `2 W + 1` wide, `W N` is at most
`3 m (2 n + K + W K) + W G (2 n + K) + W n K + W n B + W m`. -/
lemma WN_le (hS : S.Valid) (hW : 3 ≤ S.W) (hK : S.K ≤ 2 * S.W + 1) (hP : S.P = S.W) :
    S.W * S.N ≤ 3 * S.m * (2 * S.n + S.K + S.W * S.K) + S.W * S.G * (2 * S.n + S.K) +
      S.W * S.n * S.K + S.W * S.n * S.B + S.W * S.m := by
  have hC : S.W * S.C ≤ S.L + S.W * S.K := hP ▸ P_mul_C_le
  have hL := L_le hW hK
  rw [card_N hS]
  have e : S.B * S.b = S.m := rfl
  rw [e]
  nlinarith [Nat.mul_le_mul_left (3 * S.m) hC, Nat.mul_le_mul_left (3 * S.m) hL,
    Nat.mul_le_mul_left (S.W * S.G) hL]

/-! ### The greedy cover -/

lemma r4_lex : ∀ a ∈ S.rel 4, ∀ b ∈ S.rel 4, LexLt a b → a.2 ≤ b.2 := by
  intro a ha b hb hab
  rcases hab with h | ⟨-, h⟩
  · exact (r4_mono ha hb h).le
  · exact h.le

/-- Under the greedy cover `R4` is one chain, so no `x4` is thin and nothing is reached. -/
lemma not_reach_greedy (hS : S.Valid) {z x5 : ℕ} : ¬ Reach S.rel S.greedyCh z x5 := by
  rintro ⟨⟨t, ht, -, hthin, -⟩, -⟩
  have hb : 2 ≤ S.b := hS.two_le_σ.trans (Nat.le_of_dvd hS.b_pos hS.σ_dvd)
  obtain ⟨β, hβ, c, hc, rfl⟩ := S.mem_r4.mp ht
  have hmem : ∀ c' < S.b, (β, β * S.b + c') ∈ S.rel 4 :=
    fun c' hc' => S.mem_r4.mpr ⟨β, hβ, c', hc', rfl⟩
  have h0 : ∀ u ∈ S.rel 4, S.greedyCh 4 u = 0 :=
    fun u hu => chainIn_eq_zero_of_mono (r4_lex (S := S)) hu
  unfold outRun at hthin
  have hsub : ({(β, β * S.b + 0), (β, β * S.b + 1)} : Finset (ℕ × ℕ)) ⊆
      (S.rel 4).filter (fun u => u.1 = (β, β * S.b + c).1 ∧
        S.greedyCh 4 u = S.greedyCh 4 (β, β * S.b + c)) := by
    intro u hu
    rw [Finset.mem_insert, Finset.mem_singleton] at hu
    rw [Finset.mem_filter]
    rcases hu with rfl | rfl
    · exact ⟨hmem 0 (by omega), rfl, by rw [h0 _ (hmem 0 (by omega)), h0 _ (hmem c hc)]⟩
    · exact ⟨hmem 1 (by omega), rfl, by rw [h0 _ (hmem 1 (by omega)), h0 _ (hmem c hc)]⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_pair (fun h => by have := (Prod.mk.inj h).2; omega)] at hcard
  have := hcard.trans hthin.le
  omega

/-- The greedy cover sees no case (c) pair. -/
theorem greedy_none (hS : S.Valid) : sepPairs S.rel S.greedyCh = ∅ :=
  Finset.eq_empty_of_forall_notMem (fun ⟨_, _⟩ hp => by
    obtain ⟨x5, hc, -⟩ := mem_sepPairs.mp hp
    exact not_reach_greedy hS hc.1)

/-- Nor any heavy pair. -/
theorem greedy_heavy_none (hS : S.Valid) : heavyPairs S.rel S.greedyCh = ∅ :=
  Finset.eq_empty_of_forall_notMem (fun ⟨_, _⟩ hp => by
    obtain ⟨x5, hr, -⟩ := mem_heavyPairs.mp hp
    exact not_reach_greedy hS hr)

end Shape

/-- The doc's scaling: `W = (2 t)^2`, `K = 2 W + 1`, `P = b = W`, `B = 4 t` and `σ = 2 t`, so
`B σ / 2 = W`. -/
def doc (t n : ℕ) : Shape := ⟨4 * t ^ 2, 8 * t ^ 2 + 1, 4 * t ^ 2, 4 * t, 2 * t, 4 * t ^ 2, n⟩

lemma doc_valid {t n : ℕ} (ht : 1 ≤ t) (hn : 0 < n) : (doc t n).Valid := by
  have h1 : 1 ≤ t ^ 2 := Nat.one_le_pow _ _ ht
  exact {
    two_le_W := by change 2 ≤ 4 * t ^ 2; omega
    W_lt_K := by change 2 * (4 * t ^ 2) < 8 * t ^ 2 + 1; omega
    P_pos := by change 0 < 4 * t ^ 2; omega
    P_le := le_refl _
    two_le_σ := by change 2 ≤ 2 * t; omega
    σ_even := by change 2 * t % 2 = 0; omega
    σ_dvd := ⟨2 * t, by change 4 * t ^ 2 = 2 * t * (2 * t); ring⟩
    B_le := by
      change 4 * t * (2 * t / 2) ≤ 4 * t ^ 2
      rw [show 2 * t / 2 = t by omega]
      nlinarith
    b_pos := by change 0 < 4 * t ^ 2; omega
    b_le := le_refl _
    n_pos := hn }

/-- At the doc's scaling with `n ≥ 2512 t^7`, `W N ≤ 213 t^4 n`. -/
lemma doc_WN_le {t n : ℕ} (ht : 1 ≤ t) (hn : 2512 * t ^ 7 ≤ n) :
    (doc t n).W * (doc t n).N ≤ 213 * t ^ 4 * n := by
  have h7 : 1 ≤ t ^ 7 := Nat.one_le_pow _ _ ht
  have hS := doc_valid (n := n) ht (by omega)
  have hW : (doc t n).W = 4 * t ^ 2 := rfl
  have hK : (doc t n).K = 8 * t ^ 2 + 1 := rfl
  have hB : (doc t n).B = 4 * t := rfl
  have hnn : (doc t n).n = n := rfl
  have hm : (doc t n).m = 16 * t ^ 3 := by
    change 4 * t * (4 * t ^ 2) = 16 * t ^ 3
    ring
  have hG : (doc t n).G = 8 * t ^ 2 := by
    change (doc t n).m / (2 * t) = 8 * t ^ 2
    rw [hm, show 16 * t ^ 3 = 8 * t ^ 2 * (2 * t) by ring, Nat.mul_div_cancel _ (by omega)]
  have h := (doc t n).WN_le hS (by rw [hW]; nlinarith) (by rw [hK, hW]; omega) rfl
  rw [hm, hG, hW, hK, hB, hnn] at h
  rw [hW]
  have p1 : t ^ 2 ≤ t ^ 4 := Nat.pow_le_pow_right ht (by norm_num)
  have p2 : t ^ 3 ≤ t ^ 4 := Nat.pow_le_pow_right ht (by norm_num)
  have p3 : t ^ 3 ≤ t ^ 7 := Nat.pow_le_pow_right ht (by norm_num)
  have p4 : t ^ 4 ≤ t ^ 7 := Nat.pow_le_pow_right ht (by norm_num)
  have p5 : t ^ 5 ≤ t ^ 7 := Nat.pow_le_pow_right ht (by norm_num)
  have p6 : t ^ 6 ≤ t ^ 7 := Nat.pow_le_pow_right ht (by norm_num)
  have q1 : n * t ^ 2 ≤ n * t ^ 4 := Nat.mul_le_mul_left _ p1
  have q2 : n * t ^ 3 ≤ n * t ^ 4 := Nat.mul_le_mul_left _ p2
  have q3 : n ≤ n * t ^ 4 := Nat.le_mul_of_pos_right _ (by positivity)
  nlinarith

/-- The case (c) pairs at the doc's scaling: `m n K = 16 t^3 n (8 t^2 + 1)`. -/
lemma doc_sep {t n : ℕ} (ht : 1 ≤ t) (hn : 0 < n) :
    (sepPairs (doc t n).rel (doc t n).ch).card = 16 * t ^ 3 * n * (8 * t ^ 2 + 1) := by
  rw [(doc t n).card_sepPairs (doc_valid ht hn)]
  change 4 * t * (4 * t ^ 2) * n * (8 * t ^ 2 + 1) = _
  ring

/-- At the doc's scaling the case (c) pairs are at least `sqrt(W) W N / 4`, `sqrt(W) = 2 t`. -/
theorem sqrt_lower {t n : ℕ} (ht : 1 ≤ t) (hn : 2512 * t ^ 7 ≤ n) :
    (doc t n).W = (2 * t) ^ 2 ∧
      2 * t * ((doc t n).W * (doc t n).N) ≤ 4 * (sepPairs (doc t n).rel (doc t n).ch).card := by
  have h7 : 1 ≤ t ^ 7 := Nat.one_le_pow _ _ ht
  refine ⟨by change 4 * t ^ 2 = (2 * t) ^ 2; ring, ?_⟩
  rw [doc_sep ht (by omega)]
  have h := Nat.mul_le_mul_left (2 * t) (doc_WN_le ht hn)
  have e1 : 2 * t * (213 * t ^ 4 * n) = 426 * (t ^ 5 * n) := by ring
  have e2 : 4 * (16 * t ^ 3 * n * (8 * t ^ 2 + 1)) = 512 * (t ^ 5 * n) + 64 * (t ^ 3 * n) := by
    ring
  omega

/-- The band family's case (c) pairs are not `O(w N)`: for every `C`, at `t = 2 C + 1` and
`n = 2512 t^7` they exceed `C W N`, `W` bounding every relation's width. -/
theorem casec_not_linear (C : ℕ) : ∃ S : Shape, S.Valid ∧ maxWidth S.rel ≤ S.W ∧
    C * S.W * S.N < (sepPairs S.rel S.ch).card := by
  have ht : 1 ≤ 2 * C + 1 := by omega
  have h7 : 1 ≤ (2 * C + 1) ^ 7 := Nat.one_le_pow _ _ ht
  have hS := doc_valid ht (show 0 < 2512 * (2 * C + 1) ^ 7 by omega)
  refine ⟨doc (2 * C + 1) (2512 * (2 * C + 1) ^ 7), hS, Shape.maxWidth_le hS, ?_⟩
  rw [doc_sep ht (by omega)]
  have hWN := doc_WN_le ht (le_refl (2512 * (2 * C + 1) ^ 7))
  set t := 2 * C + 1 with htd
  set n := 2512 * t ^ 7 with hnd
  have hX : 0 < t ^ 4 * n := by positivity
  have h1 : 213 * C < 128 * t := by omega
  have h2 : 213 * C * (t ^ 4 * n) < 128 * t * (t ^ 4 * n) := Nat.mul_lt_mul_of_pos_right h1 hX
  have e1 : C * (213 * t ^ 4 * n) = 213 * C * (t ^ 4 * n) := by ring
  have e2 : 16 * t ^ 3 * n * (8 * t ^ 2 + 1) = 128 * t * (t ^ 4 * n) + 16 * t ^ 3 * n := by ring
  calc C * (doc t n).W * (doc t n).N = C * ((doc t n).W * (doc t n).N) := by ring
    _ ≤ C * (213 * t ^ 4 * n) := Nat.mul_le_mul_left _ hWN
    _ < 16 * t ^ 3 * n * (8 * t ^ 2 + 1) := by omega

end BandCaseC

end BaseMonoidLattice
