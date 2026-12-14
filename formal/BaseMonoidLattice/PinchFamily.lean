/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.LemmaEK

/-!
# The pinch family

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^⌈(k-2)/2⌉`. For halves of four tuples the fat-thin value needs the live out-degrees of the
three-step frontiers, and these are not `O(w^3 N)`: on this family, every relation one chain, they
grow as `N^1.5`.

`FF3K v` holds the values reached by live paths `v, y1, y2, y3` whose first tuple is fat at `v`,
and `S3` sums their live out-degrees (`liveOut`) over every `v`: Lemma E's sum (`LemmaEK.lean`)
one step further out.

Values are naturals in blocks: takers `v i = i` (each with a fat run `b i, b (i + 1)` and `D = 2 L`
padding in-tuples), the pinch's in-run `b j = L + j`, the pinch `m = 2 L + 1`, its out-run
`y k = 2 L + 2 + k`, the out-run's heads `z`, and the padding `p i t`, last. `isEdge` lists the
five relations; tuples of one relation are comparable (`cmp_of_edge`), so each relation is one
chain, and `relOf` names a tuple's relation from its first value. `graph L` is the family as a
chain graph of width one on `Fin (n L)`, and `pos L` its degree order: larger degree first, ties
by code.

Takers have degree at least `D + 2` (`deg_tk`) and the other values on their paths at most
`2 L + 1`, so a taker's paths are never cut by a value processed before it. When `v i` is
processed, every out-run value is three live steps away through `b i` and the pinch, with `D - 1`
live out-tuples: `S3 ≥ L^2 (D - 1)` (`S3_ge`) while `N ≤ n + 2 L + L (D - 1)` (`card_E_le`),
quadratic in `L`. So no constant `C` bounds `S3` by `C N` (`S3_not_linear`), over the degree order
and with the domains of a `k`-cycle for every `k ≥ 6` (`domZ`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ChainGraph

variable {V : Type*} [LinearOrder V] [Fintype V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

/-- `FF3K v`: the values reached by live paths `v, y1, y2, y3` whose first tuple is fat at `v`. -/
noncomputable def FF3K (pos : V → ℕ) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun y3 => ∃ y1 y2, (v, y1) ∈ G.live pos v ∧ G.FatOut (v, y1) ∧
    (y1, y2) ∈ G.live pos v ∧ (y2, y3) ∈ G.live pos v)

lemma mem_FF3K {pos : V → ℕ} {v y3 : V} :
    y3 ∈ G.FF3K pos v ↔ ∃ y1 y2, (v, y1) ∈ G.live pos v ∧ G.FatOut (v, y1) ∧
      (y1, y2) ∈ G.live pos v ∧ (y2, y3) ∈ G.live pos v := by
  classical
  unfold FF3K
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

omit [Fintype V] in
/-- `y`'s live out-degree when `v` is processed. -/
noncomputable def liveOut (pos : V → ℕ) (v y : V) : ℕ :=
  ((G.live pos v).filter (fun e => e.1 = y)).card

/-- The three-step frontier sum: over each `v`, the live out-degrees of the values in `FF3K v`. -/
noncomputable def S3 (pos : V → ℕ) : ℕ := ∑ v, ∑ y3 ∈ G.FF3K pos v, G.liveOut pos v y3

omit [Fintype V] in
lemma deg_le_two_card (x : V) : G.deg x ≤ 2 * G.E.card := by
  unfold deg outdeg indeg
  have h1 := Finset.card_filter_le G.E (fun e => e.1 = x)
  have h2 := Finset.card_filter_le G.E (fun e => e.2 = x)
  omega

end ChainGraph

namespace Pinch

variable (L : ℕ)

/-- The run length `D = 2 L`. -/
def D : ℕ := 2 * L

/-- The pinch's in-run starts here. -/
def oB : ℕ := L

/-- The pinch. -/
def mc : ℕ := 2 * L + 1

/-- The pinch's out-run starts here. -/
def oY : ℕ := 2 * L + 2

/-- The out-run's heads start here. -/
def oZ : ℕ := 3 * L + 2

/-- The padding starts here. -/
def oP : ℕ := oZ L + L * (D L - 2) + 1

/-- Padding value `p i t`, `i < L`, `t < D`. -/
def pc (i t : ℕ) : ℕ := oP L + i * D L + t

/-- All codes are below `n`. -/
def n : ℕ := oP L + L * D L

/-- The tuples of the five relations, read on codes. -/
def isEdge (a b : ℕ) : Prop :=
  (∃ i, i < L ∧ ∃ t, t < D L ∧ a = pc L i t ∧ b = i) ∨
  (∃ i, i < L ∧ a = i ∧ (b = oB L + i ∨ b = oB L + i + 1)) ∨
  (∃ j, j ≤ L ∧ a = oB L + j ∧ b = mc L) ∨
  (∃ k, k < L ∧ a = mc L ∧ b = oY L + k) ∨
  (∃ k, k < L ∧ ∃ t, t < D L - 1 ∧ a = oY L + k ∧ b = oZ L + k * (D L - 2) + t)

/-- The relation a tuple belongs to, read off its first value. -/
def relOf (a : ℕ) : Fin 5 :=
  if a < L then 1 else if a < 2 * L + 1 then 2 else if a = 2 * L + 1 then 3
  else if a < 3 * L + 2 then 4 else 0

/-- The domain of a code: takers `1`, the in-run `2`, the pinch `3`, the out-run `4`, its heads
`5`, padding `0`. -/
def domOf (a : ℕ) : ℕ :=
  if a < L then 1 else if a < 2 * L + 1 then 2 else if a = 2 * L + 1 then 3
  else if a < 3 * L + 2 then 4 else if a < oP L then 5 else 0

variable {L}

/-- Two pairs are comparable in the product order. -/
def Cmp (a b a' b' : ℕ) : Prop := (a ≤ a' ∧ b ≤ b') ∨ (a' ≤ a ∧ b' ≤ b)

lemma cmp_rel0 {i t i' t' : ℕ} (ht : t < D L) (ht' : t' < D L) :
    Cmp (pc L i t) i (pc L i' t') i' := by
  unfold Cmp pc
  rcases lt_trichotomy i i' with h | rfl | h
  · have := Nat.mul_le_mul_right (D L) (show i + 1 ≤ i' by omega)
    rw [add_mul, one_mul] at this
    left
    omega
  · omega
  · have := Nat.mul_le_mul_right (D L) (show i' + 1 ≤ i by omega)
    rw [add_mul, one_mul] at this
    right
    omega

lemma cmp_rel4 {k t k' t' : ℕ} (ht : t < D L - 1) (ht' : t' < D L - 1) :
    Cmp (oY L + k) (oZ L + k * (D L - 2) + t) (oY L + k') (oZ L + k' * (D L - 2) + t') := by
  unfold Cmp
  rcases lt_trichotomy k k' with h | rfl | h
  · have := Nat.mul_le_mul_right (D L - 2) (show k + 1 ≤ k' by omega)
    rw [add_mul, one_mul] at this
    left
    omega
  · omega
  · have := Nat.mul_le_mul_right (D L - 2) (show k' + 1 ≤ k by omega)
    rw [add_mul, one_mul] at this
    right
    omega

/-- The relation of each kind of tuple. -/
lemma relOf_pc (i t : ℕ) : relOf L (pc L i t) = 0 := by
  unfold relOf pc oP oZ
  split_ifs <;> first | rfl | (exfalso; omega)

lemma relOf_v {i : ℕ} (hi : i < L) : relOf L i = 1 := by
  unfold relOf
  rw [ite_eq_left hi]

lemma relOf_b {j : ℕ} (hj : j ≤ L) : relOf L (oB L + j) = 2 := by
  unfold relOf oB
  split_ifs <;> first | rfl | (exfalso; omega)

lemma relOf_m : relOf L (mc L) = 3 := by
  unfold relOf mc
  split_ifs <;> first | rfl | (exfalso; omega)

lemma relOf_y {k : ℕ} (hk : k < L) : relOf L (oY L + k) = 4 := by
  unfold relOf oY
  split_ifs <;> first | rfl | (exfalso; omega)

/-- Two tuples of one relation are comparable: each relation is one chain. -/
lemma cmp_of_edge {a b a' b' : ℕ} (h : isEdge L a b) (h' : isEdge L a' b')
    (hr : relOf L a = relOf L a') : Cmp a b a' b' := by
  rcases h with ⟨i, hi, t, ht, rfl, rfl⟩ | ⟨i, hi, rfl, hb⟩ | ⟨j, hj, rfl, rfl⟩ |
      ⟨k, hk, rfl, rfl⟩ | ⟨k, hk, t, ht, rfl, rfl⟩ <;>
    rcases h' with ⟨i', hi', t', ht', rfl, rfl⟩ | ⟨i', hi', rfl, hb'⟩ | ⟨j', hj', rfl, rfl⟩ |
      ⟨k', hk', rfl, rfl⟩ | ⟨k', hk', t', ht', rfl, rfl⟩ <;>
    first
    | exact cmp_rel0 ht ht'
    | exact cmp_rel4 ht ht'
    | (unfold Cmp; omega)
    | (exfalso
       first
       | (rw [relOf_pc, relOf_v hi'] at hr; exact absurd hr (by decide))
       | (rw [relOf_pc, relOf_b hj'] at hr; exact absurd hr (by decide))
       | (rw [relOf_pc, relOf_m] at hr; exact absurd hr (by decide))
       | (rw [relOf_pc, relOf_y hk'] at hr; exact absurd hr (by decide))
       | (rw [relOf_v hi, relOf_pc] at hr; exact absurd hr (by decide))
       | (rw [relOf_v hi, relOf_b hj'] at hr; exact absurd hr (by decide))
       | (rw [relOf_v hi, relOf_m] at hr; exact absurd hr (by decide))
       | (rw [relOf_v hi, relOf_y hk'] at hr; exact absurd hr (by decide))
       | (rw [relOf_b hj, relOf_pc] at hr; exact absurd hr (by decide))
       | (rw [relOf_b hj, relOf_v hi'] at hr; exact absurd hr (by decide))
       | (rw [relOf_b hj, relOf_m] at hr; exact absurd hr (by decide))
       | (rw [relOf_b hj, relOf_y hk'] at hr; exact absurd hr (by decide))
       | (rw [relOf_m, relOf_v hi'] at hr; exact absurd hr (by decide))
       | (rw [relOf_m, relOf_b hj'] at hr; exact absurd hr (by decide))
       | (rw [relOf_m, relOf_y hk'] at hr; exact absurd hr (by decide))
       | (rw [relOf_y hk, relOf_pc] at hr; exact absurd hr (by decide))
       | (rw [relOf_y hk, relOf_v hi'] at hr; exact absurd hr (by decide))
       | (rw [relOf_y hk, relOf_b hj'] at hr; exact absurd hr (by decide))
       | (rw [relOf_y hk, relOf_m] at hr; exact absurd hr (by decide)))

/-- Two tuples into one value lie in one relation: a value's in-tuples come from one kind. -/
lemma relOf_tail {a a' b : ℕ} (h : isEdge L a b) (h' : isEdge L a' b) :
    relOf L a = relOf L a' := by
  rcases h with ⟨i, hi, t, ht, rfl, rfl⟩ | ⟨i, hi, rfl, hb⟩ | ⟨j, hj, rfl, rfl⟩ |
      ⟨k, hk, rfl, rfl⟩ | ⟨k, hk, t, ht, rfl, rfl⟩ <;>
    rcases h' with ⟨i', hi', t', ht', rfl, he⟩ | ⟨i', hi', rfl, hb'⟩ | ⟨j', hj', rfl, he⟩ |
      ⟨k', hk', rfl, he⟩ | ⟨k', hk', t', ht', rfl, he⟩ <;>
    first
    | (rw [relOf_pc, relOf_pc])
    | (rw [relOf_v hi, relOf_v hi'])
    | (rw [relOf_b hj, relOf_b hj'])
    | (rw [relOf_y hk, relOf_y hk'])
    | rfl
    | (exfalso; simp only [oB, mc, oY, oZ] at *; omega)

/-! ### Domains -/

lemma domOf_le (L a : ℕ) : domOf L a ≤ 5 := by
  unfold domOf
  split_ifs <;> omega

/-- Each tuple steps one domain forward. -/
lemma domOf_succ {a b : ℕ} (h : isEdge L a b) : domOf L b = domOf L a + 1 := by
  rcases h with ⟨i, hi, t, ht, rfl, rfl⟩ | ⟨i, hi, rfl, rfl | rfl⟩ | ⟨j, hj, rfl, rfl⟩ |
      ⟨k, hk, rfl, rfl⟩ | ⟨k, hk, t, ht, rfl, rfl⟩
  · unfold domOf pc oP oZ
    split_ifs <;> omega
  · unfold domOf oB oP oZ
    split_ifs <;> omega
  · unfold domOf oB oP oZ
    split_ifs <;> omega
  · unfold domOf mc oB oP oZ
    split_ifs <;> omega
  · unfold domOf oY mc oP oZ
    split_ifs <;> omega
  · have := Nat.mul_le_mul_right (D L - 2) (show k + 1 ≤ L by omega)
    rw [add_mul, one_mul] at this
    unfold domOf oP oZ oY
    split_ifs <;> omega

/-- A value's relation index is its domain modulo five. -/
lemma relOf_val (a : ℕ) : (relOf L a).val = domOf L a % 5 := by
  unfold relOf domOf
  split_ifs <;> rfl

lemma relOf_of_domOf {a a' : ℕ} (h : domOf L a = domOf L a') : relOf L a = relOf L a' :=
  Fin.ext (by rw [relOf_val, relOf_val, h])

/-! ### Codes below `n` -/

lemma lt_n {a : ℕ} (h : a < oP L) : a < n L := by
  unfold n
  omega

lemma tk_lt {i : ℕ} (hi : i < L) : i < n L :=
  lt_n (by unfold oP oZ; omega)

lemma b_lt {j : ℕ} (hj : j ≤ L) : oB L + j < n L :=
  lt_n (by unfold oP oZ oB; omega)

lemma m_lt : mc L < n L :=
  lt_n (by unfold oP oZ mc; omega)

lemma y_lt {k : ℕ} (hk : k < L) : oY L + k < n L :=
  lt_n (by unfold oP oZ oY; omega)

lemma z_lt' {k t : ℕ} (hk : k < L) (ht : t < D L - 1) : oZ L + k * (D L - 2) + t < oP L := by
  have := Nat.mul_le_mul_right (D L - 2) (show k + 1 ≤ L by omega)
  rw [add_mul, one_mul] at this
  unfold oP
  omega

lemma z_lt {k t : ℕ} (hk : k < L) (ht : t < D L - 1) : oZ L + k * (D L - 2) + t < n L :=
  lt_n (z_lt' hk ht)

lemma pc_lt {i t : ℕ} (hi : i < L) (ht : t < D L) : pc L i t < n L := by
  have := Nat.mul_le_mul_right (D L) (show i + 1 ≤ L by omega)
  rw [add_mul, one_mul] at this
  unfold pc n
  omega

lemma pc_inj {i t i' t' : ℕ} (ht : t < D L) (ht' : t' < D L) (h : pc L i t = pc L i' t') :
    i = i' := by
  unfold pc at h
  rcases lt_trichotomy i i' with hlt | heq | hgt
  · have := Nat.mul_le_mul_right (D L) (show i + 1 ≤ i' by omega)
    rw [add_mul, one_mul] at this
    omega
  · exact heq
  · have := Nat.mul_le_mul_right (D L) (show i' + 1 ≤ i by omega)
    rw [add_mul, one_mul] at this
    omega

/-! ### The tuples of each kind -/

lemma edge_pc {i t : ℕ} (hi : i < L) (ht : t < D L) : isEdge L (pc L i t) i :=
  Or.inl ⟨i, hi, t, ht, rfl, rfl⟩

lemma edge_vb {i : ℕ} (hi : i < L) : isEdge L i (oB L + i) :=
  Or.inr (Or.inl ⟨i, hi, rfl, Or.inl rfl⟩)

lemma edge_vb' {i : ℕ} (hi : i < L) : isEdge L i (oB L + i + 1) :=
  Or.inr (Or.inl ⟨i, hi, rfl, Or.inr rfl⟩)

lemma edge_bm {j : ℕ} (hj : j ≤ L) : isEdge L (oB L + j) (mc L) :=
  Or.inr (Or.inr (Or.inl ⟨j, hj, rfl, rfl⟩))

lemma edge_my {k : ℕ} (hk : k < L) : isEdge L (mc L) (oY L + k) :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨k, hk, rfl, rfl⟩)))

lemma edge_yz {k t : ℕ} (hk : k < L) (ht : t < D L - 1) :
    isEdge L (oY L + k) (oZ L + k * (D L - 2) + t) :=
  Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk, t, ht, rfl, rfl⟩)))

/-- A taker's out-tuples go to its two in-run values. -/
lemma head_of_v {a c : ℕ} (ha : a < L) (h : isEdge L a c) :
    c = oB L + a ∨ c = oB L + a + 1 := by
  rcases h with ⟨i, hi, t, ht, e1, e2⟩ | ⟨i, hi, e1, e2⟩ | ⟨j, hj, e1, e2⟩ |
      ⟨k, hk, e1, e2⟩ | ⟨k, hk, t, ht, e1, e2⟩ <;>
    first | omega | (simp only [pc, oP, oZ, oB, mc, oY] at *; omega)

/-- An in-run value's out-tuples go to the pinch. -/
lemma head_of_b {a c : ℕ} (h1 : oB L ≤ a) (h2 : a ≤ oB L + L) (h : isEdge L a c) :
    c = mc L := by
  rcases h with ⟨i, hi, t, ht, e1, e2⟩ | ⟨i, hi, e1, e2⟩ | ⟨j, hj, e1, e2⟩ |
      ⟨k, hk, e1, e2⟩ | ⟨k, hk, t, ht, e1, e2⟩ <;>
    first | omega | (simp only [pc, oP, oZ, oB, mc, oY] at *; omega)

/-- An in-run value's in-tuples come from takers. -/
lemma tail_of_b {b c : ℕ} (h1 : oB L ≤ b) (h2 : b ≤ oB L + L) (h : isEdge L c b) : c < L := by
  rcases h with ⟨i, hi, t, ht, e1, e2⟩ | ⟨i, hi, e1, e2⟩ | ⟨j, hj, e1, e2⟩ |
      ⟨k, hk, e1, e2⟩ | ⟨k, hk, t, ht, e1, e2⟩ <;>
    first | omega | (simp only [pc, oP, oZ, oB, mc, oY] at *; omega)

/-- The pinch's out-tuples go to its out-run. -/
lemma head_of_m {a c : ℕ} (ha : a = mc L) (h : isEdge L a c) : oY L ≤ c ∧ c < oY L + L := by
  rcases h with ⟨i, hi, t, ht, e1, e2⟩ | ⟨i, hi, e1, e2⟩ | ⟨j, hj, e1, e2⟩ |
      ⟨k, hk, e1, e2⟩ | ⟨k, hk, t, ht, e1, e2⟩ <;>
    first | omega | (simp only [pc, oP, oZ, oB, mc, oY] at *; omega)

/-- The pinch's in-tuples come from its in-run. -/
lemma tail_of_m {b c : ℕ} (hb : b = mc L) (h : isEdge L c b) :
    oB L ≤ c ∧ c < oB L + L + 1 := by
  rcases h with ⟨i, hi, t, ht, e1, e2⟩ | ⟨i, hi, e1, e2⟩ | ⟨j, hj, e1, e2⟩ |
      ⟨k, hk, e1, e2⟩ | ⟨k, hk, t, ht, e1, e2⟩ <;>
    first | omega | (simp only [pc, oP, oZ, oB, mc, oY] at *; omega)

/-- An out-run value's out-tuples go to its run of heads. -/
lemma head_of_y {a c : ℕ} (h1 : oY L ≤ a) (h2 : a < oY L + L) (h : isEdge L a c) :
    oZ L + (a - oY L) * (D L - 2) ≤ c ∧ c < oZ L + (a - oY L) * (D L - 2) + (D L - 1) := by
  rcases h with ⟨i, hi, t, ht, e1, e2⟩ | ⟨i, hi, e1, e2⟩ | ⟨j, hj, e1, e2⟩ |
      ⟨k, hk, e1, e2⟩ | ⟨k, hk, t, ht, e1, e2⟩
  · exfalso; simp only [pc, oP, oZ, oY] at *; omega
  · exfalso; simp only [oY] at *; omega
  · exfalso; simp only [oB, oY] at *; omega
  · exfalso; simp only [mc, oY] at *; omega
  · rw [e1, Nat.add_sub_cancel_left]
    omega

/-- An out-run value's in-tuple comes from the pinch. -/
lemma tail_of_y {b c : ℕ} (h1 : oY L ≤ b) (h2 : b < oY L + L) (h : isEdge L c b) :
    c = mc L := by
  rcases h with ⟨i, hi, t, ht, e1, e2⟩ | ⟨i, hi, e1, e2⟩ | ⟨j, hj, e1, e2⟩ |
      ⟨k, hk, e1, e2⟩ | ⟨k, hk, t, ht, e1, e2⟩ <;>
    first | omega | (simp only [pc, oP, oZ, oB, mc, oY] at *; omega)

/-- The out-run's heads have no out-tuples. -/
lemma not_edge_z {a c : ℕ} (h1 : oZ L ≤ a) (h2 : a < oP L) : ¬ isEdge L a c := by
  intro h
  rcases h with ⟨i, hi, t, ht, e1, e2⟩ | ⟨i, hi, e1, e2⟩ | ⟨j, hj, e1, e2⟩ |
      ⟨k, hk, e1, e2⟩ | ⟨k, hk, t, ht, e1, e2⟩ <;>
    (simp only [pc, oZ, oB, mc, oY] at *; omega)

/-- The heads' in-tuples come from the out-run. -/
lemma tail_of_z {b c : ℕ} (h1 : oZ L ≤ b) (h : isEdge L c b) : oY L ≤ c ∧ c < oY L + L := by
  rcases h with ⟨i, hi, t, ht, e1, e2⟩ | ⟨i, hi, e1, e2⟩ | ⟨j, hj, e1, e2⟩ |
      ⟨k, hk, e1, e2⟩ | ⟨k, hk, t, ht, e1, e2⟩ <;>
    first | omega | (simp only [pc, oP, oZ, oB, mc, oY] at *; omega)

/-- A padding value's out-tuples all go to one taker. -/
lemma head_of_pc {a c c' : ℕ} (ha : oP L ≤ a) (h : isEdge L a c) (h' : isEdge L a c') :
    c = c' := by
  rcases h with ⟨i, hi, t, ht, e1, e2⟩ | ⟨i, hi, e1, e2⟩ | ⟨j, hj, e1, e2⟩ |
      ⟨k, hk, e1, e2⟩ | ⟨k, hk, t, ht, e1, e2⟩
  · rcases h' with ⟨i', hi', t', ht', e1', e2'⟩ | ⟨i', hi', e1', e2'⟩ | ⟨j', hj', e1', e2'⟩ |
        ⟨k', hk', e1', e2'⟩ | ⟨k', hk', t', ht', e1', e2'⟩
    · rw [e2, e2']
      exact pc_inj ht ht' (e1.symm.trans e1')
    all_goals (exfalso; simp only [oP, oZ, oB, mc, oY] at ha e1'; omega)
  all_goals (exfalso; simp only [oP, oZ, oB, mc, oY] at ha e1; omega)

/-! ### The chain graph and its degree order -/

/-- The pinch family's tuples, as pairs of values. -/
noncomputable def edges (L : ℕ) : Finset (Fin (n L) × Fin (n L)) := by
  classical
  exact Finset.univ.filter (fun e => isEdge L e.1.val e.2.val)

lemma mem_edges {e : Fin (n L) × Fin (n L)} : e ∈ edges L ↔ isEdge L e.1.val e.2.val := by
  classical
  unfold edges
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- The pinch family as a chain graph on `Fin (n L)`: each relation one chain, so `w = 1`. -/
noncomputable def graph (L : ℕ) : ChainGraph (Fin (n L)) (Fin 5) 1 where
  E := edges L
  rel e := relOf L e.1.val
  chainOf _ := 0
  isChain := by
    intro r c a ha b hb
    rw [Finset.mem_filter] at ha hb
    exact cmp_of_edge (mem_edges.mp ha.1) (mem_edges.mp hb.1) (ha.2.1.trans hb.2.1.symm)
  rel_out := by
    intro e _ e' _ h
    rw [h]
  rel_in := by
    intro e he e' he' h
    have h2 := mem_edges.mp he'
    rw [← h] at h2
    exact relOf_tail (mem_edges.mp he) h2
  pass := edges L
  pass_subset := Finset.Subset.refl _

lemma mem_E {e : Fin (n L) × Fin (n L)} : e ∈ (graph L).E ↔ isEdge L e.1.val e.2.val :=
  mem_edges

/-- The degree order: larger degree first, ties by code. -/
noncomputable def pos (L : ℕ) (x : Fin (n L)) : ℕ :=
  x.val + (2 * (graph L).E.card - (graph L).deg x) * n L

lemma pos_injective : Function.Injective (pos L) := by
  intro x y h
  have h1 : pos L x % n L = pos L y % n L := by rw [h]
  unfold pos at h1
  rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x.isLt,
    Nat.mod_eq_of_lt y.isLt] at h1
  exact Fin.ext h1

/-- The order is non-increasing in degree. -/
lemma deg_le_of_pos_lt {u v : Fin (n L)} (h : pos L u < pos L v) :
    (graph L).deg v ≤ (graph L).deg u := by
  by_contra hc
  have hc' : (graph L).deg u < (graph L).deg v := not_le.mp hc
  have hu := (graph L).deg_le_two_card u
  have hv := (graph L).deg_le_two_card v
  have h1 : 2 * (graph L).E.card - (graph L).deg v + 1 ≤
      2 * (graph L).E.card - (graph L).deg u := by
    omega
  have h2 := Nat.mul_le_mul_right (n L) h1
  rw [add_mul, one_mul] at h2
  have := v.isLt
  unfold pos at h
  omega

lemma not_pos_lt {u v : Fin (n L)} (h : (graph L).deg u < (graph L).deg v) :
    ¬ pos L u < pos L v :=
  fun h' => absurd (deg_le_of_pos_lt h') (not_le.mpr h)

/-- A tuple whose ends are `v` or of smaller degree than `v` is live when `v` is processed. -/
lemma live_of_ends {v : Fin (n L)} {e : Fin (n L) × Fin (n L)} (he : e ∈ (graph L).E)
    (h1 : e.1 = v ∨ (graph L).deg e.1 < (graph L).deg v)
    (h2 : e.2 = v ∨ (graph L).deg e.2 < (graph L).deg v) :
    e ∈ (graph L).live (pos L) v := by
  have key : ∀ x, (x = v ∨ (graph L).deg x < (graph L).deg v) → ¬ pos L x < pos L v := by
    intro x hx
    rcases hx with rfl | hx
    · exact lt_irrefl _
    · exact not_pos_lt hx
  rw [ChainGraph.mem_live]
  refine ⟨he, fun u hu hfat => ?_⟩
  rcases hfat with ⟨h, _⟩ | ⟨h, _⟩
  · rw [← h] at hu
    exact key _ h1 hu
  · rw [← h] at hu
    exact key _ h2 hu

/-! ### Degrees -/

lemma outdeg_le {x : Fin (n L)} (S : Finset ℕ) (h : ∀ c, isEdge L x.val c → c ∈ S) :
    (graph L).outdeg x ≤ S.card := by
  unfold ChainGraph.outdeg
  apply Finset.card_le_card_of_injOn (fun e : Fin (n L) × Fin (n L) => e.2.val)
  · intro e he
    have he' := Finset.mem_filter.mp (Finset.mem_coe.mp he)
    have hE := mem_E.mp he'.1
    rw [he'.2] at hE
    exact Finset.mem_coe.mpr (h _ hE)
  · intro e he e' he' hee
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp he')).2
    exact Prod.ext (h1.trans h2.symm) (Fin.ext hee)

lemma indeg_le {x : Fin (n L)} (S : Finset ℕ) (h : ∀ c, isEdge L c x.val → c ∈ S) :
    (graph L).indeg x ≤ S.card := by
  unfold ChainGraph.indeg
  apply Finset.card_le_card_of_injOn (fun e : Fin (n L) × Fin (n L) => e.1.val)
  · intro e he
    have he' := Finset.mem_filter.mp (Finset.mem_coe.mp he)
    have hE := mem_E.mp he'.1
    rw [he'.2] at hE
    exact Finset.mem_coe.mpr (h _ hE)
  · intro e he e' he' hee
    have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp he)).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp he')).2
    exact Prod.ext (Fin.ext hee) (h1.trans h2.symm)

/-- A taker has its two out-tuples and `D` padding in-tuples. -/
lemma deg_tk {x : Fin (n L)} (hx : x.val < L) : 2 * L + 2 ≤ (graph L).deg x := by
  have hb1 : oB L + x.val < n L := b_lt hx.le
  have hb2 : oB L + x.val + 1 < n L := by
    have := b_lt (L := L) (j := x.val + 1) (by omega)
    omega
  have hout : 2 ≤ (graph L).outdeg x := by
    unfold ChainGraph.outdeg
    have hne : (x, (⟨oB L + x.val, hb1⟩ : Fin (n L))) ≠ (x, ⟨oB L + x.val + 1, hb2⟩) := by
      intro h
      have h' : oB L + x.val = oB L + x.val + 1 :=
        congrArg (fun p : Fin (n L) × Fin (n L) => p.2.val) h
      omega
    calc 2 = ({(x, (⟨oB L + x.val, hb1⟩ : Fin (n L))), (x, ⟨oB L + x.val + 1, hb2⟩)} :
          Finset (Fin (n L) × Fin (n L))).card := (Finset.card_pair hne).symm
      _ ≤ _ := by
        apply Finset.card_le_card
        intro e he
        rw [Finset.mem_insert, Finset.mem_singleton] at he
        rw [Finset.mem_filter]
        rcases he with rfl | rfl
        · exact ⟨mem_E.mpr (edge_vb hx), rfl⟩
        · exact ⟨mem_E.mpr (edge_vb' hx), rfl⟩
  have hin : D L ≤ (graph L).indeg x := by
    unfold ChainGraph.indeg
    calc D L = (Finset.univ : Finset (Fin (D L))).card := by
          rw [Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := by
        apply Finset.card_le_card_of_injOn
          (fun t : Fin (D L) => ((⟨pc L x.val t.val, pc_lt hx t.isLt⟩ : Fin (n L)), x))
        · intro t _
          rw [Finset.mem_coe, Finset.mem_filter]
          exact ⟨mem_E.mpr (edge_pc hx t.isLt), rfl⟩
        · intro t _ t' _ h
          have h1 : pc L x.val t.val = pc L x.val t'.val :=
            congrArg (fun p : Fin (n L) × Fin (n L) => p.1.val) h
          unfold pc at h1
          exact Fin.ext (by omega)
  unfold ChainGraph.deg
  unfold D at hin
  omega

lemma deg_b {x : Fin (n L)} {j : ℕ} (hj : j ≤ L) (hx : x.val = oB L + j) :
    (graph L).deg x ≤ L + 1 := by
  have h1 : (graph L).outdeg x ≤ 1 :=
    (outdeg_le {mc L} (fun c hc => Finset.mem_singleton.mpr
      (head_of_b (by omega) (by omega) hc))).trans (Finset.card_singleton _).le
  have h2 : (graph L).indeg x ≤ L :=
    (indeg_le (Finset.range L) (fun c hc => Finset.mem_range.mpr
      (tail_of_b (by omega) (by omega) hc))).trans (Finset.card_range L).le
  unfold ChainGraph.deg
  omega

lemma deg_m {x : Fin (n L)} (hx : x.val = mc L) : (graph L).deg x ≤ 2 * L + 1 := by
  have h1 : (graph L).outdeg x ≤ L := by
    have := outdeg_le (x := x) (Finset.Ico (oY L) (oY L + L)) (fun c hc =>
      Finset.mem_Ico.mpr (head_of_m hx hc))
    rw [Nat.card_Ico] at this
    omega
  have h2 : (graph L).indeg x ≤ L + 1 := by
    have := indeg_le (x := x) (Finset.Ico (oB L) (oB L + L + 1)) (fun c hc =>
      Finset.mem_Ico.mpr (tail_of_m hx hc))
    rw [Nat.card_Ico] at this
    omega
  unfold ChainGraph.deg
  omega

lemma deg_y {x : Fin (n L)} {k : ℕ} (hk : k < L) (hx : x.val = oY L + k) :
    (graph L).deg x ≤ D L - 1 + 1 := by
  have h1 : (graph L).outdeg x ≤ D L - 1 := by
    have := outdeg_le (x := x)
      (Finset.Ico (oZ L + (x.val - oY L) * (D L - 2))
        (oZ L + (x.val - oY L) * (D L - 2) + (D L - 1)))
      (fun c hc => Finset.mem_Ico.mpr (head_of_y (by omega) (by omega) hc))
    rw [Nat.card_Ico] at this
    omega
  have h2 : (graph L).indeg x ≤ 1 :=
    (indeg_le {mc L} (fun c hc => Finset.mem_singleton.mpr
      (tail_of_y (by omega) (by omega) hc))).trans (Finset.card_singleton _).le
  unfold ChainGraph.deg
  omega

lemma deg_z {x : Fin (n L)} (h1 : oZ L ≤ x.val) (h2 : x.val < oP L) :
    (graph L).deg x ≤ L := by
  have ho : (graph L).outdeg x ≤ 0 :=
    (outdeg_le ∅ (fun c hc => absurd hc (not_edge_z h1 h2))).trans Finset.card_empty.le
  have hi : (graph L).indeg x ≤ L := by
    have := indeg_le (x := x) (Finset.Ico (oY L) (oY L + L)) (fun c hc =>
      Finset.mem_Ico.mpr (tail_of_z h1 hc))
    rw [Nat.card_Ico] at this
    omega
  unfold ChainGraph.deg
  omega

lemma deg_zk {x : Fin (n L)} {k t : ℕ} (hk : k < L) (ht : t < D L - 1)
    (hx : x.val = oZ L + k * (D L - 2) + t) : (graph L).deg x ≤ L :=
  deg_z (by omega) (by have := z_lt' hk ht; omega)

/-! ### The three-step frontier sum -/

/-- The taker `v i`. -/
def tv (i : Fin L) : Fin (n L) := ⟨i.val, tk_lt i.isLt⟩

/-- The out-run value `y k`. -/
def yv (k : Fin L) : Fin (n L) := ⟨oY L + k.val, y_lt k.isLt⟩

lemma tv_injective : Function.Injective (tv (L := L)) := by
  intro a b h
  have h1 : (tv a).val = (tv b).val := congrArg Fin.val h
  exact Fin.ext h1

lemma yv_injective : Function.Injective (yv (L := L)) := by
  intro a b h
  have h1 : oY L + a.val = oY L + b.val := congrArg Fin.val h
  exact Fin.ext (by omega)

/-- When taker `v i` is processed, every out-run value is three live steps away through `b i`
and the pinch, the first step fat at `v i`, and keeps its `D - 1` live out-tuples. -/
theorem S3_ge : L * (L * (D L - 1)) ≤ (graph L).S3 (pos L) := by
  have hlt : ∀ (i : Fin L) (x : Fin (n L)), (graph L).deg x ≤ 2 * L + 1 →
      (graph L).deg x < (graph L).deg (tv i) := by
    intro i x hx
    have := deg_tk (x := tv i) i.isLt
    omega
  have hdy : ∀ k : Fin L, (graph L).deg (yv k) ≤ 2 * L + 1 := by
    intro k
    have := deg_y (x := yv k) k.isLt rfl
    unfold D at this
    omega
  have hdm : (graph L).deg (⟨mc L, m_lt⟩ : Fin (n L)) ≤ 2 * L + 1 := deg_m rfl
  have hmem : ∀ i k : Fin L, yv k ∈ (graph L).FF3K (pos L) (tv i) := by
    intro i k
    have hb1 : oB L + i.val < n L := b_lt i.isLt.le
    have hb2 : oB L + i.val + 1 < n L := by
      have := b_lt (L := L) (j := i.val + 1) (by omega)
      omega
    have hdb : (graph L).deg (⟨oB L + i.val, hb1⟩ : Fin (n L)) ≤ 2 * L + 1 := by
      have := deg_b (x := ⟨oB L + i.val, hb1⟩) i.isLt.le rfl
      omega
    rw [ChainGraph.mem_FF3K]
    refine ⟨⟨oB L + i.val, hb1⟩, ⟨mc L, m_lt⟩, ?_, ?_, ?_, ?_⟩
    · exact live_of_ends (mem_E.mpr (edge_vb i.isLt)) (Or.inl rfl) (Or.inr (hlt i _ hdb))
    · refine ⟨(tv i, ⟨oB L + i.val + 1, hb2⟩), mem_E.mpr (edge_vb' i.isLt), rfl, ?_, rfl⟩
      intro h
      have h' : oB L + i.val + 1 = oB L + i.val := congrArg Fin.val h
      omega
    · exact live_of_ends (mem_E.mpr (edge_bm i.isLt.le)) (Or.inr (hlt i _ hdb))
        (Or.inr (hlt i _ hdm))
    · exact live_of_ends (mem_E.mpr (edge_my k.isLt)) (Or.inr (hlt i _ hdm))
        (Or.inr (hlt i _ (hdy k)))
  have hterm : ∀ i k : Fin L, D L - 1 ≤ (graph L).liveOut (pos L) (tv i) (yv k) := by
    intro i k
    unfold ChainGraph.liveOut
    calc D L - 1 = (Finset.univ : Finset (Fin (D L - 1))).card := by
          rw [Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := by
        apply Finset.card_le_card_of_injOn (fun t : Fin (D L - 1) =>
          (yv k, (⟨oZ L + k.val * (D L - 2) + t.val, z_lt k.isLt t.isLt⟩ : Fin (n L))))
        · intro t _
          have hdz : (graph L).deg
              (⟨oZ L + k.val * (D L - 2) + t.val, z_lt k.isLt t.isLt⟩ : Fin (n L)) ≤
                2 * L + 1 := by
            have := deg_zk (x := ⟨oZ L + k.val * (D L - 2) + t.val, z_lt k.isLt t.isLt⟩)
              k.isLt t.isLt rfl
            omega
          rw [Finset.mem_coe, Finset.mem_filter]
          exact ⟨live_of_ends (mem_E.mpr (edge_yz k.isLt t.isLt)) (Or.inr (hlt i _ (hdy k)))
            (Or.inr (hlt i _ hdz)), rfl⟩
        · intro t _ t' _ h
          have h1 : oZ L + k.val * (D L - 2) + t.val = oZ L + k.val * (D L - 2) + t'.val :=
            congrArg (fun p : Fin (n L) × Fin (n L) => p.2.val) h
          exact Fin.ext (by omega)
  unfold ChainGraph.S3
  calc L * (L * (D L - 1)) = ∑ _i : Fin L, ∑ _k : Fin L, (D L - 1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ ≤ ∑ i : Fin L, ∑ k : Fin L, (graph L).liveOut (pos L) (tv i) (yv k) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun k _ => hterm i k))
    _ = ∑ i : Fin L, ∑ y ∈ Finset.univ.image yv, (graph L).liveOut (pos L) (tv i) y := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_image (fun a _ b _ h => yv_injective h)]
    _ ≤ ∑ i : Fin L, ∑ y ∈ (graph L).FF3K (pos L) (tv i), (graph L).liveOut (pos L) (tv i) y := by
        refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum_of_subset ?_)
        intro y hy
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
        exact hmem i k
    _ = ∑ v ∈ Finset.univ.image tv, ∑ y ∈ (graph L).FF3K (pos L) v,
          (graph L).liveOut (pos L) v y := by
        rw [Finset.sum_image (fun a _ b _ h => tv_injective h)]
    _ ≤ ∑ v, ∑ y ∈ (graph L).FF3K (pos L) v, (graph L).liveOut (pos L) v y :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-! ### The number of tuples -/

/-- Out-degrees: two at a taker, `L` at the pinch, `D - 1` along the out-run, at most one
elsewhere. -/
lemma outdeg_bound (x : Fin (n L)) :
    (graph L).outdeg x ≤ 1 + (if x.val < L then 1 else 0) + (if x.val = mc L then L else 0) +
      (if oY L ≤ x.val ∧ x.val < oY L + L then D L - 1 else 0) := by
  rcases Nat.lt_or_ge x.val L with h0 | h0
  · have hb : (graph L).outdeg x ≤ 2 :=
      (outdeg_le {oB L + x.val, oB L + x.val + 1} (fun c hc => by
        rcases head_of_v h0 hc with h | h <;> simp [h])).trans Finset.card_le_two
    unfold mc oY
    split_ifs <;> omega
  rcases Nat.lt_or_ge x.val (2 * L + 1) with h1 | h1
  · have hb : (graph L).outdeg x ≤ 1 :=
      (outdeg_le {mc L} (fun c hc => Finset.mem_singleton.mpr
        (head_of_b (by unfold oB; omega) (by unfold oB; omega) hc))).trans
        (Finset.card_singleton _).le
    unfold mc oY
    split_ifs <;> omega
  rcases Nat.lt_or_ge x.val (2 * L + 2) with h2 | h2
  · have hx : x.val = mc L := by unfold mc; omega
    have hb : (graph L).outdeg x ≤ L := by
      have := outdeg_le (x := x) (Finset.Ico (oY L) (oY L + L)) (fun c hc =>
        Finset.mem_Ico.mpr (head_of_m hx hc))
      rw [Nat.card_Ico] at this
      omega
    unfold mc oY
    split_ifs <;> omega
  rcases Nat.lt_or_ge x.val (3 * L + 2) with h3 | h3
  · have hb : (graph L).outdeg x ≤ D L - 1 := by
      have := outdeg_le (x := x)
        (Finset.Ico (oZ L + (x.val - oY L) * (D L - 2))
          (oZ L + (x.val - oY L) * (D L - 2) + (D L - 1)))
        (fun c hc => Finset.mem_Ico.mpr
          (head_of_y (by unfold oY; omega) (by unfold oY; omega) hc))
      rw [Nat.card_Ico] at this
      omega
    unfold mc oY
    split_ifs <;> omega
  rcases Nat.lt_or_ge x.val (oP L) with h4 | h4
  · have hb : (graph L).outdeg x ≤ 0 :=
      (outdeg_le ∅ (fun c hc => absurd hc (not_edge_z (by unfold oZ; omega) h4))).trans
        Finset.card_empty.le
    omega
  · have hb : (graph L).outdeg x ≤ 1 := by
      unfold ChainGraph.outdeg
      apply Finset.card_le_one.mpr
      intro e he e' he'
      have h1' := Finset.mem_filter.mp he
      have h2' := Finset.mem_filter.mp he'
      have hE := mem_E.mp h1'.1
      have hE' := mem_E.mp h2'.1
      rw [h1'.2] at hE
      rw [h2'.2] at hE'
      exact Prod.ext (h1'.2.trans h2'.2.symm) (Fin.ext (head_of_pc h4 hE hE'))
    omega

lemma card_univ_filter_le {p : Fin (n L) → Prop} [DecidablePred p] (S : Finset ℕ)
    (h : ∀ x, p x → x.val ∈ S) : (Finset.univ.filter p).card ≤ S.card := by
  apply Finset.card_le_card_of_injOn (fun x : Fin (n L) => x.val)
  · intro x hx
    exact Finset.mem_coe.mpr (h x (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2)
  · intro x _ y _ hxy
    exact Fin.ext hxy

lemma sum_ite_const_le {p : Fin (n L) → Prop} [DecidablePred p] (c m : ℕ)
    (hm : (Finset.univ.filter p).card ≤ m) : ∑ x, (if p x then c else 0) ≤ m * c := by
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right c hm

/-- The pinch family has at most `n + 2 L + L (D - 1)` tuples. -/
theorem card_E_le : (graph L).E.card ≤ n L + L + L + L * (D L - 1) := by
  have e1 : ∑ _x : Fin (n L), 1 = n L := by simp
  have e2 : ∑ x : Fin (n L), (if x.val < L then 1 else 0) ≤ L * 1 :=
    sum_ite_const_le 1 L ((card_univ_filter_le (p := fun x : Fin (n L) => x.val < L)
      (Finset.range L) (fun x hx => Finset.mem_range.mpr hx)).trans (Finset.card_range L).le)
  have e3 : ∑ x : Fin (n L), (if x.val = mc L then L else 0) ≤ 1 * L :=
    sum_ite_const_le L 1 ((card_univ_filter_le (p := fun x : Fin (n L) => x.val = mc L)
      {mc L} (fun x hx => Finset.mem_singleton.mpr hx)).trans (Finset.card_singleton _).le)
  have e4 : ∑ x : Fin (n L), (if oY L ≤ x.val ∧ x.val < oY L + L then D L - 1 else 0) ≤
      L * (D L - 1) := by
    apply sum_ite_const_le
    have := card_univ_filter_le (p := fun x : Fin (n L) => oY L ≤ x.val ∧ x.val < oY L + L)
      (Finset.Ico (oY L) (oY L + L)) (fun x hx => Finset.mem_Ico.mpr hx)
    rw [Nat.card_Ico] at this
    omega
  rw [← (graph L).sum_outdeg]
  calc ∑ x, (graph L).outdeg x
      ≤ ∑ x : Fin (n L), (1 + (if x.val < L then 1 else 0) + (if x.val = mc L then L else 0) +
          (if oY L ≤ x.val ∧ x.val < oY L + L then D L - 1 else 0)) :=
        Finset.sum_le_sum (fun x _ => outdeg_bound x)
    _ ≤ n L + L + L + L * (D L - 1) := by
        simp only [Finset.sum_add_distrib]
        omega

/-! ### No linear bound -/

/-- The domains of the pinch family's values in `ZMod k`. -/
def domZ (k L : ℕ) (x : Fin (n L)) : ZMod k := (domOf L x.val : ZMod k)

/-- The three-step frontier sum has no linear bound: for every `C` a pinch family, over its
degree order and with the domains of a `k`-cycle, has `S3 > C N` at width one. -/
theorem S3_not_linear {k : ℕ} (hk : 6 ≤ k) (C : ℕ) :
    ∃ L, ∃ dom : Fin (n L) → ZMod k,
      Function.Injective (pos L) ∧
      (∀ u v, pos L u < pos L v → (graph L).deg v ≤ (graph L).deg u) ∧
      (∀ e ∈ (graph L).E, dom e.2 = dom e.1 + 1) ∧
      (∀ e ∈ (graph L).E, ∀ e' ∈ (graph L).E, dom e.1 = dom e'.1 →
        (graph L).rel e = (graph L).rel e') ∧
      C * (graph L).E.card < (graph L).S3 (pos L) := by
  obtain ⟨L, hL⟩ : ∃ L, L = 4 * C + 3 := ⟨_, rfl⟩
  refine ⟨L, domZ k L, pos_injective, fun u v h => deg_le_of_pos_lt h, ?_, ?_, ?_⟩
  · intro e he
    unfold domZ
    rw [domOf_succ (mem_E.mp he), Nat.cast_succ]
  · intro e _ e' _ h
    unfold domZ at h
    have h1 := (ZMod.natCast_eq_natCast_iff' _ _ k).mp h
    have h2 := domOf_le L e.1.val
    have h3 := domOf_le L e'.1.val
    rw [Nat.mod_eq_of_lt (show domOf L e.1.val < k by omega),
      Nat.mod_eq_of_lt (show domOf L e'.1.val < k by omega)] at h1
    exact relOf_of_domOf h1
  · have hS := S3_ge (L := L)
    have hE := card_E_le (L := L)
    have hD : D L = 2 * L := rfl
    have hn : n L = 3 * L + 2 + L * (D L - 2) + 1 + L * D L := rfl
    have hq1 : L * D L = 2 * (L * L) := by rw [hD]; ring
    have hq2 : L * (D L - 2) ≤ L * D L := Nat.mul_le_mul_left L (Nat.sub_le _ _)
    have hq3 : L * (D L - 1) ≤ L * D L := Nat.mul_le_mul_left L (Nat.sub_le _ _)
    have hq4 : 3 * L ≤ L * L := Nat.mul_le_mul_right L (by omega)
    have hE8 : (graph L).E.card ≤ 8 * (L * L) := by omega
    have hD1 : D L - 1 = 8 * C + 5 := by omega
    have hq0 : 0 < L * L := Nat.mul_pos (by omega) (by omega)
    have hS' : L * L * (8 * C + 5) ≤ (graph L).S3 (pos L) := by
      rw [← hD1, mul_assoc]
      exact hS
    have hring : C * (8 * (L * L)) + 5 * (L * L) = L * L * (8 * C + 5) := by ring
    calc C * (graph L).E.card ≤ C * (8 * (L * L)) := Nat.mul_le_mul_left C hE8
      _ < L * L * (8 * C + 5) := by omega
      _ ≤ (graph L).S3 (pos L) := hS'

end Pinch

end BaseMonoidLattice
