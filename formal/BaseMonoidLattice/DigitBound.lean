/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.DigitFamily
public import BaseMonoidLattice.BalancedSplit

/-!
# Every factorized value of the digit family's cycles is large

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^ceil((k-2)/2)`. The digit family attains the exponent at every `k ≥ 2` and `w ≥ 1`.

Free coefficients `f` below `w`, one per digit and one more when `k` is odd, give a cycle from
every start number at least `R` from both ends (`coefFree`, `pre`, `mkCyc`, `mkCyc_mem`):
position `i < k / 2` takes `f i`, position `k / 2 + i` takes `-(f i + f (k / 2))`, and the odd
position `f (k / 2)`, so a cycle's shifts sum to zero (`pre_k`) and never take its number more
than `R` from its start (`abs_pre_le`). Distinct starts or free coefficients give distinct cycles
(`mkCyc_injOn`), so the cycles number at least `(Q - 2 R) w^ceil(k/2)` (`card_cyc_ge`), while the
tuples number at most `2 k w Q` (`card_edges_le`) and at least `Q - 2 R` (`card_edges_ge`).

In a valid value of the cycles each cycle splits at a product subterm into two factor parts and a
context, each of at most `k / 2` tuples (`FVal.exists_split`). A second cycle splitting at the same
subterm is reached from the first in three swaps, each keeping all but `k / 2` positions
(`eq_of_split`), so it is the first (`eq_of_shared`) and the cycles number at most the subterms
(`card_cyc_le_size`). Together, once `Q ≥ 4 R`: `N w^ceil((k-2)/2) ≤ 4 k size` (`size_ge`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace Digit

/-- Three swaps of split parts, each keeping at least `k - h` members, carry one member of `E` to
another that splits with the same two factors. -/
lemma eq_of_split {X : Type*} [DecidableEq X] {E Sa Sb : Finset (Finset X)} {k h : ℕ}
    (hkh : k ≤ 2 * h + 1) (hcard : ∀ Z ∈ E, Z.card = k)
    (hshare : ∀ Z ∈ E, ∀ Z' ∈ E, ∀ D : Finset X, D ⊆ Z → D ⊆ Z' → k ≤ D.card + h → Z = Z')
    {T1 T2 a1 b1 c1 a2 b2 c2 : Finset X} (hT1E : T1 ∈ E) (hT2E : T2 ∈ E)
    (hT1 : T1 = a1 ∪ b1 ∪ c1) (hT2 : T2 = a2 ∪ b2 ∪ c2) (ha2 : a2 ∈ Sa) (hb1 : b1 ∈ Sb)
    (hb2 : b2 ∈ Sb) (ha1c : a1.card ≤ h) (hb1c : b1.card ≤ h) (hc2c : c2.card + h < T2.card)
    (hsub1 : ∀ A' ∈ Sa, ∀ B' ∈ Sb, A' ∪ B' ∪ c1 ∈ E) : T1 = T2 := by
  have hZ1 : a2 ∪ b1 ∪ c1 ∈ E := hsub1 a2 ha2 b1 hb1
  have hZ2 : a2 ∪ b2 ∪ c1 ∈ E := hsub1 a2 ha2 b2 hb2
  have e1 : T1 = a2 ∪ b1 ∪ c1 := by
    refine hshare T1 hT1E _ hZ1 (b1 ∪ c1) ?_ ?_ ?_
    · rw [hT1]
      intro x hx
      simp only [mem_union] at hx ⊢
      tauto
    · intro x hx
      simp only [mem_union] at hx ⊢
      tauto
    · have h1 := hcard T1 hT1E
      rw [hT1, union_assoc] at h1
      have := card_union_le a1 (b1 ∪ c1)
      omega
  have e2 : a2 ∪ b1 ∪ c1 = a2 ∪ b2 ∪ c1 := by
    refine hshare _ hZ1 _ hZ2 (a2 ∪ c1) ?_ ?_ ?_
    · intro x hx
      simp only [mem_union] at hx ⊢
      tauto
    · intro x hx
      simp only [mem_union] at hx ⊢
      tauto
    · have h1 := hcard _ hZ1
      have hs : a2 ∪ b1 ∪ c1 ⊆ (a2 ∪ c1) ∪ b1 := by
        intro x hx
        simp only [mem_union] at hx ⊢
        tauto
      have := card_le_card hs
      have := card_union_le (a2 ∪ c1) b1
      omega
  have e3 : a2 ∪ b2 ∪ c1 = T2 := by
    refine hshare _ hZ2 _ hT2E (a2 ∪ b2) ?_ ?_ ?_
    · intro x hx
      simp only [mem_union] at hx ⊢
      tauto
    · rw [hT2]
      intro x hx
      simp only [mem_union] at hx ⊢
      tauto
    · have h1 := hcard T2 hT2E
      have h2 := hc2c
      rw [hT2] at h1 h2
      have := card_union_le (a2 ∪ b2) c2
      omega
  rw [e1, e2, e3]

variable {k w Q : ℕ}

/-- The free coefficient at index `l`, `0` past the last. -/
def fv (f : Fin (k - k / 2) → ℕ) (l : ℕ) : ℤ := if h : l < k - k / 2 then (f ⟨l, h⟩ : ℤ) else 0

/-- The coefficient the free coefficients give position `i`: `f i` below `k / 2`, then
`-(f (i - k / 2) + f (k / 2))` below `2 (k / 2)`, then `f (k / 2)`, which is `0` for even `k`. -/
def coefFree (f : Fin (k - k / 2) → ℕ) (i : ℕ) : ℤ :=
  if i < k / 2 then fv f i
  else if i < 2 * (k / 2) then -(fv f (i - k / 2) + fv f (k / 2))
  else fv f (k / 2)

variable (w) in
/-- The shifts' running sum over the first `n` positions. -/
def pre (f : Fin (k - k / 2) → ℕ) (n : ℕ) : ℤ := ∑ i ∈ range n, coefFree f i * unit k w i

variable (k w) in
/-- How far a cycle's number can stray from its start: `2 k w (1 + 4 w + ... + (4 w)^(k/2-1))`. -/
def R : ℕ := k * (2 * w) * ∑ l ∈ range (k / 2), (4 * w) ^ l

lemma one_le_R (hk : 2 ≤ k) (hw : 1 ≤ w) : 1 ≤ R k w := by
  unfold R
  have hs : 1 ≤ ∑ l ∈ range (k / 2), (4 * w) ^ l := by
    calc 1 = (4 * w) ^ 0 := by rw [pow_zero]
      _ ≤ ∑ l ∈ range (k / 2), (4 * w) ^ l :=
        single_le_sum (f := fun l => (4 * w) ^ l) (fun _ _ => Nat.zero_le _)
          (mem_range.mpr (by omega))
  have h1 : 1 ≤ k * (2 * w) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  calc 1 = 1 * 1 := rfl
    _ ≤ k * (2 * w) * ∑ l ∈ range (k / 2), (4 * w) ^ l := Nat.mul_le_mul h1 hs

lemma sum_range_split (g : ℕ → ℤ) : ∑ i ∈ range k, g i = ∑ i ∈ range (k / 2), g i +
    ∑ i ∈ range (k / 2), g (k / 2 + i) + ∑ i ∈ range (k - 2 * (k / 2)), g (2 * (k / 2) + i) := by
  have hk : k = k / 2 + k / 2 + (k - 2 * (k / 2)) := by omega
  conv_lhs => rw [hk]
  rw [Finset.sum_range_add, Finset.sum_range_add, two_mul]

/-- A whole cycle's shifts sum to zero. -/
lemma pre_k (f : Fin (k - k / 2) → ℕ) : pre w f k = 0 := by
  unfold pre
  rw [sum_range_split (fun i => coefFree f i * unit k w i)]
  have b1 : ∑ i ∈ range (k / 2), coefFree f i * unit k w i =
      ∑ i ∈ range (k / 2), fv f i * (4 * w : ℤ) ^ i := by
    refine sum_congr rfl (fun i hi => ?_)
    have hi' := mem_range.mp hi
    unfold coefFree unit dig
    simp only [hi', ↓reduceIte, show i < 2 * (k / 2) by omega]
  have b2 : ∑ i ∈ range (k / 2), coefFree f (k / 2 + i) * unit k w (k / 2 + i) =
      ∑ i ∈ range (k / 2), -(fv f i + fv f (k / 2)) * (4 * w : ℤ) ^ i := by
    refine sum_congr rfl (fun i hi => ?_)
    have hi' := mem_range.mp hi
    unfold coefFree unit dig
    simp only [show ¬ (k / 2 + i < k / 2) by omega, show k / 2 + i < 2 * (k / 2) by omega,
      ↓reduceIte, Nat.add_sub_cancel_left]
  have b3 : ∑ i ∈ range (k - 2 * (k / 2)), coefFree f (2 * (k / 2) + i) *
      unit k w (2 * (k / 2) + i) =
      ((k - 2 * (k / 2) : ℕ) : ℤ) * (fv f (k / 2) * ∑ l ∈ range (k / 2), (4 * w : ℤ) ^ l) := by
    rw [sum_congr rfl (g := fun _ => fv f (k / 2) * ∑ l ∈ range (k / 2), (4 * w : ℤ) ^ l) ?_]
    · rw [sum_const, card_range, nsmul_eq_mul]
    · intro i _
      unfold coefFree unit
      simp only [show ¬ (2 * (k / 2) + i < k / 2) by omega,
        show ¬ (2 * (k / 2) + i < 2 * (k / 2)) by omega, ↓reduceIte]
  rw [b1, b2, b3]
  have hneg : ∑ i ∈ range (k / 2), -(fv f i + fv f (k / 2)) * (4 * w : ℤ) ^ i =
      -(∑ i ∈ range (k / 2), fv f i * (4 * w : ℤ) ^ i) -
        fv f (k / 2) * ∑ l ∈ range (k / 2), (4 * w : ℤ) ^ l := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact sum_congr rfl (fun i _ => by ring)
  rw [hneg]
  rcases Nat.lt_or_ge (k / 2) (k - k / 2) with hodd | heven
  · have h1 : k - 2 * (k / 2) = 1 := by omega
    rw [h1]
    push_cast
    ring
  · have h0 : fv f (k / 2) = 0 := by
      unfold fv
      simp only [show ¬ (k / 2 < k - k / 2) by omega, ↓reduceDIte]
    have h1 : k - 2 * (k / 2) = 0 := by omega
    rw [h0, h1]
    push_cast
    ring

lemma fv_nonneg (f : Fin (k - k / 2) → ℕ) (l : ℕ) : 0 ≤ fv f l := by
  unfold fv
  split_ifs
  · exact Nat.cast_nonneg _
  · exact le_refl 0

lemma fv_lt (hw : 1 ≤ w) {f : Fin (k - k / 2) → ℕ} (hf : ∀ l, f l < w) (l : ℕ) :
    fv f l < w := by
  unfold fv
  split_ifs
  · exact_mod_cast hf _
  · exact_mod_cast (show 0 < w by omega)

lemma coefFree_mem (hw : 1 ≤ w) {f : Fin (k - k / 2) → ℕ} (hf : ∀ l, f l < w) (i : ℕ) :
    coefFree f i ∈ coefs k w i := by
  have h1 := fv_lt hw hf (i - k / 2)
  have h2 := fv_lt hw hf (k / 2)
  have h3 := fv_nonneg f (i - k / 2)
  have h4 := fv_nonneg f (k / 2)
  unfold coefFree coefs
  split_ifs <;>
    first
    | (exfalso; omega)
    | (rw [mem_Ico]; exact ⟨fv_nonneg _ _, fv_lt hw hf _⟩)
    | (rw [mem_Ioc]; constructor <;> linarith)

lemma unit_le (i : ℕ) : unit k w i ≤ ∑ l ∈ range (k / 2), (4 * w : ℤ) ^ l := by
  unfold unit
  split_ifs with h
  · exact single_le_sum (f := fun l => (4 * w : ℤ) ^ l) (fun _ _ => by positivity)
      (mem_range.mpr (dig_lt h))
  · exact le_refl _

/-- A cycle's number never strays more than `R` from its start. -/
lemma abs_pre_le (hk : 2 ≤ k) (hw : 1 ≤ w) {f : Fin (k - k / 2) → ℕ} (hf : ∀ l, f l < w)
    {n : ℕ} (hn : n ≤ k) : |pre w f n| ≤ (R k w : ℤ) := by
  unfold pre R
  push_cast
  calc |∑ i ∈ range n, coefFree f i * unit k w i|
      ≤ ∑ i ∈ range n, |coefFree f i * unit k w i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ range n, (2 * w : ℤ) * ∑ l ∈ range (k / 2), (4 * w : ℤ) ^ l := by
        refine sum_le_sum (fun i _ => ?_)
        rw [abs_mul, abs_of_pos (unit_pos hk hw i)]
        have hc : |coefFree f i| ≤ 2 * w := by
          have := natAbs_lt (coefFree_mem hw hf i)
          rw [Int.abs_eq_natAbs]
          exact_mod_cast this.le
        exact mul_le_mul hc (unit_le i) (unit_pos hk hw i).le (by positivity)
    _ = n * ((2 * w : ℤ) * ∑ l ∈ range (k / 2), (4 * w : ℤ) ^ l) := by
        rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ k * ((2 * w : ℤ) * ∑ l ∈ range (k / 2), (4 * w : ℤ) ^ l) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
    _ = k * (2 * w) * ∑ l ∈ range (k / 2), (4 * w : ℤ) ^ l := by ring

section Cycles

variable [NeZero k]

variable (w) in
/-- The cycle from start number `x0` with free coefficients `f`, its numbers clamped below `Q`. -/
def mkCyc (hQ : 1 ≤ Q) (x0 : ℕ) (f : Fin (k - k / 2) → ℕ) (j : ZMod k) : Fin (k * Q) :=
  ⟨j.val * Q + min ((x0 : ℤ) + pre w f j.val).toNat (Q - 1), by
    have h1 := ZMod.val_lt j
    have h2 : (j.val + 1) * Q ≤ k * Q := Nat.mul_le_mul_right Q h1
    rw [add_mul, one_mul] at h2
    have h3 := min_le_right (((x0 : ℤ) + pre w f j.val).toNat) (Q - 1)
    omega⟩

lemma mkCyc_div (hQ : 1 ≤ Q) (x0 : ℕ) (f : Fin (k - k / 2) → ℕ) (j : ZMod k) :
    (mkCyc w hQ x0 f j).val / Q = j.val := by
  have h3 := min_le_right (((x0 : ℤ) + pre w f j.val).toNat) (Q - 1)
  change (j.val * Q + min ((x0 : ℤ) + pre w f j.val).toNat (Q - 1)) / Q = j.val
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]

lemma mkCyc_num (hk : 2 ≤ k) (hw : 1 ≤ w) (hQ : 1 ≤ Q) {x0 : ℕ}
    (hx0 : R k w ≤ x0 ∧ x0 + R k w < Q) {f : Fin (k - k / 2) → ℕ} (hf : ∀ l, f l < w)
    (j : ZMod k) : (((mkCyc w hQ x0 f j).val % Q : ℕ) : ℤ) = x0 + pre w f j.val := by
  have hb := abs_pre_le hk hw hf (ZMod.val_lt j).le
  rw [abs_le] at hb
  have hR : (R k w : ℤ) ≤ x0 := by exact_mod_cast hx0.1
  have hQ' : (x0 : ℤ) + R k w < Q := by exact_mod_cast hx0.2
  have h0 : 0 ≤ (x0 : ℤ) + pre w f j.val := by linarith
  have hle : ((x0 : ℤ) + pre w f j.val).toNat ≤ Q - 1 := by
    rw [Int.toNat_le]
    push_cast [show 1 ≤ Q from hQ]
    linarith
  change (((j.val * Q + min ((x0 : ℤ) + pre w f j.val).toNat (Q - 1)) % Q : ℕ) : ℤ) = _
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, min_eq_left hle,
    Nat.mod_eq_of_lt (by omega), Int.toNat_of_nonneg h0]

lemma val_succ (i : ZMod k) : (i + 1).val = (i.val + 1) % k := by
  have := val_add_natCast i 1
  rwa [Nat.cast_one] at this

lemma pre_succ (f : Fin (k - k / 2) → ℕ) (i : ZMod k) :
    pre w f (i + 1).val = pre w f i.val + coefFree f i.val * unit k w i.val := by
  rw [val_succ]
  have hi := ZMod.val_lt i
  by_cases h : i.val + 1 < k
  · rw [Nat.mod_eq_of_lt h]
    unfold pre
    rw [Finset.sum_range_succ]
  · have hk : i.val + 1 = k := by omega
    rw [hk, Nat.mod_self]
    have h0 : pre w f 0 = 0 := by
      unfold pre
      rw [Finset.sum_range_zero]
    have hk' : pre w f (i.val + 1) = 0 := by rw [hk]; exact pre_k f
    unfold pre at hk' ⊢
    rw [Finset.sum_range_succ] at hk'
    rw [Finset.sum_range_zero, hk']

lemma mkCyc_step (hk : 2 ≤ k) (hw : 1 ≤ w) (hQ : 1 ≤ Q) {x0 : ℕ}
    (hx0 : R k w ≤ x0 ∧ x0 + R k w < Q) {f : Fin (k - k / 2) → ℕ} (hf : ∀ l, f l < w)
    (i : ZMod k) :
    (((mkCyc w hQ x0 f (i + 1)).val % Q : ℕ) : ℤ) = (((mkCyc w hQ x0 f i).val % Q : ℕ) : ℤ) +
      coefFree f i.val * unit k w ((mkCyc w hQ x0 f i).val / Q) := by
  rw [mkCyc_num hk hw hQ hx0 hf, mkCyc_num hk hw hQ hx0 hf, mkCyc_div, pre_succ]
  ring

lemma mkCyc_mem (hk : 2 ≤ k) (hw : 1 ≤ w) (hQ : 1 ≤ Q) {x0 : ℕ}
    (hx0 : R k w ≤ x0 ∧ x0 + R k w < Q) {f : Fin (k - k / 2) → ℕ} (hf : ∀ l, f l < w) :
    mkCyc w hQ x0 f ∈ cyc (k := k) (w := w) (Q := Q) := by
  classical
  refine mem_filter.mpr ⟨mem_univ _, ?_, fun i => ?_⟩
  · unfold domD
    rw [mkCyc_div, ZMod.val_zero, Nat.cast_zero]
  · refine mem_edges.mpr ⟨?_, coefFree f i.val, ?_, mkCyc_step hk hw hQ hx0 hf i⟩
    · rw [mkCyc_div, mkCyc_div, val_succ]
    · rw [mkCyc_div]
      exact coefFree_mem hw hf _

lemma cc_mkCyc (hk : 2 ≤ k) (hw : 1 ≤ w) (hQ : 1 ≤ Q) {x0 : ℕ}
    (hx0 : R k w ≤ x0 ∧ x0 + R k w < Q) {f : Fin (k - k / 2) → ℕ} (hf : ∀ l, f l < w)
    (i : ZMod k) : cc (w := w) (mkCyc w hQ x0 f) i = coefFree f i.val :=
  coefOf_eq hk hw (mkCyc_step hk hw hQ hx0 hf i)

omit [NeZero k] in
/-- The free coefficients are read off the cycle's coefficients. -/
lemma eq_of_coefFree (hk : 2 ≤ k) {f f' : Fin (k - k / 2) → ℕ}
    (h : ∀ i : ZMod k, coefFree f i.val = coefFree f' i.val) : f = f' := by
  funext l
  have hl := l.isLt
  by_cases hlt : l.val < k / 2
  · have := h (l.val : ZMod k)
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at this
    unfold coefFree fv at this
    simp only [hlt, ↓reduceIte, l.isLt, ↓reduceDIte, Fin.eta, Nat.cast_inj] at this
    exact this
  · have hl2 : l.val = k / 2 := by omega
    have := h ((2 * (k / 2) : ℕ) : ZMod k)
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at this
    unfold coefFree fv at this
    simp only [show ¬ (2 * (k / 2) < k / 2) by omega, show ¬ (2 * (k / 2) < 2 * (k / 2)) by omega,
      ↓reduceIte, show k / 2 < k - k / 2 by omega, ↓reduceDIte, Nat.cast_inj] at this
    have e : (⟨k / 2, by omega⟩ : Fin (k - k / 2)) = l := Fin.ext hl2.symm
    rw [e] at this
    exact this

variable (k w Q) in
/-- The parameters of the counted cycles: a start number at least `R` from both ends, and free
coefficients below `w`. -/
noncomputable def params : Finset (ℕ × (Fin (k - k / 2) → ℕ)) :=
  Ico (R k w) (Q - R k w) ×ˢ Fintype.piFinset (fun _ => range w)

omit [NeZero k] in
lemma mem_params {p : ℕ × (Fin (k - k / 2) → ℕ)} (hp : p ∈ params k w Q) :
    (R k w ≤ p.1 ∧ p.1 + R k w < Q) ∧ ∀ l, p.2 l < w := by
  rw [params, mem_product, mem_Ico, Fintype.mem_piFinset] at hp
  exact ⟨⟨hp.1.1, by omega⟩, fun l => mem_range.mp (hp.2 l)⟩

lemma mkCyc_injOn (hk : 2 ≤ k) (hw : 1 ≤ w) (hQ : 1 ≤ Q) :
    Set.InjOn (fun p : ℕ × (Fin (k - k / 2) → ℕ) => mkCyc w hQ p.1 p.2)
      (params k w Q : Set (ℕ × (Fin (k - k / 2) → ℕ))) := by
  intro p hp p' hp' h
  have h' : mkCyc w hQ p.1 p.2 = mkCyc w hQ p'.1 p'.2 := h
  obtain ⟨hx0, hf⟩ := mem_params (mem_coe.mp hp)
  obtain ⟨hx0', hf'⟩ := mem_params (mem_coe.mp hp')
  have h1 : p.1 = p'.1 := by
    have e := congrArg (fun x : ZMod k → Fin (k * Q) => (((x 0).val % Q : ℕ) : ℤ)) h'
    rw [mkCyc_num hk hw hQ hx0 hf, mkCyc_num hk hw hQ hx0' hf', ZMod.val_zero] at e
    unfold pre at e
    simp only [Finset.sum_range_zero, add_zero] at e
    exact_mod_cast e
  have h2 : p.2 = p'.2 := by
    apply eq_of_coefFree hk
    intro i
    rw [← cc_mkCyc hk hw hQ hx0 hf, ← cc_mkCyc hk hw hQ hx0' hf', h']
  exact Prod.ext h1 h2

/-- The cycles number at least `(Q - 2 R) w^ceil(k/2)`. -/
theorem card_cyc_ge (hk : 2 ≤ k) (hw : 1 ≤ w) (hQ : 4 * R k w ≤ Q) :
    (Q - 2 * R k w) * w ^ (k - k / 2) ≤ (cyc (k := k) (w := w) (Q := Q)).card := by
  have hQ1 : 1 ≤ Q := by have := one_le_R hk hw; omega
  have hc := card_le_card_of_injOn (fun p : ℕ × (Fin (k - k / 2) → ℕ) => mkCyc w hQ1 p.1 p.2)
    (fun p hp => mem_coe.mpr (mkCyc_mem hk hw hQ1 (mem_params (mem_coe.mp hp)).1
      (mem_params (mem_coe.mp hp)).2)) (mkCyc_injOn hk hw hQ1)
  rw [params, card_product, Nat.card_Ico, Fintype.card_piFinset, prod_const, card_range,
    card_univ, Fintype.card_fin] at hc
  calc (Q - 2 * R k w) * w ^ (k - k / 2) = (Q - R k w - R k w) * w ^ (k - k / 2) := by
        congr 1
        omega
    _ ≤ _ := hc

/-- The tuples number at least `Q - 2 R`: each start number begins a cycle's first tuple. -/
theorem card_edges_ge (hk : 2 ≤ k) (hw : 1 ≤ w) (hQ : 4 * R k w ≤ Q) :
    Q - 2 * R k w ≤ (edges k w Q).card := by
  have hQ1 : 1 ≤ Q := by have := one_le_R hk hw; omega
  have hf0 : ∀ l : Fin (k - k / 2), (fun _ => 0 : Fin (k - k / 2) → ℕ) l < w :=
    fun _ => show 0 < w by omega
  have hc := card_le_card_of_injOn
    (fun x0 : ℕ => (mkCyc w hQ1 x0 (fun _ => 0) 0, mkCyc w hQ1 x0 (fun _ => 0) (0 + 1)))
    (s := Ico (R k w) (Q - R k w)) (t := edges k w Q)
    (fun x0 hx0 => by
      rw [mem_coe, mem_Ico] at hx0
      exact mem_coe.mpr (edge_cyc (mkCyc_mem hk hw hQ1 ⟨hx0.1, by omega⟩ hf0) 0))
    (fun x0 hx0 x0' hx0' h => by
      rw [mem_coe, mem_Ico] at hx0 hx0'
      have e := congrArg (fun e : Fin (k * Q) × Fin (k * Q) => ((e.1.val % Q : ℕ) : ℤ)) h
      simp only at e
      rw [mkCyc_num hk hw hQ1 ⟨hx0.1, by omega⟩ hf0,
        mkCyc_num hk hw hQ1 ⟨hx0'.1, by omega⟩ hf0, ZMod.val_zero] at e
      unfold pre at e
      simp only [Finset.sum_range_zero, add_zero] at e
      exact_mod_cast e)
  rw [Nat.card_Ico] at hc
  omega

end Cycles

/-- The tuples number at most `2 k w Q`: a tuple is its first value and its coefficient. -/
theorem card_edges_le (hk : 2 ≤ k) (hw : 1 ≤ w) : (edges k w Q).card ≤ k * Q * (2 * w) := by
  classical
  have hc := card_le_card_of_injOn
    (fun e : Fin (k * Q) × Fin (k * Q) => (e.1, (graph k w Q hk hw).chainOf e))
    (s := edges k w Q) (t := univ) (fun _ _ => mem_coe.mpr (mem_univ _))
    (fun e he e' he' h => by
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      obtain ⟨hc, hs⟩ := coefOf_mem hk hw (mem_coe.mp he)
      obtain ⟨hc', hs'⟩ := coefOf_mem hk hw (mem_coe.mp he')
      rw [h1] at hc hs
      have hab : (coefOf k w Q e).natAbs = (coefOf k w Q e').natAbs := by
        have h3 := congrArg Fin.val h2
        change (coefOf k w Q e).natAbs % (2 * w) = (coefOf k w Q e').natAbs % (2 * w) at h3
        rwa [Nat.mod_eq_of_lt (natAbs_lt hc), Nat.mod_eq_of_lt (natAbs_lt hc')] at h3
      have hce := eq_of_natAbs_eq hc hc' hab
      have hpos : e.2.val / Q = e'.2.val / Q := by
        rw [(mem_edges.mp (mem_coe.mp he)).1, (mem_edges.mp (mem_coe.mp he')).1, h1]
      have hnum : e.2.val % Q = e'.2.val % Q := by
        have : ((e.2.val % Q : ℕ) : ℤ) = ((e'.2.val % Q : ℕ) : ℤ) := by rw [hs, hs', hce]
        exact_mod_cast this
      exact Prod.ext h1 (eq_of_div_mod hpos hnum))
  rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hc
  exact hc

section Bound

variable [NeZero k]

/-- In a valid value of the cycles, distinct cycles split at distinct product subterms, so the
cycles number at most the value's subterms. -/
theorem card_cyc_le_size (hk : 2 ≤ k) (hw : 1 ≤ w) {t : FVal (Fin (k * Q) × Fin (k * Q))}
    (hv : t.Valid (fun e => domD k Q e.1))
    (he : t.exp = (cyc (k := k) (w := w) (Q := Q)).image CutValue.tupleSet) :
    (cyc (k := k) (w := w) (Q := Q)).card ≤ t.size := by
  classical
  have hcardF : ((cyc (k := k) (w := w) (Q := Q)).image CutValue.tupleSet).card =
      (cyc (k := k) (w := w) (Q := Q)).card :=
    card_image_of_injOn (CutValue.tupleSet_injOn (fun _ h => domD_succ h))
  have hcard : ∀ Z ∈ t.exp, Z.card = k := by
    intro Z hZ
    rw [he] at hZ
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hZ
    exact card_tupleSet hz
  have hshare : ∀ Z ∈ t.exp, ∀ Z' ∈ t.exp, ∀ D, D ⊆ Z → D ⊆ Z' → k ≤ D.card + k / 2 →
      Z = Z' := by
    intro Z hZ Z' hZ' D hD hD' hc
    rw [he] at hZ hZ'
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hZ
    obtain ⟨z', hz', rfl⟩ := mem_image.mp hZ'
    rw [eq_of_shared hk hw hz hz' hD hD' hc]
  have key : ∀ T ∈ t.exp, ∃ s u : FVal (Fin (k * Q) × Fin (k * Q)), FVal.mul s u ∈ t.nodes ∧
      ∃ A ∈ s.exp, ∃ B ∈ u.exp, ∃ C : Finset (Fin (k * Q) × Fin (k * Q)),
        T = A ∪ B ∪ C ∧ A.card ≤ k / 2 ∧ B.card ≤ k / 2 ∧ C.card + k / 2 < T.card ∧
        ∀ A' ∈ s.exp, ∀ B' ∈ u.exp, A' ∪ B' ∪ C ∈ t.exp := by
    intro T hT
    exact FVal.exists_split (by omega) hv T hT (by rw [hcard T hT]; omega)
  have : Nonempty (FVal (Fin (k * Q) × Fin (k * Q))) := ⟨FVal.zero⟩
  choose! s u hmem A hA B hB C hTe hAc hBc hCc hsub using key
  have hinj : Set.InjOn (fun T => FVal.mul (s T) (u T)) (t.exp : Set _) := by
    intro T1 hT1 T2 hT2 h
    simp only at h
    obtain ⟨hs, hu⟩ := FVal.mul.inj h
    rw [mem_coe] at hT1 hT2
    exact eq_of_split (Sa := (s T1).exp) (Sb := (u T1).exp) (h := k / 2) (by omega) hcard
      hshare hT1 hT2 (hTe T1 hT1) (hTe T2 hT2) (hs ▸ hA T2 hT2) (hB T1 hT1) (hu ▸ hB T2 hT2)
      (hAc T1 hT1) (hBc T1 hT1) (hCc T2 hT2) (hsub T1 hT1)
  have hle := card_le_card_of_injOn (fun T => FVal.mul (s T) (u T))
    (fun T hT => mem_coe.mpr (hmem T (mem_coe.mp hT))) hinj
  rw [he, hcardF] at hle
  exact hle

/-- The digit family attains the exponent: once `Q ≥ 4 R`, every valid factorized value of its
`k`-cycles has at least `N w^ceil((k-2)/2) / (4 k)` subterms, `N` its tuples, in a chain graph of
width `2 w`. -/
theorem size_ge (hk : 2 ≤ k) (hw : 1 ≤ w) (hQ : 4 * R k w ≤ Q)
    (t : FVal (Fin (k * Q) × Fin (k * Q))) (hv : t.Valid (fun e => domD k Q e.1))
    (he : t.exp = (CutValue.cycles (domD k Q) (graph k w Q hk hw).E).image
      CutValue.tupleSet) :
    (graph k w Q hk hw).E.card * w ^ ((k - 1) / 2) ≤ 4 * k * t.size := by
  have h1 := card_edges_le (Q := Q) hk hw
  have h2 := card_cyc_ge hk hw hQ
  have h3 := card_cyc_le_size hk hw hv he
  have hpow : w ^ (k - k / 2) = w * w ^ ((k - 1) / 2) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [hpow] at h2
  have hQ2 : Q ≤ 2 * (Q - 2 * R k w) := by omega
  change (edges k w Q).card * w ^ ((k - 1) / 2) ≤ 4 * k * t.size
  calc (edges k w Q).card * w ^ ((k - 1) / 2)
      ≤ k * Q * (2 * w) * w ^ ((k - 1) / 2) := Nat.mul_le_mul_right _ h1
    _ = 2 * k * (Q * (w * w ^ ((k - 1) / 2))) := by ring
    _ ≤ 2 * k * (2 * (Q - 2 * R k w) * (w * w ^ ((k - 1) / 2))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hQ2)
    _ = 4 * k * ((Q - 2 * R k w) * (w * w ^ ((k - 1) / 2))) := by ring
    _ ≤ 4 * k * t.size := Nat.mul_le_mul_left _ (h2.trans h3)

end Bound

end Digit

end BaseMonoidLattice
