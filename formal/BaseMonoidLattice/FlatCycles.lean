/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.LemmaA

/-!
# Width does not bound flat cycle output for `k ≥ 4`

`docs/MULTI_BASE_LATTICE.md`, results table: for `k ≥ 4` the flat `k`-cycle output is not bounded
by width, because runs inside chains form rectangles. The `k`-cycles through relations
`R 0, …, R (k - 1)` over values `D` are the tuples `x` of values with `(x i, x (i + 1)) ∈ R i`
around the cycle (`cycles`). The rectangle relations, `R 0 = {(a, 0)}`, `R 1 = {(0, c)}`,
`R 2 = {(c, 0)}`, `{(0, 0)}` between, and `R (k - 1) = {(0, a)}` for `a, c < m` (`rel`), are
each one monotone chain (`chain_rel`), hold at most `m` tuples each (`card_rel_le`), and carry the
`m^2` cycles `(a, 0, c, 0, …, 0)` (`cyc_mem`, `card_cycles_ge`): with `m = C k + 1` the cycles
outnumber `C` times the tuples (`width_not_bound`), so no function of the width alone times `N`
bounds the flat output.
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace FlatCycles

/-- The `k`-cycles through relations `R 0, …, R (k - 1)` over the values `D`: the tuples `x` of
values with `(x i, x (i + 1)) ∈ R i` around the cycle. -/
def cycles (k : ℕ) (hk : 0 < k) (D : Finset ℕ) (R : ℕ → Finset (ℕ × ℕ)) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset (fun _ => D)).filter
    (fun x => ∀ i : Fin k, (x i, x ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩) ∈ R i.val)

/-- The rectangle relations: `R 0 = {(a, 0)}`, `R 1 = {(0, c)}`, `R 2 = {(c, 0)}`, `{(0, 0)}`
between, and `R (k - 1) = {(0, a)}`, for `a, c < m`. -/
def rel (k m i : ℕ) : Finset (ℕ × ℕ) :=
  if i = 0 then (range m).image (fun a => (a, 0))
  else if i = 1 then (range m).image (fun c => (0, c))
  else if i = 2 then (range m).image (fun c => (c, 0))
  else if i = k - 1 then (range m).image (fun a => (0, a))
  else {(0, 0)}

/-- The image of a monotone map on `range m` is one chain. -/
lemma chain_image {m : ℕ} {f : ℕ → ℕ × ℕ}
    (hf : ∀ a b, a ≤ b → (f a).1 ≤ (f b).1 ∧ (f a).2 ≤ (f b).2) :
    IsChain' ((range m).image f) := by
  intro x hx y hy
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hy
  rcases le_total a b with h | h
  · exact Or.inl (hf a b h)
  · exact Or.inr (hf b a h)

/-- Every rectangle relation is one monotone chain: width 1. -/
lemma chain_rel (k m i : ℕ) : IsChain' (rel k m i) := by
  unfold rel
  split_ifs
  · exact chain_image (fun a b h => ⟨h, le_refl 0⟩)
  · exact chain_image (fun a b h => ⟨le_refl 0, h⟩)
  · exact chain_image (fun a b h => ⟨h, le_refl 0⟩)
  · exact chain_image (fun a b h => ⟨le_refl 0, h⟩)
  · intro x hx y hy
    rw [Finset.mem_singleton] at hx hy
    subst hx
    subst hy
    exact Or.inl ⟨le_refl _, le_refl _⟩

lemma card_rel_le (k : ℕ) {m : ℕ} (hm : 0 < m) (i : ℕ) : (rel k m i).card ≤ m := by
  unfold rel
  split_ifs
  · exact Finset.card_image_le.trans (Finset.card_range m).le
  · exact Finset.card_image_le.trans (Finset.card_range m).le
  · exact Finset.card_image_le.trans (Finset.card_range m).le
  · exact Finset.card_image_le.trans (Finset.card_range m).le
  · rw [Finset.card_singleton]
    exact hm

lemma rel_zero (k m : ℕ) : rel k m 0 = (range m).image (fun a => (a, 0)) := by
  simp [rel]

lemma rel_one (k m : ℕ) : rel k m 1 = (range m).image (fun c => (0, c)) := by
  simp [rel]

lemma rel_two (k m : ℕ) : rel k m 2 = (range m).image (fun c => (c, 0)) := by
  simp [rel]

lemma rel_last {k : ℕ} (hk : 4 ≤ k) (m : ℕ) :
    rel k m (k - 1) = (range m).image (fun a => (0, a)) := by
  have h0 : k - 1 ≠ 0 := by omega
  have h1 : k - 1 ≠ 1 := by omega
  have h2 : k - 1 ≠ 2 := by omega
  simp [rel, h0, h1, h2]

lemma rel_mid {k m i : ℕ} (h3 : 3 ≤ i) (hi : i ≠ k - 1) : rel k m i = {(0, 0)} := by
  have h0 : i ≠ 0 := by omega
  have h1 : i ≠ 1 := by omega
  have h2 : i ≠ 2 := by omega
  simp [rel, h0, h1, h2, hi]

/-- The cycle through `a` and `c`: `a` at the first value, `c` at the third, the hub `0`
elsewhere. -/
def cyc (k a c : ℕ) : Fin k → ℕ := fun i => if i.val = 0 then a else if i.val = 2 then c else 0

lemma cyc_val (k a c : ℕ) (i : Fin k) :
    cyc k a c i = if i.val = 0 then a else if i.val = 2 then c else 0 := rfl

/-- Each `(a, c)` with `a, c < m` gives a cycle. -/
lemma cyc_mem {k : ℕ} (hk : 4 ≤ k) {m a c : ℕ} (ha : a < m) (hc : c < m) :
    cyc k a c ∈ cycles k (by omega) (range m) (rel k m) := by
  unfold cycles
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [cyc_val, Finset.mem_range]
    split_ifs <;> omega
  · have hi := i.isLt
    rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ (3 ≤ i.val ∧ i.val ≠ k - 1) ∨
        i.val = k - 1 by omega) with h | h | h | ⟨h3, hne⟩ | h
    · have hjv : (i.val + 1) % k = 1 := by
        rw [h]
        exact Nat.mod_eq_of_lt (by omega)
      have key : (cyc k a c i, cyc k a c ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) =
          (a, 0) := Prod.ext (by simp [cyc_val, h]) (by simp [cyc_val, hjv])
      rw [key, h, rel_zero]
      exact Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr ha, rfl⟩
    · have hjv : (i.val + 1) % k = 2 := by
        rw [h]
        exact Nat.mod_eq_of_lt (by omega)
      have key : (cyc k a c i, cyc k a c ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) =
          (0, c) := Prod.ext (by simp [cyc_val, h]) (by simp [cyc_val, hjv])
      rw [key, h, rel_one]
      exact Finset.mem_image.mpr ⟨c, Finset.mem_range.mpr hc, rfl⟩
    · have hjv : (i.val + 1) % k = 3 := by
        rw [h]
        exact Nat.mod_eq_of_lt (by omega)
      have key : (cyc k a c i, cyc k a c ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) =
          (c, 0) := Prod.ext (by simp [cyc_val, h]) (by simp [cyc_val, hjv])
      rw [key, h, rel_two]
      exact Finset.mem_image.mpr ⟨c, Finset.mem_range.mpr hc, rfl⟩
    · have hjv : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      have e2 : i.val ≠ 0 := by omega
      have e3 : i.val ≠ 2 := by omega
      have e5 : i.val + 1 ≠ 2 := by omega
      have key : (cyc k a c i, cyc k a c ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) =
          (0, 0) := Prod.ext (by simp [cyc_val, e2, e3]) (by simp [cyc_val, hjv, e5])
      rw [key, rel_mid h3 hne, Finset.mem_singleton]
    · have hjv : (i.val + 1) % k = 0 := by
        have : i.val + 1 = k := by omega
        rw [this, Nat.mod_self]
      have e2 : k - 1 ≠ 0 := by omega
      have e3 : k - 1 ≠ 2 := by omega
      have key : (cyc k a c i, cyc k a c ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) =
          (0, a) := Prod.ext (by simp [cyc_val, h, e2, e3]) (by simp [cyc_val, hjv])
      rw [key, h, rel_last hk]
      exact Finset.mem_image.mpr ⟨a, Finset.mem_range.mpr ha, rfl⟩

/-- The rectangle relations carry at least `m^2` cycles. -/
lemma card_cycles_ge {k : ℕ} (hk : 4 ≤ k) (m : ℕ) :
    m * m ≤ (cycles k (by omega) (range m) (rel k m)).card := by
  have hinj : Set.InjOn (fun p : ℕ × ℕ => cyc k p.1 p.2)
      ((range m ×ˢ range m : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro p _ p' _ h
    have h0 := congrFun h ⟨0, by omega⟩
    have h2 := congrFun h ⟨2, by omega⟩
    simp only [cyc_val] at h0 h2
    simp only [↓reduceIte, OfNat.ofNat_ne_zero] at h0 h2
    exact Prod.ext h0 h2
  calc m * m = (range m ×ˢ range m).card := by rw [Finset.card_product, Finset.card_range]
    _ = ((range m ×ˢ range m).image (fun p => cyc k p.1 p.2)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ _ := Finset.card_le_card (fun x hx => by
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
        exact cyc_mem hk (Finset.mem_range.mp h1) (Finset.mem_range.mp h2))

/-- Width does not bound the flat output for `k ≥ 4`: for every `C` there are `k` relations, each
one monotone chain, whose `k`-cycles number more than `C` times their tuples. -/
theorem width_not_bound (k : ℕ) (hk : 4 ≤ k) (C : ℕ) :
    ∃ m, (∀ i, IsChain' (rel k m i)) ∧
      C * ∑ i ∈ range k, (rel k m i).card < (cycles k (by omega) (range m) (rel k m)).card := by
  refine ⟨C * k + 1, fun i => chain_rel k _ i, ?_⟩
  have hN : ∑ i ∈ range k, (rel k (C * k + 1) i).card ≤ k * (C * k + 1) := by
    calc _ ≤ ∑ _i ∈ range k, (C * k + 1) :=
          Finset.sum_le_sum (fun i _ => card_rel_le k (by omega) i)
      _ = k * (C * k + 1) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hc := card_cycles_ge hk (C * k + 1)
  have he : C * (k * (C * k + 1)) = C * k * (C * k + 1) := by ring
  calc C * ∑ i ∈ range k, (rel k (C * k + 1) i).card ≤ C * (k * (C * k + 1)) :=
        Nat.mul_le_mul_left C hN
    _ = C * k * (C * k + 1) := he
    _ < (C * k + 1) * (C * k + 1) :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.succ_pos _)
    _ ≤ _ := hc

end FlatCycles

end BaseMonoidLattice
