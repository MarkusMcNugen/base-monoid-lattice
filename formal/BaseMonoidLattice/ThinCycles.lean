/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.FatThin

/-!
# Cycles of thin tuples, for every length

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values track
`N w^⌈(k-2)/2⌉`. In the fat-thin order the cycles that use no fat tuple form the all-thin
remainder; this file prices that part for every `k`.

* `ChainGraph.thinT`: the tuples thin at both ends. Each value has at most `w` of them on each
  side (`ChainGraph.card_out_thin_le`, Lemma C).
* `paths`: the paths of `L` tuples of a set. Through tuples with at most `w` out of each value they
  number at most `w^(L-1)` times the tuples (`card_paths_le`).
* `cyc`: the closed paths of `a + b` tuples. Split at the value `a` steps along, a closed path is a
  path of `a` tuples and a path of `b` tuples back (`fwd`, `bwd`, `glue`), so the closed paths
  number the sum, over the pair of split values, of the products of the two path sets
  (`card_cyc_eq`): keyed by that pair, each closed path lies in exactly one product.
* `valueSize`: that value's size, one entry per key and one per path in each of its two nodes. It is
  at most `(2 w^(a-1) + w^(b-1)) |T|` (`valueSize_le`), so with `a = ⌊k/2⌋` and `b = ⌈k/2⌉` at most
  `3 |T| w^(⌈k/2⌉ - 1)`, which is `3 |T| w^⌈(k-2)/2⌉` (`valueSize_half_le`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace ThinCycles

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The paths of `L` tuples of `T`: values `p 0, …, p L`, each consecutive pair a tuple of `T`. -/
def paths (T : Finset (V × V)) (L : ℕ) : Finset (Fin (L + 1) → V) :=
  Finset.univ.filter (fun p => ∀ i : Fin L, (p i.castSucc, p i.succ) ∈ T)

lemma mem_paths {T : Finset (V × V)} {L : ℕ} {p : Fin (L + 1) → V} :
    p ∈ paths T L ↔ ∀ i : Fin L, (p i.castSucc, p i.succ) ∈ T := by
  simp [paths]

lemma card_paths_one_le (T : Finset (V × V)) : (paths T 1).card ≤ T.card := by
  apply Finset.card_le_card_of_injOn (fun p => (p 0, p 1))
  · intro p hp
    have h := (mem_paths.mp hp) 0
    simpa using h
  · intro p _ q _ hpq
    simp only [Prod.mk.injEq] at hpq
    funext i
    fin_cases i
    · exact hpq.1
    · exact hpq.2

/-- A path's values before its last. -/
def dropLast {L : ℕ} (q : Fin (L + 2) → V) : Fin (L + 1) → V := fun i => q i.castSucc

/-- A path of `L + 1` tuples is a path of `L` tuples and one more tuple out of its last value. -/
lemma card_paths_succ_le (T : Finset (V × V)) {w : ℕ}
    (hdeg : ∀ x, (T.filter (fun e => e.1 = x)).card ≤ w) (L : ℕ) :
    (paths T (L + 1)).card ≤ w * (paths T L).card := by
  have himg : (paths T (L + 1)).image dropLast ⊆ paths T L := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    rw [mem_paths] at hq ⊢
    intro i
    have h := hq i.castSucc
    have e : (i.castSucc.succ : Fin (L + 2)) = i.succ.castSucc := Fin.ext (by simp)
    rw [e] at h
    exact h
  calc (paths T (L + 1)).card
      ≤ w * ((paths T (L + 1)).image dropLast).card := by
        apply Finset.card_le_mul_card_image
        intro p _
        calc ((paths T (L + 1)).filter (fun q => dropLast q = p)).card
            ≤ (T.filter (fun e => e.1 = p (Fin.last L))).card := by
              apply Finset.card_le_card_of_injOn
                (fun q => (p (Fin.last L), q (Fin.last (L + 1))))
              · intro q hq
                have hq' := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
                apply Finset.mem_coe.mpr
                rw [Finset.mem_filter]
                refine ⟨?_, rfl⟩
                have h := (mem_paths.mp hq'.1) (Fin.last L)
                rw [← hq'.2]
                rw [Fin.succ_last] at h
                exact h
              · intro q1 hq1 q2 hq2 h12
                have e1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hq1)).2
                have e2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hq2)).2
                have hl : q1 (Fin.last (L + 1)) = q2 (Fin.last (L + 1)) := (Prod.mk.inj h12).2
                funext i
                rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
                · have h1 := congrFun e1 j
                  have h2 := congrFun e2 j
                  unfold dropLast at h1 h2
                  rw [h1, h2]
                · exact hl
          _ ≤ w := hdeg _
    _ ≤ w * (paths T L).card := Nat.mul_le_mul_left _ (Finset.card_le_card himg)

/-- The paths of `L + 1` tuples number at most `w^L` times the tuples. -/
theorem card_paths_le (T : Finset (V × V)) {w : ℕ}
    (hdeg : ∀ x, (T.filter (fun e => e.1 = x)).card ≤ w) :
    ∀ L : ℕ, (paths T (L + 1)).card ≤ w ^ L * T.card
  | 0 => by simpa using card_paths_one_le T
  | L + 1 => by
    calc (paths T (L + 2)).card ≤ w * (paths T (L + 1)).card := card_paths_succ_le T hdeg (L + 1)
      _ ≤ w * (w ^ L * T.card) := Nat.mul_le_mul_left _ (card_paths_le T hdeg L)
      _ = w ^ (L + 1) * T.card := by ring

/-- The paths of `L` tuples from `u` to `z`. -/
def pathsFrom (T : Finset (V × V)) (L : ℕ) (u z : V) : Finset (Fin (L + 1) → V) :=
  (paths T L).filter (fun p => p 0 = u ∧ p (Fin.last L) = z)

lemma sum_card_pathsFrom (T : Finset (V × V)) (L : ℕ) :
    ∑ uz : V × V, (pathsFrom T L uz.1 uz.2).card = (paths T L).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p => (p 0, p (Fin.last L)))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro uz _
  unfold pathsFrom
  congr 1

lemma sum_card_pathsFrom_swap (T : Finset (V × V)) (L : ℕ) :
    ∑ uz : V × V, (pathsFrom T L uz.2 uz.1).card = (paths T L).card := by
  rw [← sum_card_pathsFrom T L]
  exact Fintype.sum_equiv (Equiv.prodComm V V) _ _ (fun _ => rfl)

/-- The closed paths of `a + b` tuples. -/
def cyc (T : Finset (V × V)) (a b : ℕ) : Finset (Fin (a + b + 1) → V) :=
  (paths T (a + b)).filter (fun p => p 0 = p (Fin.last (a + b)))

/-- The first `a` tuples of a path of `a + b`. -/
def fwd (a b : ℕ) (p : Fin (a + b + 1) → V) : Fin (a + 1) → V :=
  fun i => p ⟨i, by have := i.isLt; omega⟩

/-- The last `b` tuples of a path of `a + b`. -/
def bwd (a b : ℕ) (p : Fin (a + b + 1) → V) : Fin (b + 1) → V :=
  fun j => p ⟨a + j, by have := j.isLt; omega⟩

/-- A path of `a` tuples followed by a path of `b` tuples. -/
def glue (a b : ℕ) (f : Fin (a + 1) → V) (g : Fin (b + 1) → V) : Fin (a + b + 1) → V :=
  fun i => if h : (i : ℕ) ≤ a then f ⟨i, by omega⟩ else g ⟨i - a, by have := i.isLt; omega⟩

/-- The split value of a closed path. -/
def mid (a b : ℕ) (p : Fin (a + b + 1) → V) : V := p ⟨a, by omega⟩

omit [Fintype V] [DecidableEq V] in
lemma glue_fwd_bwd (a b : ℕ) (p : Fin (a + b + 1) → V) : glue a b (fwd a b p) (bwd a b p) = p := by
  funext i
  unfold glue fwd bwd
  split_ifs with h
  · rfl
  · congr 1
    ext
    simp only
    omega

omit [Fintype V] [DecidableEq V] in
lemma fwd_glue (a b : ℕ) (f : Fin (a + 1) → V) (g : Fin (b + 1) → V) :
    fwd a b (glue a b f g) = f := by
  funext i
  unfold fwd glue
  have hi : (i : ℕ) ≤ a := by have := i.isLt; omega
  simp only [hi, ↓reduceDIte]

omit [Fintype V] [DecidableEq V] in
lemma bwd_glue (a b : ℕ) (f : Fin (a + 1) → V) (g : Fin (b + 1) → V)
    (hfg : f (Fin.last a) = g 0) : bwd a b (glue a b f g) = g := by
  funext j
  unfold bwd glue
  split_ifs with h
  · have h' : a + (j : ℕ) ≤ a := h
    have hj' : j = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    subst hj'
    rw [← hfg]
    congr 1
  · congr 1
    ext
    simp only
    omega

lemma glue_mem_paths {T : Finset (V × V)} {a b : ℕ} {f : Fin (a + 1) → V} {g : Fin (b + 1) → V}
    (hf : f ∈ paths T a) (hg : g ∈ paths T b) (hfg : f (Fin.last a) = g 0) :
    glue a b f g ∈ paths T (a + b) := by
  rw [mem_paths] at hf hg ⊢
  intro i
  unfold glue
  simp only [Fin.val_castSucc, Fin.val_succ]
  by_cases h1 : (i : ℕ) + 1 ≤ a
  · have h0 : (i : ℕ) ≤ a := by omega
    simp only [h0, h1, ↓reduceDIte]
    have h := hf ⟨i, by omega⟩
    simpa [Fin.ext_iff] using h
  · by_cases h0 : (i : ℕ) ≤ a
    · have hia : (i : ℕ) = a := by omega
      simp only [h0, h1, ↓reduceDIte]
      have h := hg ⟨0, by have := i.isLt; omega⟩
      have e1 : f ⟨i, by omega⟩ = g 0 := by
        rw [← hfg]
        congr 1
        ext
        simp [hia]
      rw [e1]
      have e2 : (⟨(i : ℕ) + 1 - a, by have := i.isLt; omega⟩ : Fin (b + 1)) =
          (⟨0, by have := i.isLt; omega⟩ : Fin b).succ := by
        ext
        simp
        omega
      rw [e2]
      simpa using h
    · simp only [h0, h1, ↓reduceDIte]
      have h := hg ⟨(i : ℕ) - a, by have := i.isLt; omega⟩
      have e1 : (⟨(i : ℕ) - a, by have := i.isLt; omega⟩ : Fin (b + 1)) =
          (⟨(i : ℕ) - a, by have := i.isLt; omega⟩ : Fin b).castSucc := rfl
      have e2 : (⟨(i : ℕ) + 1 - a, by have := i.isLt; omega⟩ : Fin (b + 1)) =
          (⟨(i : ℕ) - a, by have := i.isLt; omega⟩ : Fin b).succ := by
        ext
        simp
        omega
      rw [e1, e2]
      exact h

lemma fwd_mem_paths {T : Finset (V × V)} {a b : ℕ} {p : Fin (a + b + 1) → V}
    (hp : p ∈ paths T (a + b)) : fwd a b p ∈ paths T a := by
  rw [mem_paths] at hp ⊢
  intro i
  have h := hp ⟨i, by have := i.isLt; omega⟩
  unfold fwd
  simpa using h

lemma bwd_mem_paths {T : Finset (V × V)} {a b : ℕ} {p : Fin (a + b + 1) → V}
    (hp : p ∈ paths T (a + b)) : bwd a b p ∈ paths T b := by
  rw [mem_paths] at hp ⊢
  intro j
  have h := hp ⟨a + j, by have := j.isLt; omega⟩
  unfold bwd
  simpa [add_assoc] using h

/-- Keyed by the first value and the split value, each closed path lies in exactly one product of
a path set out of the first value and one back into it: the closed paths number the sum of the
products. -/
theorem card_cyc_eq (T : Finset (V × V)) (a b : ℕ) (hb : 0 < b) :
    (cyc T a b).card =
      ∑ uz : V × V, (pathsFrom T a uz.1 uz.2).card * (pathsFrom T b uz.2 uz.1).card := by
  have hsig : ∑ uz : V × V, (pathsFrom T a uz.1 uz.2).card * (pathsFrom T b uz.2 uz.1).card =
      ((Finset.univ : Finset (V × V)).sigma
        (fun uz => pathsFrom T a uz.1 uz.2 ×ˢ pathsFrom T b uz.2 uz.1)).card := by
    rw [Finset.card_sigma]
    apply Finset.sum_congr rfl
    intro uz _
    rw [Finset.card_product]
  have fwd_zero : ∀ p : Fin (a + b + 1) → V, fwd a b p 0 = p 0 := by
    intro p
    unfold fwd
    congr 1
  have fwd_last : ∀ p : Fin (a + b + 1) → V, fwd a b p (Fin.last a) = mid a b p := fun _ => rfl
  have bwd_zero : ∀ p : Fin (a + b + 1) → V, bwd a b p 0 = mid a b p := by
    intro p
    unfold bwd mid
    congr 1
  have bwd_last : ∀ p : Fin (a + b + 1) → V, bwd a b p (Fin.last b) = p (Fin.last (a + b)) :=
    fun _ => rfl
  have glue_zero : ∀ (f : Fin (a + 1) → V) (g : Fin (b + 1) → V), glue a b f g 0 = f 0 := by
    intro f g
    unfold glue
    have h0 : ((0 : Fin (a + b + 1)) : ℕ) ≤ a := by simp
    simp only [h0, ↓reduceDIte]
    congr 1
  have glue_last : ∀ (f : Fin (a + 1) → V) (g : Fin (b + 1) → V),
      glue a b f g (Fin.last (a + b)) = g (Fin.last b) := by
    intro f g
    unfold glue
    have hl : ¬ ((Fin.last (a + b) : Fin (a + b + 1)) : ℕ) ≤ a := by simp; omega
    simp only [hl, ↓reduceDIte]
    congr 1
    ext
    simp
  have mid_glue : ∀ (f : Fin (a + 1) → V) (g : Fin (b + 1) → V),
      mid a b (glue a b f g) = f (Fin.last a) := by
    intro f g
    unfold mid glue
    simp only [le_refl, ↓reduceDIte]
    rfl
  rw [hsig]
  apply Finset.card_nbij'
    (fun p => (⟨(p 0, mid a b p), (fwd a b p, bwd a b p)⟩ :
      Σ _ : V × V, (Fin (a + 1) → V) × (Fin (b + 1) → V)))
    (fun x => glue a b x.2.1 x.2.2)
  · intro p hp
    have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
    apply Finset.mem_coe.mpr
    rw [Finset.mem_sigma, Finset.mem_product]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · unfold pathsFrom
      rw [Finset.mem_filter]
      exact ⟨fwd_mem_paths hp'.1, fwd_zero p, fwd_last p⟩
    · unfold pathsFrom
      rw [Finset.mem_filter]
      exact ⟨bwd_mem_paths hp'.1, bwd_zero p, (bwd_last p).trans hp'.2.symm⟩
  · rintro ⟨⟨u, z⟩, f, g⟩ hx
    have hx' := Finset.mem_coe.mp hx
    rw [Finset.mem_sigma, Finset.mem_product] at hx'
    obtain ⟨_, hf, hg⟩ := hx'
    unfold pathsFrom at hf hg
    rw [Finset.mem_filter] at hf hg
    simp only at hf hg
    apply Finset.mem_coe.mpr
    rw [cyc, Finset.mem_filter]
    refine ⟨glue_mem_paths hf.1 hg.1 (hf.2.2.trans hg.2.1.symm), ?_⟩
    change glue a b f g 0 = glue a b f g (Fin.last (a + b))
    rw [glue_zero, glue_last, hf.2.1, hg.2.2]
  · intro p _
    exact glue_fwd_bwd a b p
  · rintro ⟨⟨u, z⟩, f, g⟩ hx
    have hx' := Finset.mem_coe.mp hx
    rw [Finset.mem_sigma, Finset.mem_product] at hx'
    obtain ⟨_, hf, hg⟩ := hx'
    unfold pathsFrom at hf hg
    rw [Finset.mem_filter] at hf hg
    simp only at hf hg
    have hfg : f (Fin.last a) = g 0 := hf.2.2.trans hg.2.1.symm
    simp only
    rw [fwd_glue, bwd_glue a b f g hfg, glue_zero, mid_glue, hf.2.1, hf.2.2]

/-- The value of the closed paths keyed by their first value and split value, the two path sets
as shared nodes: one entry per key, one per path in each node. -/
def valueSize (T : Finset (V × V)) (a b : ℕ) : ℕ :=
  ∑ uz : V × V, if (pathsFrom T a uz.1 uz.2).Nonempty ∧ (pathsFrom T b uz.2 uz.1).Nonempty then
    1 + (pathsFrom T a uz.1 uz.2).card + (pathsFrom T b uz.2 uz.1).card else 0

/-- The value has size at most `(2 w^(a-1) + w^(b-1)) |T|`. -/
theorem valueSize_le (T : Finset (V × V)) {w : ℕ}
    (hdeg : ∀ x, (T.filter (fun e => e.1 = x)).card ≤ w) (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    valueSize T a b ≤ (2 * w ^ (a - 1) + w ^ (b - 1)) * T.card := by
  have hpt : ∀ uz : V × V,
      (if (pathsFrom T a uz.1 uz.2).Nonempty ∧ (pathsFrom T b uz.2 uz.1).Nonempty then
        1 + (pathsFrom T a uz.1 uz.2).card + (pathsFrom T b uz.2 uz.1).card else 0) ≤
      2 * (pathsFrom T a uz.1 uz.2).card + (pathsFrom T b uz.2 uz.1).card := by
    intro uz
    split_ifs with h
    · have := Finset.card_pos.mpr h.1
      omega
    · exact Nat.zero_le _
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  calc valueSize T (a' + 1) (b' + 1)
      ≤ ∑ uz : V × V, (2 * (pathsFrom T (a' + 1) uz.1 uz.2).card +
          (pathsFrom T (b' + 1) uz.2 uz.1).card) := Finset.sum_le_sum (fun uz _ => hpt uz)
    _ = 2 * (paths T (a' + 1)).card + (paths T (b' + 1)).card := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_card_pathsFrom,
          sum_card_pathsFrom_swap]
    _ ≤ 2 * (w ^ a' * T.card) + w ^ b' * T.card :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (card_paths_le T hdeg a'))
          (card_paths_le T hdeg b')
    _ = (2 * w ^ (a' + 1 - 1) + w ^ (b' + 1 - 1)) * T.card := by
        simp only [Nat.add_sub_cancel]
        ring

/-- Split at the middle, `a = ⌊k/2⌋` and `b = ⌈k/2⌉`: the value of the closed paths of `k ≥ 2`
tuples has size at most `3 |T| w^(⌈k/2⌉ - 1)`, which is `3 |T| w^⌈(k-2)/2⌉`. -/
theorem valueSize_half_le (T : Finset (V × V)) {w : ℕ} (hw : 0 < w)
    (hdeg : ∀ x, (T.filter (fun e => e.1 = x)).card ≤ w) (k : ℕ) (hk : 2 ≤ k) :
    valueSize T (k / 2) (k - k / 2) ≤ 3 * w ^ (k - k / 2 - 1) * T.card := by
  have ha : 0 < k / 2 := by omega
  have hb : 0 < k - k / 2 := by omega
  have hab : k / 2 - 1 ≤ k - k / 2 - 1 := by omega
  have hpow : w ^ (k / 2 - 1) ≤ w ^ (k - k / 2 - 1) := Nat.pow_le_pow_right hw hab
  calc valueSize T (k / 2) (k - k / 2)
      ≤ (2 * w ^ (k / 2 - 1) + w ^ (k - k / 2 - 1)) * T.card := valueSize_le T hdeg _ _ ha hb
    _ ≤ (2 * w ^ (k - k / 2 - 1) + w ^ (k - k / 2 - 1)) * T.card := by
        apply Nat.mul_le_mul_right
        omega
    _ = 3 * w ^ (k - k / 2 - 1) * T.card := by ring

end ThinCycles

namespace ChainGraph

variable {V : Type*} [LinearOrder V] {ι : Type*} [DecidableEq ι] {w : ℕ}
variable (G : ChainGraph V ι w)

open Classical in
/-- The tuples thin at both ends: neither end has another tuple of the same chain on that side. -/
noncomputable def thinT : Finset (V × V) := G.E.filter (fun e => ¬ G.FatOut e ∧ ¬ G.FatIn e)

lemma thinT_subset : G.thinT ⊆ G.E := by
  classical
  unfold thinT
  exact Finset.filter_subset _ _

/-- Lemma C on the thin tuples: each value has at most `w` of them going out. -/
lemma card_out_thin_le (x : V) : (G.thinT.filter (fun e => e.1 = x)).card ≤ w := by
  classical
  apply G.lemmaC_out G.thinT G.thinT_subset x
  intro e he hfat
  unfold thinT at he
  have h := (Finset.mem_filter.mp he).2
  rcases hfat with ⟨_, hfo⟩ | ⟨_, hfi⟩
  · exact h.1 hfo
  · exact h.2 hfi

/-- The cycles of `k ≥ 2` tuples thin at both ends, split at the middle and keyed by their first
value and split value: a value of size at most `3 N w^⌈(k-2)/2⌉`, `N` the tuples. -/
theorem thin_valueSize_le [Fintype V] (hw : 0 < w) (k : ℕ) (hk : 2 ≤ k) :
    ThinCycles.valueSize G.thinT (k / 2) (k - k / 2) ≤ 3 * w ^ (k - k / 2 - 1) * G.E.card :=
  (ThinCycles.valueSize_half_le G.thinT hw G.card_out_thin_le k hk).trans
    (Nat.mul_le_mul_left _ (Finset.card_le_card G.thinT_subset))

end ChainGraph

end BaseMonoidLattice
