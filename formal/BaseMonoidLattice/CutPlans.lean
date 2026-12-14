/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.CutValue

/-!
# Cut plans from sorted cuts

`docs/MULTI_BASE_LATTICE.md`, Cost of joint readings: factorized `k`-cycle values. Cuts at
strictly increasing positions `v 0 < … < v (m-1) < k` give a cut plan (`CutPlan.ofSorted`): window
`t` runs from `v t` to the next cut, the last one wrapping past `k` to `v 0` (`lenOf`). The
windows cover every position (`exists_window_ofSorted`) and their lengths sum to `k`
(`sum_lenOf`), so each position lies in exactly one window at exactly one offset. A nonempty set of
positions, sorted, gives such a plan whose cuts are exactly the set (`exists_cutPlan`).
-/

@[expose] public section

open Finset

namespace BaseMonoidLattice

namespace CutValue

variable {k m : ℕ} [NeZero m]

/-- The index of `t` among the sorted cuts. -/
def idx (t : ZMod m) : Fin m := ⟨t.val, ZMod.val_lt t⟩

/-- Window lengths for sorted cuts: the gap to the next cut, and for the last the wrap past `k` to
the first. -/
def lenOf (k : ℕ) (v : Fin m → ℕ) (j : ℕ) : ℕ :=
  if h : j + 1 < m then v ⟨j + 1, h⟩ - v ⟨j, by omega⟩ else k - v ⟨m - 1, by
    have := NeZero.pos m; omega⟩ + v ⟨0, NeZero.pos m⟩

variable {v : Fin m → ℕ}

lemma lenOf_lt {j : ℕ} (h : j + 1 < m) : lenOf k v j = v ⟨j + 1, h⟩ - v ⟨j, by omega⟩ := by
  simp only [lenOf, h, ↓reduceDIte]

lemma lenOf_last : lenOf k v (m - 1) =
    k - v ⟨m - 1, by have := NeZero.pos m; omega⟩ + v ⟨0, NeZero.pos m⟩ := by
  unfold lenOf
  split_ifs with h'
  · omega
  · rfl

lemma lenOf_pos (hv : StrictMono v) (hk : ∀ j, v j < k) (j : ℕ) : 0 < lenOf k v j := by
  unfold lenOf
  split_ifs with h
  · have := hv (show (⟨j, by omega⟩ : Fin m) < ⟨j + 1, h⟩ from Fin.mk_lt_mk.mpr (by omega))
    omega
  · have := hk ⟨m - 1, by have := NeZero.pos m; omega⟩
    omega

/-- The lengths of sorted cuts' windows sum to `k`. -/
lemma sum_lenOf (hv : StrictMono v) (hk : ∀ j, v j < k) :
    ∑ j ∈ Finset.range m, lenOf k v j = k := by
  have hm := NeZero.pos m
  set u : ℕ → ℕ := fun j => if h : j < m then v ⟨j, h⟩ else v ⟨m - 1, by omega⟩ with hu
  have hu_lt : ∀ j (h : j < m), u j = v ⟨j, h⟩ := by
    intro j h
    simp only [hu, h, ↓reduceDIte]
  have hmono : Monotone u := by
    intro a b hab
    simp only [hu]
    split_ifs with ha hb hb
    · exact hv.monotone (Fin.mk_le_mk.mpr hab)
    · exact hv.monotone (Fin.mk_le_mk.mpr (by omega))
    · omega
    · exact le_refl _
  have hsucc := Finset.sum_range_succ (fun j => lenOf k v j) (m - 1)
  rw [show m - 1 + 1 = m by omega] at hsucc
  have hsplit : ∑ j ∈ Finset.range m, lenOf k v j =
      ∑ j ∈ Finset.range (m - 1), (u (j + 1) - u j) + lenOf k v (m - 1) := by
    rw [hsucc]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [lenOf_lt (by omega), hu_lt (j + 1) (by omega), hu_lt j (by omega)]
  rw [hsplit, Finset.sum_range_tsub hmono, lenOf_last, hu_lt (m - 1) (by omega), hu_lt 0 hm]
  have hle : v ⟨0, hm⟩ ≤ v ⟨m - 1, by omega⟩ := hv.monotone (Fin.mk_le_mk.mpr (by omega))
  have hlt := hk ⟨m - 1, by omega⟩
  omega

omit [NeZero m] in
lemma val_natCast_of_lt {j : ℕ} (h : j < m) : ((j : ZMod m)).val = j := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt h]

lemma idx_natCast {j : ℕ} (h : j < m) : idx (j : ZMod m) = ⟨j, h⟩ :=
  Fin.ext (val_natCast_of_lt h)

/-- The windows of sorted cuts cover every position. -/
lemma exists_window_ofSorted [NeZero k] (hk : ∀ j, v j < k) (i : ZMod k) :
    ∃ t : ZMod m, ∃ r < lenOf k v t.val, (v (idx t) : ZMod k) + (r : ZMod k) = i := by
  classical
  have hm := NeZero.pos m
  set n := i.val with hn
  have hnk : n < k := ZMod.val_lt i
  have hni : (n : ZMod k) = i := ZMod.natCast_zmod_val i
  by_cases h0 : n < v ⟨0, hm⟩
  · refine ⟨((m - 1 : ℕ) : ZMod m), k - v ⟨m - 1, by omega⟩ + n, ?_, ?_⟩
    · rw [val_natCast_of_lt (by omega), lenOf_last]
      omega
    · rw [idx_natCast (by omega), ← hni, ← Nat.cast_add]
      have hlt := hk ⟨m - 1, by omega⟩
      rw [show v ⟨m - 1, by omega⟩ + (k - v ⟨m - 1, by omega⟩ + n) = k + n by omega,
        Nat.cast_add, ZMod.natCast_self, zero_add]
  · set J := (Finset.univ : Finset (Fin m)).filter (fun j => v j ≤ n) with hJ
    have hJne : J.Nonempty := ⟨⟨0, hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
    set j := J.max' hJne with hjdef
    have hjJ : v j ≤ n := (Finset.mem_filter.mp (J.max'_mem hJne)).2
    refine ⟨((j.val : ℕ) : ZMod m), n - v j, ?_, ?_⟩
    · rw [val_natCast_of_lt j.isLt]
      by_cases hj1 : j.val + 1 < m
      · rw [lenOf_lt hj1]
        simp only [Fin.eta]
        have hnot : ¬ v ⟨j.val + 1, hj1⟩ ≤ n := by
          intro hle
          have hmem : (⟨j.val + 1, hj1⟩ : Fin m) ∈ J :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
          have := J.le_max' _ hmem
          rw [← hjdef, Fin.le_def] at this
          simp at this
        omega
      · have hjl : j.val = m - 1 := by omega
        have hjeq : j = ⟨m - 1, by omega⟩ := Fin.ext hjl
        have hvj : v j = v ⟨m - 1, by omega⟩ := congrArg v hjeq
        rw [hjl, lenOf_last]
        omega
    · rw [idx_natCast j.isLt, ← hni, ← Nat.cast_add]
      simp only [Fin.eta]
      congr 1
      omega

/-- The cut plan of strictly increasing cuts `v 0 < … < v (m-1) < k`. -/
noncomputable def CutPlan.ofSorted [NeZero k] (v : Fin m → ℕ) (hv : StrictMono v)
    (hk : ∀ j, v j < k) : CutPlan k m where
  c t := (v (idx t) : ZMod k)
  len t := lenOf k v t.val
  len_pos t := lenOf_pos hv hk t.val
  next t := by
    have hm := NeZero.pos m
    have ht := ZMod.val_lt t
    have hcast : t + 1 = ((t.val + 1 : ℕ) : ZMod m) := by
      rw [Nat.cast_succ, ZMod.natCast_zmod_val]
    by_cases h1 : t.val + 1 < m
    · rw [hcast, idx_natCast h1, lenOf_lt h1, ← Nat.cast_add]
      congr 1
      have := hv.monotone (show (⟨t.val, ht⟩ : Fin m) ≤ ⟨t.val + 1, h1⟩ from
        Fin.mk_le_mk.mpr (by omega))
      unfold idx
      omega
    · have htl : t.val = m - 1 := by omega
      have h0 : t + 1 = ((0 : ℕ) : ZMod m) := by
        rw [hcast, show t.val + 1 = m by omega, ZMod.natCast_self, Nat.cast_zero]
      rw [h0, idx_natCast hm, htl, lenOf_last, ← Nat.cast_add]
      have hidx : idx t = ⟨m - 1, by omega⟩ := Fin.ext htl
      rw [hidx]
      have hlt := hk ⟨m - 1, by omega⟩
      rw [show v ⟨m - 1, by omega⟩ + (k - v ⟨m - 1, by omega⟩ + v ⟨0, hm⟩) = k + v ⟨0, hm⟩ by
        omega, Nat.cast_add, ZMod.natCast_self, zero_add]
  part i := by
    classical
    obtain ⟨t, r, hr, hti⟩ := exists_window_ofSorted hk i
    refine ⟨(t, r), ⟨hr, hti⟩, ?_⟩
    rintro ⟨t', r'⟩ ⟨hr', hti'⟩
    set S := (Finset.univ : Finset (ZMod m)).sigma (fun t => Finset.range (lenOf k v t.val))
      with hS
    have hcard : S.card ≤ (Finset.univ : Finset (ZMod k)).card := by
      rw [Finset.card_sigma, Finset.card_univ, ZMod.card]
      simp only [Finset.card_range]
      have himg : (Finset.univ : Finset (ZMod m)).image ZMod.val = Finset.range m := by
        ext j
        rw [Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨t, _, rfl⟩
          exact ZMod.val_lt t
        · intro hj
          exact ⟨(j : ZMod m), Finset.mem_univ _, val_natCast_of_lt hj⟩
      rw [← Finset.sum_image (f := fun j => lenOf k v j) (fun a _ b _ h => ZMod.val_injective m h),
        himg, sum_lenOf hv hk]
    have hinj := Finset.inj_on_of_surj_on_of_card_le
      (fun (p : Σ _ : ZMod m, ℕ) (_ : p ∈ S) => (v (idx p.1) : ZMod k) + (p.2 : ZMod k))
      (fun _ _ => Finset.mem_univ _)
      (by
        intro b _
        obtain ⟨t₀, r₀, hr₀, h₀⟩ := exists_window_ofSorted hk b
        exact ⟨⟨t₀, r₀⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hr₀⟩,
          h₀⟩)
      hcard
    have hm1 : (⟨t', r'⟩ : Σ _ : ZMod m, ℕ) ∈ S :=
      Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hr'⟩
    have hm2 : (⟨t, r⟩ : Σ _ : ZMod m, ℕ) ∈ S :=
      Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hr⟩
    have := hinj hm1 hm2 (hti'.trans hti.symm)
    simp only [Sigma.mk.injEq] at this
    obtain ⟨h1, h2⟩ := this
    subst h1
    simp only [heq_eq_eq] at h2
    rw [h2]

omit [NeZero m] in
/-- A window has at most `k` positions. -/
lemma CutPlan.len_le [NeZero k] (P : CutPlan k m) (t : ZMod m) : P.len t ≤ k := by
  have hcard := Finset.card_le_univ (P.window t)
  rw [ZMod.card] at hcard
  calc P.len t = (P.window t).card := by
        unfold CutPlan.window
        rw [Finset.card_image_of_injOn, Finset.card_range]
        intro a ha b hb hab
        obtain ⟨q, _, hq⟩ := P.part (P.c t + (a : ZMod k))
        have h1 := hq (t, a) ⟨Finset.mem_range.mp ha, rfl⟩
        have h2 := hq (t, b) ⟨Finset.mem_range.mp hb, hab.symm⟩
        exact congrArg Prod.snd (h1.trans h2.symm)
    _ ≤ k := hcard

omit [NeZero m] in
/-- A position strictly inside a window is not a cut. -/
lemma CutPlan.not_cut_of_lt (P : CutPlan k m) {t t' : ZMod m} {r : ℕ} (hr0 : 0 < r)
    (hr : r < P.len t) : P.c t + (r : ZMod k) ≠ P.c t' := by
  intro h
  obtain ⟨p, _, hp⟩ := P.part (P.c t')
  have h1 := hp (t, r) ⟨hr, h⟩
  have h2 := hp (t', 0) ⟨P.len_pos t', by simp⟩
  have := congrArg Prod.snd (h1.trans h2.symm)
  simp only at this
  omega

/-- A nonempty set of positions, sorted, gives a cut plan whose cuts are exactly the set. -/
theorem exists_cutPlan [NeZero k] (C : Finset (ZMod k)) [NeZero C.card] :
    ∃ P : CutPlan k C.card, ∀ i, i ∈ C ↔ ∃ t, P.c t = i := by
  classical
  set S := C.image ZMod.val with hS
  have hSc : S.card = C.card :=
    Finset.card_image_of_injective _ (ZMod.val_injective k)
  set e := S.orderEmbOfFin hSc with he
  have hv : StrictMono (fun j => e j) := e.strictMono
  have hmem : ∀ j, e j ∈ S := fun j => Finset.orderEmbOfFin_mem S hSc j
  have hk : ∀ j, e j < k := by
    intro j
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hmem j)
    rw [← hi]
    exact ZMod.val_lt i
  refine ⟨CutPlan.ofSorted (fun j => e j) hv hk, fun i => ?_⟩
  constructor
  · intro hi
    have hiS : i.val ∈ S := Finset.mem_image_of_mem _ hi
    have hrange : i.val ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact hiS
    obtain ⟨j, hj⟩ := hrange
    refine ⟨(j.val : ZMod C.card), ?_⟩
    change ((e (idx (j.val : ZMod C.card)) : ℕ) : ZMod k) = i
    rw [idx_natCast j.isLt, Fin.eta, hj, ZMod.natCast_zmod_val]
  · rintro ⟨t, rfl⟩
    change ((e (idx t) : ℕ) : ZMod k) ∈ C
    obtain ⟨i, hi, hie⟩ := Finset.mem_image.mp (hmem (idx t))
    rw [← hie, ZMod.natCast_zmod_val]
    exact hi

end CutValue

end BaseMonoidLattice
