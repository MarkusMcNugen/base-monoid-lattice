/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.RandomWidthVariance

/-!
# The exit decomposition of the stationary last-passage value

`docs/MULTI_BASE_LATTICE.md`, the width paragraph; `RandomWidthBurke.lean` and
`RandomWidthUpper.lean` for the values. The stationary value leaves its boundary somewhere: along
the bottom after `k` columns, collecting the first `k` bottom bits, or up the left side after `l`
rows. What it collects after that is a value with no boundary on the box beyond.

* `Recur`, `ZeroBd`: a function on lattice points obeying the last-passage recursion on a box,
  and one vanishing on the axes. The values of a stack of rows obey it (`gv`, `gv_succ_succ`).
* `exit_le`: a function obeying the recursion is at most the best over the exits of the
  boundary's sum up to the exit plus the value with no boundary beyond it (`exits`).
* `sub_le_cols`, `sub_le_rows`: a value with no boundary on a box is at least the one on a box
  inside it.
* `stat_le_exits`: the stationary value is at most its best exit; `lastL_mapDrop_le`,
  `lastL_drop_le`: the value on fewer columns or rows is at most the full one; `Ev_drop`,
  `Ew_mapDrop`, `Ew_drop`: weights left out of a function do not change its mean.
-/

@[expose] public section

namespace BaseMonoidLattice

namespace RandomWidth

/-! ### The recursion on a box -/

/-- `F` obeys the last-passage recursion with weights `w` on the box of `M` columns and `N`
rows. -/
def Recur (w : ℕ → ℕ → ℕ) (M N : ℕ) (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ i j, i < M → j < N →
    F (i + 1) (j + 1) = max (max (F i (j + 1)) (F (i + 1) j)) (F i j + w (i + 1) (j + 1))

/-- `F` vanishes on the two axes. -/
def ZeroBd (F : ℕ → ℕ → ℕ) : Prop := (∀ j, F 0 j = 0) ∧ ∀ i, F i 0 = 0

lemma Recur_congr {w w' : ℕ → ℕ → ℕ} {M N : ℕ} {F : ℕ → ℕ → ℕ} (h : Recur w M N F)
    (hw : ∀ i j, i < M → j < N → w (i + 1) (j + 1) = w' (i + 1) (j + 1)) :
    Recur w' M N F := by
  intro i j hi hj
  rw [h i j hi hj, hw i j hi hj]

lemma recur_mono_i {w : ℕ → ℕ → ℕ} {M N : ℕ} {F : ℕ → ℕ → ℕ} (hF : Recur w M N F)
    (hz : ZeroBd F) {i j : ℕ} (hi : i < M) (hj : j ≤ N) : F i j ≤ F (i + 1) j := by
  cases j with
  | zero => rw [hz.2, hz.2]
  | succ j => rw [hF i j hi (by omega)]; omega

lemma recur_mono_j {w : ℕ → ℕ → ℕ} {M N : ℕ} {F : ℕ → ℕ → ℕ} (hF : Recur w M N F)
    (hz : ZeroBd F) {i j : ℕ} (hi : i ≤ M) (hj : j < N) : F i j ≤ F i (j + 1) := by
  cases i with
  | zero => rw [hz.1, hz.1]
  | succ i => rw [hF i j (by omega) hj]; omega

/-- The best over the exits: along the bottom after `k` columns, the bottom sum `S k` plus the
value `L k` with no boundary beyond; up the left side after `l ≥ 1` rows, `T l` plus `L' l`. -/
def exits (S T : ℕ → ℕ) (L L' : ℕ → ℕ → ℕ → ℕ) (i j : ℕ) : ℕ :=
  max ((Finset.range (i + 1)).sup (fun k => S k + L k (i - k) j))
    ((Finset.Icc 1 j).sup (fun l => T l + L' l i (j - l)))

lemma sup_add_le {s : Finset ℕ} {f : ℕ → ℕ} {c Y : ℕ} (h : ∀ x ∈ s, f x + c ≤ Y) (hc : c ≤ Y) :
    s.sup f + c ≤ Y := by
  have : s.sup f ≤ Y - c := Finset.sup_le (fun x hx => by have := h x hx; omega)
  omega

section Exits

variable {w : ℕ → ℕ → ℕ} {M N : ℕ} {S T : ℕ → ℕ} {L L' : ℕ → ℕ → ℕ → ℕ}
  (hL : ∀ k, Recur (fun i j => w (k + i) j) (M - k) N (L k)) (hLz : ∀ k, ZeroBd (L k))
  (hL' : ∀ l, Recur (fun i j => w i (l + j)) M (N - l) (L' l)) (hL'z : ∀ l, ZeroBd (L' l))

include hL hLz hL' hL'z in
lemma exits_mono_i {i j : ℕ} (hi : i < M) (hj : j ≤ N) :
    exits S T L L' i j ≤ exits S T L L' (i + 1) j := by
  apply max_le_max
  · apply Finset.sup_le
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have h1 : L k (i - k) j ≤ L k (i - k + 1) j :=
      recur_mono_i (hL k) (hLz k) (by omega) hj
    calc S k + L k (i - k) j ≤ S k + L k (i + 1 - k) j := by
          rw [show i + 1 - k = i - k + 1 by omega]; omega
      _ ≤ _ := Finset.le_sup (f := fun k => S k + L k (i + 1 - k) j)
          (Finset.mem_range.mpr (by omega))
  · apply Finset.sup_le
    intro l hl
    have hl' := Finset.mem_Icc.mp hl
    have h1 : L' l i (j - l) ≤ L' l (i + 1) (j - l) :=
      recur_mono_i (hL' l) (hL'z l) hi (by omega)
    calc T l + L' l i (j - l) ≤ T l + L' l (i + 1) (j - l) := by omega
      _ ≤ _ := Finset.le_sup (f := fun l => T l + L' l (i + 1) (j - l)) hl

include hL hLz hL' hL'z in
lemma exits_mono_j {i j : ℕ} (hi : i ≤ M) (hj : j < N) :
    exits S T L L' i j ≤ exits S T L L' i (j + 1) := by
  apply max_le_max
  · apply Finset.sup_le
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have h1 : L k (i - k) j ≤ L k (i - k) (j + 1) :=
      recur_mono_j (hL k) (hLz k) (by omega) hj
    calc S k + L k (i - k) j ≤ S k + L k (i - k) (j + 1) := by omega
      _ ≤ _ := Finset.le_sup (f := fun k => S k + L k (i - k) (j + 1)) hk
  · apply Finset.sup_le
    intro l hl
    have hl' := Finset.mem_Icc.mp hl
    have h1 : L' l i (j - l) ≤ L' l i (j - l + 1) :=
      recur_mono_j (hL' l) (hL'z l) hi (by omega)
    calc T l + L' l i (j - l) ≤ T l + L' l i (j + 1 - l) := by
          rw [show j + 1 - l = j - l + 1 by omega]; omega
      _ ≤ _ := Finset.le_sup (f := fun l => T l + L' l i (j + 1 - l))
          (Finset.mem_Icc.mpr ⟨hl'.1, by omega⟩)

include hL hL' in
lemma exits_step {i j : ℕ} (hi : i < M) (hj : j < N) :
    exits S T L L' i j + w (i + 1) (j + 1) ≤ exits S T L L' (i + 1) (j + 1) := by
  have hA : ∀ k ∈ Finset.range (i + 1), S k + L k (i - k) j + w (i + 1) (j + 1) ≤
      (Finset.range (i + 1 + 1)).sup (fun k => S k + L k (i + 1 - k) (j + 1)) := by
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hr := hL k (i - k) j (by omega) hj
    simp only [show k + (i - k + 1) = i + 1 by omega] at hr
    calc S k + L k (i - k) j + w (i + 1) (j + 1) ≤ S k + L k (i + 1 - k) (j + 1) := by
          rw [show i + 1 - k = i - k + 1 by omega, hr]; omega
      _ ≤ _ := Finset.le_sup (f := fun k => S k + L k (i + 1 - k) (j + 1))
          (Finset.mem_range.mpr (by omega))
  have hB : ∀ l ∈ Finset.Icc 1 j, T l + L' l i (j - l) + w (i + 1) (j + 1) ≤
      (Finset.Icc 1 (j + 1)).sup (fun l => T l + L' l (i + 1) (j + 1 - l)) := by
    intro l hl
    have hl' := Finset.mem_Icc.mp hl
    have hr := hL' l i (j - l) hi (by omega)
    simp only [show l + (j - l + 1) = j + 1 by omega] at hr
    calc T l + L' l i (j - l) + w (i + 1) (j + 1) ≤ T l + L' l (i + 1) (j + 1 - l) := by
          rw [show j + 1 - l = j - l + 1 by omega, hr]; omega
      _ ≤ _ := Finset.le_sup (f := fun l => T l + L' l (i + 1) (j + 1 - l))
          (Finset.mem_Icc.mpr ⟨hl'.1, by omega⟩)
  have hw : w (i + 1) (j + 1) ≤ exits S T L L' (i + 1) (j + 1) := by
    have := hA 0 (Finset.mem_range.mpr (by omega))
    unfold exits
    omega
  unfold exits at hw ⊢
  have h1 := sup_add_le hA (by have := hA 0 (Finset.mem_range.mpr (by omega)); omega)
  have h2 := sup_add_le (Y := max ((Finset.range (i + 1 + 1)).sup
      (fun k => S k + L k (i + 1 - k) (j + 1)))
    ((Finset.Icc 1 (j + 1)).sup (fun l => T l + L' l (i + 1) (j + 1 - l))))
    (fun l hl => le_trans (hB l hl) (le_max_right _ _)) hw
  omega

include hL hLz hL' hL'z in
/-- A function obeying the last-passage recursion is at most the best over its exits of the
boundary's sum up to the exit plus the value with no boundary beyond it. -/
theorem exit_le {G : ℕ → ℕ → ℕ} (hG : Recur w M N G) (hS : ∀ i, G i 0 = S i)
    (hT : ∀ j, 1 ≤ j → G 0 j = T j) :
    ∀ j i, i ≤ M → j ≤ N → G i j ≤ exits S T L L' i j := by
  intro j
  induction j with
  | zero =>
    intro i _ _
    unfold exits
    have h0 : S i + L i (i - i) 0 ≤ (Finset.range (i + 1)).sup (fun k => S k + L k (i - k) 0) :=
      Finset.le_sup (f := fun k => S k + L k (i - k) 0) (Finset.mem_range.mpr (by omega))
    rw [Nat.sub_self, (hLz i).1 0] at h0
    rw [hS]
    omega
  | succ j ihj =>
    intro i
    induction i with
    | zero =>
      intro _ _
      unfold exits
      have h0 : T (j + 1) + L' (j + 1) 0 (j + 1 - (j + 1)) ≤
          (Finset.Icc 1 (j + 1)).sup (fun l => T l + L' l 0 (j + 1 - l)) :=
        Finset.le_sup (f := fun l => T l + L' l 0 (j + 1 - l)) (Finset.mem_Icc.mpr (by omega))
      rw [Nat.sub_self, (hL'z (j + 1)).2 0] at h0
      rw [hT (j + 1) (by omega)]
      omega
    | succ i ihi =>
      intro hi hj
      rw [hG i j (by omega) (by omega)]
      have e1 := le_trans (ihi (by omega) hj)
        (exits_mono_i hL hLz hL' hL'z (S := S) (T := T) (by omega) hj)
      have e2 := le_trans (ihj (i + 1) hi (by omega))
        (exits_mono_j hL hLz hL' hL'z (S := S) (T := T) hi (by omega))
      have e3 := ihj i (by omega) (by omega)
      have e4 := exits_step hL hL' (S := S) (T := T) (i := i) (j := j) (by omega) (by omega)
      omega

end Exits

/-- A value with no boundary on a box is at least the one on the box from column `k` on. -/
theorem sub_le_cols {w : ℕ → ℕ → ℕ} {M N k : ℕ} {F F' : ℕ → ℕ → ℕ} (hF : Recur w M N F)
    (hF' : Recur (fun i j => w (k + i) j) (M - k) N F') (hF'z : ZeroBd F') :
    ∀ j i, k + i ≤ M → j ≤ N → F' i j ≤ F (k + i) j := by
  intro j
  induction j with
  | zero => intro i _ _; rw [hF'z.2]; omega
  | succ j ihj =>
    intro i
    induction i with
    | zero => intro _ _; rw [hF'z.1]; omega
    | succ i ihi =>
      intro hi hj
      rw [hF' i j (by omega) (by omega), show k + (i + 1) = k + i + 1 by omega,
        hF (k + i) j (by omega) (by omega)]
      have a := ihi (by omega) hj
      have b := ihj (i + 1) (by omega) (by omega)
      have c := ihj i (by omega) (by omega)
      simp only [show k + (i + 1) = k + i + 1 by omega] at b ⊢
      omega

/-- A value with no boundary on a box is at least the one on the box from row `l` on. -/
theorem sub_le_rows {w : ℕ → ℕ → ℕ} {M N l : ℕ} {F F' : ℕ → ℕ → ℕ} (hF : Recur w M N F)
    (hF' : Recur (fun i j => w i (l + j)) M (N - l) F') (hF'z : ZeroBd F') :
    ∀ j i, i ≤ M → l + j ≤ N → F' i j ≤ F i (l + j) := by
  intro j
  induction j with
  | zero => intro i _ _; rw [hF'z.2]; omega
  | succ j ihj =>
    intro i
    induction i with
    | zero => intro _ _; rw [hF'z.1]; omega
    | succ i ihi =>
      intro hi hj
      rw [hF' i j (by omega) (by omega), show l + (j + 1) = l + j + 1 by omega,
        hF i (l + j) (by omega) (by omega)]
      have a := ihi (by omega) hj
      have b := ihj (i + 1) hi (by omega)
      have c := ihj i (by omega) (by omega)
      simp only [show l + (j + 1) = l + j + 1 by omega] at a ⊢
      omega

/-! ### The values of a stack of rows obey the recursion -/

lemma rowv_length (ps : List ℕ) : ∀ (ws : List Bool) (l p0 : ℕ),
    (rowv l p0 ps ws).length = min ps.length ws.length + 1 := by
  induction ps with
  | nil => intro ws l p0; simp [rowv]
  | cons p1 ps ih =>
    intro ws l p0
    cases ws with
    | nil => simp [rowv]
    | cons w ws => simp only [rowv, List.length_cons, ih]; omega

lemma rowv_getD_zero (l p0 : ℕ) (ps : List ℕ) (ws : List Bool) :
    (rowv l p0 ps ws).getD 0 0 = l := by
  cases ps <;> cases ws <;> rfl

lemma rowv_getD_succ (ps : List ℕ) : ∀ (ws : List Bool) (l p0 t : ℕ),
    t < ps.length → t < ws.length →
      (rowv l p0 ps ws).getD (t + 1) 0 =
        max (max ((rowv l p0 ps ws).getD t 0) (ps.getD t 0))
          ((p0 :: ps).getD t 0 + (ws.getD t false).toNat) := by
  induction ps with
  | nil => intro ws l p0 t ht; simp at ht
  | cons p1 ps ih =>
    intro ws l p0 t ht hw
    cases ws with
    | nil => simp at hw
    | cons w ws =>
      cases t with
      | zero => simp only [rowv, List.getD_cons_succ, List.getD_cons_zero, rowv_getD_zero]
      | succ t =>
        simp only [rowv, List.getD_cons_succ]
        exact ih ws _ p1 t (by simpa using ht) (by simpa using hw)

lemma nextRow_length (p0 : ℕ) (ps : List ℕ) (c : Bool) (ws : List Bool)
    (hw : ps.length ≤ ws.length) : (nextRow (p0 :: ps) c ws).length = ps.length + 1 := by
  simp only [nextRow, rowv_length]
  omega

lemma nextRow_getD_succ (p0 : ℕ) (ps : List ℕ) (c : Bool) (ws : List Bool) (t : ℕ)
    (ht : t < ps.length) (hw : t < ws.length) :
    (nextRow (p0 :: ps) c ws).getD (t + 1) 0 =
      max (max ((nextRow (p0 :: ps) c ws).getD t 0) ((p0 :: ps).getD (t + 1) 0))
        ((p0 :: ps).getD t 0 + (ws.getD t false).toNat) := by
  rw [List.getD_cons_succ]
  exact rowv_getD_succ ps ws (p0 + c.toNat) p0 t ht hw

lemma topv_length (M : ℕ) (rs : List (Bool × List Bool)) (hrs : ∀ r ∈ rs, M ≤ r.2.length) :
    ∀ V : List ℕ, V.length = M + 1 → (topv V rs).length = M + 1 := by
  induction rs with
  | nil => intro V hV; exact hV
  | cons r rs ih =>
    intro V hV
    apply ih (fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr'))
    cases V with
    | nil => simp at hV
    | cons p0 ps =>
      have hps : ps.length = M := by simpa using hV
      have hr : M ≤ r.2.length := hrs r (by simp)
      rw [nextRow_length p0 ps r.1 r.2 (by omega)]
      omega

lemma topv_head (rs : List (Bool × List Bool)) : ∀ (p0 : ℕ) (ps : List ℕ),
    (topv (p0 :: ps) rs).getD 0 0 = p0 + cnt (rs.map Prod.fst) := by
  induction rs with
  | nil => intro p0 ps; simp [topv, cnt]
  | cons r rs ih =>
    intro p0 ps
    change (topv (rowv (p0 + r.1.toNat) p0 ps r.2) rs).getD 0 0 = _
    have hne : rowv (p0 + r.1.toNat) p0 ps r.2 =
        (p0 + r.1.toNat) :: (rowv (p0 + r.1.toNat) p0 ps r.2).tail := by
      cases ps <;> cases r.2 <;> rfl
    rw [hne, ih]
    simp only [List.map_cons, cnt]
    omega

/-- The value at column `i` of row `j` of the stack of rows `rs` over the bottom values `V`. -/
def gv (V : List ℕ) (rs : List (Bool × List Bool)) (i j : ℕ) : ℕ :=
  (topv V (rs.take j)).getD i 0

lemma gv_zero (V : List ℕ) (rs : List (Bool × List Bool)) (i : ℕ) : gv V rs i 0 = V.getD i 0 :=
  rfl

lemma gv_cons_succ (V : List ℕ) (r : Bool × List Bool) (rs : List (Bool × List Bool)) (i j : ℕ) :
    gv V (r :: rs) i (j + 1) = gv (nextRow V r.1 r.2) rs i j :=
  rfl

/-- The values of a stack of rows obey the last-passage recursion, the weight at `(i + 1, j + 1)`
being the `i`-th of row `j`. -/
lemma gv_succ_succ (M : ℕ) : ∀ (j : ℕ) (V : List ℕ) (rs : List (Bool × List Bool)),
    V.length = M + 1 → (∀ r ∈ rs, M ≤ r.2.length) → j < rs.length → ∀ i, i < M →
      gv V rs (i + 1) (j + 1) = max (max (gv V rs i (j + 1)) (gv V rs (i + 1) j))
        (gv V rs i j + ((rs.getD j (false, [])).2.getD i false).toNat) := by
  intro j
  induction j with
  | zero =>
    intro V rs hV hrs hj i hi
    cases rs with
    | nil => simp at hj
    | cons r rs =>
      cases V with
      | nil => simp at hV
      | cons p0 ps =>
        simp only [gv_cons_succ, gv_zero, List.getD_cons_zero]
        have hps : ps.length = M := by simpa using hV
        have hr : M ≤ r.2.length := hrs r (by simp)
        exact nextRow_getD_succ p0 ps r.1 r.2 i (by omega) (by omega)
  | succ j ih =>
    intro V rs hV hrs hj i hi
    cases rs with
    | nil => simp at hj
    | cons r rs =>
      have hrs' : ∀ r' ∈ rs, M ≤ r'.2.length := fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr')
      have hV' : (nextRow V r.1 r.2).length = M + 1 := by
        have := topv_length M [r] (fun r' hr' => hrs r' (by simp at hr'; simp [hr'])) V hV
        simpa [topv] using this
      simp only [gv_cons_succ, List.getD_cons_succ]
      exact ih (nextRow V r.1 r.2) rs hV' hrs' (by simpa using hj) i hi

lemma Recur_gv (M N : ℕ) (V : List ℕ) (rs : List (Bool × List Bool)) (hV : V.length = M + 1)
    (hrs : ∀ r ∈ rs, M ≤ r.2.length) (hN : N ≤ rs.length) :
    Recur (fun i j => ((rs.getD (j - 1) (false, [])).2.getD (i - 1) false).toNat) M N
      (gv V rs) := by
  intro i j hi hj
  exact gv_succ_succ M j V rs hV hrs (by omega) i hi

lemma gv_left (V : List ℕ) (hV : V ≠ []) (rs : List (Bool × List Bool)) (j : ℕ) :
    gv V rs 0 j = V.getD 0 0 + cnt ((rs.map Prod.fst).take j) := by
  obtain ⟨p0, ps, rfl⟩ : ∃ p0 ps, V = p0 :: ps := by
    cases V with
    | nil => exact absurd rfl hV
    | cons p0 ps => exact ⟨p0, ps, rfl⟩
  unfold gv
  rw [topv_head, List.map_take]
  rfl

/-! ### List lemmas -/

lemma getD_drop {α : Type*} (k : ℕ) : ∀ (l : List α) (j : ℕ) (d : α),
    (l.drop k).getD j d = l.getD (k + j) d := by
  induction k with
  | zero => intro l j d; simp
  | succ k ih =>
    intro l j d
    cases l with
    | nil => simp
    | cons a l =>
      rw [List.drop_succ_cons, ih, show k + 1 + j = k + j + 1 by omega, List.getD_cons_succ]

lemma getD_map {α β : Type*} (f : α → β) : ∀ (l : List α) (j : ℕ) (d : α),
    (l.map f).getD j (f d) = f (l.getD j d) := by
  intro l
  induction l with
  | nil => intro j d; simp
  | cons a l ih =>
    intro j d
    cases j with
    | zero => simp
    | succ j => simp only [List.map_cons, List.getD_cons_succ]; exact ih j d

lemma getD_snd (rs : List (Bool × List Bool)) : ∀ j : ℕ,
    (rs.getD j (false, [])).2 = (rs.map Prod.snd).getD j [] := by
  induction rs with
  | nil => intro j; simp
  | cons a rs ih =>
    intro j
    cases j with
    | zero => rfl
    | succ j => simp only [List.map_cons, List.getD_cons_succ]; exact ih j

lemma getD_map_false (wss : List (List Bool)) : ∀ j : ℕ,
    ((wss.map (fun ws => (false, ws))).getD j (false, [])).2 = wss.getD j [] := by
  induction wss with
  | nil => intro j; simp
  | cons a wss ih =>
    intro j
    cases j with
    | zero => rfl
    | succ j => simp only [List.map_cons, List.getD_cons_succ]; exact ih j

lemma getD_mapDrop (k : ℕ) (wss : List (List Bool)) : ∀ j : ℕ,
    (wss.map (List.drop k)).getD j [] = (wss.getD j []).drop k := by
  induction wss with
  | nil => intro j; simp
  | cons a wss ih =>
    intro j
    cases j with
    | zero => rfl
    | succ j => simp only [List.map_cons, List.getD_cons_succ]; exact ih j

lemma incr_ne_nil (v : ℕ) (xs : List Bool) : incr v xs ≠ [] := by
  cases xs <;> simp [incr]

lemma incr_getD (xs : List Bool) : ∀ (v i : ℕ), i ≤ xs.length →
    (incr v xs).getD i 0 = v + cnt (xs.take i) := by
  induction xs with
  | nil =>
    intro v i hi
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    simp [incr, cnt]
  | cons x xs ih =>
    intro v i hi
    cases i with
    | zero => simp [incr, cnt]
    | succ i =>
      simp only [incr, List.getD_cons_succ, List.take_succ_cons, cnt]
      rw [ih _ i (by simpa using hi)]
      omega

lemma incr_length (v : ℕ) (xs : List Bool) : (incr v xs).length = xs.length + 1 := by
  induction xs generalizing v with
  | nil => rfl
  | cons x xs ih => simp [incr, ih]

lemma incr_replicate_getD (M i : ℕ) : (incr 0 (List.replicate M false)).getD i 0 = 0 := by
  induction M generalizing i with
  | zero => cases i <;> rfl
  | succ M ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change (incr (0 + false.toNat) (List.replicate M false)).getD i 0 = 0
      exact ih i

lemma getLastD_eq_getD (M : ℕ) : ∀ (l : List ℕ) (d : ℕ), l.length = M + 1 →
    l.getLastD d = l.getD M 0 := by
  induction M with
  | zero =>
    intro l d hl
    match l, hl with
    | [a], _ => rfl
  | succ M ih =>
    intro l d hl
    match l, hl with
    | a :: l', hl' =>
      rw [List.getLastD_cons, ih l' a (by simpa using hl'), List.getD_cons_succ]

/-! ### The stationary value against its exits -/

/-- The grid of the value with no boundary on the rows of weights `wss`, `M` columns to a row. -/
def gL (M : ℕ) (wss : List (List Bool)) (i j : ℕ) : ℕ :=
  gv (incr 0 (List.replicate M false)) (wss.map (fun ws => (false, ws))) i j

lemma cnt_take_false (wss : List (List Bool)) : ∀ j : ℕ,
    cnt (((wss.map (fun ws => (false, ws))).map Prod.fst).take j) = 0 := by
  induction wss with
  | nil => intro j; simp [cnt]
  | cons a wss ih =>
    intro j
    cases j with
    | zero => simp [cnt]
    | succ j => simp only [List.map_cons, List.take_succ_cons, cnt]; simpa using ih j

lemma ZeroBd_gL (M : ℕ) (wss : List (List Bool)) : ZeroBd (gL M wss) := by
  constructor
  · intro j
    unfold gL
    rw [gv_left _ (incr_ne_nil _ _), incr_replicate_getD, cnt_take_false]
  · intro i
    exact incr_replicate_getD M i

lemma Recur_gL (M N : ℕ) (wss : List (List Bool)) (hw : ∀ ws ∈ wss, M ≤ ws.length)
    (hN : N ≤ wss.length) :
    Recur (fun i j => ((wss.getD (j - 1) []).getD (i - 1) false).toNat) M N (gL M wss) := by
  have h := Recur_gv M N (incr 0 (List.replicate M false)) (wss.map (fun ws => (false, ws)))
    (by rw [incr_length, List.length_replicate])
    (fun r hr => by
      obtain ⟨ws, hws, rfl⟩ := List.mem_map.mp hr
      exact hw ws hws)
    (by simpa using hN)
  refine Recur_congr h ?_
  intro i j _ _
  rw [getD_map_false]

lemma lastL_eq_gL (M : ℕ) (wss : List (List Bool)) (hw : ∀ ws ∈ wss, M ≤ ws.length) :
    lastL M wss = gL M wss M wss.length := by
  unfold lastL gL gv
  rw [show (wss.map (fun ws => (false, ws))).take wss.length = wss.map (fun ws => (false, ws)) by
    simp]
  apply getLastD_eq_getD
  apply topv_length M _ _ _ (by rw [incr_length, List.length_replicate])
  intro r hr
  obtain ⟨ws, hws, rfl⟩ := List.mem_map.mp hr
  exact hw ws hws

/-- The value with no boundary on the columns from `k` on is at most the full one. -/
theorem lastL_mapDrop_le (m k : ℕ) (wss : List (List Bool)) (hw : ∀ ws ∈ wss, ws.length = m)
    (hk : k ≤ m) : lastL (m - k) (wss.map (List.drop k)) ≤ lastL m wss := by
  have hw' : ∀ ws ∈ wss.map (List.drop k), m - k ≤ ws.length := by
    intro ws hws
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hws
    simp [hw v hv]
  rw [lastL_eq_gL _ _ hw', lastL_eq_gL m wss (fun ws hws => (hw ws hws).ge), List.length_map]
  have hF := Recur_gL m wss.length wss (fun ws hws => (hw ws hws).ge) le_rfl
  have hF' := Recur_gL (m - k) wss.length (wss.map (List.drop k)) hw' (by simp)
  have hF'' : Recur (fun i j => ((wss.getD (j - 1) []).getD (k + i - 1) false).toNat) (m - k)
      wss.length (gL (m - k) (wss.map (List.drop k))) := by
    refine Recur_congr hF' ?_
    intro i j _ _
    rw [getD_mapDrop, getD_drop, show k + (i + 1) - 1 = k + (i + 1 - 1) by omega]
  have hsub := sub_le_cols (k := k) hF hF'' (ZeroBd_gL _ _) wss.length (m - k) (by omega) le_rfl
  rwa [show k + (m - k) = m by omega] at hsub

/-- The value with no boundary on the rows from `l` on is at most the full one. -/
theorem lastL_drop_le (m l : ℕ) (wss : List (List Bool)) (hw : ∀ ws ∈ wss, ws.length = m)
    (hl : l ≤ wss.length) : lastL m (wss.drop l) ≤ lastL m wss := by
  have hw' : ∀ ws ∈ wss.drop l, m ≤ ws.length := fun ws hws => (hw ws (List.mem_of_mem_drop hws)).ge
  rw [lastL_eq_gL _ _ hw', lastL_eq_gL m wss (fun ws hws => (hw ws hws).ge), List.length_drop]
  have hF := Recur_gL m wss.length wss (fun ws hws => (hw ws hws).ge) le_rfl
  have hF' := Recur_gL m (wss.length - l) (wss.drop l) hw' (by simp)
  have hF'' : Recur (fun i j => ((wss.getD (l + j - 1) []).getD (i - 1) false).toNat) m
      (wss.length - l) (gL m (wss.drop l)) := by
    refine Recur_congr hF' ?_
    intro i j _ _
    rw [getD_drop, show l + (j + 1) - 1 = l + (j + 1 - 1) by omega]
  have hsub := sub_le_rows (l := l) hF hF'' (ZeroBd_gL _ _) (wss.length - l) m le_rfl (by omega)
  rwa [show l + (wss.length - l) = wss.length by omega] at hsub

/-- The stationary value is at most its best exit: the first `k` bottom bits plus the value with
no boundary on the columns from `k` on, or the first `l ≥ 1` left bits plus the one on the rows
from `l` on. -/
theorem stat_le_exits (m : ℕ) (xs : List Bool) (rs : List (Bool × List Bool))
    (hxs : xs.length = m) (hrs : ∀ r ∈ rs, r.2.length = m) :
    stat xs rs ≤ max ((Finset.range (m + 1)).sup
        (fun k => cnt (xs.take k) + lastL (m - k) ((rs.map Prod.snd).map (List.drop k))))
      ((Finset.Icc 1 rs.length).sup
        (fun l => cnt ((rs.map Prod.fst).take l) + lastL m ((rs.map Prod.snd).drop l))) := by
  have hw : ∀ ws ∈ rs.map Prod.snd, ws.length = m := by
    intro ws hws
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hws
    exact hrs r hr
  have hwl : (rs.map Prod.snd).length = rs.length := List.length_map _
  have hG : Recur (fun i j => (((rs.map Prod.snd).getD (j - 1) []).getD (i - 1) false).toNat)
      m rs.length (gv (incr 0 xs) rs) := by
    refine Recur_congr (Recur_gv m rs.length (incr 0 xs) rs (by rw [incr_length, hxs])
      (fun r hr => (hrs r hr).ge) le_rfl) ?_
    intro i j _ _
    rw [getD_snd]
  have hstat : stat xs rs = gv (incr 0 xs) rs m rs.length := by
    rw [← stat_eq]
    unfold gv
    rw [List.take_length]
    exact getLastD_eq_getD m _ 0
      (topv_length m rs (fun r hr => (hrs r hr).ge) _ (by rw [incr_length, hxs]))
  have hwk : ∀ k, ∀ ws ∈ (rs.map Prod.snd).map (List.drop k), m - k ≤ ws.length := by
    intro k ws hws
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hws
    simp [hw v hv]
  have hL : ∀ k, Recur (fun i j => (((rs.map Prod.snd).getD (j - 1) []).getD (k + i - 1)
      false).toNat) (m - k) rs.length (gL (m - k) ((rs.map Prod.snd).map (List.drop k))) := by
    intro k
    refine Recur_congr (Recur_gL (m - k) rs.length ((rs.map Prod.snd).map (List.drop k)) (hwk k)
      (by simp)) ?_
    intro i j _ _
    rw [getD_mapDrop, getD_drop, show k + (i + 1) - 1 = k + (i + 1 - 1) by omega]
  have hwl' : ∀ l, ∀ ws ∈ (rs.map Prod.snd).drop l, m ≤ ws.length :=
    fun l ws hws => (hw ws (List.mem_of_mem_drop hws)).ge
  have hL' : ∀ l, Recur (fun i j => (((rs.map Prod.snd).getD (l + j - 1) []).getD (i - 1)
      false).toNat) m (rs.length - l) (gL m ((rs.map Prod.snd).drop l)) := by
    intro l
    refine Recur_congr (Recur_gL m (rs.length - l) ((rs.map Prod.snd).drop l) (hwl' l)
      (by simp)) ?_
    intro i j _ _
    rw [getD_drop, show l + (j + 1) - 1 = l + (j + 1 - 1) by omega]
  have hex := exit_le
    (w := fun i j => (((rs.map Prod.snd).getD (j - 1) []).getD (i - 1) false).toNat)
    (M := m) (N := rs.length)
    (S := fun i => gv (incr 0 xs) rs i 0) (T := fun j => gv (incr 0 xs) rs 0 j)
    (L := fun k => gL (m - k) ((rs.map Prod.snd).map (List.drop k)))
    (L' := fun l => gL m ((rs.map Prod.snd).drop l))
    hL (fun k => ZeroBd_gL _ _) hL' (fun l => ZeroBd_gL _ _) hG
    (fun i => rfl) (fun j _ => rfl) rs.length m le_rfl le_rfl
  rw [hstat]
  refine le_trans hex (max_le_max (Finset.sup_mono_fun ?_) (Finset.sup_mono_fun ?_))
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    have e1 : gv (incr 0 xs) rs k 0 = cnt (xs.take k) := by
      rw [gv_zero, incr_getD xs 0 k (by omega)]
      omega
    have e2 : gL (m - k) ((rs.map Prod.snd).map (List.drop k)) (m - k) rs.length =
        lastL (m - k) ((rs.map Prod.snd).map (List.drop k)) := by
      rw [lastL_eq_gL _ _ (hwk k), List.length_map, hwl]
    beta_reduce
    rw [e1, e2]
  · intro l _
    have e1 : gv (incr 0 xs) rs 0 l = cnt ((rs.map Prod.fst).take l) := by
      rw [gv_left _ (incr_ne_nil _ _), incr_getD xs 0 0 (by omega)]
      simp [cnt]
    have e2 : gL m ((rs.map Prod.snd).drop l) m (rs.length - l) =
        lastL m ((rs.map Prod.snd).drop l) := by
      rw [lastL_eq_gL _ _ (hwl' l), List.length_drop, hwl]
    beta_reduce
    rw [e1, e2]

/-! ### Means over fewer weights -/

lemma Ev_drop (p : ℝ) (k : ℕ) : ∀ (m : ℕ) (g : List Bool → ℝ),
    Ev p m (fun ws => g (ws.drop k)) = Ev p (m - k) g := by
  induction k with
  | zero => intro m g; rfl
  | succ k ih =>
    intro m g
    cases m with
    | zero => rw [Nat.zero_sub]; rfl
    | succ m =>
      change Eb p (fun b => Ev p m (fun ws => g ((b :: ws).drop (k + 1)))) =
        Ev p (m + 1 - (k + 1)) g
      simp only [List.drop_succ_cons]
      rw [show m + 1 - (k + 1) = m - k by omega, ih m g, Eb_const]

/-- Leaving out the first `k` weights of every row: the mean over rows of `m - k` weights. -/
lemma Ew_mapDrop (p : ℝ) (m k : ℕ) : ∀ (n : ℕ) (F : List (List Bool) → ℝ),
    Ew p m n (fun wss => F (wss.map (List.drop k))) = Ew p (m - k) n F := by
  intro n
  induction n with
  | zero => intro F; rfl
  | succ n ih =>
    intro F
    change Ev p m (fun ws => Ew p m n (fun wss => F (ws.drop k :: wss.map (List.drop k)))) =
      Ev p (m - k) (fun ws => Ew p (m - k) n (fun wss => F (ws :: wss)))
    rw [show (fun (ws : List Bool) =>
          Ew p m n (fun wss => F (ws.drop k :: wss.map (List.drop k)))) =
        (fun (ws : List Bool) => Ew p (m - k) n (fun wss => F (ws.drop k :: wss))) from
      funext (fun ws => ih (fun wss => F (ws.drop k :: wss)))]
    exact Ev_drop p k m (fun ws => Ew p (m - k) n (fun wss => F (ws :: wss)))

/-- Leaving out the first `l` rows: the mean over `n - l` rows. -/
lemma Ew_drop (p : ℝ) (m l : ℕ) : ∀ (n : ℕ) (F : List (List Bool) → ℝ),
    Ew p m n (fun wss => F (wss.drop l)) = Ew p m (n - l) F := by
  induction l with
  | zero => intro n F; rfl
  | succ l ih =>
    intro n F
    cases n with
    | zero => rw [Nat.zero_sub]; rfl
    | succ n =>
      change Ev p m (fun ws => Ew p m n (fun wss => F ((ws :: wss).drop (l + 1)))) =
        Ew p m (n + 1 - (l + 1)) F
      simp only [List.drop_succ_cons]
      rw [show n + 1 - (l + 1) = n - l by omega, ih n F, Ev_const]

end RandomWidth

end BaseMonoidLattice
