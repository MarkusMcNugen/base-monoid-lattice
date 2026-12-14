/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.RandomWidthExit

/-!
# Means over the stationary square, and its exits in blocks

`docs/MULTI_BASE_LATTICE.md`, the width paragraph; `RandomWidthExit.lean` for the exits. On the
`m` by `m` square with both boundaries of mean `a` and weights of mean `p`, the stationary value's
mean is read against blocks of its exits.

* `Ej`: the mean over the bottom bits and the rows together, linear and monotone on lists of the
  right lengths (`Ej_lin`, `Ej_add`, `Ej_sum`, `Ej_mono`), with the bottom bits, the left bits and
  the weights each read alone (`Ej_xs`, `Ej_fst`, `Ej_snd`); the stationary value has mean `2 m a`
  (`Ej_stat`).
* `Ev_take`, `Ev_cnt_take`: the first `K` of `m` bits are `K` bits, their count of mean `K q`.
* `exits_blocks_bot`, `exits_blocks_left`: exits taken in blocks of `b`, block `j` read at the
  count up to its last exit and the box from its first.
* `cast_sup_le`: the largest of some naturals is at most any bound on their centers plus the sum
  of their distances to them.
* `Ej_absX_le`, `Ej_absY_le`: a block's distance to its mean has mean at most `2 sqrt m`.
-/

@[expose] public section

namespace BaseMonoidLattice

namespace RandomWidth

/-! ### The mean over the stationary square -/

/-- The mean over the bottom bits and the rows of the `m` by `m` square, both boundaries of mean
`a`, the weights of mean `p`. -/
noncomputable def Ej (a p : ℝ) (m : ℕ) (F : List Bool → List (Bool × List Bool) → ℝ) : ℝ :=
  Ev a m (fun xs => Er a p m m (fun rs => F xs rs))

lemma Ej_lin (a p α β : ℝ) (m : ℕ) (F G : List Bool → List (Bool × List Bool) → ℝ) :
    Ej a p m (fun xs rs => α * F xs rs + β * G xs rs) = α * Ej a p m F + β * Ej a p m G := by
  unfold Ej
  rw [show (fun xs => Er a p m m (fun rs => α * F xs rs + β * G xs rs)) =
      (fun xs => α * Er a p m m (fun rs => F xs rs) + β * Er a p m m (fun rs => G xs rs)) from
    funext (fun xs => Er_lin a p α β m m _ _)]
  exact Ev_lin a α β m _ _

lemma Ej_const (a p k : ℝ) (m : ℕ) : Ej a p m (fun _ _ => k) = k := by
  unfold Ej
  simp only [Er_const, Ev_const]

lemma Ej_add (a p : ℝ) (m : ℕ) (F G : List Bool → List (Bool × List Bool) → ℝ) :
    Ej a p m (fun xs rs => F xs rs + G xs rs) = Ej a p m F + Ej a p m G := by
  have h := Ej_lin a p 1 1 m F G
  simp only [one_mul] at h
  exact h

lemma Ej_sum (a p : ℝ) (m : ℕ) (R : Finset ℕ)
    (F : ℕ → List Bool → List (Bool × List Bool) → ℝ) :
    Ej a p m (fun xs rs => ∑ j ∈ R, F j xs rs) = ∑ j ∈ R, Ej a p m (F j) := by
  induction R using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Ej_const a p 0 m
  | @insert j R hj ih =>
    simp only [Finset.sum_insert hj]
    rw [Ej_add, ih]

lemma Er_mono_len {b p : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m n : ℕ) :
    ∀ {f g : List (Bool × List Bool) → ℝ},
      (∀ rs, rs.length = n → (∀ r ∈ rs, r.2.length = m) → f rs ≤ g rs) →
        Er b p m n f ≤ Er b p m n g := by
  induction n with
  | zero => intro f g h; exact h [] rfl (by simp)
  | succ n ih =>
    intro f g h
    exact Eb_mono hb0 hb1 (fun c => Ev_mono hp0 hp1 m (fun ws hws => ih (fun rs hrs hr =>
      h ((c, ws) :: rs) (by simp [hrs]) (by
        intro r hr'
        rcases List.mem_cons.mp hr' with rfl | h'
        · exact hws
        · exact hr r h'))))

lemma Ew_mono_len {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m n : ℕ) :
    ∀ {f g : List (List Bool) → ℝ},
      (∀ W, W.length = n → (∀ ws ∈ W, ws.length = m) → f W ≤ g W) →
        Ew p m n f ≤ Ew p m n g := by
  induction n with
  | zero => intro f g h; exact h [] rfl (by simp)
  | succ n ih =>
    intro f g h
    exact Ev_mono hp0 hp1 m (fun ws hws => ih (fun W hW hw =>
      h (ws :: W) (by simp [hW]) (by
        intro v hv
        rcases List.mem_cons.mp hv with rfl | h'
        · exact hws
        · exact hw v h')))

lemma Ej_mono {a p : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m : ℕ)
    {F G : List Bool → List (Bool × List Bool) → ℝ}
    (h : ∀ xs rs, xs.length = m → rs.length = m → (∀ r ∈ rs, r.2.length = m) →
      F xs rs ≤ G xs rs) : Ej a p m F ≤ Ej a p m G :=
  Ev_mono ha0 ha1 m (fun xs hxs => Er_mono_len ha0 ha1 hp0 hp1 m m (fun rs hrs hr =>
    h xs rs hxs hrs hr))

lemma Ej_xs (a p : ℝ) (m : ℕ) (f : List Bool → ℝ) : Ej a p m (fun xs _ => f xs) = Ev a m f := by
  unfold Ej
  simp only [Er_const]

lemma Ej_fst (a p : ℝ) (m : ℕ) (g : List Bool → ℝ) :
    Ej a p m (fun _ rs => g (rs.map Prod.fst)) = Ev a m g := by
  unfold Ej
  beta_reduce
  rw [Er_fst, Ev_const]

lemma Ej_snd (a p : ℝ) (m : ℕ) (h : List (List Bool) → ℝ) :
    Ej a p m (fun _ rs => h (rs.map Prod.snd)) = Ew p m m h := by
  unfold Ej
  beta_reduce
  rw [Er_snd, Ev_const]

/-- The stationary value on the square has mean `2 m a` when `a a = p (1 - a) (1 - a)`. -/
lemma Ej_stat {a p : ℝ} (h : a * a = p * ((1 - a) * (1 - a))) (m : ℕ) :
    Ej a p m (fun xs rs => (stat xs rs : ℝ)) = 2 * m * a := by
  unfold Ej
  rw [expect_stat h m m]
  ring

/-! ### The first bits -/

lemma Ev_take (q : ℝ) (K : ℕ) : ∀ (m : ℕ) (g : List Bool → ℝ), K ≤ m →
    Ev q m (fun l => g (l.take K)) = Ev q K g := by
  induction K with
  | zero => intro m g _; simp only [List.take_zero]; exact Ev_const q (g []) m
  | succ K ih =>
    intro m g hK
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    change Eb q (fun b => Ev q m' (fun l => g ((b :: l).take (K + 1)))) =
      Eb q (fun b => Ev q K (fun l => g (b :: l)))
    simp only [List.take_succ_cons]
    congr 1
    funext b
    exact ih m' (fun l => g (b :: l)) (by omega)

lemma Ev_cnt_take (q : ℝ) (m K : ℕ) (hK : K ≤ m) :
    Ev q m (fun l => (cnt (l.take K) : ℝ)) = K * q := by
  have h := Ev_take q K m (fun l => (cnt l : ℝ)) hK
  rw [Ev_cnt] at h
  exact h

lemma cnt_take_mono (l : List Bool) : ∀ {k K : ℕ}, k ≤ K → cnt (l.take k) ≤ cnt (l.take K) := by
  induction l with
  | nil => intro k K _; simp
  | cons x l ih =>
    intro k K hkK
    cases k with
    | zero => simp [cnt]
    | succ k =>
      cases K with
      | zero => omega
      | succ K =>
        simp only [List.take_succ_cons, cnt]
        have := ih (k := k) (K := K) (by omega)
        omega

lemma drop_drop' {α : Type*} (D : ℕ) :
    ∀ (l : List α) (e : ℕ), (l.drop D).drop e = l.drop (D + e) := by
  induction D with
  | zero => intro l e; simp
  | succ D ih =>
    intro l e
    cases l with
    | nil => simp
    | cons x l =>
      rw [List.drop_succ_cons, ih, show D + 1 + e = (D + e) + 1 by omega, List.drop_succ_cons]

lemma map_drop_drop (W : List (List Bool)) (D e : ℕ) :
    (W.map (List.drop D)).map (List.drop e) = W.map (List.drop (D + e)) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro ws _
  exact drop_drop' D ws e

/-! ### Exits in blocks -/

lemma block_facts (b k : ℕ) (hb : 1 ≤ b) :
    k / b * b ≤ k ∧ k < (k / b + 1) * b := by
  have h1 := Nat.div_add_mod' k b
  have h2 := Nat.mod_lt k (by omega : 0 < b)
  have h3 : (k / b + 1) * b = k / b * b + b := by ring
  constructor <;> omega

/-- Bottom exits in blocks of `b`: block `j` read at the count up to its last exit and the box
from its first. -/
lemma exits_blocks_bot (m b : ℕ) (hb : 1 ≤ b) (xs : List Bool) (W : List (List Bool))
    (hW : ∀ ws ∈ W, ws.length = m) :
    (Finset.range (m + 1)).sup (fun k => cnt (xs.take k) + lastL (m - k) (W.map (List.drop k))) ≤
      (Finset.range (m / b + 1)).sup (fun j => cnt (xs.take (min ((j + 1) * b) m)) +
        lastL (m - j * b) (W.map (List.drop (j * b)))) := by
  apply Finset.sup_le
  intro k hk
  have hk' := Finset.mem_range.mp hk
  obtain ⟨hjb, hkj⟩ := block_facts b k hb
  have hjJ : k / b < m / b + 1 := Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))
  have h1 : cnt (xs.take k) ≤ cnt (xs.take (min ((k / b + 1) * b) m)) :=
    cnt_take_mono xs (by omega)
  have h2 : lastL (m - k) (W.map (List.drop k)) ≤
      lastL (m - k / b * b) (W.map (List.drop (k / b * b))) := by
    have hW' : ∀ ws ∈ W.map (List.drop (k / b * b)), ws.length = m - k / b * b := by
      intro ws hws
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hws
      simp [hW v hv]
    have := lastL_mapDrop_le (m - k / b * b) (k - k / b * b) (W.map (List.drop (k / b * b))) hW'
      (by omega)
    rwa [map_drop_drop, show k / b * b + (k - k / b * b) = k by omega,
      show m - k / b * b - (k - k / b * b) = m - k by omega] at this
  calc cnt (xs.take k) + lastL (m - k) (W.map (List.drop k))
      ≤ cnt (xs.take (min ((k / b + 1) * b) m)) +
          lastL (m - k / b * b) (W.map (List.drop (k / b * b))) := Nat.add_le_add h1 h2
    _ ≤ _ := Finset.le_sup (f := fun j => cnt (xs.take (min ((j + 1) * b) m)) +
          lastL (m - j * b) (W.map (List.drop (j * b)))) (Finset.mem_range.mpr hjJ)

/-- Left exits in blocks of `b`: block `j` read at the count up to its last exit and the box from
its first. -/
lemma exits_blocks_left (m b : ℕ) (hb : 1 ≤ b) (T : List Bool) (W : List (List Bool))
    (hW : ∀ ws ∈ W, ws.length = m) (hWl : W.length = m) :
    (Finset.Icc 1 m).sup (fun l => cnt (T.take l) + lastL m (W.drop l)) ≤
      (Finset.range (m / b + 1)).sup (fun j => cnt (T.take (min ((j + 1) * b) m)) +
        lastL m (W.drop (j * b))) := by
  apply Finset.sup_le
  intro l hl
  have hl' := Finset.mem_Icc.mp hl
  obtain ⟨hjb, hlj⟩ := block_facts b l hb
  have hjJ : l / b < m / b + 1 := Nat.lt_succ_of_le (Nat.div_le_div_right hl'.2)
  have h1 : cnt (T.take l) ≤ cnt (T.take (min ((l / b + 1) * b) m)) :=
    cnt_take_mono T (by omega)
  have h2 : lastL m (W.drop l) ≤ lastL m (W.drop (l / b * b)) := by
    have hW' : ∀ ws ∈ W.drop (l / b * b), ws.length = m :=
      fun ws hws => hW ws (List.mem_of_mem_drop hws)
    have := lastL_drop_le m (l - l / b * b) (W.drop (l / b * b)) hW'
      (by rw [List.length_drop, hWl]; omega)
    rwa [drop_drop', show l / b * b + (l - l / b * b) = l by omega] at this
  calc cnt (T.take l) + lastL m (W.drop l)
      ≤ cnt (T.take (min ((l / b + 1) * b) m)) + lastL m (W.drop (l / b * b)) :=
        Nat.add_le_add h1 h2
    _ ≤ _ := Finset.le_sup (f := fun j => cnt (T.take (min ((j + 1) * b) m)) +
          lastL m (W.drop (j * b))) (Finset.mem_range.mpr hjJ)

/-! ### The largest of some values against their centers -/

/-- The largest of some naturals is at most any bound `M ≥ 0` on their centers plus the sum of
their distances to them. -/
lemma cast_sup_le {R : Finset ℕ} (X : ℕ → ℕ) (c : ℕ → ℝ) (M : ℝ) (hM : ∀ j ∈ R, c j ≤ M)
    (hM0 : 0 ≤ M) : ((R.sup X : ℕ) : ℝ) ≤ M + ∑ j ∈ R, |(X j : ℝ) - c j| := by
  have hS : 0 ≤ ∑ j ∈ R, |(X j : ℝ) - c j| := Finset.sum_nonneg (fun j _ => abs_nonneg _)
  rcases R.eq_empty_or_nonempty with hR | hR
  · subst hR
    simpa using hM0
  · obtain ⟨j₀, hj₀, hsup⟩ := Finset.exists_mem_eq_sup R hR X
    rw [hsup]
    have h1 : (X j₀ : ℝ) ≤ c j₀ + |(X j₀ : ℝ) - c j₀| := by
      linarith [le_abs_self ((X j₀ : ℝ) - c j₀)]
    have h2 : |(X j₀ : ℝ) - c j₀| ≤ ∑ j ∈ R, |(X j : ℝ) - c j| :=
      Finset.single_le_sum (f := fun j => |(X j : ℝ) - c j|) (fun j _ => abs_nonneg _) hj₀
    linarith [hM j₀ hj₀]

/-! ### A block's distance to its mean -/

/-- A bottom block's distance to its mean has mean at most `2 sqrt m`. -/
lemma Ej_absX_le {a p : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (m K D : ℕ) (hK : K ≤ m) :
    Ej a p m (fun xs rs => |((cnt (xs.take K) +
        lastL (m - D) ((rs.map Prod.snd).map (List.drop D)) : ℕ) : ℝ) -
      (K * a + Ew p (m - D) m (fun W => (lastL (m - D) W : ℝ)))|) ≤ 2 * Real.sqrt m := by
  set lam := Ew p (m - D) m (fun W => (lastL (m - D) W : ℝ)) with hlam
  have hpt : ∀ (xs : List Bool) (rs : List (Bool × List Bool)), |((cnt (xs.take K) +
        lastL (m - D) ((rs.map Prod.snd).map (List.drop D)) : ℕ) : ℝ) - (K * a + lam)| ≤
      |(cnt (xs.take K) : ℝ) - K * a| +
        |(lastL (m - D) ((rs.map Prod.snd).map (List.drop D)) : ℝ) - lam| := by
    intro xs rs
    push_cast
    rw [show (cnt (xs.take K) : ℝ) + (lastL (m - D) ((rs.map Prod.snd).map (List.drop D)) : ℝ) -
        (K * a + lam) = ((cnt (xs.take K) : ℝ) - K * a) +
          ((lastL (m - D) ((rs.map Prod.snd).map (List.drop D)) : ℝ) - lam) by ring]
    exact abs_add_le _ _
  calc _ ≤ Ej a p m (fun xs rs => |(cnt (xs.take K) : ℝ) - K * a| +
        |(lastL (m - D) ((rs.map Prod.snd).map (List.drop D)) : ℝ) - lam|) :=
        Ej_mono ha0 ha1 hp0 hp1 m (fun xs rs _ _ _ => hpt xs rs)
    _ = Ev a m (fun xs => |(cnt (xs.take K) : ℝ) - K * a|) +
        Ew p (m - D) m (fun W => |(lastL (m - D) W : ℝ) - lam|) := by
        rw [Ej_add a p m (fun xs _ => |(cnt (xs.take K) : ℝ) - K * a|)
          (fun _ rs => |(lastL (m - D) ((rs.map Prod.snd).map (List.drop D)) : ℝ) - lam|),
          Ej_xs, Ej_snd a p m (fun W => |(lastL (m - D) (W.map (List.drop D)) : ℝ) - lam|),
          Ew_mapDrop p m D m (fun W => |(lastL (m - D) W : ℝ) - lam|)]
    _ ≤ Real.sqrt m + Real.sqrt m := by
        apply add_le_add
        · have h := Ev_abs_le_sqrt ha0 ha1 m (fun l => (cnt (l.take K) : ℝ))
          rw [Ev_cnt_take a m K hK] at h
          exact le_trans h (Real.sqrt_le_sqrt (varV_cnt_take_le ha0 ha1 m K))
        · have h := Ew_abs_le_sqrt hp0 hp1 (m - D) m (fun W => (lastL (m - D) W : ℝ))
          rw [← hlam] at h
          exact le_trans h (Real.sqrt_le_sqrt (varW_lastL_le hp0 hp1 (m - D) m))
    _ = 2 * Real.sqrt m := by ring

/-- A left block's distance to its mean has mean at most `2 sqrt m`. -/
lemma Ej_absY_le {a p : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (m K D : ℕ) (hK : K ≤ m) :
    Ej a p m (fun _ rs => |((cnt ((rs.map Prod.fst).take K) +
        lastL m ((rs.map Prod.snd).drop D) : ℕ) : ℝ) -
      (K * a + Ew p m (m - D) (fun W => (lastL m W : ℝ)))|) ≤ 2 * Real.sqrt m := by
  set mu := Ew p m (m - D) (fun W => (lastL m W : ℝ)) with hmu
  have hpt : ∀ (rs : List (Bool × List Bool)),
      |((cnt ((rs.map Prod.fst).take K) +
        lastL m ((rs.map Prod.snd).drop D) : ℕ) : ℝ) - (K * a + mu)| ≤
      |(cnt ((rs.map Prod.fst).take K) : ℝ) - K * a| +
        |(lastL m ((rs.map Prod.snd).drop D) : ℝ) - mu| := by
    intro rs
    push_cast
    rw [show (cnt ((rs.map Prod.fst).take K) : ℝ) + (lastL m ((rs.map Prod.snd).drop D) : ℝ) -
        (K * a + mu) = ((cnt ((rs.map Prod.fst).take K) : ℝ) - K * a) +
          ((lastL m ((rs.map Prod.snd).drop D) : ℝ) - mu) by ring]
    exact abs_add_le _ _
  calc _ ≤ Ej a p m (fun _ rs => |(cnt ((rs.map Prod.fst).take K) : ℝ) - K * a| +
        |(lastL m ((rs.map Prod.snd).drop D) : ℝ) - mu|) :=
        Ej_mono ha0 ha1 hp0 hp1 m (fun _ rs _ _ _ => hpt rs)
    _ = Ev a m (fun T => |(cnt (T.take K) : ℝ) - K * a|) +
        Ew p m (m - D) (fun W => |(lastL m W : ℝ) - mu|) := by
        rw [Ej_add a p m (fun _ rs => |(cnt ((rs.map Prod.fst).take K) : ℝ) - K * a|)
          (fun _ rs => |(lastL m ((rs.map Prod.snd).drop D) : ℝ) - mu|),
          Ej_fst a p m (fun T => |(cnt (T.take K) : ℝ) - K * a|),
          Ej_snd a p m (fun W => |(lastL m (W.drop D) : ℝ) - mu|),
          Ew_drop p m D m (fun W => |(lastL m W : ℝ) - mu|)]
    _ ≤ Real.sqrt m + Real.sqrt m := by
        apply add_le_add
        · have h := Ev_abs_le_sqrt ha0 ha1 m (fun l => (cnt (l.take K) : ℝ))
          rw [Ev_cnt_take a m K hK] at h
          exact le_trans h (Real.sqrt_le_sqrt (varV_cnt_take_le ha0 ha1 m K))
        · have h := Ew_abs_le_sqrt hp0 hp1 m (m - D) (fun W => (lastL m W : ℝ))
          rw [← hmu] at h
          refine le_trans h (Real.sqrt_le_sqrt (le_trans (varW_lastL_le hp0 hp1 m (m - D)) ?_))
          exact_mod_cast Nat.sub_le m D
    _ = 2 * Real.sqrt m := by ring

end RandomWidth

end BaseMonoidLattice
