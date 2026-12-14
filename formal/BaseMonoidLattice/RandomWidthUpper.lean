/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.RandomWidthBurke

/-!
# The last-passage value among Bernoulli points: the exact upper bound

`docs/MULTI_BASE_LATTICE.md`, the width paragraph; `RandomWidthBurke.lean` for the stationary
value. On `m` columns and `n` rows of sites, each occupied independently with probability `p`,
the last-passage value with no boundary is computed row by row by
`L (i, j) = max (L (i - 1, j)) (L (i, j - 1)) (L (i - 1, j - 1) + w (i, j))`
(`rowv`, `nextRow`, `topv`), and `lastL` is its value at the far corner.

* `topv_incr`: over a bottom row whose values are the running counts of its increments, the
  values of the top row are the left boundary's count plus the running counts of the increments
  `top` carries up, so the stationary value is the value at the far corner (`stat_eq`).
* `topv_mono`: the values are monotone in the bottom row and in the left boundary bits, so the
  value with no boundary is at most the stationary one (`lastL_le_stat`).
* `expect_lastL_le`: its mean is at most `m a + n b` for every `a, b` in `[0, 1]` with
  `a b = p (1 - a) (1 - b)`; with `p = s^2` and `a = b = s / (1 + s)` that is
  `(m + n) s / (1 + s)` (`expect_lastL_le_sq`), and `2 m / 3` on the square at `p = 1 / 4`
  (`expect_lastL_le_quarter`).
-/

@[expose] public section

namespace BaseMonoidLattice

namespace RandomWidth

/-- The values `v, v + x₁, v + x₁ + x₂, …` along a row from its left value `v` and its increments
`x₁, x₂, …`. -/
def incr : ℕ → List Bool → List ℕ
  | v, [] => [v]
  | v, x :: xs => v :: incr (v + x.toNat) xs

lemma incr_cons_tail (v : ℕ) (l : List Bool) : incr v l = v :: (incr v l).tail := by
  cases l <;> rfl

lemma getLastD_incr (l : List Bool) : ∀ (v d : ℕ), (incr v l).getLastD d = v + cnt l := by
  induction l with
  | nil => intro v d; simp [incr, cnt]
  | cons x l ih =>
    intro v d
    simp only [incr, List.getLastD_cons, ih, cnt]
    omega

/-- One row of values: `l` its left value, `p0` the value below its left end, `ps` the remaining
values of the row below, `ws` the row's weights. -/
def rowv : ℕ → ℕ → List ℕ → List Bool → List ℕ
  | l, p0, p1 :: ps, w :: ws => l :: rowv (max (max l p1) (p0 + w.toNat)) p1 ps ws
  | l, _, [], _ => [l]
  | l, _, _ :: _, [] => [l]

/-- The row of values above the values `pv`, its left value raised by the bit `c`, with the
weights `ws`. -/
def nextRow : List ℕ → Bool → List Bool → List ℕ
  | [], _, _ => []
  | p0 :: ps, c, ws => rowv (p0 + c.toNat) p0 ps ws

/-- The values of the top row of a stack of rows over the values `pv`, each row a left boundary
bit and its weights, taken from the bottom up. -/
def topv (pv : List ℕ) : List (Bool × List Bool) → List ℕ
  | [] => pv
  | r :: rs => topv (nextRow pv r.1 r.2) rs

lemma cell_max (p : ℕ) (x c w : Bool) :
    max (max (p + c.toNat) (p + x.toNat)) (p + w.toNat) = p + x.toNat + (cell x c w).2.toNat := by
  cases x <;> cases c <;> cases w <;> simp

lemma cell_sum (x c w : Bool) :
    x.toNat + (cell x c w).2.toNat = c.toNat + (cell x c w).1.toNat := by
  cases x <;> cases c <;> cases w <;> rfl

/-- A row of values over the running counts of the increments `xs`, its left value raised by `c`,
is the running count of the increments its cells put above it. -/
lemma rowv_incr (xs : List Bool) : ∀ (ws : List Bool) (p : ℕ) (c : Bool),
    rowv (p + c.toNat) p (incr p xs).tail ws = incr (p + c.toNat) (row c xs ws).1 := by
  induction xs with
  | nil => intro ws p c; rfl
  | cons x xs ih =>
    intro ws p c
    cases ws with
    | nil =>
      change rowv (p + c.toNat) p (incr (p + x.toNat) xs) [] = [p + c.toNat]
      rw [incr_cons_tail]
      rfl
    | cons w ws =>
      change rowv (p + c.toNat) p (incr (p + x.toNat) xs) (w :: ws) =
        incr (p + c.toNat) ((cell x c w).1 :: (row (cell x c w).2 xs ws).1)
      rw [incr_cons_tail (p + x.toNat) xs]
      change (p + c.toNat) :: rowv (max (max (p + c.toNat) (p + x.toNat)) (p + w.toNat))
          (p + x.toNat) (incr (p + x.toNat) xs).tail ws =
        (p + c.toNat) :: incr (p + c.toNat + (cell x c w).1.toNat) (row (cell x c w).2 xs ws).1
      rw [cell_max, ih ws (p + x.toNat) (cell x c w).2,
        show p + x.toNat + (cell x c w).2.toNat = p + c.toNat + (cell x c w).1.toNat by
          have := cell_sum x c w
          omega]

/-- Over a bottom row of running counts, the top row is the left boundary's count plus the
running counts of the increments `top` carries up. -/
lemma topv_incr (rs : List (Bool × List Bool)) : ∀ (p : ℕ) (xs : List Bool),
    topv (incr p xs) rs = incr (p + cnt (rs.map Prod.fst)) (top xs rs) := by
  induction rs with
  | nil => intro p xs; simp [topv, top, cnt]
  | cons r rs ih =>
    intro p xs
    have hrow : nextRow (incr p xs) r.1 r.2 = incr (p + r.1.toNat) (row r.1 xs r.2).1 := by
      rw [incr_cons_tail p xs]
      exact rowv_incr xs r.2 p r.1
    change topv (nextRow (incr p xs) r.1 r.2) rs =
      incr (p + cnt (r.1 :: rs.map Prod.fst)) (top (row r.1 xs r.2).1 rs)
    rw [hrow, ih]
    simp only [cnt]
    congr 1
    omega

/-- The stationary value is the value at the far corner. -/
lemma stat_eq (xs : List Bool) (rs : List (Bool × List Bool)) :
    (topv (incr 0 xs) rs).getLastD 0 = stat xs rs := by
  rw [topv_incr, getLastD_incr, stat]
  omega

/-- The last-passage value with no boundary at the far corner of the rows of weights `wss`, `m`
columns to a row. -/
def lastL (m : ℕ) (wss : List (List Bool)) : ℕ :=
  (topv (incr 0 (List.replicate m false)) (wss.map (fun ws => (false, ws)))).getLastD 0

lemma rowv_mono (ps ps' : List ℕ) (hps : List.Forall₂ (· ≤ ·) ps ps') :
    ∀ (ws : List Bool) (l l' p0 p0' : ℕ), l ≤ l' → p0 ≤ p0' →
      List.Forall₂ (· ≤ ·) (rowv l p0 ps ws) (rowv l' p0' ps' ws) := by
  induction hps with
  | nil => intro ws l l' p0 p0' hl _; exact List.Forall₂.cons hl List.Forall₂.nil
  | cons hab _ ih =>
    intro ws l l' p0 p0' hl hp0
    cases ws with
    | nil => exact List.Forall₂.cons hl List.Forall₂.nil
    | cons w ws =>
      exact List.Forall₂.cons hl
        (ih ws _ _ _ _ (max_le_max (max_le_max hl hab) (Nat.add_le_add_right hp0 _)) hab)

lemma nextRow_mono {pv pv' : List ℕ} (h : List.Forall₂ (· ≤ ·) pv pv') {c c' : Bool}
    (hc : c.toNat ≤ c'.toNat) (ws : List Bool) :
    List.Forall₂ (· ≤ ·) (nextRow pv c ws) (nextRow pv' c' ws) := by
  cases h with
  | nil => exact List.Forall₂.nil
  | cons h0 hps => exact rowv_mono _ _ hps ws _ _ _ _ (Nat.add_le_add h0 hc) h0

/-- The values are monotone in the bottom row and in the left boundary bits. -/
lemma topv_mono {rs rs' : List (Bool × List Bool)}
    (hr : List.Forall₂ (fun r r' => r.1.toNat ≤ r'.1.toNat ∧ r.2 = r'.2) rs rs') :
    ∀ {pv pv' : List ℕ}, List.Forall₂ (· ≤ ·) pv pv' →
      List.Forall₂ (· ≤ ·) (topv pv rs) (topv pv' rs') := by
  induction hr with
  | nil => intro pv pv' h; exact h
  | cons hrr _ ih =>
    intro pv pv' h
    obtain ⟨hc, hw⟩ := hrr
    apply ih
    rw [← hw]
    exact nextRow_mono h hc _

lemma getLastD_mono {l l' : List ℕ} (h : List.Forall₂ (· ≤ ·) l l') :
    ∀ {d d' : ℕ}, d ≤ d' → l.getLastD d ≤ l'.getLastD d' := by
  induction h with
  | nil => intro d d' hd; exact hd
  | cons hab _ ih =>
    intro d d' _
    simp only [List.getLastD_cons]
    exact ih hab

lemma incr_replicate_le (xs : List Bool) : ∀ (v v' : ℕ), v ≤ v' →
    List.Forall₂ (· ≤ ·) (incr v (List.replicate xs.length false)) (incr v' xs) := by
  induction xs with
  | nil => intro v v' h; exact List.Forall₂.cons h List.Forall₂.nil
  | cons x xs ih =>
    intro v v' h
    exact List.Forall₂.cons h (ih v (v' + x.toNat) (by simpa using Nat.le_add_right_of_le h))

lemma rows_false_le (rs : List (Bool × List Bool)) :
    List.Forall₂ (fun r r' => r.1.toNat ≤ r'.1.toNat ∧ r.2 = r'.2)
      ((rs.map Prod.snd).map (fun ws => (false, ws))) rs := by
  induction rs with
  | nil => exact List.Forall₂.nil
  | cons r rs ih => exact List.Forall₂.cons ⟨by simp, rfl⟩ ih

/-- The value with no boundary is at most the stationary value on the same weights. -/
lemma lastL_le_stat (xs : List Bool) (rs : List (Bool × List Bool)) :
    lastL xs.length (rs.map Prod.snd) ≤ stat xs rs := by
  rw [← stat_eq]
  exact getLastD_mono (topv_mono (rows_false_le rs) (incr_replicate_le xs 0 0 le_rfl)) le_rfl

lemma Eb_mono {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {f g : Bool → ℝ} (h : ∀ b, f b ≤ g b) :
    Eb q f ≤ Eb q g :=
  add_le_add (mul_le_mul_of_nonneg_left (h true) hq0)
    (mul_le_mul_of_nonneg_left (h false) (by linarith))

lemma Ev_mono {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m : ℕ) : ∀ {f g : List Bool → ℝ},
    (∀ l, l.length = m → f l ≤ g l) → Ev q m f ≤ Ev q m g := by
  induction m with
  | zero => intro f g h; exact h [] rfl
  | succ m ih =>
    intro f g h
    exact Eb_mono hq0 hq1 (fun b => ih (fun l hl => h (b :: l) (by simp [hl])))

lemma Er_mono {b p : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m n : ℕ) :
    ∀ {f g : List (Bool × List Bool) → ℝ}, (∀ rs, f rs ≤ g rs) →
      Er b p m n f ≤ Er b p m n g := by
  induction n with
  | zero => intro f g h; exact h []
  | succ n ih =>
    intro f g h
    exact Eb_mono hb0 hb1
      (fun c => Ev_mono hp0 hp1 m (fun ws _ => ih (fun rs => h ((c, ws) :: rs))))

/-- Expectation over `n` independent rows of `m` weights of mean `p`. -/
noncomputable def Ew (p : ℝ) (m : ℕ) : ℕ → (List (List Bool) → ℝ) → ℝ
  | 0, f => f []
  | n + 1, f => Ev p m (fun ws => Ew p m n (fun wss => f (ws :: wss)))

/-- A function of the weights alone has the same mean with the left boundary bits beside them. -/
lemma Er_snd (b p : ℝ) (m n : ℕ) : ∀ f : List (List Bool) → ℝ,
    Er b p m n (fun rs => f (rs.map Prod.snd)) = Ew p m n f := by
  induction n with
  | zero => intro f; rfl
  | succ n ih =>
    intro f
    change Eb b (fun c => Ev p m (fun ws => Er b p m n (fun rs => f (ws :: rs.map Prod.snd)))) =
      Ev p m (fun ws => Ew p m n (fun wss => f (ws :: wss)))
    rw [show (fun ws => Er b p m n (fun rs => f (ws :: rs.map Prod.snd))) =
        (fun ws => Ew p m n (fun wss => f (ws :: wss))) from
      funext (fun ws => ih (fun wss => f (ws :: wss))), Eb_const]

/-- The mean of the last-passage value with no boundary is at most `m a + n b`, for every `a`, `b`
in `[0, 1]` with `a b = p (1 - a) (1 - b)`. -/
theorem expect_lastL_le {a b p : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : a * b = p * ((1 - a) * (1 - b))) (m n : ℕ) :
    Ew p m n (fun wss => (lastL m wss : ℝ)) ≤ m * a + n * b := by
  have hE : Ev a m (fun _ => Er b p m n (fun rs => (lastL m (rs.map Prod.snd) : ℝ))) =
      Ew p m n (fun wss => (lastL m wss : ℝ)) := by
    rw [Ev_const]
    exact Er_snd b p m n (fun wss => (lastL m wss : ℝ))
  rw [← hE, ← expect_stat h m n]
  apply Ev_mono ha0 ha1 m
  intro xs hxs
  apply Er_mono hb0 hb1 hp0 hp1 m n
  intro rs
  have h1 := lastL_le_stat xs rs
  rw [hxs] at h1
  exact_mod_cast h1

/-- With `p = s^2` and `a = b = s / (1 + s)`: the mean is at most `(m + n) s / (1 + s)`. -/
theorem expect_lastL_le_sq {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (m n : ℕ) :
    Ew (s ^ 2) m n (fun wss => (lastL m wss : ℝ)) ≤ (m + n) * (s / (1 + s)) := by
  have h1s : 0 < 1 + s := by linarith
  have hne : (1 + s) ≠ 0 := h1s.ne'
  have ha0 : 0 ≤ s / (1 + s) := div_nonneg hs0 h1s.le
  have ha1 : s / (1 + s) ≤ 1 := by rw [div_le_one h1s]; linarith
  have hp0 : 0 ≤ s ^ 2 := sq_nonneg s
  have hp1 : s ^ 2 ≤ 1 := by nlinarith
  have hb : s / (1 + s) * (s / (1 + s)) =
      s ^ 2 * ((1 - s / (1 + s)) * (1 - s / (1 + s))) := by
    field_simp
    ring
  have h := expect_lastL_le ha0 ha1 ha0 ha1 hp0 hp1 hb m n
  calc Ew (s ^ 2) m n (fun wss => (lastL m wss : ℝ))
      ≤ m * (s / (1 + s)) + n * (s / (1 + s)) := h
    _ = (m + n) * (s / (1 + s)) := by ring

/-- At `p = 1 / 4` the last-passage value with no boundary on the `m` by `m` square has mean at
most `2 m / 3`. -/
theorem expect_lastL_le_quarter (m : ℕ) :
    Ew (1 / 4) m m (fun wss => (lastL m wss : ℝ)) ≤ 2 * m / 3 := by
  have h := expect_lastL_le_sq (s := 1 / 2) (by norm_num) (by norm_num) m m
  have h4 : ((1 : ℝ) / 2) ^ 2 = 1 / 4 := by norm_num
  rw [h4] at h
  calc Ew (1 / 4) m m (fun wss => (lastL m wss : ℝ))
      ≤ (m + m) * ((1 / 2) / (1 + 1 / 2)) := h
    _ = 2 * m / 3 := by ring

end RandomWidth

end BaseMonoidLattice
