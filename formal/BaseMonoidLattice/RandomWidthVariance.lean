/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.RandomWidthUpper

/-!
# Variance bounds for the last-passage value among Bernoulli points

`docs/MULTI_BASE_LATTICE.md`, the width paragraph; `RandomWidthUpper.lean` for the value. The
value's fluctuations are of order `sqrt n` against a mean of order `n`, by the Efron-Stein
inequality over rows: a chain strictly increasing in both coordinates takes at most one site from
a row, so replacing one row of weights moves the value by at most one.

* `varW_le`: over `n` independent rows, a function that one replaced row raises by at most one
  (`RowLip`) has variance at most `n`; `varV_le` is the same over independent bits (`BitLip`).
* `rowLip_lastL`: the value with no boundary is such a function: one row of any weights adds at
  most one to the values above it (`rowv_unit`), and a slack carries through the rows above
  unchanged (`rowv_slack`, `topv_slack`); so `varW_lastL_le`.
* `bitLip_cnt_take`: the count of set bits among the first `k` is such a function over bits.
* `Ev_abs_le_sqrt`, `Ew_abs_le_sqrt`: the mean absolute deviation is at most the square root of
  the variance.
-/

@[expose] public section

namespace BaseMonoidLattice

namespace RandomWidth

/-! ### Expectation over rows -/

lemma Ew_lin (p α β : ℝ) (m n : ℕ) : ∀ f g : List (List Bool) → ℝ,
    Ew p m n (fun wss => α * f wss + β * g wss) = α * Ew p m n f + β * Ew p m n g := by
  induction n with
  | zero => intro f g; rfl
  | succ n ih =>
    intro f g
    change Ev p m (fun ws => Ew p m n (fun wss => α * f (ws :: wss) + β * g (ws :: wss))) =
      α * Ev p m (fun ws => Ew p m n (fun wss => f (ws :: wss))) +
        β * Ev p m (fun ws => Ew p m n (fun wss => g (ws :: wss)))
    rw [show (fun ws => Ew p m n (fun wss => α * f (ws :: wss) + β * g (ws :: wss))) =
        (fun ws => α * Ew p m n (fun wss => f (ws :: wss)) +
          β * Ew p m n (fun wss => g (ws :: wss))) from
      funext (fun ws => ih (fun wss => f (ws :: wss)) (fun wss => g (ws :: wss)))]
    exact Ev_lin p α β m _ _

lemma Ew_const (p k : ℝ) (m n : ℕ) : Ew p m n (fun _ => k) = k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Ev p m (fun _ => Ew p m n (fun _ => k)) = k
    rw [ih, Ev_const]

lemma Ew_add_const (p k : ℝ) (m n : ℕ) (f : List (List Bool) → ℝ) :
    Ew p m n (fun wss => f wss + k) = Ew p m n f + k := by
  have h := Ew_lin p 1 k m n f (fun _ => 1)
  simp only [one_mul, mul_one, Ew_const] at h
  exact h

lemma Ew_mono {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m n : ℕ) :
    ∀ {f g : List (List Bool) → ℝ}, (∀ wss, f wss ≤ g wss) → Ew p m n f ≤ Ew p m n g := by
  induction n with
  | zero => intro f g h; exact h []
  | succ n ih =>
    intro f g h
    exact Ev_mono hp0 hp1 m (fun ws _ => ih (fun wss => h (ws :: wss)))

/-! ### Variances -/

/-- The variance over one bit of mean `q`. -/
noncomputable def VarB (q : ℝ) (f : Bool → ℝ) : ℝ := Eb q (fun b => (f b) ^ 2) - (Eb q f) ^ 2

/-- The variance over `m` independent bits of mean `q`. -/
noncomputable def VarV (q : ℝ) (m : ℕ) (f : List Bool → ℝ) : ℝ :=
  Ev q m (fun l => (f l) ^ 2) - (Ev q m f) ^ 2

/-- The variance over `n` independent rows of `m` weights of mean `p`. -/
noncomputable def VarW (p : ℝ) (m n : ℕ) (f : List (List Bool) → ℝ) : ℝ :=
  Ew p m n (fun wss => (f wss) ^ 2) - (Ew p m n f) ^ 2

lemma Ev_sq_dev (q c : ℝ) (m : ℕ) (f : List Bool → ℝ) :
    Ev q m (fun l => (f l - c) ^ 2) = VarV q m f + (Ev q m f - c) ^ 2 := by
  have h1 : (fun l => (f l - c) ^ 2) = (fun l => (1 * (f l) ^ 2 + (-2 * c) * f l) + c ^ 2) := by
    funext l; ring
  rw [h1, Ev_add_const, Ev_lin]
  simp only [VarV]
  ring

lemma Ew_sq_dev (p c : ℝ) (m n : ℕ) (f : List (List Bool) → ℝ) :
    Ew p m n (fun wss => (f wss - c) ^ 2) = VarW p m n f + (Ew p m n f - c) ^ 2 := by
  have h1 : (fun wss => (f wss - c) ^ 2) =
      (fun wss => (1 * (f wss) ^ 2 + (-2 * c) * f wss) + c ^ 2) := by
    funext wss; ring
  rw [h1, Ew_add_const, Ew_lin]
  simp only [VarW]
  ring

lemma VarV_le_sq_dev (q c : ℝ) (m : ℕ) (f : List Bool → ℝ) :
    VarV q m f ≤ Ev q m (fun l => (f l - c) ^ 2) := by
  rw [Ev_sq_dev]
  nlinarith [sq_nonneg (Ev q m f - c)]

lemma VarV_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m : ℕ) (f : List Bool → ℝ) :
    0 ≤ VarV q m f := by
  have h := Ev_sq_dev q (Ev q m f) m f
  have h0 : (Ev q m f - Ev q m f) ^ 2 = 0 := by ring
  rw [h0, add_zero] at h
  rw [← h]
  calc (0 : ℝ) = Ev q m (fun _ => 0) := (Ev_const q 0 m).symm
    _ ≤ Ev q m (fun l => (f l - Ev q m f) ^ 2) := Ev_mono hq0 hq1 m (fun l _ => sq_nonneg _)

lemma VarW_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m n : ℕ) (f : List (List Bool) → ℝ) :
    0 ≤ VarW p m n f := by
  have h := Ew_sq_dev p (Ew p m n f) m n f
  have h0 : (Ew p m n f - Ew p m n f) ^ 2 = 0 := by ring
  rw [h0, add_zero] at h
  rw [← h]
  calc (0 : ℝ) = Ew p m n (fun _ => 0) := (Ew_const p 0 m n).symm
    _ ≤ Ew p m n (fun wss => (f wss - Ew p m n f) ^ 2) :=
        Ew_mono hp0 hp1 m n (fun wss => sq_nonneg _)

/-- A function on one bit whose two values are within one of each other has variance at most
one. -/
lemma VarB_le_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (h : Bool → ℝ)
    (hlip : ∀ b b', h b ≤ h b' + 1) : VarB q h ≤ 1 := by
  have e : VarB q h = q * (1 - q) * (h true - h false) ^ 2 := by
    simp only [VarB, Eb]
    ring
  have a := hlip true false
  have b := hlip false true
  have hd : (h true - h false) ^ 2 ≤ 1 := by nlinarith
  have hq : q * (1 - q) ≤ 1 := by nlinarith
  rw [e]
  nlinarith [mul_nonneg hq0 (sub_nonneg.2 hq1), sq_nonneg (h true - h false)]

/-- A function on lists of `m` bits whose values are within one of each other has variance at
most one. -/
lemma VarV_le_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m : ℕ) (h : List Bool → ℝ)
    (hlip : ∀ l l', l.length = m → l'.length = m → h l ≤ h l' + 1) : VarV q m h ≤ 1 := by
  have hc_le : ∀ l, l.length = m → Ev q m h ≤ h l + 1 := by
    intro l hl
    calc Ev q m h ≤ Ev q m (fun _ => h l + 1) :=
          Ev_mono hq0 hq1 m (fun l' hl' => hlip l' l hl' hl)
      _ = h l + 1 := Ev_const _ _ _
  have hc_ge : ∀ l, l.length = m → h l - 1 ≤ Ev q m h := by
    intro l hl
    calc h l - 1 = Ev q m (fun _ => h l - 1) := (Ev_const _ _ _).symm
      _ ≤ Ev q m h := Ev_mono hq0 hq1 m (fun l' hl' => by
          have := hlip l l' hl hl'
          linarith)
  calc VarV q m h ≤ Ev q m (fun l => (h l - Ev q m h) ^ 2) := VarV_le_sq_dev _ _ _ _
    _ ≤ Ev q m (fun _ => 1) := Ev_mono hq0 hq1 m (fun l hl => by
        have a := hc_le l hl
        have b := hc_ge l hl
        nlinarith)
    _ = 1 := Ev_const _ _ _

/-! ### Efron-Stein -/

/-- Replacing one bit raises `f` by at most one. -/
def BitLip (f : List Bool → ℝ) : Prop :=
  ∀ (pre post : List Bool) (b b' : Bool), f (pre ++ b :: post) ≤ f (pre ++ b' :: post) + 1

/-- Replacing one row of weights, of length `m`, by another raises `f` by at most one. -/
def RowLip (m : ℕ) (f : List (List Bool) → ℝ) : Prop :=
  ∀ (pre post : List (List Bool)) (ws ws' : List Bool), ws.length = m → ws'.length = m →
    f (pre ++ ws :: post) ≤ f (pre ++ ws' :: post) + 1

/-- Efron-Stein over bits: over `m` independent bits a function that one replaced bit raises by
at most one has variance at most `m`. -/
theorem varV_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m : ℕ) :
    ∀ f, BitLip f → VarV q m f ≤ m := by
  induction m with
  | zero => intro f _; simp [VarV, Ev]
  | succ m ih =>
    intro f hf
    have hg : ∀ b, BitLip (fun l => f (b :: l)) := by
      intro b pre post x x'
      simpa using hf (b :: pre) post x x'
    have hdec : VarV q (m + 1) f =
        Eb q (fun b => VarV q m (fun l => f (b :: l))) +
          VarB q (fun b => Ev q m (fun l => f (b :: l))) := by
      have e1 : (fun b => Ev q m (fun l => (f (b :: l)) ^ 2)) =
          (fun b => VarV q m (fun l => f (b :: l)) + (Ev q m (fun l => f (b :: l))) ^ 2) := by
        funext b
        simp only [VarV]
        ring
      have e2 : VarV q (m + 1) f =
          Eb q (fun b => Ev q m (fun l => (f (b :: l)) ^ 2)) -
            (Eb q (fun b => Ev q m (fun l => f (b :: l)))) ^ 2 := rfl
      rw [e2, e1]
      simp only [VarB, Eb]
      ring
    have h1 : Eb q (fun b => VarV q m (fun l => f (b :: l))) ≤ m := by
      calc Eb q (fun b => VarV q m (fun l => f (b :: l))) ≤ Eb q (fun _ => (m : ℝ)) :=
            Eb_mono hq0 hq1 (fun b => ih _ (hg b))
        _ = m := Eb_const _ _
    have h2 : VarB q (fun b => Ev q m (fun l => f (b :: l))) ≤ 1 :=
      VarB_le_one hq0 hq1 _ (fun b b' => by
        calc Ev q m (fun l => f (b :: l)) ≤ Ev q m (fun l => f (b' :: l) + 1) :=
              Ev_mono hq0 hq1 m (fun l _ => by simpa using hf [] l b b')
          _ = Ev q m (fun l => f (b' :: l)) + 1 := Ev_add_const _ _ _ _)
    rw [hdec]
    push_cast
    linarith

/-- Efron-Stein over rows: over `n` independent rows a function that one replaced row raises by
at most one has variance at most `n`. -/
theorem varW_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m n : ℕ) :
    ∀ f, RowLip m f → VarW p m n f ≤ n := by
  induction n with
  | zero => intro f _; simp [VarW, Ew]
  | succ n ih =>
    intro f hf
    have hg : ∀ ws, RowLip m (fun wss => f (ws :: wss)) := by
      intro ws pre post x x' hx hx'
      simpa using hf (ws :: pre) post x x' hx hx'
    have hdec : VarW p m (n + 1) f =
        Ev p m (fun ws => VarW p m n (fun wss => f (ws :: wss))) +
          VarV p m (fun ws => Ew p m n (fun wss => f (ws :: wss))) := by
      have e1 : (fun ws => Ew p m n (fun wss => (f (ws :: wss)) ^ 2)) =
          (fun ws => 1 * VarW p m n (fun wss => f (ws :: wss)) +
            1 * (Ew p m n (fun wss => f (ws :: wss))) ^ 2) := by
        funext ws
        simp only [VarW]
        ring
      have e2 : VarW p m (n + 1) f =
          Ev p m (fun ws => Ew p m n (fun wss => (f (ws :: wss)) ^ 2)) -
            (Ev p m (fun ws => Ew p m n (fun wss => f (ws :: wss)))) ^ 2 := rfl
      rw [e2, e1, Ev_lin]
      simp only [VarV]
      ring
    have h1 : Ev p m (fun ws => VarW p m n (fun wss => f (ws :: wss))) ≤ n := by
      calc Ev p m (fun ws => VarW p m n (fun wss => f (ws :: wss))) ≤ Ev p m (fun _ => (n : ℝ)) :=
            Ev_mono hp0 hp1 m (fun ws _ => ih _ (hg ws))
        _ = n := Ev_const _ _ _
    have h2 : VarV p m (fun ws => Ew p m n (fun wss => f (ws :: wss))) ≤ 1 :=
      VarV_le_one hp0 hp1 m _ (fun ws ws' hws hws' => by
        calc Ew p m n (fun wss => f (ws :: wss)) ≤ Ew p m n (fun wss => f (ws' :: wss) + 1) :=
              Ew_mono hp0 hp1 m n (fun wss => by simpa using hf [] wss ws ws' hws hws')
          _ = Ew p m n (fun wss => f (ws' :: wss)) + 1 := Ew_add_const _ _ _ _ _)
    rw [hdec]
    push_cast
    linarith

/-! ### The value moves by at most one with a row -/

/-- A slack `d` between the row below and the left values carries to the row above. -/
lemma rowv_slack (d : ℕ) (ps ps' : List ℕ) (hps : List.Forall₂ (fun a b => a ≤ b + d) ps ps') :
    ∀ (ws : List Bool) (l l' p0 p0' : ℕ), l ≤ l' + d → p0 ≤ p0' + d →
      List.Forall₂ (fun a b => a ≤ b + d) (rowv l p0 ps ws) (rowv l' p0' ps' ws) := by
  induction hps with
  | nil => intro ws l l' p0 p0' hl _; exact List.Forall₂.cons hl List.Forall₂.nil
  | cons hab _ ih =>
    intro ws l l' p0 p0' hl hp0
    cases ws with
    | nil => exact List.Forall₂.cons hl List.Forall₂.nil
    | cons w ws => exact List.Forall₂.cons hl (ih ws _ _ _ _ (by omega) hab)

/-- One row of any weights, over one row below, adds at most one to its values. -/
lemma rowv_unit (ps : List ℕ) : ∀ (ws ws' : List Bool) (l l' p0 : ℕ),
    ws.length = ws'.length → l ≤ l' + 1 →
      List.Forall₂ (fun a b => a ≤ b + 1) (rowv l p0 ps ws) (rowv l' p0 ps ws') := by
  induction ps with
  | nil => intro ws ws' l l' p0 _ hl; exact List.Forall₂.cons hl List.Forall₂.nil
  | cons p1 ps ih =>
    intro ws ws' l l' p0 hlen hl
    cases ws with
    | nil =>
      cases ws' with
      | nil => exact List.Forall₂.cons hl List.Forall₂.nil
      | cons _ _ => simp at hlen
    | cons w ws =>
      cases ws' with
      | nil => simp at hlen
      | cons w' ws' =>
        have hw : w.toNat ≤ 1 := by cases w <;> decide
        exact List.Forall₂.cons hl (ih ws ws' _ _ p1 (by simpa using hlen) (by omega))

lemma nextRow_slack (d : ℕ) {pv pv' : List ℕ} (h : List.Forall₂ (fun a b => a ≤ b + d) pv pv')
    (c : Bool) (ws : List Bool) :
    List.Forall₂ (fun a b => a ≤ b + d) (nextRow pv c ws) (nextRow pv' c ws) := by
  cases h with
  | nil => exact List.Forall₂.nil
  | cons h0 hps => exact rowv_slack d _ _ hps ws _ _ _ _ (by omega) h0

lemma nextRow_unit (pv : List ℕ) (c : Bool) {ws ws' : List Bool} (hlen : ws.length = ws'.length) :
    List.Forall₂ (fun a b => a ≤ b + 1) (nextRow pv c ws) (nextRow pv c ws') := by
  cases pv with
  | nil => exact List.Forall₂.nil
  | cons p0 ps => exact rowv_unit ps ws ws' _ _ p0 hlen (by omega)

lemma topv_append (pv : List ℕ) (rs rs' : List (Bool × List Bool)) :
    topv pv (rs ++ rs') = topv (topv pv rs) rs' := by
  induction rs generalizing pv with
  | nil => rfl
  | cons r rs ih => exact ih _

lemma topv_slack (d : ℕ) (rs : List (Bool × List Bool)) : ∀ {pv pv' : List ℕ},
    List.Forall₂ (fun a b => a ≤ b + d) pv pv' →
      List.Forall₂ (fun a b => a ≤ b + d) (topv pv rs) (topv pv' rs) := by
  induction rs with
  | nil => intro pv pv' h; exact h
  | cons r rs ih => intro pv pv' h; exact ih (nextRow_slack d h r.1 r.2)

lemma getLastD_slack (d : ℕ) {l l' : List ℕ} (h : List.Forall₂ (fun a b => a ≤ b + d) l l') :
    ∀ {a a' : ℕ}, a ≤ a' + d → l.getLastD a ≤ l'.getLastD a' + d := by
  induction h with
  | nil => intro a a' h; exact h
  | cons hab _ ih =>
    intro a a' _
    simp only [List.getLastD_cons]
    exact ih hab

/-- Replacing a row of weights of length `m` by another raises the value with no boundary by at
most one. -/
theorem rowLip_lastL (m : ℕ) : RowLip m (fun wss => (lastL m wss : ℝ)) := by
  intro pre post ws ws' hws hws'
  have key : lastL m (pre ++ ws :: post) ≤ lastL m (pre ++ ws' :: post) + 1 := by
    unfold lastL
    simp only [List.map_append, List.map_cons]
    rw [topv_append, topv_append]
    exact getLastD_slack 1 (topv_slack 1 _ (nextRow_unit _ false (by rw [hws, hws'])))
      (by omega)
  beta_reduce
  exact_mod_cast key

/-- The value with no boundary on `n` rows has variance at most `n`. -/
theorem varW_lastL_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m n : ℕ) :
    VarW p m n (fun wss => (lastL m wss : ℝ)) ≤ n :=
  varW_le hp0 hp1 m n _ (rowLip_lastL m)

/-- Replacing one bit moves the count of set bits among the first `k` by at most one. -/
lemma bitLip_cnt_take (k : ℕ) : BitLip (fun l => (cnt (l.take k) : ℝ)) := by
  intro pre post b b'
  have key : ∀ k, cnt ((pre ++ b :: post).take k) ≤ cnt ((pre ++ b' :: post).take k) + 1 := by
    induction pre with
    | nil =>
      intro k
      cases k with
      | zero => simp [cnt]
      | succ k =>
        have hb : b.toNat ≤ 1 := by cases b <;> decide
        simp only [List.nil_append, List.take_succ_cons, cnt]
        omega
    | cons x pre ih =>
      intro k
      cases k with
      | zero => simp [cnt]
      | succ k =>
        have := ih k
        simp only [List.cons_append, List.take_succ_cons, cnt]
        omega
  beta_reduce
  exact_mod_cast key k

/-- The count of set bits among the first `k` of `m` bits has variance at most `m`. -/
theorem varV_cnt_take_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m k : ℕ) :
    VarV q m (fun l => (cnt (l.take k) : ℝ)) ≤ m :=
  varV_le hq0 hq1 m _ (bitLip_cnt_take k)

/-- A function of the left boundary bits alone has the mean of those bits read as a list. -/
lemma Er_fst (b p : ℝ) (m n : ℕ) : ∀ F : List Bool → ℝ,
    Er b p m n (fun rs => F (rs.map Prod.fst)) = Ev b n F := by
  induction n with
  | zero => intro F; rfl
  | succ n ih =>
    intro F
    change Eb b (fun c => Ev p m (fun ws => Er b p m n (fun rs => F (c :: rs.map Prod.fst)))) =
      Eb b (fun c => Ev b n (fun l => F (c :: l)))
    congr 1
    funext c
    rw [show (fun ws => Er b p m n (fun rs => F (c :: rs.map Prod.fst))) =
        (fun _ => Ev b n (fun l => F (c :: l))) from
      funext (fun _ => ih (fun l => F (c :: l))), Ev_const]

/-! ### Mean absolute deviation -/

lemma Ev_abs_le_sqrt {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m : ℕ) (f : List Bool → ℝ) :
    Ev q m (fun l => |f l - Ev q m f|) ≤ Real.sqrt (VarV q m f) := by
  have hnn : 0 ≤ Ev q m (fun l => |f l - Ev q m f|) := by
    calc (0 : ℝ) = Ev q m (fun _ => 0) := (Ev_const _ _ _).symm
      _ ≤ _ := Ev_mono hq0 hq1 m (fun l _ => abs_nonneg _)
  have e1 : Ev q m (fun l => |f l - Ev q m f| ^ 2) = VarV q m f := by
    have h := Ev_sq_dev q (Ev q m f) m f
    have h0 : (Ev q m f - Ev q m f) ^ 2 = 0 := by ring
    rw [h0, add_zero] at h
    rw [← h]
    congr 1
    funext l
    exact sq_abs _
  have h1 := VarV_nonneg hq0 hq1 m (fun l => |f l - Ev q m f|)
  simp only [VarV] at h1
  rw [e1] at h1
  calc Ev q m (fun l => |f l - Ev q m f|)
      = Real.sqrt ((Ev q m (fun l => |f l - Ev q m f|)) ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt (VarV q m f) := Real.sqrt_le_sqrt (by linarith)

lemma Ew_abs_le_sqrt {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m n : ℕ)
    (f : List (List Bool) → ℝ) :
    Ew p m n (fun wss => |f wss - Ew p m n f|) ≤ Real.sqrt (VarW p m n f) := by
  have hnn : 0 ≤ Ew p m n (fun wss => |f wss - Ew p m n f|) := by
    calc (0 : ℝ) = Ew p m n (fun _ => 0) := (Ew_const _ _ _ _).symm
      _ ≤ _ := Ew_mono hp0 hp1 m n (fun wss => abs_nonneg _)
  have e1 : Ew p m n (fun wss => |f wss - Ew p m n f| ^ 2) = VarW p m n f := by
    have h := Ew_sq_dev p (Ew p m n f) m n f
    have h0 : (Ew p m n f - Ew p m n f) ^ 2 = 0 := by ring
    rw [h0, add_zero] at h
    rw [← h]
    congr 1
    funext wss
    exact sq_abs _
  have h1 := VarW_nonneg hp0 hp1 m n (fun wss => |f wss - Ew p m n f|)
  simp only [VarW] at h1
  rw [e1] at h1
  calc Ew p m n (fun wss => |f wss - Ew p m n f|)
      = Real.sqrt ((Ew p m n (fun wss => |f wss - Ew p m n f|)) ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt (VarW p m n f) := Real.sqrt_le_sqrt (by linarith)

end RandomWidth

end BaseMonoidLattice
