/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import Mathlib

/-!
# A discrete Burke theorem for strictly increasing chains among Bernoulli points

`docs/MULTI_BASE_LATTICE.md`, the width paragraph: the width of a uniformly random relation is
about `1.3 sqrt(N)`. Its constant is the limit of the longest chain of sites, strictly increasing
in both coordinates, among the sites of a grid occupied independently with probability `p`
(Seppäläinen, 1997). This file proves the exactly solvable step behind it: the stationary
version of that last-passage value.

The value on the lattice points is `G (i, j) = max (G (i - 1, j)) (G (i, j - 1))
(G (i - 1, j - 1) + w (i, j))`, with Bernoulli weights `w` inside and a boundary of its own along
the two axes. Its increments are bits. A cell with increment `u` on its bottom edge and `v` on its
left edge has the increments `cell u v w` on its top and right edges: the two pass through when
they differ, cancel when both are set, and both copy the weight when neither is.

Expectations are finite sums: `Eb` over one bit, `Ev` over a list of independent bits, `Er` over
a stack of rows, each a left boundary bit and a row of weights.

* `cell_burke`: with `u`, `v`, `w` independent of means `a`, `b`, `p` and
  `a b = p (1 - a) (1 - b)`, the top and right increments are independent of means `a` and `b`.
* `row_burke`: a row of cells maps independent bottom increments of mean `a`, a left increment of
  mean `b` and weights of mean `p` to independent top increments of mean `a` and a right increment
  of mean `b`.
* `top_burke`, `expect_stat`: rows stacked on a bottom boundary of mean `a`, each with a left
  boundary bit of mean `b`, leave the top increments distributed as the bottom boundary, so the
  stationary value at the far corner, its left boundary bits plus its top increments, has mean
  `m a + n b` over `m` columns and `n` rows.
-/

@[expose] public section

namespace BaseMonoidLattice

namespace RandomWidth

/-- Expectation over one bit of mean `q`. -/
noncomputable def Eb (q : ℝ) (f : Bool → ℝ) : ℝ := q * f true + (1 - q) * f false

/-- Expectation over `m` independent bits of mean `q`, read as a list. -/
noncomputable def Ev (q : ℝ) : ℕ → (List Bool → ℝ) → ℝ
  | 0, f => f []
  | m + 1, f => Eb q (fun b => Ev q m (fun l => f (b :: l)))

lemma Eb_const (q k : ℝ) : Eb q (fun _ => k) = k := by
  unfold Eb; ring

lemma Eb_comm (q r : ℝ) (f : Bool → Bool → ℝ) :
    Eb q (fun x => Eb r (fun y => f x y)) = Eb r (fun y => Eb q (fun x => f x y)) := by
  unfold Eb; ring

lemma Ev_const (q k : ℝ) (m : ℕ) : Ev q m (fun _ => k) = k := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change Eb q (fun _ => Ev q m (fun _ => k)) = k
    rw [ih, Eb_const]

lemma Ev_lin (q α β : ℝ) (m : ℕ) : ∀ f g : List Bool → ℝ,
    Ev q m (fun l => α * f l + β * g l) = α * Ev q m f + β * Ev q m g := by
  induction m with
  | zero => intro f g; rfl
  | succ m ih =>
    intro f g
    have h1 : ∀ b, Ev q m (fun l => α * f (b :: l) + β * g (b :: l)) =
        α * Ev q m (fun l => f (b :: l)) + β * Ev q m (fun l => g (b :: l)) :=
      fun b => ih (fun l => f (b :: l)) (fun l => g (b :: l))
    change Eb q (fun b => Ev q m (fun l => α * f (b :: l) + β * g (b :: l))) =
      α * Eb q (fun b => Ev q m (fun l => f (b :: l))) +
        β * Eb q (fun b => Ev q m (fun l => g (b :: l)))
    simp only [Eb, h1]
    ring

lemma Ev_add_const (q k : ℝ) (m : ℕ) (f : List Bool → ℝ) :
    Ev q m (fun l => f l + k) = Ev q m f + k := by
  have h := Ev_lin q 1 k m f (fun _ => 1)
  simp only [one_mul, mul_one, Ev_const] at h
  exact h

/-- Bits read one list and then another are bits read in the other order. -/
lemma Ev_Eb (q r : ℝ) (m : ℕ) (f : List Bool → Bool → ℝ) :
    Ev q m (fun l => Eb r (fun b => f l b)) = Eb r (fun b => Ev q m (fun l => f l b)) := by
  unfold Eb
  exact Ev_lin q r (1 - r) m (fun l => f l true) (fun l => f l false)

/-- A cell's increments above and to its right, from the increment `u` below it, `v` to its left
and its weight `w`. -/
def cell (u v w : Bool) : Bool × Bool :=
  if u = v then (!u && w, !u && w) else (u, v)

@[simp] lemma cell_tt (w : Bool) : cell true true w = (false, false) := by simp [cell]
@[simp] lemma cell_tf (w : Bool) : cell true false w = (true, false) := by simp [cell]
@[simp] lemma cell_ft (w : Bool) : cell false true w = (false, true) := by simp [cell]
@[simp] lemma cell_ff (w : Bool) : cell false false w = (w, w) := by simp [cell]

/-- The cell keeps the stationary law: independent bits of means `a` below and `b` to the left,
with a weight of mean `p`, come out above and to the right as independent bits of means `a` and
`b`, when `a b = p (1 - a) (1 - b)`. -/
theorem cell_burke {a b p : ℝ} (h : a * b = p * ((1 - a) * (1 - b))) (K : Bool → Bool → ℝ) :
    Eb a (fun u => Eb b (fun v => Eb p (fun w => K (cell u v w).1 (cell u v w).2))) =
      Eb a (fun u => Eb b (fun v => K u v)) := by
  simp only [Eb, cell_tt, cell_tf, cell_ft, cell_ff]
  linear_combination (K false false - K true true) * h

/-- A row of cells: `c` the increment left of its first cell, `xs` the increments below its cells,
`ws` their weights; the increments above its cells and the one right of its last cell. -/
def row : Bool → List Bool → List Bool → List Bool × Bool
  | c, [], _ => ([], c)
  | c, _ :: _, [] => ([], c)
  | c, x :: xs, w :: ws =>
    ((cell x c w).1 :: (row (cell x c w).2 xs ws).1, (row (cell x c w).2 xs ws).2)

/-- A row of cells keeps the stationary law: independent increments of mean `a` below, one of
mean `b` to the left and weights of mean `p` give independent increments of mean `a` above and one
of mean `b` to the right. -/
theorem row_burke {a b p : ℝ} (h : a * b = p * ((1 - a) * (1 - b))) (m : ℕ) :
    ∀ K : List Bool → Bool → ℝ,
      Eb b (fun c => Ev a m (fun xs => Ev p m (fun ws => K (row c xs ws).1 (row c xs ws).2))) =
        Ev a m (fun ys => Eb b (fun c => K ys c)) := by
  induction m with
  | zero => intro K; rfl
  | succ m ih =>
    intro K
    calc Eb b (fun c => Ev a (m + 1) (fun xs => Ev p (m + 1) (fun ws =>
            K (row c xs ws).1 (row c xs ws).2)))
        = Eb b (fun c => Eb a (fun x => Ev a m (fun xs => Eb p (fun w =>
            Ev p m (fun ws => K ((cell x c w).1 :: (row (cell x c w).2 xs ws).1)
              (row (cell x c w).2 xs ws).2))))) := rfl
      _ = Eb b (fun c => Eb a (fun x => Eb p (fun w => Ev a m (fun xs =>
            Ev p m (fun ws => K ((cell x c w).1 :: (row (cell x c w).2 xs ws).1)
              (row (cell x c w).2 xs ws).2))))) := by
          simp only [Ev_Eb]
      _ = Eb a (fun x => Eb b (fun c => Eb p (fun w => Ev a m (fun xs =>
            Ev p m (fun ws => K ((cell x c w).1 :: (row (cell x c w).2 xs ws).1)
              (row (cell x c w).2 xs ws).2))))) := Eb_comm _ _ _
      _ = Eb a (fun u => Eb b (fun v => Ev a m (fun xs => Ev p m (fun ws =>
            K (u :: (row v xs ws).1) (row v xs ws).2)))) :=
          cell_burke h (fun u v => Ev a m (fun xs => Ev p m (fun ws =>
            K (u :: (row v xs ws).1) (row v xs ws).2)))
      _ = Eb a (fun u => Ev a m (fun ys => Eb b (fun c => K (u :: ys) c))) := by
          congr 1
          funext u
          exact ih (fun ys c => K (u :: ys) c)
      _ = Ev a (m + 1) (fun ys => Eb b (fun c => K ys c)) := rfl

/-- The increments above a stack of rows on the bottom increments `xs`, each row a left
increment and its weights, taken from the bottom up. -/
def top (xs : List Bool) : List (Bool × List Bool) → List Bool
  | [] => xs
  | r :: rs => top (row r.1 xs r.2).1 rs

/-- Expectation over `n` independent rows, each a left bit of mean `b` and `m` weights of mean
`p`. -/
noncomputable def Er (b p : ℝ) (m : ℕ) : ℕ → (List (Bool × List Bool) → ℝ) → ℝ
  | 0, f => f []
  | n + 1, f => Eb b (fun c => Ev p m (fun ws => Er b p m n (fun rs => f ((c, ws) :: rs))))

lemma Er_lin (b p α β : ℝ) (m n : ℕ) : ∀ f g : List (Bool × List Bool) → ℝ,
    Er b p m n (fun rs => α * f rs + β * g rs) = α * Er b p m n f + β * Er b p m n g := by
  induction n with
  | zero => intro f g; rfl
  | succ n ih =>
    intro f g
    have h1 : ∀ c ws, Er b p m n (fun rs => α * f ((c, ws) :: rs) + β * g ((c, ws) :: rs)) =
        α * Er b p m n (fun rs => f ((c, ws) :: rs)) +
          β * Er b p m n (fun rs => g ((c, ws) :: rs)) :=
      fun c ws => ih (fun rs => f ((c, ws) :: rs)) (fun rs => g ((c, ws) :: rs))
    change Eb b (fun c => Ev p m (fun ws =>
        Er b p m n (fun rs => α * f ((c, ws) :: rs) + β * g ((c, ws) :: rs)))) =
      α * Eb b (fun c => Ev p m (fun ws => Er b p m n (fun rs => f ((c, ws) :: rs)))) +
        β * Eb b (fun c => Ev p m (fun ws => Er b p m n (fun rs => g ((c, ws) :: rs))))
    simp only [h1, Ev_lin, Eb]
    ring

lemma Er_const (b p k : ℝ) (m n : ℕ) : Er b p m n (fun _ => k) = k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Eb b (fun _ => Ev p m (fun _ => Er b p m n (fun _ => k))) = k
    rw [ih, Ev_const, Eb_const]

lemma Er_add_const (b p k : ℝ) (m n : ℕ) (f : List (Bool × List Bool) → ℝ) :
    Er b p m n (fun rs => f rs + k) = Er b p m n f + k := by
  have h := Er_lin b p 1 k m n f (fun _ => 1)
  simp only [one_mul, mul_one, Er_const] at h
  exact h

/-- Rows stacked on a bottom boundary keep its law: with bottom increments of mean `a`, left bits
of mean `b` and weights of mean `p`, `a b = p (1 - a) (1 - b)`, the increments above the stack are
independent of mean `a`. -/
theorem top_burke {a b p : ℝ} (h : a * b = p * ((1 - a) * (1 - b))) (m n : ℕ) :
    ∀ g : List Bool → ℝ, Ev a m (fun xs => Er b p m n (fun rs => g (top xs rs))) = Ev a m g := by
  induction n with
  | zero => intro g; rfl
  | succ n ih =>
    intro g
    calc Ev a m (fun xs => Er b p m (n + 1) (fun rs => g (top xs rs)))
        = Ev a m (fun xs => Eb b (fun c => Ev p m (fun ws =>
            Er b p m n (fun rs => g (top (row c xs ws).1 rs))))) := rfl
      _ = Eb b (fun c => Ev a m (fun xs => Ev p m (fun ws =>
            Er b p m n (fun rs => g (top (row c xs ws).1 rs))))) :=
          Ev_Eb a b m (fun xs c => Ev p m (fun ws =>
            Er b p m n (fun rs => g (top (row c xs ws).1 rs))))
      _ = Ev a m (fun ys => Eb b (fun _ => Er b p m n (fun rs => g (top ys rs)))) :=
          row_burke h m (fun ys _ => Er b p m n (fun rs => g (top ys rs)))
      _ = Ev a m (fun ys => Er b p m n (fun rs => g (top ys rs))) := by
          simp only [Eb_const]
      _ = Ev a m g := ih g

/-- The number of set bits of a list. -/
def cnt : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + cnt l

lemma Ev_cnt (q : ℝ) (m : ℕ) : Ev q m (fun l => (cnt l : ℝ)) = m * q := by
  induction m with
  | zero => simp [Ev, cnt]
  | succ m ih =>
    have h1 : ∀ b : Bool, Ev q m (fun l => (cnt (b :: l) : ℝ)) = b.toNat + m * q := by
      intro b
      have h2 : (fun l => (cnt (b :: l) : ℝ)) = (fun l => (cnt l : ℝ) + b.toNat) := by
        funext l
        simp only [cnt]
        push_cast
        ring
      rw [h2, Ev_add_const, ih]
      ring
    change Eb q (fun b => Ev q m (fun l => (cnt (b :: l) : ℝ))) = ((m + 1 : ℕ) : ℝ) * q
    rw [show (fun b => Ev q m (fun l => (cnt (b :: l) : ℝ))) = (fun b => (b.toNat : ℝ) + m * q)
      from funext h1]
    simp only [Eb, Bool.toNat_true, Bool.toNat_false]
    push_cast
    ring

lemma Er_cnt (b p : ℝ) (m n : ℕ) :
    Er b p m n (fun rs => (cnt (rs.map Prod.fst) : ℝ)) = n * b := by
  induction n with
  | zero => simp [Er, cnt]
  | succ n ih =>
    have h1 : ∀ (c : Bool) (ws : List Bool),
        Er b p m n (fun rs => (cnt (((c, ws) :: rs).map Prod.fst) : ℝ)) = c.toNat + n * b := by
      intro c ws
      have h2 : (fun rs : List (Bool × List Bool) => (cnt (((c, ws) :: rs).map Prod.fst) : ℝ)) =
          (fun rs => (cnt (rs.map Prod.fst) : ℝ) + c.toNat) := by
        funext rs
        simp only [List.map_cons, cnt]
        push_cast
        ring
      rw [h2, Er_add_const, ih]
      ring
    have h3 : ∀ c : Bool, Ev p m (fun ws =>
        Er b p m n (fun rs => (cnt (((c, ws) :: rs).map Prod.fst) : ℝ))) = c.toNat + n * b := by
      intro c
      rw [show (fun ws => Er b p m n (fun rs => (cnt (((c, ws) :: rs).map Prod.fst) : ℝ))) =
          (fun _ => (c.toNat : ℝ) + n * b) from funext (h1 c), Ev_const]
    change Eb b (fun c => Ev p m (fun ws =>
        Er b p m n (fun rs => (cnt (((c, ws) :: rs).map Prod.fst) : ℝ)))) = ((n + 1 : ℕ) : ℝ) * b
    rw [show (fun c => Ev p m (fun ws =>
        Er b p m n (fun rs => (cnt (((c, ws) :: rs).map Prod.fst) : ℝ)))) =
        (fun c => (c.toNat : ℝ) + n * b) from funext h3]
    simp only [Eb, Bool.toNat_true, Bool.toNat_false]
    push_cast
    ring

/-- The stationary value at the far corner of `m` columns and `n` rows: its left boundary bits
plus the increments above its rows. -/
def stat (xs : List Bool) (rs : List (Bool × List Bool)) : ℕ :=
  cnt (rs.map Prod.fst) + cnt (top xs rs)

/-- The stationary value has mean `m a + n b`: bottom boundary bits of mean `a`, left boundary
bits of mean `b` and weights of mean `p`, with `a b = p (1 - a) (1 - b)`. -/
theorem expect_stat {a b p : ℝ} (h : a * b = p * ((1 - a) * (1 - b))) (m n : ℕ) :
    Ev a m (fun xs => Er b p m n (fun rs => (stat xs rs : ℝ))) = m * a + n * b := by
  have hsplit : ∀ xs, Er b p m n (fun rs => (stat xs rs : ℝ)) =
      n * b + Er b p m n (fun rs => (cnt (top xs rs) : ℝ)) := by
    intro xs
    have h2 := Er_lin b p 1 1 m n (fun rs => (cnt (rs.map Prod.fst) : ℝ))
      (fun rs => (cnt (top xs rs) : ℝ))
    simp only [one_mul, Er_cnt] at h2
    rw [← h2]
    congr 1
    funext rs
    simp [stat]
  simp only [hsplit]
  rw [show (fun xs => (n : ℝ) * b + Er b p m n (fun rs => (cnt (top xs rs) : ℝ))) =
      (fun xs => Er b p m n (fun rs => (cnt (top xs rs) : ℝ)) + n * b) from
    funext (fun _ => add_comm _ _), Ev_add_const,
    top_burke h m n (fun ys => (cnt ys : ℝ)), Ev_cnt]

end RandomWidth

end BaseMonoidLattice
