/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import BaseMonoidLattice.SynchronizedCuts

/-!
# A joint reading extended by the open interval at each edge

`docs/MULTI_BASE_LATTICE.md`, the Synchronized Cut law: a joint reading that holds only at cuts on
shared letters is extended by the open interval at each edge, and then holds at every consistent
cut; and, under "Geometry of tracks", the edges of a face are readings of its vertices: cutting a
joint reading at any cut needs only the single tracks' readings of the partial intervals at that
cut.

The shared letters `S` cut a word into intervals. A joint reading gives each interval the value
`φ` of its content, read in a monoid `B` through `β`, and each shared letter the value `ψ`, joined
in order (`joint`). It holds at every cut beside a shared letter (`joint_append_cons`,
`joint_append_singleton`) but not at other cuts in general (`joint_fails`: the count of pairs of
an `a` and a `b` in one interval), and every function of words that holds at the cuts beside
shared letters is one (`joint_eq`). The extension keeps the open interval at each edge (`Ext`):
`edge b` has met no shared letter, `span l x r` keeps the open intervals `l` and `r` at its edges
and the joined value `x` between them, and joining two values closes the intervals that meet
(`Ext.monoid`). The extended value of a word (`ext`) holds at every cut (`ext_append`), and the
joint reading is read off it (`read_ext`). When every track carries the shared letters and the
contents of letters no track carries together commute, it is a reading of the combined base and
holds at every consistent cut (`ext_cut_law`, `ext_consistent`). Its edges are the contents of the
open intervals (`ext_edge`, `ext_left`, `ext_right`). Read through each track's own reading
(`trackContent`), the content of a word is the tuple of the single tracks' readings of their
projections (`trackContent_prod`), and such contents always commute (`trackContent_comm`); a joint
reading needs only the readings its interval value depends on (`joint_map`).
-/

@[expose] public section

namespace BaseMonoidLattice

namespace EdgeExtension

/-- A value extended by the open interval at each edge, joined through the interval value `φ`:
`edge b` has met no shared letter and holds its content `b`; `span l x r` holds the open
intervals `l` and `r` at its edges and the joined value `x` between them. -/
inductive Ext {B M : Type*} (φ : B → M) where
  | edge (b : B)
  | span (l : B) (x : M) (r : B)

open ProjectionLemma

variable {α ι B B' M : Type*} [DecidableEq α] [Monoid B] [Monoid B'] [Monoid M]

namespace Ext

variable {φ : B → M}

/-- Joining two extended values closes the two open intervals that meet. -/
def mul : Ext φ → Ext φ → Ext φ
  | edge b, edge b' => edge (b * b')
  | edge b, span l x r => span (b * l) x r
  | span l x r, edge b => span l x (r * b)
  | span l x r, span l' y r' => span l (x * φ (r * l') * y) r'

lemma mul_assoc' (e₁ e₂ e₃ : Ext φ) : mul (mul e₁ e₂) e₃ = mul e₁ (mul e₂ e₃) := by
  rcases e₁ with a | ⟨l, x, r⟩ <;> rcases e₂ with b | ⟨l', y, r'⟩ <;>
    rcases e₃ with c | ⟨l'', z, r''⟩ <;> simp only [mul, mul_assoc]

lemma one_mul' (e : Ext φ) : mul (edge 1) e = e := by
  rcases e with b | ⟨l, x, r⟩ <;> simp only [mul, one_mul]

lemma mul_one' (e : Ext φ) : mul e (edge 1) = e := by
  rcases e with b | ⟨l, x, r⟩ <;> simp only [mul, mul_one]

/-- The extended values form a monoid. -/
instance monoid : Monoid (Ext φ) where
  mul := mul
  one := edge 1
  mul_assoc := mul_assoc'
  one_mul := one_mul'
  mul_one := mul_one'

lemma one_def : (1 : Ext φ) = edge 1 := rfl

lemma edge_mul_edge (b b' : B) : (edge b * edge b' : Ext φ) = edge (b * b') := rfl

lemma edge_mul_span (b l : B) (x : M) (r : B) :
    (edge b * span l x r : Ext φ) = span (b * l) x r := rfl

lemma span_mul_edge (l : B) (x : M) (r b : B) :
    (span l x r * edge b : Ext φ) = span l x (r * b) := rfl

lemma span_mul_span (l : B) (x : M) (r l' : B) (y : M) (r' : B) :
    (span l x r * span l' y r' : Ext φ) = span l (x * φ (r * l') * y) r' := rfl

/-- Reading the joint value off an extended value closes the open interval at each edge. -/
def read : Ext φ → M
  | edge b => φ b
  | span l x r => φ l * x * φ r

lemma read_span_mul (l : B) (x : M) (e : Ext φ) :
    read (span l x 1 * e) = φ l * x * read e := by
  rcases e with b | ⟨l', y, r'⟩
  · change φ l * x * φ (1 * b) = φ l * x * φ b
    rw [one_mul]
  · change φ l * (x * φ (1 * l') * y) * φ r' = φ l * x * (φ l' * y * φ r')
    rw [one_mul]
    simp only [mul_assoc]

lemma read_mul_span (hφ : φ 1 = 1) (e : Ext φ) (y : M) (r : B) :
    read (e * span 1 y r) = read e * read (span 1 y r : Ext φ) := by
  rcases e with b | ⟨l, x, r₀⟩
  · change φ (b * 1) * y * φ r = φ b * (φ 1 * y * φ r)
    rw [mul_one, hφ, one_mul, mul_assoc]
  · change φ l * (x * φ (r₀ * 1) * y) * φ r = φ l * x * φ r₀ * (φ 1 * y * φ r)
    rw [mul_one, hφ, one_mul]
    simp only [mul_assoc]

lemma read_span_one_mul (hφ : φ 1 = 1) (l : B) (x : M) (e : Ext φ) :
    read (span l x 1 * e) = read (span l x 1 : Ext φ) * read e := by
  rw [read_span_mul]
  change φ l * x * read e = φ l * x * φ 1 * read e
  rw [hφ, mul_one]

end Ext

open Ext

variable (S : Finset α) (β : α → B) (φ : B → M) (ψ : α → M)

/-- The extended value of a letter: a shared letter closes the interval before it. -/
def letter (a : α) : Ext φ := if a ∈ S then span 1 (ψ a) 1 else edge (β a)

/-- The extended value of a word. -/
def ext (u : List α) : Ext φ := (u.map (letter S β φ ψ)).prod

/-- The joint reading from an open interval of content `b`: each interval's value `φ` of its
content and each shared letter's value `ψ`, joined in order. -/
def jointFrom : List α → B → M
  | [], b => φ b
  | a :: t, b => if a ∈ S then φ b * ψ a * jointFrom t 1 else jointFrom t (b * β a)

/-- The joint reading of a word. -/
def joint (u : List α) : M := jointFrom S β φ ψ u 1

theorem ext_nil : ext S β φ ψ [] = 1 := rfl

theorem ext_cons (a : α) (u : List α) :
    ext S β φ ψ (a :: u) = letter S β φ ψ a * ext S β φ ψ u := by
  simp only [ext, List.map_cons, List.prod_cons]

/-- The extension holds at every cut. -/
theorem ext_append (u v : List α) :
    ext S β φ ψ (u ++ v) = ext S β φ ψ u * ext S β φ ψ v := by
  simp only [ext, List.map_append, List.prod_append]

lemma ext_singleton_shared {a : α} (ha : a ∈ S) : ext S β φ ψ [a] = span 1 (ψ a) 1 := by
  rw [ext_cons, ext_nil, mul_one]
  simp only [letter, ha, ↓reduceIte]

/-- The joint reading is read off the extension. -/
theorem read_ext (u : List α) : read (ext S β φ ψ u) = joint S β φ ψ u := by
  suffices h : ∀ (u : List α) (b : B), read (edge b * ext S β φ ψ u) = jointFrom S β φ ψ u b by
    have h1 := h u 1
    rw [← one_def, one_mul] at h1
    exact h1
  intro u
  induction u with
  | nil =>
    intro b
    rw [ext_nil, mul_one]
    rfl
  | cons a t ih =>
    intro b
    rw [ext_cons, ← mul_assoc]
    by_cases ha : a ∈ S
    · simp only [letter, jointFrom, ha, ↓reduceIte]
      rw [edge_mul_span, mul_one, read_span_mul, ← ih 1, ← one_def, one_mul]
    · simp only [letter, jointFrom, ha, ↓reduceIte]
      rw [edge_mul_edge]
      exact ih (b * β a)

lemma ext_shared_cons {a : α} (ha : a ∈ S) (u : List α) :
    ∃ y r, ext S β φ ψ (a :: u) = span 1 y r := by
  rw [ext_cons]
  simp only [letter, ha, ↓reduceIte]
  generalize ext S β φ ψ u = e
  rcases e with b | ⟨l, x, r⟩
  · exact ⟨ψ a, 1 * b, rfl⟩
  · exact ⟨ψ a * φ (1 * l) * x, r, rfl⟩

lemma ext_append_shared {a : α} (ha : a ∈ S) (u : List α) :
    ∃ l x, ext S β φ ψ (u ++ [a]) = span l x 1 := by
  rw [ext_append, ext_singleton_shared S β φ ψ ha]
  generalize ext S β φ ψ u = e
  rcases e with b | ⟨l, x, r⟩
  · exact ⟨b * 1, ψ a, rfl⟩
  · exact ⟨l, x * φ (r * 1) * ψ a, rfl⟩

/-- The joint reading holds at a cut just before a shared letter ... -/
theorem joint_append_cons (hφ : φ 1 = 1) {a : α} (ha : a ∈ S) (u v : List α) :
    joint S β φ ψ (u ++ a :: v) = joint S β φ ψ u * joint S β φ ψ (a :: v) := by
  rw [← read_ext, ← read_ext, ← read_ext, ext_append]
  obtain ⟨y, r, h⟩ := ext_shared_cons S β φ ψ ha v
  rw [h, read_mul_span hφ]

/-- ... and just after one. -/
theorem joint_append_singleton (hφ : φ 1 = 1) {a : α} (ha : a ∈ S) (u v : List α) :
    joint S β φ ψ (u ++ [a] ++ v) = joint S β φ ψ (u ++ [a]) * joint S β φ ψ v := by
  rw [← read_ext, ← read_ext, ← read_ext, ext_append S β φ ψ (u ++ [a])]
  obtain ⟨l, x, h⟩ := ext_append_shared S β φ ψ ha u
  rw [h, read_span_one_mul hφ]

omit [DecidableEq α] [Monoid B] [Monoid M] in
/-- The joint reading need not hold at a cut inside an interval: with no shared letter, the count
of pairs of an `a` (`true`) and a `b` (`false`) in one interval is `0` on `a` and on `b` but `1`
on `a b`. -/
theorem joint_fails : ∃ (c : Bool → Multiplicative (ℕ × ℕ))
    (f : Multiplicative (ℕ × ℕ) → Multiplicative ℕ) (g : Bool → Multiplicative ℕ), f 1 = 1 ∧
    joint ∅ c f g ([true] ++ [false]) ≠ joint ∅ c f g [true] * joint ∅ c f g [false] := by
  refine ⟨fun a => Multiplicative.ofAdd (if a then (1, 0) else (0, 1)),
    fun p => Multiplicative.ofAdd ((Multiplicative.toAdd p).1 * (Multiplicative.toAdd p).2),
    fun _ => 1, rfl, ?_⟩
  decide

omit [Monoid B] in
/-- Every function of words that holds at the cuts beside shared letters is a joint reading: its
interval value is its own value on the content, read as a word. -/
theorem joint_eq (F : List α → M)
    (hbefore : ∀ u v a, a ∈ S → F (u ++ a :: v) = F u * F (a :: v))
    (hafter : ∀ u v a, a ∈ S → F (u ++ [a] ++ v) = F (u ++ [a]) * F v) (u : List α) :
    joint S FreeMonoid.of (fun b => F (FreeMonoid.toList b)) (fun a => F [a]) u = F u := by
  suffices h : ∀ (u b : List α), jointFrom S FreeMonoid.of (fun b => F (FreeMonoid.toList b))
      (fun a => F [a]) u (FreeMonoid.ofList b) = F (b ++ u) by
    simpa [joint] using h u []
  intro u
  induction u with
  | nil => intro b; simp [jointFrom]
  | cons a t ih =>
    intro b
    by_cases ha : a ∈ S
    · have h1 := ih []
      rw [FreeMonoid.ofList_nil, List.nil_append] at h1
      simp only [jointFrom, ha, ↓reduceIte, h1]
      rw [hbefore b t a ha, mul_assoc]
      congr 1
      exact (by simpa using hafter [] t a ha : F (a :: t) = F [a] * F t).symm
    · simp only [jointFrom, ha, ↓reduceIte]
      rw [← FreeMonoid.ofList_singleton, ← FreeMonoid.ofList_append, ih]
      simp

variable {A : ι → Finset α}

/-- With every track carrying the shared letters and the contents of letters no track carries
together commuting, the extended values of letters no track carries together commute ... -/
theorem ext_comm (hα : ∀ a, ∃ i, a ∈ A i) (hS : ∀ a ∈ S, ∀ i, a ∈ A i)
    (hβ : ∀ a b, Indep A a b → β a * β b = β b * β a) (a b : α) (hab : Indep A a b) :
    ext S β φ ψ [a] * ext S β φ ψ [b] = ext S β φ ψ [b] * ext S β φ ψ [a] := by
  have ha : a ∉ S := fun ha => by
    obtain ⟨i, hi⟩ := hα b
    exact hab i ⟨hS a ha i, hi⟩
  have hb : b ∉ S := fun hb => by
    obtain ⟨i, hi⟩ := hα a
    exact hab i ⟨hi, hS b hb i⟩
  simp only [ext_cons, ext_nil, mul_one, letter, ha, hb, ↓reduceIte]
  rw [edge_mul_edge, edge_mul_edge, hβ a b hab]

/-- ... so the extension is a reading of the combined base: at a cut it is the join of its values on
the two sides, whichever words carry them. -/
theorem ext_cut_law (hα : ∀ a, ∃ i, a ∈ A i) (hS : ∀ a ∈ S, ∀ i, a ∈ A i)
    (hβ : ∀ a b, Indep A a b → β a * β b = β b * β a) {u v₁ v₂ : List α} {c : ι → ℕ}
    (h₁ : ∀ i, proj A i v₁ = (proj A i u).take (c i))
    (h₂ : ∀ i, proj A i v₂ = (proj A i u).drop (c i)) :
    ext S β φ ψ u = ext S β φ ψ v₁ * ext S β φ ψ v₂ :=
  SynchronizedCuts.cut_law (ext S β φ ψ) (ext_append S β φ ψ) (ext_comm S β φ ψ hα hS hβ)
    (fun a _ => hα a) (fun a _ => hα a) h₁ h₂

/-- At every consistent cut the extension is the join of its values on the two sides, and the
joint reading is read off that join. -/
theorem ext_consistent (hα : ∀ a, ∃ i, a ∈ A i) (hS : ∀ a ∈ S, ∀ i, a ∈ A i)
    (hβ : ∀ a b, Indep A a b → β a * β b = β b * β a) {u : List α} {c : ι → ℕ}
    (hc : ConsistentCuts.Consistent A u c) :
    ∃ v₁ v₂ : List α, (∀ i, proj A i v₁ = (proj A i u).take (c i)) ∧
      (∀ i, proj A i v₂ = (proj A i u).drop (c i)) ∧
      ext S β φ ψ u = ext S β φ ψ v₁ * ext S β φ ψ v₂ ∧
      joint S β φ ψ u = read (ext S β φ ψ v₁ * ext S β φ ψ v₂) := by
  obtain ⟨v₁, v₂, -, h₁, h₂⟩ := SynchronizedCuts.cut_factor u c hc
  have h := ext_cut_law S β φ ψ hα hS hβ h₁ h₂
  exact ⟨v₁, v₂, h₁, h₂, h, by rw [← read_ext, h]⟩

/-- A word with no shared letter extends to its content. -/
theorem ext_edge (u : List α) (hu : ∀ a ∈ u, a ∉ S) : ext S β φ ψ u = edge (u.map β).prod := by
  induction u with
  | nil => rfl
  | cons a t ih =>
    rw [ext_cons, ih (fun b hb => hu b (List.mem_cons_of_mem a hb))]
    simp only [letter, hu a (by simp), ↓reduceIte, List.map_cons, List.prod_cons]
    rfl

/-- The left edge of a word is the content of its first, open interval ... -/
theorem ext_left (L W : List α) {s : α} (hs : s ∈ S) (hL : ∀ a ∈ L, a ∉ S) :
    ∃ x r, ext S β φ ψ (L ++ s :: W) = span (L.map β).prod x r := by
  rw [ext_append, ext_edge S β φ ψ L hL]
  obtain ⟨y, r, h⟩ := ext_shared_cons S β φ ψ hs W
  rw [h, edge_mul_span, mul_one]
  exact ⟨y, r, rfl⟩

/-- ... and its right edge the content of its last. -/
theorem ext_right (W R : List α) {s : α} (hs : s ∈ S) (hR : ∀ a ∈ R, a ∉ S) :
    ∃ l x, ext S β φ ψ (W ++ s :: R) = span l x (R.map β).prod := by
  rw [show W ++ s :: R = (W ++ [s]) ++ R by simp, ext_append, ext_edge S β φ ψ R hR]
  obtain ⟨l, x, h⟩ := ext_append_shared S β φ ψ hs W
  rw [h, span_mul_edge, one_mul]
  exact ⟨l, x, rfl⟩

variable {N : ι → Type*} [∀ i, Monoid (N i)]

omit [DecidableEq α] in
/-- Content read through each track's own reading: a letter adds `σ i a` to the reading of every
track `i` that carries it. -/
def trackContent (A : ι → Finset α) (σ : ∀ i, α → N i) (a : α) : ∀ i, N i :=
  fun i => if a ∈ A i then σ i a else 1

/-- The content of a word is the tuple of the single tracks' readings of their projections. -/
theorem trackContent_prod (σ : ∀ i, α → N i) (u : List α) :
    (u.map (trackContent A σ)).prod = fun i => ((proj A i u).map (σ i)).prod := by
  induction u with
  | nil =>
    funext i
    simp [proj]
  | cons a t ih =>
    funext i
    rw [List.map_cons, List.prod_cons, ih, Pi.mul_apply]
    by_cases h : a ∈ A i
    · simp [trackContent, h, SynchronizedCuts.proj_cons_of_mem h]
    · simp [trackContent, h, SynchronizedCuts.proj_cons_of_not_mem h]

/-- Contents of letters no track carries together commute. -/
theorem trackContent_comm (σ : ∀ i, α → N i) (a b : α) (hab : Indep A a b) :
    trackContent A σ a * trackContent A σ b = trackContent A σ b * trackContent A σ a := by
  funext i
  simp only [Pi.mul_apply, trackContent]
  by_cases ha : a ∈ A i
  · have hb : b ∉ A i := fun hb => hab i ⟨ha, hb⟩
    simp [ha, hb]
  · simp [ha]

/-- A joint reading needs only the readings its interval value depends on: an interval value that
factors through a reading `π` of the content gives the same joint reading on `π`'s values. -/
theorem joint_map (π : B →* B') (Φ : B' → M) (hφ : ∀ b, φ b = Φ (π b)) (u : List α) :
    joint S β φ ψ u = joint S (fun a => π (β a)) Φ ψ u := by
  suffices h : ∀ (u : List α) (b : B),
      jointFrom S β φ ψ u b = jointFrom S (fun a => π (β a)) Φ ψ u (π b) by
    have h1 := h u 1
    rw [map_one] at h1
    exact h1
  intro u
  induction u with
  | nil => intro b; simp only [jointFrom, hφ]
  | cons a t ih =>
    intro b
    by_cases ha : a ∈ S
    · simp only [jointFrom, ha, ↓reduceIte, hφ, ih, map_one]
    · simp only [jointFrom, ha, ↓reduceIte, ih, map_mul]

end EdgeExtension

end BaseMonoidLattice
