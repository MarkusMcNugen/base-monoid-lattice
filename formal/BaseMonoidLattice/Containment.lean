/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import Mathlib

/-!
# Containment: each track's lattice is the filter above its projection's kernel

`docs/MULTI_BASE_LATTICE.md`, "Containment". Readings are monoid homomorphisms out of the base, and
the lattice of a base's readings is its lattice of congruences (`docs/MONOID_LATTICE.md`). For any
surjective homomorphism `π : B →* T`, the congruences of `B` above `π`'s kernel correspond, as
ordered sets, to the congruences of `T` (`containment`: Mathlib's correspondence theorem, carried
across the quotient's isomorphism with `T` by `conCongr`); a reading of `T`, with all its rungs, is
a reading of `B` lying in that filter (`ker_le_lift`, `lift_comp`). Track `i` keeps the letters of
`A i` (`proj`, onto its free monoid: `proj_surjective`); the combined base is the words up to
equal projections (`base`), which embeds in the product of the tracks' free monoids
(`toProduct_injective`), and its projection onto each track is surjective (`bproj_surjective`), so
each track's lattice is the filter above its projection's kernel (`track_containment`).
-/

@[expose] public section

namespace BaseMonoidLattice

namespace Containment

/-- Congruences of isomorphic monoids correspond. -/
def conCongr {X Y : Type*} [Monoid X] [Monoid Y] (e : X ≃* Y) : Con X ≃o Con Y where
  toFun c := c.comap e.symm (map_mul e.symm)
  invFun d := d.comap e (map_mul e)
  left_inv c := by
    ext x y
    simp only [Con.comap_rel, MulEquiv.symm_apply_apply]
  right_inv d := by
    ext x y
    simp only [Con.comap_rel, MulEquiv.apply_symm_apply]
  map_rel_iff' := by
    intro c c'
    simp only [Equiv.coe_fn_mk]
    constructor
    · intro h x y hxy
      have := h (x := e x) (y := e y)
      simp only [Con.comap_rel, MulEquiv.symm_apply_apply] at this
      exact this hxy
    · intro h x y hxy
      simp only [Con.comap_rel] at hxy ⊢
      exact h hxy

/-- The correspondence: the congruences above a surjection's kernel are the target's
congruences. -/
noncomputable def containment {B T : Type*} [Monoid B] [Monoid T] (π : B →* T)
    (hπ : Function.Surjective π) : {d : Con B // Con.ker π ≤ d} ≃o Con T :=
  Con.correspondence.trans (conCongr (Con.quotientKerEquivOfSurjective π hπ))

/-- A reading of the target is a reading of the source above the kernel. -/
theorem ker_le_lift {B T M : Type*} [Monoid B] [Monoid T] [Monoid M] (π : B →* T)
    (f : T →* M) : Con.ker π ≤ Con.ker (f.comp π) := by
  intro x y h
  rw [Con.ker_rel] at h ⊢
  simp only [MonoidHom.comp_apply, h]

/-- ... and so is each of its rungs. -/
theorem lift_comp {B T M M' : Type*} [Monoid B] [Monoid T] [Monoid M] [Monoid M'] (π : B →* T)
    (f : T →* M) (g : M →* M') : (g.comp f).comp π = g.comp (f.comp π) := rfl

variable {α ι : Type*} (A : ι → Set α) [∀ i, DecidablePred (· ∈ A i)]

/-- The projection onto track `i`: its letters, in order. -/
def proj (i : ι) : FreeMonoid α →* FreeMonoid (A i) :=
  FreeMonoid.lift (fun a => if h : a ∈ A i then FreeMonoid.of ⟨a, h⟩ else 1)

/-- Every word of track `i` is a projection. -/
theorem proj_surjective (i : ι) : Function.Surjective (proj A i) := by
  intro v
  refine ⟨FreeMonoid.map (fun x : A i => (x : α)) v, ?_⟩
  induction v using FreeMonoid.inductionOn' with
  | one => simp
  | of_mul x xs ih =>
    rw [map_mul, map_mul, ih, FreeMonoid.map_of]
    simp only [proj, FreeMonoid.lift_eval_of, x.2, ↓reduceDIte, Subtype.coe_eta]

/-- All the projections at once. -/
def projAll : FreeMonoid α →* (∀ i, FreeMonoid (A i)) := MonoidHom.pi (proj A)

/-- The combined base: words up to equal projections onto every track. -/
def base : Type _ := (Con.ker (projAll A)).Quotient

noncomputable instance : Monoid (base A) :=
  inferInstanceAs (Monoid (Con.ker (projAll A)).Quotient)

/-- The combined base's projection onto track `i`. -/
def bproj (i : ι) : base A →* FreeMonoid (A i) :=
  (Con.ker (projAll A)).lift (proj A i) (fun x y h => by
    rw [Con.ker_rel] at h ⊢
    exact congrFun h i)

theorem bproj_mk (i : ι) (u : FreeMonoid α) :
    bproj A i ((Con.ker (projAll A)).toQuotient u) = proj A i u := rfl

/-- Each track's projection of the combined base is onto. -/
theorem bproj_surjective (i : ι) : Function.Surjective (bproj A i) := by
  intro v
  obtain ⟨u, hu⟩ := proj_surjective A i v
  exact ⟨(Con.ker (projAll A)).toQuotient u, hu⟩

/-- An input is determined by its tuple of tracks: the combined base embeds in the product of the
tracks' free monoids. -/
theorem toProduct_injective :
    Function.Injective (fun x : base A => fun i => bproj A i x) := by
  intro x y h
  induction x using Con.induction_on with
  | H u =>
  induction y using Con.induction_on with
  | H v =>
  apply (Con.eq _).mpr
  rw [Con.ker_rel]
  funext i
  exact congrFun h i

/-- Containment: track `i`'s lattice is the filter above its projection's kernel. -/
noncomputable def track_containment (i : ι) :
    {d : Con (base A) // Con.ker (bproj A i) ≤ d} ≃o Con (FreeMonoid (A i)) :=
  containment (bproj A i) (bproj_surjective A i)

end Containment

end BaseMonoidLattice
