/-
Copyright (c) 2026 Mark Newton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Newton
-/
module

public import Mathlib

/-!
# Two dimensions: Eckmann-Hilton

`docs/MULTI_BASE_LATTICE.md`, "Two dimensions": with no shared order at all, a value that composes
in two directions has two joins, each with its identity, and the interchange law between them.
Eckmann-Hilton forces the two joins and their identities to coincide (`joins_eq`, `ids_eq`) and
the join to commute (`join_comm`). So a reading whose join does not commute admits no second
direction (`no_second_direction`): an order-sensitive reading needs values typed by their
boundaries. A commutative reading composes in two directions with its own join
(`comm_two_directions`), and commutative readings of two tracks that share nothing extend freely
to their combined base, the product, by multiplying (`extend_comm`, `extend_comm_apply`).
-/

@[expose] public section

namespace BaseMonoidLattice

namespace TwoDimensions

variable {X : Type*}

/-- Two joins with identities that satisfy the interchange law coincide. -/
theorem joins_eq {m₁ m₂ : X → X → X} {e₁ e₂ : X} (h₁ : EckmannHilton.IsUnital m₁ e₁)
    (h₂ : EckmannHilton.IsUnital m₂ e₂)
    (interchange : ∀ a b c d, m₁ (m₂ a b) (m₂ c d) = m₂ (m₁ a c) (m₁ b d)) : m₁ = m₂ :=
  EckmannHilton.mul h₁ h₂ interchange

/-- ... and so do their identities. -/
theorem ids_eq {m₁ m₂ : X → X → X} {e₁ e₂ : X} (h₁ : EckmannHilton.IsUnital m₁ e₁)
    (h₂ : EckmannHilton.IsUnital m₂ e₂)
    (interchange : ∀ a b c d, m₁ (m₂ a b) (m₂ c d) = m₂ (m₁ a c) (m₁ b d)) : e₁ = e₂ :=
  EckmannHilton.one h₁ h₂ interchange

/-- ... and the join commutes. -/
theorem join_comm {m₁ m₂ : X → X → X} {e₁ e₂ : X} (h₁ : EckmannHilton.IsUnital m₁ e₁)
    (h₂ : EckmannHilton.IsUnital m₂ e₂)
    (interchange : ∀ a b c d, m₁ (m₂ a b) (m₂ c d) = m₂ (m₁ a c) (m₁ b d)) (a b : X) :
    m₂ a b = m₂ b a :=
  (EckmannHilton.mul_comm h₁ h₂ interchange).comm a b

/-- A monoid whose join does not commute admits no second unital join interchanging with it. -/
theorem no_second_direction [Monoid X] (hnc : ∃ a b : X, a * b ≠ b * a) {m₂ : X → X → X}
    {e₂ : X} (h₂ : EckmannHilton.IsUnital m₂ e₂)
    (interchange : ∀ a b c d, m₂ a b * m₂ c d = m₂ (a * c) (b * d)) : False := by
  obtain ⟨a, b, hab⟩ := hnc
  have hm := joins_eq EckmannHilton.MulOneClass.isUnital h₂ interchange
  have hc := join_comm EckmannHilton.MulOneClass.isUnital h₂ interchange a b
  have e1 : a * b = m₂ a b := congrFun (congrFun hm a) b
  have e2 : b * a = m₂ b a := congrFun (congrFun hm b) a
  exact hab (e1.trans (hc.trans e2.symm))

/-- A commutative monoid's join satisfies the interchange law with itself. -/
theorem comm_two_directions [CommMonoid X] (a b c d : X) :
    (a * b) * (c * d) = (a * c) * (b * d) :=
  mul_mul_mul_comm a b c d

/-- Commutative readings of two tracks that share nothing extend to their product, the combined
base, by multiplying. -/
def extend_comm {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂] [CommMonoid X] (f : M₁ →* X)
    (g : M₂ →* X) : M₁ × M₂ →* X :=
  f.comp (MonoidHom.fst M₁ M₂) * g.comp (MonoidHom.snd M₁ M₂)

theorem extend_comm_apply {M₁ M₂ : Type*} [Monoid M₁] [Monoid M₂] [CommMonoid X] (f : M₁ →* X)
    (g : M₂ →* X) (u : M₁) (v : M₂) : extend_comm f g (u, v) = f u * g v := rfl

end TwoDimensions

end BaseMonoidLattice
