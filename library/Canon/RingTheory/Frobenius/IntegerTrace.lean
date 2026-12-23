import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.Ring.Int.Defs

/-!
# Frobenius rings

A Frobenius ring is a ring `A` with an additive map `θ : A → ℤ`, the trace, which is symmetric on
products and for which the pairing `(a, b) ↦ θ (a * b)` is perfect: every additive map `A → ℤ` is
`b ↦ θ (a * b)` for exactly one `a`.

## Main definitions

* `AddMonoidHom.IsFrobeniusTrace θ`: the pair `(A, θ)` is a Frobenius ring.
-/

namespace AddMonoidHom

variable {A : Type*} [Ring A]

/-- The pair `(A, θ)` of a ring `A` with identity and an additive map `θ : A → ℤ` is a
**Frobenius ring**: `θ (a * b) = θ (b * a)` for all `a`, `b`, and the pairing `(a, b) ↦ θ (a * b)`
is perfect, that is, the additive map from `A` to `Hom (A, ℤ)` sending `a` to `b ↦ θ (a * b)` is
bijective.

See more: freed-remarks-chern-simons p.12 -/
structure IsFrobeniusTrace (θ : A →+ ℤ) : Prop where
  /-- The trace is symmetric on products. -/
  map_mul_comm : ∀ a b : A, θ (a * b) = θ (b * a)
  /-- The map `a ↦ (b ↦ θ (a * b))` from `A` to `Hom (A, ℤ)` is bijective. -/
  bijective_adjoint : Function.Bijective ((AddMonoidHom.compHom θ).comp AddMonoidHom.mul)

end AddMonoidHom
