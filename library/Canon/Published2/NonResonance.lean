import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Non-resonant difference and differential equations

A difference equation `φ(u + 1) = A(u) φ(u)` with `A(u) = 1 + A₀ / u + ⋯`, or a differential
equation `z y'(z) = A(z) y(z)` with `A(0) = A₀`, is reduced to one with constant coefficients by a
formal series with coefficients in an algebra of operators as soon as no nonzero integer is an
eigenvalue of the commutator with `A₀` on this algebra.

## Main definition

* `Published2.NonResonance.IsNonResonant A₀`: the equation is non-resonant relative to the algebra.
-/

namespace Published2.NonResonance

variable {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]

/-- The system of difference equations `φ(u + 1) = A(u) φ(u)` with `A(u) = 1 + A₀ / u + ⋯` is
**non-resonant** relative to the algebra `𝒜`, for instance of operators on the space of values: no
nonzero integer is an eigenvalue of the commutator `X ↦ A₀ X - X A₀` on `𝒜`.

See more: gautam-toledano-laredo-yangians-quantum-loop p.23
Convention: a property of the coefficient `A₀`, the only part of the system on which it depends; the algebra is any complex algebra that contains `A₀`. -/
def IsNonResonant (A₀ : 𝒜) : Prop :=
  ∀ n : ℤ, Module.End.HasEigenvalue (LinearMap.mulLeft ℂ A₀ - LinearMap.mulRight ℂ A₀) (n : ℂ) →
    n = 0

end Published2.NonResonance
