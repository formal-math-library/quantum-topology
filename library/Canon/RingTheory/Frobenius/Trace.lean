import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Ideal.Defs

/-!
# Frobenius algebras by a trace functional

A Frobenius algebra over a field `K` is a finite-dimensional `K`-algebra `A` together with a
linear functional `θ : A → K` whose kernel contains no left ideal of `A` other than zero.

## Main definitions

* `LinearMap.IsFrobeniusTrace θ`: the functional `θ` on the finite-dimensional algebra `A` makes
  `(A, θ)` a Frobenius algebra.
-/

/-- The linear functional `θ` on a finite-dimensional algebra `A` over a field `K` is a Frobenius
trace, so that `(A, θ)` is a Frobenius algebra over `K`, when the zero ideal is the only left
ideal of `A` on which `θ` vanishes.

See more: juhasz-tqft-via-surgery p.30
See more: kock-frobenius-algebras-2d-tqft-notes p.22
See more: carqueville-runkel-introductory-lectures-tqft p.29 -/
def LinearMap.IsFrobeniusTrace {K A : Type*} [Field K] [Ring A] [Algebra K A]
    [FiniteDimensional K A] (θ : A →ₗ[K] K) : Prop :=
  ∀ I : Ideal A, (∀ a ∈ I, θ a = 0) → I = ⊥
