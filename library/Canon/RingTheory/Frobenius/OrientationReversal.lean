import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# The orientation-reversal map of a Frobenius algebra

For a commutative Frobenius algebra `(A, f)` over a field `K`, the two-dimensional topological
field theory attached to it sends the pair of pants followed by the cap to the bilinear form
`(a, b) ↦ f (a * b)` on `A`.  Its adjoint `A → A*` is the effect of orientation reversal.

## Main definition

* `LinearMap.orientationReversal f`: the linear map `A → A*` sending `a` to the functional
  `b ↦ f (a * b)`.
-/

namespace LinearMap

variable {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A]

/-- The *orientation-reversal map* `λ : A → A*` of an algebra `A` over `K` with a linear
functional `f : A → K`: it sends `a` to the functional `b ↦ f (a * b)`, and is the adjoint of
the bilinear form `f ∘ μ` given by the multiplication `μ` followed by `f`.

For a commutative Frobenius algebra `(A, f)` over a field, where `A` is finite-dimensional and
`f (a * b) = 0` for all `b` forces `a = 0`, it is a linear isomorphism.  The map is defined here
for every algebra and every functional.

See more: khovanov-functor-valued-tangles p.52
See more: andersen-ueno-rt-from-cft p.7 -/
def orientationReversal (f : A →ₗ[K] K) : A →ₗ[K] Module.Dual K A :=
  (LinearMap.mul K A).compr₂ f

end LinearMap
