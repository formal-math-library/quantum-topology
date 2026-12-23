/-
Specializations of the points of an affine space.
-/
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Field.Defs

/-!
# Specializations of points

## Main definition

* `Published3.IsSpecialization k x y`: the point `y` of an affine space is a specialization of the
  point `x` over the field `k`.
-/

namespace Published3

/-- The point `y` is a **specialization** of the point `x` over the field `k`: every polynomial with
coefficients in `k` that vanishes at `x` vanishes at `y`.  The coordinates of the points are
elements of an extension field `K` of `k`.

Original citation: Weil, Foundations of Algebraic Geometry.
See more: standard notion (Wikipedia, Generic point) -/
def IsSpecialization (k : Type*) [Field k] {σ K : Type*} [Field K] [Algebra k K] (x y : σ → K) :
    Prop :=
  ∀ f : MvPolynomial σ k, MvPolynomial.aeval x f = 0 → MvPolynomial.aeval y f = 0

end Published3
