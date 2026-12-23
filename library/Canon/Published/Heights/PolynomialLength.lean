/-
The length of a polynomial.
-/
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.Normed.Ring.Basic

/-!
# The length of a polynomial

The length of a polynomial, also called its `ℓ¹`-norm, is the sum of the absolute values of its
coefficients.  Like the largest of these absolute values and the Mahler measure, it measures the
size of a polynomial in the theory of heights.

* `Published.Heights.length`
-/

namespace Published.Heights

open scoped Polynomial

variable {A : Type*} [SeminormedRing A]

/-- The **length** `L(p) = ∑ i, ‖a i‖` of a polynomial `p = ∑ i, a i X ^ i` in one variable, also
called its `ℓ¹`-norm: the sum of the norms of the coefficients.

See more: standard textbooks
Convention: the coefficients lie in any ring with a seminorm, such as `ℂ`, `ℤ` or a field with an absolute value; the length of the zero polynomial is `0`. -/
noncomputable def length (p : A[X]) : ℝ :=
  ∑ i ∈ p.support, ‖p.coeff i‖

end Published.Heights
