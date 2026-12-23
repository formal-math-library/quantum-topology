/-
Vinberg's positivity criterion for matrices of finite type.
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic

/-!
# Vinberg's criterion for finite type

Kac divides the indecomposable real square matrices with non-positive entries off the diagonal and
a symmetric pattern of zeros, the indecomposable generalized Cartan matrices among them, into those
of finite, of affine and of indefinite type.  By Vinberg's theorem the type can be read off from the
image of one positive vector, and a matrix is of finite type exactly when some vector with positive
coordinates has an image with positive coordinates.

## Main definitions

* `Published.KacMoody.FiniteTypeCriterion A`: the matrix `A` satisfies the criterion.
-/

namespace Published.KacMoody

open scoped Matrix

/-- **Vinberg's criterion for finite type**: some vector `u` with positive coordinates is sent by
the real square matrix `A` to a vector `A u` with positive coordinates.  For an indecomposable
generalized Cartan matrix this holds exactly when the matrix is of finite type, that is, when it is
the Cartan matrix of a finite-dimensional simple Lie algebra.

See more: standard notion (Kleshchev, Lectures on Infinite Dimensional Lie Algebras, Theorem 4.1.12 (i);
Perrin, Introduction to Kac-Moody groups and Lie algebras)
Convention: the criterion is stated for every real square matrix; when a generalized Cartan matrix is decomposable it says that every block is of finite type, and the empty matrix satisfies it. -/
def FiniteTypeCriterion {I : Type*} [Fintype I] (A : Matrix I I ℝ) : Prop :=
  ∃ u : I → ℝ, (∀ i, 0 < u i) ∧ ∀ i, 0 < (A *ᵥ u) i

end Published.KacMoody
