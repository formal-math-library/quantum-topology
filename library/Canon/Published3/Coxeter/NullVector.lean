/-
The null vector of an affine Coxeter or Cartan matrix.
-/
import Mathlib.Data.Matrix.Mul

/-!
# The null vector of an affine matrix

The bilinear form of an irreducible affine Coxeter matrix has a radical of dimension one, spanned
by a vector `δ` with positive coordinates, and a generalised Cartan matrix `A` of affine type has a
vector `δ` with positive coordinates such that `A δ = 0`.  Such a vector is unique up to a factor.

## Main definitions

* `Published3.Coxeter.IsPositiveNullVector A δ`: the vector `δ` is positive and `A δ = 0`.
-/

namespace Published3.Coxeter

open Matrix

variable {B R : Type*} [Fintype B] [NonUnitalNonAssocSemiring R] [LT R]

/-- A **positive null vector** of a square matrix `A`: a vector `δ` with positive coordinates such
that `A δ = 0`.  An irreducible affine Coxeter matrix, with `A` the matrix of its bilinear form, and
a generalised Cartan matrix `A` of affine type have one, unique up to a factor.

See more: standard notion (Perrin, Introduction to Kac-Moody groups and Lie algebras, Theorem 8.1.5)
Convention: all coordinates are positive; the columns of `A` are combined, `∑ⱼ aᵢⱼ δⱼ = 0`; the factor is not fixed. -/
def IsPositiveNullVector (A : Matrix B B R) (δ : B → R) : Prop := (∀ i, 0 < δ i) ∧ A *ᵥ δ = 0

instance [DecidableEq R] [DecidableLT R] (A : Matrix B B R) (δ : B → R) :
    Decidable (IsPositiveNullVector A δ) :=
  inferInstanceAs (Decidable (_ ∧ _))

end Published3.Coxeter
