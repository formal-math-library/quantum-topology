import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Signature

/-!
# Integral symmetric bilinear forms

An integral symmetric bilinear form, such as the intersection form of a four-manifold or the
linking matrix of a framed link, is given by a symmetric integer matrix. We define when it is even
or unimodular, and its signature.
-/

noncomputable section

namespace Canon.IntegralForm

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A symmetric integer matrix is even when all its diagonal entries are even, that is, when the
form it defines takes only even values on the diagonal.
-/
def IsEven (A : Matrix n n ℤ) : Prop :=
  A.IsSymm ∧ ∀ i, Even (A i i)

/-- A symmetric integer matrix is unimodular when its determinant is `±1`.
-/
def IsUnimodular (A : Matrix n n ℤ) : Prop :=
  A.IsSymm ∧ IsUnit A.det

/-- The real quadratic form `x ↦ xᵀ A x` of an integer matrix. -/
def realForm (A : Matrix n n ℤ) : QuadraticForm ℝ (n → ℝ) :=
  (A.map (Int.cast : ℤ → ℝ)).toQuadraticForm'

/-- The signature of an integer matrix: the dimension of a largest positive definite subspace
minus that of a largest negative definite subspace, for its form on real vectors.

-/
def signature (A : Matrix n n ℤ) : ℤ :=
  (sigPos (realForm A) : ℤ) - sigNeg (realForm A)

end Canon.IntegralForm
