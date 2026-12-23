/-
Sign-skew-symmetric integer matrices.
-/
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Sign-skew-symmetric matrices

The sign condition on exchange matrices that is weaker than skew-symmetrizability.

## Main definitions

* `StandardForms.ClusterType.IsSignSkewSymmetric`: a sign-skew-symmetric matrix.
-/

namespace StandardForms.ClusterType

/-- An integer square matrix is **sign-skew-symmetric** when at every pair of places `(i, j)`,
`(j, i)` either both entries vanish or their product is negative.

See more: fomin-zelevinsky-cluster-algebras-ii p.3
Convention: stated for any index set; the case `i = j` is included, so the diagonal is zero. -/
def IsSignSkewSymmetric {I : Type*} (B : Matrix I I ℤ) : Prop :=
  ∀ i j, (B i j = 0 ∧ B j i = 0) ∨ B i j * B j i < 0

end StandardForms.ClusterType
