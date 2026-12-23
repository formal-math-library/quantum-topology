import Mathlib.Analysis.Complex.Norm
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# The fundamental groups of torus bundles

The torus bundle `M_A` over the circle with monodromy `A` has the fundamental group `Γ_A`, an
extension of `ℤ` by `ℤ²`.  It is given by three generators and three relations.  When `A` is
hyperbolic, `M_A` has Sol geometry, and `A` can be read off from the group up to conjugation and
inversion.

## Main definitions

* `Published3.torusBundleRelators A`: the three relators.
* `Published3.TorusBundleGroup A`: the group `Γ_A`.
* `Published3.IsAnosovMatrix A`: the matrix `A` is hyperbolic.
* `Published3.IsConjUpToInverse A B`: `A` is conjugate to `B` or to its inverse.
-/

namespace Published3

open scoped MatrixGroups

/-- The relators of the group `Γ_A` of the torus bundle with monodromy `A`, in the free group on
`t`, `a` and `b`: they say that `a b = b a`, `t a t⁻¹ = a ^ A₁₁ b ^ A₁₂` and
`t b t⁻¹ = a ^ A₂₁ b ^ A₂₂`.

See more: funar-torus-bundles-not p.4
Convention: the generators `t`, `a`, `b` have the indices `0`, `1`, `2`; `A` is any integral matrix, in the source one of determinant `1`. -/
def torusBundleRelators (A : Matrix (Fin 2) (Fin 2) ℤ) : Set (FreeGroup (Fin 3)) :=
  let t := FreeGroup.of 0
  let a := FreeGroup.of 1
  let b := FreeGroup.of 2
  {a * b * (b * a)⁻¹, t * a * t⁻¹ * (a ^ A 0 0 * b ^ A 0 1)⁻¹,
    t * b * t⁻¹ * (a ^ A 1 0 * b ^ A 1 1)⁻¹}

/-- The group `Γ_A` of the torus bundle with monodromy `A`: the group with the generators `t`, `a`
and `b` and the relations `a b = b a`, `t a t⁻¹ = a ^ A₁₁ b ^ A₁₂` and `t b t⁻¹ = a ^ A₂₁ b ^ A₂₂`.

See more: funar-torus-bundles-not p.4
Convention: `A` is any integral matrix, in the source one of determinant `1`. -/
abbrev TorusBundleGroup (A : Matrix (Fin 2) (Fin 2) ℤ) : Type :=
  PresentedGroup (torusBundleRelators A)

/-- The integral matrix `A` is **hyperbolic**, or Anosov: it is invertible over the integers and no
complex eigenvalue of it has absolute value one.

See more: standard textbooks -/
def IsAnosovMatrix (A : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  IsUnit A.det ∧ ∀ z : ℂ, (A.map (Int.castRingHom ℂ)).charpoly.IsRoot z → ‖z‖ ≠ 1

/-- The matrix `A` is conjugate to `B` or to `B⁻¹` within `GL(2, ℤ)`.  For matrices of determinant
`1` and trace other than `2` this is the condition under which the groups of the two torus bundles
are isomorphic.

See more: funar-torus-bundles-not p.4 -/
def IsConjUpToInverse (A B : GL (Fin 2) ℤ) : Prop :=
  IsConj A B ∨ IsConj A B⁻¹

end Published3
