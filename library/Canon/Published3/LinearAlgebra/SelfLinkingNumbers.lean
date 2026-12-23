/-
The self-linking numbers of the linking form of an integer matrix.
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# Self-linking numbers of an integer matrix

A symmetric integer matrix `A` gives a form with values in `ℚ/ℤ` on the torsion subgroup of the
cokernel of `A`.  When `A` is the linking matrix of a framed link of the 3-sphere, this is the
linking form of the 3-manifold that surgery on the link produces.

## Main definitions

* `Published3.selfLinkingNumbers A`: the values that this form takes on pairs of equal classes.
-/

open scoped Matrix

namespace Published3

variable {ι : Type*} [Fintype ι]

/-- The set of the **self-linking numbers** `λ(x, x)` of the linking form `λ` of the symmetric
integer matrix `A`.  Its members are the classes in `ℚ/ℤ` of the numbers `yᵀ A y`, for the rational
vectors `y` such that `x = A y` is integral.  The vector `x` represents a torsion element of the
cokernel of `A`, and every such element; for an invertible matrix `A` the number is `xᵀ A⁻¹ x`, with
`x` any integral vector.

See more: gpv-fivebranes-3-manifold p.50
Convention: the 3-manifold is given by the linking matrix `A` of a surgery presentation, which may be singular, and the diagonal values of the linking form are collected in a set. -/
def selfLinkingNumbers (A : Matrix ι ι ℤ) : Set (AddCircle (1 : ℚ)) :=
  {q | ∃ (x : ι → ℤ) (y : ι → ℚ), A.map (Int.cast : ℤ → ℚ) *ᵥ y = (fun i => (x i : ℚ)) ∧
    q = ((y ⬝ᵥ fun i => (x i : ℚ) : ℚ) : AddCircle (1 : ℚ))}

end Published3
