import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# The quantum trace of a free orthogonal quantum group

For an irreducible corepresentation `x` of a compact quantum group and a nonzero fixed vector `t` of
`x ⊗ x̄` there are the antilinear map `S ξ = (ξ* ⊗ 1) t` and the positive operator `Q = S* S`.  With
the normalisation `Tr Q = Tr Q⁻¹` the number `Tr Q` is the quantum dimension of `x`, and
`T ↦ Tr (Q T)` is the quantum trace.  In orthonormal bases of the two spaces
`t = ∑ i, e_i ⊗ F e_i` and `S ξ = F ξ̄`.  For the fundamental corepresentation `U` of the free
orthogonal quantum group `O⁺(F)`, which is its own conjugate, this is the parameter `F`.

## Main definitions

* `fundamentalWeight F`: the operator `Q` of `x`.
* `traceWeight F k`: the operator `Q` for the `k`-th tensor power of `U`.
-/

open Matrix

namespace Published.FreeOrthogonal

variable {n : ℕ}

/-- The matrix of `S* S`, for the antilinear map `S ξ = F ξ̄`. -/
def antilinearSquare (F : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (F : Matrix (Fin n) (Fin n) ℂ)ᵀ * (F : Matrix (Fin n) (Fin n) ℂ).map star

/-- The operator `Q` of an irreducible corepresentation `x` on `ℂⁿ`, for the fixed vector
`t = ∑ i, e_i ⊗ F e_i` of `x ⊗ x̄`: the positive multiple of `S* S` with `Tr Q = Tr Q⁻¹`, where
`S ξ = (ξ* ⊗ 1) t = F ξ̄`.  The fundamental corepresentation of the free orthogonal quantum group
`O⁺(F)` has this fixed vector.

See more: bdv-ergodic-coactions-with p.6
Convention: the space of the conjugate `x̄` has the same dimension and is taken with an orthonormal basis, in which every nonzero fixed vector has this form with an invertible matrix `F`. -/
noncomputable def fundamentalWeight (F : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (√((antilinearSquare F)⁻¹.trace.re / (antilinearSquare F).trace.re) : ℂ) • antilinearSquare F

/-- The weight of the quantum trace on the `k`-th tensor power of the fundamental corepresentation
of the free orthogonal quantum group `O⁺(F)`: the `k`-th tensor power of the operator `Q`, as a
matrix in the basis of the words of length `k`.

See more: bdv-ergodic-coactions-with p.6
Original citation: Neshveyev, Tuset, Compact quantum groups and their representation categories.
See more: Krajczok, Symmetry of eigenvalues of operators associated with representations of compact
quantum groups, arXiv:1803.05658, §2, after (2.1)
Convention: `Q` is usually defined for an irreducible corepresentation, such as `U`; for a tensor product the operators `Q` are tensored. -/
noncomputable def traceWeight (F : GL (Fin n) ℂ) (k : ℕ) :
    Matrix (Fin k → Fin n) (Fin k → Fin n) ℂ :=
  .of fun w z => ∏ i, fundamentalWeight F (w i) (z i)

end Published.FreeOrthogonal
