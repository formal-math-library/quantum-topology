import Canon.Algebra.Homology.BasedChainComplex
import Mathlib.Algebra.Group.Units.Opposite
import Mathlib.LinearAlgebra.Basis.SMul

/-!
# Multiplying the basis vectors of a based chain complex by units

Another choice of the lifts or of the orientations of the cells of a covering multiplies the basis
vectors of its cellular chain complex by units.
-/

universe u

namespace Published2.BasedComplex

variable {R : Type u} [Ring R]

/-- The based chain complex `C` with the basis vector `e` number `i` of degree `n` replaced by its
multiple `e · u n i`, for units `u n i`.  The matrices of the differentials are multiplied by
diagonal matrices of units from both sides.

See more: standard textbooks -/
noncomputable def rescale (C : BasedChainComplex R) (u : ∀ n, Fin (C.rank n) → Rˣ) :
    BasedChainComplex R :=
  { C with
    basis := fun n => (C.basis n).unitsSMul fun i => Units.opEquiv.symm (MulOpposite.op (u n i)) }

end Published2.BasedComplex
