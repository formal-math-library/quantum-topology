/-
The boundary depth of a filtered complex.
-/
import Mathlib.Algebra.Module.Submodule.Range

/-!
# Boundary depth

Let `d` be the differential of a filtered complex, written as an endomorphism of the sum `M` of its
terms, and let `⋯ ⊇ F q ⊇ F (q + 1) ⊇ ⋯` be the filtration. A boundary that lies in `F q` is the
image of some element of `M`, which may have to be taken from a larger step of the filtration. The
*boundary depth* is the least `b` such that `F (q - b)` always suffices. It is the largest `r` for
which the spectral sequence of the filtration has a nonzero differential `d_r`, when the filtration
has finite length and the depth is positive.

* `Published.Homology.HasBoundaryDepthLE`: the boundary depth is at most `b`.

## See more

* M. Usher, *Boundary depth in Floer theory and its applications to Hamiltonian dynamics and
  coisotropic submanifolds*
-/

namespace Published.Homology

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- The differential `d` of a module with the decreasing filtration `F` *has boundary depth at most
`b`* if every boundary in `F q` is the image of an element of `F (q - b)`, for all `q`.

See more: standard notion (M. Usher, Boundary depth in Floer theory and its applications to Hamiltonian dynamics and coisotropic submanifolds)
Convention: filtrations are indexed by the integers and decrease, so an increasing `C^λ` is `F (-λ)`; the depth is the least such `b ≥ 0`, and `b < 0` is allowed here; stated for every endomorphism `d` and every family `F`. -/
def HasBoundaryDepthLE (d : M →ₗ[R] M) (F : ℤ → Submodule R M) (b : ℤ) : Prop :=
  ∀ q, F q ⊓ LinearMap.range d ≤ (F (q - b)).map d

end Published.Homology
