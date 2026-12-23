import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# The energy levels of a Hamiltonian

For a Hamiltonian on a finite-dimensional system, a Hermitian operator on `ℂ^ι`, the energy levels
are its eigenvalues in increasing order, each repeated as often as its multiplicity.

## Main definitions

* `Quantum.energyLevel`: the list of the energy levels, indexed from the lowest one.
-/

namespace Quantum

variable {ι : Type*} [Fintype ι]

open Classical in
/-- The energy levels of a Hermitian operator `H` on `ℂ^ι`, for a finite set `ι` with `n` elements:
the `n` eigenvalues of `H` listed in increasing order, each as often as the dimension of its
eigenspace. The index `0` is the lowest level, so the level with index `j` is the one usually
written `λ_{j+1}`.

See more: bravyi-hastings-short-proof-stability p.10
Convention: multiplicities are counted, so level `i` is the (i+1)-th smallest eigenvalue in this sense and equal levels may be adjacent; the list of the distinct eigenvalues is the set of the values of the levels; levels are indexed from 0; for an operator that is not Hermitian every level is 0. -/
noncomputable def energyLevel (H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :
    Fin (Fintype.card ι) → ℝ :=
  if h : IsSelfAdjoint H then fun i => h.isSymmetric.eigenvalues finrank_euclideanSpace i.rev
  else 0

end Quantum
