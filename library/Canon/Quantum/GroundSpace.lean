import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Ground energy and ground space of a Hamiltonian

A many-body quantum system consists of a Hilbert space with a distinguished orthonormal basis,
the classical configurations, and of a Hamiltonian, a Hermitian operator on it. In the coordinates
of the basis the Hilbert space is `ℂ^ι`, for the finite set `ι` of configurations, with its
standard basis; this is the form of the system used here, and the Hamiltonian is an operator on
`ℂ^ι`. The energy levels of the system are its eigenvalues; the smallest eigenvalue is the ground energy
and its eigenspace is the space of ground states.
-/

namespace Quantum

section Energy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The ground energy of an operator `H`: the infimum of its real eigenvalues. For a Hermitian
operator on a non-zero finite-dimensional Hilbert space this is its smallest eigenvalue. -/
noncomputable def groundEnergy (H : E →L[ℂ] E) : ℝ :=
  sInf {μ : ℝ | Module.End.HasEigenvalue (H : E →ₗ[ℂ] E) (μ : ℂ)}

end Energy

variable {ι : Type*} [Fintype ι]

open Classical in
/-- The ground space (ground state manifold) of the many-body quantum system with Hilbert space
`ℂ^ι`, for a finite set `ι` of configurations, the standard basis as its distinguished basis and
the Hermitian operator `H` as its Hamiltonian: the eigenspace of `H` for its smallest eigenvalue,
the ground energy. Its vectors are the ground states.

See more: rowell-wang-math-tqc p.27
Convention: the system is (ℂ^ι, its standard basis, H) for a finite set ι; for an operator H that is not Hermitian the value is the zero subspace; the smallest eigenvalue is taken as the infimum of the real eigenvalues, which a Hermitian H on a non-zero space attains. -/
noncomputable def groundSpace (H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :
    Submodule ℂ (EuclideanSpace ℂ ι) :=
  if IsSelfAdjoint H then
    Module.End.eigenspace (H : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) (groundEnergy H : ℂ)
  else ⊥

end Quantum
