import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The fermionic Fock space of finitely many modes

## Main definitions

* `Quantum.Fermion.FockSpace`: the antisymmetric Fock space over `ℓ²` of a finite set of modes, in
  the basis of occupation numbers.
-/

namespace Quantum.Fermion

/-- The fermionic (antisymmetric) Fock space of a finite set `M` of modes: the exterior algebra of
`ℓ²(M)` as a Hilbert space, in its orthonormal basis indexed by the sets of occupied modes. The
annihilation and creation operators act on it by `Quantum.Fermion.annihilation` and its adjoint.

See more: standard notion (fermionic Fock space)
Convention: written in the occupation basis: for an order of the modes the basis vector of a set stands for the exterior product of its modes in increasing order. -/
abbrev FockSpace (M : Type*) [Fintype M] : Type _ := EuclideanSpace ℂ (Finset M)

end Quantum.Fermion
