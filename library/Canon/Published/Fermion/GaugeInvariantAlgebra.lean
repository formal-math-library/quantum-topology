/-
The charge-conserving observables of a region of a fermionic lattice system.
-/
import Canon.Quantum.FermionFock

/-!
# The gauge-invariant algebra of a region

The observables of a system of fermions whose number of particles is conserved are the operators
commuting with that number. Those of a region form a star subalgebra, the gauge-invariant part of
the algebra of the canonical anticommutation relations of the region.

* `Published.Fermion.gaugeInvariantAlgebra X`: the charge-conserving operators supported in `X`.
-/

open Quantum.Fermion

namespace Published.Fermion

variable {M : Type*} [Fintype M] [LinearOrder M]

/-- The *gauge-invariant algebra* of a set `X` of modes: the operators supported in `X` that
commute with the total charge, the number of particles in all the modes. They are the operators
supported in `X` that are invariant under the group `U(1)` of gauge transformations, which
multiply every annihilation operator by the same phase. On a lattice with finitely many modes at
each site, the algebra of a set of sites is that of the modes at these sites.

See more: standard notion (gauge-invariant part of the algebra of the canonical anticommutation relations) -/
noncomputable def gaugeInvariantAlgebra (X : Finset M) :
    StarSubalgebra ℂ (EuclideanSpace ℂ (Finset M) →L[ℂ] EuclideanSpace ℂ (Finset M)) :=
  operatorsOn X ⊓ StarSubalgebra.centralizer ℂ {charge Finset.univ}

end Published.Fermion
