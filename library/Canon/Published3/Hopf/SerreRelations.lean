/-
The quantum Serre relations of a datum of finite Cartan type.
-/
import Canon.Published3.Hopf.CartanTypeDatum
import Canon.Published3.QuantumGroup.IteratedQCommutator
import Canon.QuantumGroup.Component
import Mathlib.Algebra.FreeAlgebra

/-!
# Quantum Serre relations

In the pointed Hopf algebra of a datum of finite Cartan type the generators `xᵢ` of one connected
component of the Dynkin diagram satisfy the quantum Serre relations.  Those of two different
components satisfy the linking relations instead.

## Main definition

* `Published3.CartanTypeDatum.serreRelations D`: the quantum Serre relations of the datum `D`.
-/

namespace Published3

variable {k Γ I : Type*} [Field k] [CommGroup Γ] [Fintype I] {C : QuantumGroup.CartanDatum I}

open FreeAlgebra in
/-- The **quantum Serre relations** of a datum of finite Cartan type with the Cartan matrix `(aᵢⱼ)`:
the elements `(ad_c xᵢ)^(1 - aᵢⱼ) (xⱼ)` of the free algebra on the generators `xᵢ`, for two
different vertices `i` and `j` of one connected component of the Dynkin diagram.

See more: mpsw-cohomology-finite-dimensional p.6
Convention: the relations are the left sides, the elements of the free algebra that are set equal to `0`. -/
def CartanTypeDatum.serreRelations (D : CartanTypeDatum k Γ C) : Set (FreeAlgebra k I) :=
  {r | ∃ i j, i ≠ j ∧ C.component i = C.component j ∧
    r = QuantumGroup.iteratedQCommutator (D.braiding i i : k) (D.braiding i j) (ι k i) (ι k j)
      (C.serreExp i j)}

end Published3
