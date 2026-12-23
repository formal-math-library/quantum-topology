import Canon.Published3.FunctionField.Adeles
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Vector bundles on a curve as families of lattices

Following Weil, a vector bundle on a curve over `k` with the function field `K` is given by its
generic fibre, a vector space `V` over `K`, and by a lattice in `V` for every place.

## Main definitions

* `Published3.FunctionField.basisLattice b x`: the lattice of the basis `b` at the place `x`.
* `Published3.FunctionField.IsLatticeFamily L`: the family `L` is a vector bundle.
-/

namespace Published3.FunctionField

open AlgebraicSet Module

variable {k K V : Type*} [Field k] [Field K] [Algebra k K] [AddCommGroup V] [Module k V]
  [Module K V] [IsScalarTower k K V]

/-- The **lattice** of a basis `b` of `V` over `K` at the place `x`: the vectors with all their
coordinates in the local ring of `x`. -/
noncomputable def basisLattice {ι : Type*} (b : Basis ι K V) (x : Place k K) : Submodule k V :=
  ⨅ i, (localRing x).comap ((b.coord i).restrictScalars k)

/-- A family `L` of subspaces of a vector space `V` over a function field `K`, one for each place,
is a **vector bundle** with the generic fibre `V` if at every place it is the lattice of some basis
of `V`, and if one basis of `V` gives it at all but finitely many places.

Original citation: Weil, Généralisation des fonctions abéliennes.
See more: Montessinos, Algebraic algorithms for vector bundles over curves, arXiv:2403.09449, Definition
3.0.1 (3) (after Weil, 1938), matrix divisors
Convention: Weil gives the lattices by invertible matrices over the local fields; here they are the subspaces of `V` itself, and `V` is finite-dimensional. -/
def IsLatticeFamily (L : Place k K → Submodule k V) : Prop :=
  (∀ x, ∃ b : Basis (Fin (finrank K V)) K V, L x = basisLattice b x) ∧
    ∃ b : Basis (Fin (finrank K V)) K V, ∀ᶠ x in Filter.cofinite, L x = basisLattice b x

end Published3.FunctionField
