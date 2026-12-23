import Canon.QuantumTeichmuller.OrderedTriangulation.Space
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.AlgebraicTopology.SingularHomology.Basic

/-!
# Admissible triangulations

The Teichmüller TQFT is defined on the triangulated pseudo 3-manifolds whose second homology
vanishes once the vertices are taken out.

## Main definitions

* `OrderedTriangulation.IsAdmissible`: admissible triangulations.
-/

open AlgebraicTopology

namespace QuantumTeichmuller.OrderedTriangulation

/-- The triangulation is **admissible**: the second homology with integer coefficients of the
complement of its vertices is zero.

See more: andersen-kashaev-tqft-quantum-teichmuller p.9 -/
def IsAdmissible (X : OrderedTriangulation) : Prop :=
  Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of ↥X.verticesᶜ))

end QuantumTeichmuller.OrderedTriangulation
