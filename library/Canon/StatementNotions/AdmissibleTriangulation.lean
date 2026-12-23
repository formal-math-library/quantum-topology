/-
Ordered triangulations whose space without the vertices has no second homology.
-/
import Canon.StatementNotions.TriangulatedSpace
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.AlgebraicTopology.SingularHomology.Basic

/-!
# Admissible triangulations

The partition functions of the Teichmüller TQFT are defined on an oriented triangulated pseudo
3-manifold if its space has no second homology once its vertices are taken away.

## Main definitions

* `StatementNotions.IsAdmissibleTriangulation X`: the space without its vertices has no second
  homology with integral coefficients.
-/

noncomputable section

open AlgebraicTopology CategoryTheory QuantumTeichmuller

namespace StatementNotions

variable (X : OrderedTriangulation)

/-- An oriented triangulated pseudo 3-manifold `X` is **admissible** if its space without the
vertices has no second singular homology: `H₂(X - Δ₀(X), ℤ) = 0`.

See more: andersen-kashaev-tqft-quantum-teichmuller p.9 -/
def IsAdmissibleTriangulation : Prop :=
  Limits.IsZero (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
    (TopCat.of ↥(TriangulatedSpace.vertices X)ᶜ))

end StatementNotions

end
