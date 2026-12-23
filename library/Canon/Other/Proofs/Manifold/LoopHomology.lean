import Canon.Other.Proofs.Manifold.FirstHomology
import Canon.Other.Proofs.Manifold.Torsion.EulerStructure

/-!
# The homology class of a loop

The class in first singular homology of a closed curve parametrised by the circle.
-/

noncomputable section

namespace Canon

variable {X : Type} [TopologicalSpace X]

/-- The class in `H₁(X; ℤ)` of a closed curve parametrised by the anticlockwise circle: the
Hurewicz image of the based loop that runs once along it.
-/
def loopHomologyClass (γ : C(Circle, X)) : singularHomology 1 X :=
  hurewiczHom (γ 1) (abelianizedClass (curveClass γ))

end Canon

end
