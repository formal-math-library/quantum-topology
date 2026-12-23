import Canon.Topology.Knot.FiniteType.ChordDiagram.Algebra
import Canon.Topology.Knot.FiniteType.JacobiDiagram.Open

noncomputable section
open JacobiDiagram (HalfEdge)
abbrev TangleJacobiDiagram (X : TangleSkeleton) : Type :=
  {D : JacobiDiagram X Empty // D.IsBoundaryConnected}

abbrev TangleJacobiSpace (R : Type*) [CommRing R] (X : TangleSkeleton) : Type _ :=
  (TangleJacobiDiagram X →₀ R) ⧸ Submodule.span R {r : TangleJacobiDiagram X →₀ R |
    JacobiDiagram.Relator R false (r.mapDomain Subtype.val)}

def TangleJacobiSpace.gradedPart (R : Type*) [CommRing R] (X : TangleSkeleton) (n : ℕ) :
    Submodule R (TangleJacobiSpace R X) :=
  Submodule.span R (Set.range fun D : {D : TangleJacobiDiagram X // D.1.degree = n} =>
    Submodule.Quotient.mk (Finsupp.single D.1 1))

abbrev TangleWeightSystem (R : Type*) [CommRing R] (X : TangleSkeleton) (n : ℕ) : Type _ :=
  ↥(TangleJacobiSpace.gradedPart R X n) →ₗ[R] R
