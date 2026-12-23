import Canon.Manifold3.CullerShalen.Proofs.BoundarySlope
import Canon.StandardForms.IdealPointSurface.Statements

/-!
# The surface of an ideal point in a manifold bounded by a torus: proof

The standard form is the theorem that an ideal point determines a boundary slope, with the closed
surfaces given as those disjoint from the boundary.
-/

open scoped Manifold ContDiff

namespace StandardForms.IdealPointSurface

-- `Disjoint` on sets must read its order as in the statement, hence this local priority.
attribute [local instance 1100] ChainCompletePartialOrder.toPartialOrder HeytingAlgebra.toOrderBot in
/-- **Culler and Shalen's theorem for an ideal point of a manifold bounded by one torus.**

Route: the lift, the associated essential surface, the criterion for a closed one and the slope
are `Manifold3.boundary_slope_of_isIdealPoint_proved`, whose proof follows Culler and Shalen with
the departure recorded there; disjointness from the boundary is emptiness of the intersection. -/
theorem associated_surface_of_isIdealPoint_proved {N : Type*} [TopologicalSpace N] [T2Space N]
    [SecondCountableTopology N] [CompactSpace N] [ConnectedSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
    (hN : Manifold.IsOrientableB (𝓡∂ 3) N) (hirr : Manifold3.IsIrreducible N)
    (hT : Nonempty (Manifold3.BoundaryTori N 1))
    (b : ↥((𝓡∂ 3).boundary N))
    (C : AlgebraicSet.Curve (CharacterVariety.characterCoordinateRing (FundamentalGroup N b)))
    (x : AlgebraicSet.Place ℂ C.functionField) (hx : C.IsIdealPoint x) :
    (∃ (D : AlgebraicSet.Curve (CharacterVariety.coordinateRing (FundamentalGroup N b)))
        (y : AlgebraicSet.Place ℂ D.functionField), CharacterVariety.IsLift D y C x) ∧
      ∀ (D : AlgebraicSet.Curve (CharacterVariety.coordinateRing (FundamentalGroup N b)))
        (y : AlgebraicSet.Place ℂ D.functionField), CharacterVariety.IsLift D y C x →
        (∃ S : Set N, Manifold3.IsEssentialSystem S ∧
            Manifold3.HasFixedVerticesAndEdges (BruhatTitsB.tree y.ring D.functionField) (b : N)
              (CharacterVariety.curveTautologicalRep D) S) ∧
          ((∃ S : Set N, Manifold3.IsEssentialSystem S ∧
              Manifold3.HasFixedVerticesAndEdges (BruhatTitsB.tree y.ring D.functionField) (b : N)
                (CharacterVariety.curveTautologicalRep D) S ∧
              Disjoint S ((𝓡∂ 3).boundary N)) ↔
            ∀ α ∈ (FundamentalGroup.map
                ((ContinuousMap.id N).restrict ((𝓡∂ 3).boundary N)) b).range,
              CharacterVariety.curveTrace C α ∈ x.ring) ∧
          ((∃ α ∈ (FundamentalGroup.map
                ((ContinuousMap.id N).restrict ((𝓡∂ 3).boundary N)) b).range,
              CharacterVariety.curveTrace C α ∉ x.ring) →
            ∃ α : FundamentalGroup ↥((𝓡∂ 3).boundary N) b, Group.IsPrimitive α ∧
              CharacterVariety.curveTrace C
                (FundamentalGroup.map
                  ((ContinuousMap.id N).restrict ((𝓡∂ 3).boundary N)) b α) ∈ x.ring ∧
              (∀ β : FundamentalGroup ↥((𝓡∂ 3).boundary N) b, Group.IsPrimitive β →
                CharacterVariety.curveTrace C
                  (FundamentalGroup.map
                    ((ContinuousMap.id N).restrict ((𝓡∂ 3).boundary N)) b β) ∈ x.ring →
                β = α ∨ β = α⁻¹) ∧
              ∀ S : Set N, Manifold3.IsEssentialSystem S →
                Manifold3.HasFixedVerticesAndEdges (BruhatTitsB.tree y.ring D.functionField)
                  (b : N) (CharacterVariety.curveTautologicalRep D) S →
                ∀ p ∈ S ∩ (𝓡∂ 3).boundary N,
                  Manifold3.IsCurveOfSlope α
                    (Subtype.val ⁻¹' connectedComponentIn (S ∩ (𝓡∂ 3).boundary N) p)) := by
  have h := Manifold3.boundary_slope_of_isIdealPoint_proved hN hirr hT b C x hx
  simp only [Set.disjoint_iff_inter_eq_empty]
  exact h

end StandardForms.IdealPointSurface
