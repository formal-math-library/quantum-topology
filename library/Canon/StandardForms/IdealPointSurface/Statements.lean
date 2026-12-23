/-
The surface of an ideal point in a 3-manifold bounded by a torus.
-/
import Canon.AlgebraicSet.Curve
import Canon.BruhatTits.Tree
import Canon.CharacterVariety.Character
import Canon.CharacterVariety.IdealPoint
import Canon.GroupTheory.Primitive
import Canon.Manifold.Orientation
import Canon.Manifold3.BoundaryTori
import Canon.Manifold3.EssentialSystem
import Canon.Manifold3.Irreducible
import Canon.Manifold3.SlopeCurve
import Canon.Manifold3.TreeAction
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# The surface of an ideal point in a manifold bounded by a torus

An ideal point of a curve of characters of a compact, orientable, irreducible 3-manifold bounded
by one torus gives an essential surface, and the traces of the peripheral elements decide whether
this surface can avoid the boundary; if it cannot, they single out the slope of its boundary.
-/

open scoped Manifold ContDiff

namespace StandardForms.IdealPointSurface

/-- **Theorem of Culler and Shalen for an ideal point.**  Let `N` be a compact, connected,
orientable, irreducible 3-manifold whose boundary is one torus, with a base point `b` on that
boundary, and let `x` be an ideal point of an irreducible curve `C` in the character variety of
`π₁(N, b)`.  The pair `(C, x)` has a lift `(D, y)`.  Every lift lets `π₁(N, b)` act, through the
tautological representation of `D`, on the tree of `SL₂` over the function field of `D` at the
valuation ring of `y`, and then:

* a nonempty essential surface `S` of `N` is associated to this action in the sense of Culler and
  Shalen: `π₁` of each component of `N ∖ S` fixes a vertex of the tree and `π₁` of each
  component of `S` fixes an edge, both read in `π₁(N, b)` through paths from `b`;
* such a surface can be chosen disjoint from `∂N` if and only if the trace function of every
  element in the image of `π₁(∂N, b)` is regular at `x`;
* if one of these trace functions has a pole at `x`, some primitive `α` in `π₁(∂N, b)` has the
  trace function of its image regular at `x`, it is unique up to inversion, and each boundary
  component of each essential surface associated to the action is a curve of slope `α` on `∂N`.

The last item is the second case of the theorem in the source; the first two are its first case,
with the existence of the surface and of the lift.  Which parametrisation of the torus is taken in
`Manifold3.BoundaryTori N 1` plays no part.

Convention: a surface is associated to the action when the group of each piece of its complement fixes a vertex and that of each of its components fixes an edge, the two conditions of Culler–Shalen, Proposition 2.3.1, which the sources leave to be understood; no equivariant map to the tree is part of it.

Catalogue: qt-thm-w-std-an-ideal-point-gives-an-associated-essential-surface -/
theorem associated_surface_of_isIdealPoint {N : Type*} [TopologicalSpace N] [T2Space N]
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
                    (Subtype.val ⁻¹' connectedComponentIn (S ∩ (𝓡∂ 3).boundary N) p)) := sorry

end StandardForms.IdealPointSurface
