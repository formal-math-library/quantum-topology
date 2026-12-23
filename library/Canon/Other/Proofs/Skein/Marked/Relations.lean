import Canon.Other.Proofs.Skein.Marked.Diagram
import Canon.Other.Proofs.Skein.SkeinModule

/-!
# Local moves on curve diagrams and links

The moves that define the skein algebras of a marked surface: resolution of a crossing, removal
of a loop bounding a disc, removal of a monogon at a marked point, and change of the order of
strands at a marked point, with the integer by which the last changes the class.

## Main definitions

* `Canon.MarkedSurface.Link.endpointTwist`;
* `Canon.MarkedSurface.CurveDiagram.IsResolution`, `Canon.MarkedSurface.Link.IsKauffmanTriple`;
* `Canon.MarkedSurface.CurveDiagram.IsLoopRemoval`, `Canon.MarkedSurface.CurveDiagram.HasMonogon`.
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

open Classical in
/-- The twist of a link at its marked points: over the ordered pairs of ends `a`, `b` at one
marked point with `a` clockwise of `b`, the sum of `+1` when `a` is over `b`, `-1` when it is
under and `0` when they are simultaneous. It is the exponent of `q^(1/2)` which the boundary
skein relation attaches to the link relative to the link with all ends simultaneous. -/
def Link.endpointTwist (L : Link S) : ℤ :=
  ∑ a ∈ L.ends, ∑ b ∈ L.ends,
    if L.curve a.1 (endParam a.2) = L.curve b.1 (endParam b.2) ∧
        IsPositiveFrame (L.curve a.1 (endParam a.2)) (endVelocity S (L.curve a.1) a.2)
          (endVelocity S (L.curve b.1) b.2) then
      ((SignType.sign (L.height a.1 (endParam a.2) - L.height b.1 (endParam b.2)) : SignType) : ℤ)
    else 0

/-- The open square `(-1, 1)²`, in which the local models are compared. -/
def modelSquare : Set (EuclideanSpace ℝ (Fin 2)) := {p | ∀ i, |p i| < 1}

/-- The planar crossing: the two axes. -/
def crossingShape : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 * p 1 = 0}

/-- The planar smoothing with arcs in the second and fourth quadrants. It joins the two regions
which the first axis sweeps when it turns anticlockwise onto the second. -/
def smoothingShapeA : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 * p 1 = -Skein.bend ((p 0 + p 1) ^ 2)}

/-- The planar smoothing with arcs in the first and third quadrants. -/
def smoothingShapeB : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 * p 1 = Skein.bend ((p 0 - p 1) ^ 2)}

/-- An orientation preserving smooth embedding of the plane in the interior of the surface, away
from the marked points. -/
def IsPlanarWindow (S : MarkedSurface) (φ : EuclideanSpace ℝ (Fin 2) → S.carrier) : Prop :=
  ContMDiff (𝓡 2) (𝓡∂ 2) ∞ φ ∧ Function.Injective φ ∧
  ∀ z, (𝓡∂ 2).IsInteriorPoint (φ z) ∧ φ z ∉ S.marked ∧
    IsPositiveFrame (φ z) (mfderiv (𝓡 2) (𝓡∂ 2) φ z (EuclideanSpace.single 0 1))
      (mfderiv (𝓡 2) (𝓡∂ 2) φ z (EuclideanSpace.single 1 1))

namespace CurveDiagram

/-- In the square of the window `φ` the three diagrams are the crossing, its A-smoothing and its
B-smoothing; outside they have the same points. -/
def IsResolution (φ : EuclideanSpace ℝ (Fin 2) → S.carrier) (D DA DB : CurveDiagram S) : Prop :=
  IsPlanarWindow S φ ∧
  D.image ∩ φ '' modelSquare = φ '' (crossingShape ∩ modelSquare) ∧
  DA.image ∩ φ '' modelSquare = φ '' (smoothingShapeA ∩ modelSquare) ∧
  DB.image ∩ φ '' modelSquare = φ '' (smoothingShapeB ∩ modelSquare) ∧
  DA.image \ φ '' modelSquare = D.image \ φ '' modelSquare ∧
  DB.image \ φ '' modelSquare = D.image \ φ '' modelSquare

/-- `D'` is `D` without a loop, and that loop bounds an embedded closed disc which holds no other
point of `D` and exactly `k` marked points: for `k = 0` the trivial loop of relation (U), for
`k = 1` the loop around a puncture of relation (P). -/
def IsLoopRemoval (k : ℕ) (D D' : CurveDiagram S) : Prop :=
  ∃ f : closedBall (0 : ℂ) 1 → S.carrier, Topology.IsEmbedding f ∧
    f '' {z | ‖(z : ℂ)‖ = 1} ⊆ D.image ∧
    (∀ x ∈ f '' {z | ‖(z : ℂ)‖ = 1}, (𝓡∂ 2).IsInteriorPoint x ∧ x ∉ S.marked) ∧
    Disjoint (f '' {z | ‖(z : ℂ)‖ < 1}) D.image ∧
    (f '' {z | ‖(z : ℂ)‖ < 1} ∩ S.marked).ncard = k ∧
    D'.image = D.image \ f '' {z | ‖(z : ℂ)‖ = 1}

/-- The diagram has the contractible arc at a marked point of relation (M): an arc which meets no
strand away from its ends and which, with both ends at one marked point, bounds a disc that holds
no point of the diagram and no marked point inside; other arcs may end at that point. -/
def HasMonogon (D : CurveDiagram S) : Prop :=
  ∃ i, D.isArc i = true ∧ D.curve i 0 = D.curve i 1 ∧
    (∀ j, j ≠ i → Disjoint (D.component j) (D.component i \ S.marked)) ∧
    ∃ f : closedBall (0 : ℂ) 1 → S.carrier, Topology.IsEmbedding f ∧
      f '' {z | ‖(z : ℂ)‖ = 1} = D.component i ∧
      Disjoint (f '' {z | ‖(z : ℂ)‖ < 1}) (D.image ∪ S.marked)

end CurveDiagram

namespace Link

/-- A Kauffman triple: `L` has a crossing, the over strand running along the first axis of a
window, `LA` and `LB` are its two smoothings there, and all other crossing data agree.

-/
def IsKauffmanTriple (L LA LB : Link S) : Prop :=
  ∃ φ, CurveDiagram.IsResolution φ L.toCurveDiagram LA.toCurveDiagram LB.toCurveDiagram ∧
    L.IsOver (φ 0) (mfderiv (𝓡 2) (𝓡∂ 2) φ 0 (EuclideanSpace.single 0 1))
      (mfderiv (𝓡 2) (𝓡∂ 2) φ 0 (EuclideanSpace.single 1 1)) ∧
    ∀ x ∉ φ '' modelSquare, LA.IsOver x = L.IsOver x ∧ LB.IsOver x = L.IsOver x

/-- `L'` is `L` without an unknot which bounds an empty disc, with the same crossing data. -/
def IsUnknotRemoval (L L' : Link S) : Prop :=
  CurveDiagram.IsLoopRemoval 0 L.toCurveDiagram L'.toCurveDiagram ∧ L'.IsOver = L.IsOver

/-- The two links have the same underlying multicurve and the same data at every crossing; only
the orders of the ends at the marked points of the boundary may differ, as only there is a boundary
skein relation. -/
def SameCrossings (L L' : Link S) : Prop :=
  L.image = L'.image ∧ ∀ x, x ∉ S.marked ∨ x ∉ S.boundary → L.IsOver x = L'.IsOver x

end Link

end Canon.MarkedSurface
