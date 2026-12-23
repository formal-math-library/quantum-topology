/-
The relation which the exterior of a framed link in a bordism determines on its boundary.
-/
import Canon.AlgebraicTopology.RelativePath
import Canon.Bordism.Ends
import Canon.Published2.SolidTori.Longitude
import Canon.Topology.Knot.Isotopy.CircleLoop

/-!
# The relation of a link exterior

The exterior of a framed link in a bordism of surfaces is a 3-manifold whose boundary consists of
the boundary tori of the link and of the ends of the bordism.  The first real cohomology classes of
the boundary which extend over the exterior form a subspace, the cohomological form of the
Lagrangian subspace of the classes that bound.  On each torus a class is given by its values on the
meridian and on the longitude of the framing.

## Main definitions

* `Published2.Bordism.exteriorRelation h hν`: the subspace for the solid tori `ν` in the bordism and
  its outgoing end.
-/

open Metric AlgebraicTopology
open Published2.SolidTori

noncomputable section

namespace Published2.Bordism

variable {M N : BordismB.ClosedOrientedManifold 2} {W : BordismB M N} {ι : Type*}
  {ν : ι → Circle × closedBall (0 : ℂ) 1 → W.carrier}

/-- The relation determined by the exterior of a framed link in a bordism `W` of surfaces, between
the boundary tori of the link and the outgoing end `N` of `W`.

The link is given by disjoint solid tori `ν i` whose cores do not meet the outgoing end.  A class in
the first real cohomology of the complement of the cores has a value on the meridian and a value on
the longitude of each solid torus, and a restriction to `N`.  The relation is the subspace of all
pairs `((mᵢ, lᵢ)ᵢ, b)` which one class gives in this way.  When `W` has no incoming end it is the
image of the cohomology of the exterior in that of its boundary, the classes of the tori being
written in the coordinates dual to the meridians and longitudes.

See more: standard textbooks
Convention: the complement of the cores stands for the exterior, to which it retracts; homology is replaced by the Poincaré dual cohomology; the value on the meridian comes first; an incoming end is allowed and plays no part. -/
def exteriorRelation (h : IsDisjointFamily ν) (hν : ∀ y, W.outEnd y ∈ coresComplement ν) :
    Submodule ℝ ((ι → ℝ × ℝ) × singularCohomologyB ℝ N.carrier ℝ 1) :=
  LinearMap.range <|
    (LinearMap.pi fun i =>
      (singularCohomologyB.evalLoop ℝ ℝ (meridian h i 1).circleLoop).prod
        (singularCohomologyB.evalLoop ℝ ℝ (longitude h i 1).circleLoop)).prod
    (singularCohomologyB.map ℝ ℝ 1
      (⟨fun y => ⟨W.outEnd y, hν y⟩, W.outEnd.continuous.subtype_mk _⟩ :
        C(N.carrier, coresComplement ν)))

end Published2.Bordism
