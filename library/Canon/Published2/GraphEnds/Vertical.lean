/-
Vertical ribbon graphs in a cylinder and near the ends of a cobordism.
-/
import Canon.CGP.Cylinder
import Canon.Bordism.Cylinder

/-!
# Vertical ribbon graphs

The identity of a decorated surface is the cylinder over the surface with one vertical ribbon over
each marked point.  A ribbon graph in a cobordism with collars looks the same near the two ends.

## Main definitions

* `Published2.GraphEnds.verticalGraph S`: the vertical ribbons in the cylinder over the decorated
  surface `S`.
* `Published2.GraphEnds.IsVerticalNear S c out T`: the ribbon graph `T` is vertical near the
  boundary, in the collar `c` of the decorated surface `S`.
-/

noncomputable section

namespace Published2.GraphEnds

open scoped Manifold
open BordismB CGP

variable {r : ℕ}

/-- The **vertical ribbon graph** in the cylinder `[0, 1] × S` over the decorated surface `S`: over
each marked point `p` the segment `[0, 1] × {p}`, with the colour of `p` and with the framing of `p`
carried along the segment.  It is the ribbon graph of the identity of `S`.

See more: bcgp-non-semisimple-tqft p.13
Convention: the graph is given by its figure, without its end points; directions and framings are those of `CGP.CobordismGraph`: a ribbon over a positive point runs upwards, and the framing is minus the tangent vector of the point. -/
def verticalGraph (S : DecoratedSurface r) :
    ManifoldFigure r (BordismB.cylinder S.surface).carrier :=
  verticalFigure S fun t x =>
    (cylinderDiffeomorph S.surface).symm (Set.projIcc (0 : ℝ) 1 zero_le_one t, x)

/-- The ribbon graph `T` in the 3-manifold `X` is **vertical near the boundary** in the collar `c`
of the decorated surface `S`: in a small part of the collar it consists of one segment over each
marked point of `S`, with the colour and with the framing of this point, and it has no coupon
there.

For an incoming surface (`out = false`) the collar leads upwards, from the boundary into `X`; for an
outgoing surface (`out = true`) it leads downwards.

See more: haioun-wrt-boundary-crane-yetter p.17
Convention: the condition is asked at the heights below some `ε > 0` of the collar, which is long; directions and framings are those of `CGP.CobordismGraph`: a ribbon over a positive point runs upwards, and the framing is minus the tangent vector of the point. -/
def IsVerticalNear (S : DecoratedSurface r) {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
    (c : EuclideanHalfSpace 1 × S.surface.carrier → X) (out : Bool) (T : ManifoldFigure r X) :
    Prop :=
  ∃ ε : ℝ, 0 < ε ∧ T.part (c '' {q | Manifold.halfLineCoord q.1 < ε}) =
    verticalFigure S fun t x => c (Manifold.halfLineMk (ε * if out then 1 - t else t), x)

end Published2.GraphEnds
