/-
Framed oriented tangles in the boxes of `Canon.Tangle.Basic`: tangles with oriented ribbons, as
in Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Remark 8.10.3, the ribbons given by normal
vector fields that have the value `(0, -1, 0)` at the end points.

Main declarations: the structure `FramedTangleB` and the predicate `FramedTangleB.IsBlackboard`.
-/
import Canon.Tangle.Basic

open Set
open scoped ContDiff

/-- A framed tangle with `a` interval components and `c` circle components: a parametrised tangle
in its box together with a framing, that is, a smooth
vector field along every component which is nowhere tangent to it, so that it represents a
nowhere-vanishing section of the normal bundle, and which is the vector `(0, -1, 0)` at both end
points of every arc.

The framing is given in the parametrisation: `arcFrame i t` is the framing vector at the point
`arc i t` and `circleFrame j t` the one at `circle j t`. Being nowhere tangent is expressed by
saying that the framing vector is never a real multiple of the velocity vector; the multiple
zero is included, so the framing vector never vanishes. Along a closed component the field is
`1`-periodic, like the component, and along an arc it is the restriction to the parameter
interval of a smooth map on `ℝ`.

The framed tangle is a parametrised tangle in the sense of Etingof, Gelaki, Nikshych and Ostrik
together with the ribbons along its components: the ribbon of a component is the band swept out by
it and its framing, oriented by the direction of the component, that of the increasing parameter,
and by the framing. At the faces all ribbons show the same side, so that ribbons of stacked
tangles glue. The arcs may meet the faces at any angle, as in that definition of a tangle and as
in the framed tangles of Bar-Natan, Le and Thurston; since `(0, -1, 0)` is not tangent to an arc
at its end points, no arc leaves or reaches a face in the direction of the `y`-axis. Every framed
tangle is isotopic with fixed end points to one which is vertical at its end points. Isotopy is a
relation on framed tangles, `FramedTangleB.FixedEndIsotopic` and
`FramedTangleB.FreeEndIsotopic`.

See more: egno-tensor-categories p.233
See more: le-murakami-universal-vk-arxiv p.5
See more: bar-natan-le-thurston-wheels p.12
Convention: ribbons as nowhere-tangent fields; end vector Le–Murakami's (0,-1,0), the negative of Bar-Natan–Le–Thurston's (sources differ; EGNO fixes none); ends at any angle as in EGNO and Bar-Natan–Le–Thurston, not orthogonal as Le–Murakami's, and each class contains one of theirs (proved).
-/
structure FramedTangleB (a c : ℕ) extends TangleB a c where
  /-- The framing vector at the point of parameter `t` of the `i`-th arc. -/
  arcFrame (i : Fin a) (t : ℝ) : ℝ × ℝ × ℝ
  /-- The framing vector at the point of parameter `t` of the `j`-th closed component. -/
  circleFrame (j : Fin c) (t : ℝ) : ℝ × ℝ × ℝ
  arcFrame_not_tangent : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ c : ℝ, arcFrame i t ≠ c • deriv (arc i) t
  arcFrame_zero : ∀ i, arcFrame i 0 = (0, -1, 0)
  arcFrame_one : ∀ i, arcFrame i 1 = (0, -1, 0)
  arcFrame_contDiff : ∀ i, ContDiff ℝ ∞ (arcFrame i)
  circleFrame_not_tangent : ∀ j t, ∀ c : ℝ, circleFrame j t ≠ c • deriv (circle j) t
  circleFrame_periodic : ∀ j, Function.Periodic (circleFrame j) 1
  circleFrame_contDiff : ∀ j, ContDiff ℝ ∞ (circleFrame j)

namespace FramedTangleB

/-- The framing of a framed tangle is the blackboard framing: at every point of the tangle the
framing vector is `(0, -1, 0)`, perpendicular to the plane `y = 0` onto which tangles are
projected to draw their diagrams, and pointing towards a viewer who sees the `x`-axis to the
right and the `z`-axis upwards. The framing curve is then the tangle shifted in the direction
perpendicular to the plane of projection.

This is a condition on the framing alone. The framed tangle that Le–Murakami attach to a tangle
diagram is a tangle that projects to the diagram and carries this framing.

See more: cdm-vassiliev-book p.268
Convention: the plane of projection is the plane `y = 0` and the field is the constant vector `(0, -1, 0)` perpendicular to it, the normal vector of Le–Murakami's framed tangle of a diagram; the condition is on the framing alone, for any framed tangle.
-/
def IsBlackboard {a c : ℕ} (T : FramedTangleB a c) : Prop :=
  (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, T.arcFrame i t = (0, -1, 0)) ∧ ∀ j t, T.circleFrame j t = (0, -1, 0)

end FramedTangleB
