import Canon.Topology.HomotopyFixedPoint
import Mathlib.AlgebraicTopology.SingularSet

/-!
# The homotopy fixed ∞-groupoid of a group acting on an ∞-groupoid

An ∞-groupoid `C` with an action of a topological group `G` is presented by a space `X` with an
action of `G`, of which `C` is the fundamental ∞-groupoid. Its homotopy fixed ∞-groupoid `C^{hG}`
is the fundamental ∞-groupoid of the homotopy fixed point space `X^{hG}`.

## Main definitions

* `MulAction.homotopyFixedGroupoid G X`: the singular simplicial set of the homotopy fixed point
  space of `X`.
-/

universe u v

namespace MulAction

/-- The homotopy fixed ∞-groupoid `C^{hG}` of an ∞-groupoid `C` with an action of a topological
group `G`, where `C` is presented as the fundamental ∞-groupoid of a space `X` on which `G` acts
continuously: the fundamental ∞-groupoid of the homotopy fixed point space `X^{hG}`, that is,
its singular simplicial set, whose vertices are the homotopy fixed points and whose edges are
the paths of homotopy fixed points.

See more: lurie-classification-tft-cobordism-hypothesis p.47
See more: lurie-classification-tft-cobordism-hypothesis p.47
Convention: an ∞-groupoid is a Kan complex and the fundamental ∞-groupoid of a space is its singular simplicial set; the ∞-groupoid with its action is given through a space X with an action of G that presents it. -/
noncomputable def homotopyFixedGroupoid (G : Type u) (X : Type v) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X] [MulAction G X]
    [ContinuousSMul G X] : SSet.{max u v} :=
  TopCat.toSSet.obj (homotopyFixedPoints G X)

end MulAction
