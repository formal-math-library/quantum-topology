/-
A link as one map of a disjoint union of circles.
-/
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Instances.AddCircle.Defs
import Canon.Knot.Basic

/-!
# The map of a link

## Main definition

* `Published3.linkMap`: a link with `n` components as a map of the disjoint union of `n` circles
  into the ambient manifold.
-/

noncomputable section

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- The parametrized link `L` with `n` components in the manifold `M` as one map, from the disjoint
union `S¹ ⊔ ⋯ ⊔ S¹` of `n` circles to `M`: on the `i`-th circle it is the `i`-th component of `L`.

See more: cdm-vassiliev-book p.20
Convention: the `n` circles are the product of the set of the `n` indices with the circle `ℝ / 2πℤ`, whose point `t` goes to `L i t`. -/
def linkMap (L : Knot.Link I M n) : C(Fin n × AddCircle (2 * Real.pi), M) where
  toFun p := (L.periodic p.1).lift p.2
  continuous_toFun := continuous_prod_of_discrete_left.2 fun i =>
    continuous_coinduced_dom.2 (L.contMDiff i).continuous

end Published3

end
