import Canon.Topology.Knot.Tangle.Basic

/-!
# Framed isotopies of tangles

A framed tangle is a tangle with a normal vector field along it. In a framed isotopy the tangle and
its normal vector field move smoothly.

## Main definitions

* `Published.Tangle.IsFramedIsotopy H`: the framed tangles `H u` form a framed isotopy.
-/

namespace Published.Tangle

open scoped ContDiff

/-- A **framed isotopy**: a smooth one-parameter family `H u`, `u ∈ ℝ`, of framed tangles. The
curves of the tangles form a smooth isotopy of tangles, and the normal vector fields that frame them
are smooth in the parameter `u` of the isotopy and the parameter of the curve together.

See more: le-murakami-universal-vk-arxiv p.5
Convention: a deformation within the class of framed tangles is presented as a smooth family with parameter in `ℝ`, run from `0` to `1`; its end points may slide along the top and bottom lines. -/
def IsFramedIsotopy {X : TangleSkeleton} (H : ℝ → FramedTangle X) : Prop :=
  ((∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (H p.1).circ i (Circle.exp p.2)) ∧
    ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (H p.1).arc j p.2) ∧
  (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (H p.1).circFrame i (Circle.exp p.2)) ∧
    ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (H p.1).arcFrame j p.2

end Published.Tangle
