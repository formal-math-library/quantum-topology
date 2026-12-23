import Canon.Topology.Surface.Curve.GoldmanBracket

/-!
# Closed curves meeting transversely in double points

Two oriented smooth closed curves `α, β : S¹ → S` on a smooth surface `S` intersect transversely in
double points when they are transverse to each other as maps and every point of `S` has at most
two preimages under `α ⊔ β : S¹ ⊔ S¹ → S`. Each point where the curves meet is then a simple point
of both, so that the classes of the two curves in the fundamental group based at that point are
defined.

## Main definitions

* `ClosedCurve.IntersectTransverselyInDoublePoints α β`: the curves `α` and `β` intersect
  transversely in double points.
-/

open scoped Manifold ContDiff

namespace ClosedCurve

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- Two oriented smooth closed curves `α, β : S¹ → S` on a smooth surface `S` intersect
transversely in double points when
(1) the maps `α` and `β` are transverse to each other: wherever `α s = β t = p`, the images of the
differentials of `α` at `s` and of `β` at `t` together span the tangent plane of `S` at `p`
(both differentials are read in the model plane `ℝ²` through the chart at `p`); and
(2) every point `p` of `S` has at most two preimages under `α ⊔ β : S¹ ⊔ S¹ → S`, counting the
points of the first circle that `α` sends to `p` together with the points of the second circle
that `β` sends to `p`.

See more: goldman-invariant-functions p.14 -/
def IntersectTransverselyInDoublePoints [IsManifold (𝓡 2) ∞ S] (α β : ClosedCurve S) : Prop :=
  (∀ s t, α s = β t →
    LinearMap.range
        (show _ →L[ℝ] EuclideanSpace ℝ (Fin 2) from mfderiv (𝓡 1) (𝓡 2) α s).toLinearMap ⊔
      LinearMap.range
        (show _ →L[ℝ] EuclideanSpace ℝ (Fin 2) from mfderiv (𝓡 1) (𝓡 2) β t).toLinearMap = ⊤) ∧
    ∀ p : S, (Sum.elim α β ⁻¹' {p}).encard ≤ 2

end ClosedCurve
