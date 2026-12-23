import Canon.Topology.ThreeManifold.NonSemisimple.Invariant

/-!
# Orienting the boundary of a cobordism that contains a graph

This file fixes two sign conventions.

## Main definitions

* `TangentOrientation.IsBoundaryOrientationOutwardFirst`: the boundary orientation for which an
  outward vector comes before a basis of the boundary.
* `ColoredRibbonGraph.endSign`: the sign attached to each end of a directed edge.
-/

open Module Manifold
open scoped Manifold ContDiff

noncomputable section

local notation "𝓑" d:max =>
  ModelWithCorners.prod (𝓡 d) (𝓡∂ 1)

/-- Let `M` be an oriented `(d + 1)`-manifold with boundary, `f : S → M` a map from a
`d`-manifold, and `τ y` an orientation of the tangent space of `S` at each point `y`.  This
predicate says that `τ` is the orientation induced on the boundary along `f` when the outward
vector is written first.

It asks for two things:

* `f` is an immersion into the boundary: each `f y` is a boundary point of `M`, and `f` is
  differentiable at `y` with injective differential;
* take a basis `u` of the tangent space of `S` at `y`, and a basis `v` of the tangent space of
  `M` at `f y` that starts with an outward vector and continues with the images of the vectors
  of `u` under the differential of `f`.  Then `v` is positive for `o` exactly when `u` is
  positive for `τ y`.

Here `M` has the model `ℝᵈ × [0, ∞)`, so at a boundary point "outward" means that the component
along `[0, ∞)`, in the chart at that point, is negative.

Moving the outward vector from the first place to the last is a cyclic permutation of `d + 1`
vectors.  It is even for `d = 2`, where this rule therefore agrees with
`TangentOrientation.IsBoundaryOrientation`, and odd for `d = 1`, where the two rules orient the
boundary oppositely.

See more: bcgp-non-semisimple-tqft p.10 -/
def TangentOrientation.IsBoundaryOrientationOutwardFirst
    {d : ℕ} {M : Type*} {S : Type*}
    [TopologicalSpace M]
    [ChartedSpace
      (ModelProd (EuclideanSpace ℝ (Fin d))
        (EuclideanHalfSpace 1)) M]
    [IsManifold (𝓑 d) 1 M]
    [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin d)) S]
    (o : TangentOrientation (𝓑 d) M (d + 1))
    (f : S → M)
    (τ : ∀ y : S, Orientation ℝ (TangentSpace (𝓡 d) y) (Fin d)) : Prop :=
  (∀ p,
    (𝓑 d).IsBoundaryPoint (f p) ∧
      MDifferentiableAt (𝓡 d) (𝓑 d) f p ∧
      Function.Injective (mfderiv (𝓡 d) (𝓑 d) f p)) ∧
  ∀ p (v : Basis (Fin (d + 1)) ℝ (TangentSpace (𝓑 d) (f p)))
    (u : Basis (Fin d) ℝ (TangentSpace (𝓡 d) p)),
    (∀ k, v k.succ = mfderiv (𝓡 d) (𝓑 d) f p (u k)) →
    WithLp.ofLp (Prod.snd (v 0)) 0 < 0 →
    (v.orientation = o.toFun (f p) ↔ u.orientation = τ p)

/-- Turaev's sign for the vertex at one end of a directed edge of a ribbon graph.  The end from
which the edge departs has sign `+1`, and the end which it reaches has sign `-1`.

Edges are parametrised by the product of `[0, 1]` and a disc, and their direction is that of
increasing parameter.  The Boolean argument selects the end: `false` stands for the parameter
`0`, where the edge is outgoing, and `true` for the parameter `1`, where it is incoming.

Beware that orienting the boundary of a directed interval by the outward-vector-first rule gives
the opposite signs, since that rule makes the final point positive.

See more: bcgp-non-semisimple-tqft p.10
Convention: a directed edge is parametrised by `[0, 1]` in its direction and a Boolean names its end: `false` the end at `0`, where it is outgoing, `true` the end at `1`, where it is incoming. -/
def ColoredRibbonGraph.endSign (incoming : Bool) : ℤˣ :=
  if incoming then -1 else 1
