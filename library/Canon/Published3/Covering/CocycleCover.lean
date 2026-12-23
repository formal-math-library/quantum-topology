import Canon.AlgebraicTopology.SingularCohomology
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Topology.Covering.Basic

/-!
# The covering space of a singular cocycle of degree one

A cocycle `a` of degree one on a space `X` with values in a commutative group `G` gives a character
of the first homology of `X`, and so a regular covering of `X` with the group `G`. A point of that
covering is known by its image in `X` and by a label in `G`, and along a path the label grows by the
value of `a` on the image of the path.

## Main definitions

* `Published3.IsCocycleCover p a b`: `p` with the labels `b` is the covering of the cocycle `a`.
-/

open AlgebraicTopology

namespace Published3

universe u v

/-- The map `p : E → X` is the **covering with the group `G` corresponding to the cocycle `a`** of
degree one, and the function `b` labels the points of `E` by `G`. That is, `p` is a covering map,
every fibre has exactly one point with each label, and along every path of `E` the label grows by
the value of `a` on the image of the path in `X`.

See more: livingston-survey-knot-concordance p.9
Convention: for a locally path-connected space `X`, such as a manifold; the covering need not be connected. -/
structure IsCocycleCover {E X : Type u} [TopologicalSpace E] [TopologicalSpace X] {G : Type v}
    [AddCommGroup G] (p : C(E, X)) (a : singularCochain X G 1) (b : E → G) : Prop where
  /-- The map is a covering map. -/
  isCoveringMap : IsCoveringMap p
  /-- Every fibre has exactly one point with each label. -/
  bijOn (x : X) : Set.BijOn b (p ⁻¹' {x}) Set.univ
  /-- The pull-back of the cocycle to `E` is the coboundary of the labels. -/
  coboundary : singularCochainMap ℤ G 1 p a =
    singularCoboundary ℤ E G 0 (b ∘ TopCat.toSSetObj₀Equiv)

end Published3
