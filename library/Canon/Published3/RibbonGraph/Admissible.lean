/-
Admissible ribbon graphs: coloured ribbon graphs with an edge whose colour lies in a given ideal.
-/
import Canon.RibbonGraph.Meridian

/-!
# Admissible ribbon graphs

Let `C` be a monoidal category with duals and let `I` be an ideal of `C`, for instance the ideal
of its projective objects.  The renormalised invariants of `C`-coloured ribbon graphs and of
3-manifolds with such graphs cut a graph open at an edge whose colour lies in `I`.  They are
defined on the graphs that have such an edge, the `I`-admissible graphs.

## Main definitions

* `Published3.RibbonGraph.IsAdmissible I T`: the ribbon graph `T` is `I`-admissible.
-/

open CategoryTheory
open scoped Manifold ContDiff

namespace Published3.RibbonGraph

open RibbonGraphB

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] {o : Manifold.Orientation J M}

/-- The `C`-coloured ribbon graph `T` in the oriented manifold `(M, o)` is **`I`-admissible**, for
a class `I` of objects of `C`: at least one edge of `T`, that is one of its ribbons or annuli, is
coloured by an object of `I`.

When `I` is the ideal of projective objects, these are the ribbon graphs with an edge coloured by
a projective object, on which the renormalised invariant `F'` is defined.

See more: geer-patureau-virelizier-traces-ideals p.12
See more: rggpr-3-dimensional-tqfts p.20
Convention: for a ribbon graph in any oriented manifold, the first source's lying on the sphere and the second's in space; `I` may be any class of objects, in the sources an ideal; a graph without edges is not admissible, and the colours of coupons play no role. -/
def IsAdmissible (I : ObjectProperty C) (T : InManifold C o) : Prop :=
  ∃ (e : Set M) (X : C), T.IsEdge e X ∧ I X

end Published3.RibbonGraph
