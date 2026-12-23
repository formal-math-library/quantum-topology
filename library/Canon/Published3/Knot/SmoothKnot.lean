/-
Smooth knots of a manifold, as subsets.
-/
import Canon.Knot.Basic

/-!
# Smooth knots, as subsets

A smooth knot of the 3-sphere is a smooth submanifold of the sphere that is diffeomorphic to the
circle.  It is a subset: it carries neither a parametrisation nor an orientation.

## Main definitions

* `Published3.IsSmoothKnot I K`: the subset `K` of the manifold `M` is a smooth knot.
-/

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The subset `K` of the manifold `M` (classically: of the 3-sphere) is a *smooth knot*: a
smooth submanifold diffeomorphic to the circle.  This is said through a parametrisation: `K` is
the image of some smooth embedding of the circle into `M`, that is, of a parametrized knot, a
`Knot.Link` with one component.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.362.
See more: Friedl, Algebraic Topology I–VI, §8.10, Definition and Remark (1); Chmutov, Duzhin and
Mostovoy, Introduction to Vassiliev Knot Invariants, arXiv:1103.5628, Definition 1.1.1
Convention: a submanifold diffeomorphic to the circle is the image of a smooth embedding of the circle, and the notion asks that such an embedding exists; the ambient manifold may have any dimension and any model, the classical case being the 3-sphere. -/
def IsSmoothKnot (I : ModelWithCorners ℝ E H) (K : Set M) : Prop :=
  ∃ k : Knot.Link I M 1, k.carrier = K

end Published3
