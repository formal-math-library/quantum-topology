import Mathlib.Topology.MetricSpace.Isometry

/-!
# Gluing metric spaces along a common subspace

A family of metric spaces `X l`, each with a closed subspace isometric to one space `A`, is glued to
one metric space: the copies of `A` are identified, and a path from one space to another has to pass
through `A`. The doubling of a metric space along a subspace is the case of two equal spaces.

## Main definitions

* `Published3.IsMetricGluing`: the gluing of a family of metric spaces along a common subspace.
-/

namespace Published3

/-- The metric space `C` with the maps `f l : X l → C` is the **gluing of the metric spaces `X l`
along the isometric subspaces** `i l : A → X l`. The maps `f l` are isometric embeddings which
together cover `C` and agree on `A`, and two points of different spaces `X l` and `X m` have the
smallest distance that a way through a point of `A` allows.

Original citation: Bridson, Haefliger, Metric Spaces of Non-Positive Curvature.
See more: Adamaszek, Adams, Gasparovic, Gommel, Purvine, Sazdanovic, Wang, Wang, Ziegelmeier, On
homotopy types of Vietoris–Rips complexes of metric gluings, arXiv:1712.06224, Section 2, Gluings of
metric spaces
Convention: the source constructs the space as a quotient of the disjoint union; here it is characterised, up to a unique isometry, by its maps and its distance. The common subspace is not empty. -/
structure IsMetricGluing {L A C : Type*} {X : L → Type*} [MetricSpace A] [∀ l, MetricSpace (X l)]
    [MetricSpace C] (i : ∀ l, A → X l) (f : ∀ l, X l → C) : Prop where
  /-- The common subspace has a point. -/
  nonempty : Nonempty A
  /-- The common subspace is embedded isometrically in every space. -/
  isometry_inclusion (l : L) : Isometry (i l)
  /-- The common subspace is closed in every space. -/
  isClosed_range (l : L) : IsClosed (Set.range (i l))
  /-- Every space is embedded isometrically in the glued space. -/
  isometry (l : L) : Isometry (f l)
  /-- The glued space is covered by the spaces. -/
  exists_eq (c : C) : ∃ l x, f l x = c
  /-- The spaces are identified along the common subspace. -/
  apply_inclusion (l m : L) (a : A) : f l (i l a) = f m (i m a)
  /-- The distance between different spaces is measured through the common subspace. -/
  dist_eq {l m : L} (h : l ≠ m) (x : X l) (y : X m) :
    dist (f l x) (f m y) = ⨅ a, (dist x (i l a) + dist (i m a) y)

end Published3
