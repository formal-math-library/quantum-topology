/-
Skeletons of a geometric simplicial complex, and the boundary of a simplex.
-/
import Mathlib.Analysis.Convex.SimplicialComplex.Basic

/-!
# Skeletons of simplicial complexes

A simplex of a geometric simplicial complex is the convex hull of the finite set of its vertices,
and a simplex of dimension `q` has `q + 1` vertices.

## Main definitions

* `Published2.SimplicialSkeleton.skeleton K q`: the `q`-skeleton of the complex `K`.
* `Published2.SimplicialSkeleton.simplexBoundary 𝕜 s`: the boundary of the simplex with the
  vertices `s`.
-/

namespace Published2.SimplicialSkeleton

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- The **`q`-skeleton** of a simplicial complex `K` in a vector space: the union of the simplices
of `K` of dimension at most `q`, those with at most `q + 1` vertices, as a subset of the space that
`K` triangulates.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.19.
See more: Friedl, Algebraic Topology I–VI (lecture notes), §61.4, Definition (5)(d); §61.1; Lackenby,
Topology and Groups, Definition III.29; Gutev, Constructing selections stepwise over skeletons of
nerves of covers, arXiv:1809.07745 -/
def skeleton (K : Geometry.SimplicialComplex 𝕜 E) (q : ℕ) : Set E :=
  {x | ∃ s ∈ K.faces, s.card ≤ q + 1 ∧ x ∈ convexHull 𝕜 (s : Set E)}

variable (𝕜) in
/-- The **boundary** of the simplex whose vertices are the members of `s`: the union of its proper
faces, the simplices spanned by the proper subsets of `s`.

See more: schwede-symmetric-spectra p.428
See more: douglas-reutter-fusion-2-categories-4-manifolds p.59
See more: douglas-reutter-fusion-2-categories-4-manifolds p.7
Convention: the simplex is any one in a vector space, given by the finite set of its vertices, which are meant to be affinely independent; the boundary of a point is empty. -/
def simplexBoundary (s : Finset E) : Set E :=
  {x | ∃ t : Finset E, t ⊂ s ∧ x ∈ convexHull 𝕜 (t : Set E)}

end Published2.SimplicialSkeleton
