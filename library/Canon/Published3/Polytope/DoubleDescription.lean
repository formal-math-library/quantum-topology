import Mathlib.Analysis.Convex.Independent
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

/-!
# Polytopes with their inequalities and their vertices

A convex polytope is both the set of the solutions of finitely many linear inequalities and the
convex hull of its vertices.  The inequalities that are equalities at a vertex tell which faces the
vertex belongs to.

## Main definitions

* `Published3.solutionSet A ℓ`: the points of `A` at which no form `ℓ i` is negative.
* `Published3.IsDoubleDescription A ℓ v T`: the points `v j` are the vertices of the polytope
  `solutionSet A ℓ`, and `T j` are the forms that vanish at `v j`.
* `Published3.faceVertices A ℓ S`: the vertices of the face on which the forms `ℓ i`, `i ∈ S`,
  vanish.
-/

namespace Published3

variable {E ι J : Type*} [AddCommGroup E] [Module ℝ E]

/-- The **convex polyhedron** cut out of the affine space `A` by the finitely many inequalities
`0 ≤ ℓ i`.

See more: standard notion (Gallier, Notes on Convex Sets, Polytopes, Polyhedra, Combinatorial Topology, Voronoi
Diagrams and Delaunay Triangulations, arXiv:0805.0292, Definition 4.1; Friedl, Algebraic topology
I-VI; Thomas, Integer Hulls of Rational Polyhedra) -/
def solutionSet [Finite ι] (A : AffineSubspace ℝ E) (ℓ : ι → E →ᵃ[ℝ] ℝ) : Set E :=
  {x | x ∈ A ∧ ∀ i, 0 ≤ ℓ i x}

/-- A **double description** of a convex polytope: finitely many affine forms `ℓ i` and finitely
many points `v j` such that the part of the affine space `A` on which no form is negative is the
convex hull of the points.  No point can be left out, so that they are the vertices of the polytope,
each listed once.  The set `T j` records the incidences: it consists of the forms that vanish at the
vertex `v j`.

See more: standard notion (Gallier, Notes on Convex Sets, Polytopes, Polyhedra, Combinatorial Topology, Voronoi
Diagrams and Delaunay Triangulations, arXiv:0805.0292, Definition 4.1, Theorem 4.7; after Fukuda and
Prodon, 1996)
Convention: inequalities may be superfluous, and the polytope may be empty. -/
structure IsDoubleDescription [Finite ι] [Finite J] (A : AffineSubspace ℝ E)
    (ℓ : ι → E →ᵃ[ℝ] ℝ) (v : J → E) (T : J → Set ι) : Prop where
  /-- The solutions of the inequalities are the convex hull of the points. -/
  convexHull_range : convexHull ℝ (Set.range v) = solutionSet A ℓ
  /-- No point lies in the convex hull of others. -/
  convexIndependent : ConvexIndependent ℝ v
  /-- The incidences. -/
  mem_iff : ∀ i j, i ∈ T j ↔ ℓ i (v j) = 0

/-- The **vertices of the face** of the polyhedron `solutionSet A ℓ` on which the forms `ℓ i` with
`i ∈ S` vanish.

See more: standard notion (Thomas, Integer Hulls of Rational Polyhedra, Definition 4.1, Proposition 4.6;
vertices before Theorem 4.10; Friedl, Algebraic topology I-VI; Gallier, Notes on Convex Sets,
Polytopes, Polyhedra, Combinatorial Topology, Voronoi Diagrams and Delaunay Triangulations,
arXiv:0805.0292, Definition 4.2) -/
def faceVertices [Finite ι] (A : AffineSubspace ℝ E) (ℓ : ι → E →ᵃ[ℝ] ℝ) (S : Set ι) : Set E :=
  {x | x ∈ solutionSet A ℓ ∧ ∀ i ∈ S, ℓ i x = 0}.extremePoints ℝ

end Published3
