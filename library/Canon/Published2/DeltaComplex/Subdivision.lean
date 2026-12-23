import Canon.AlgebraicTopology.DeltaComplex.Basic
import Canon.Published2.BarycentricSubdivision.Coordinate
import Canon.Published2.Triangulation.Carrier

/-!
# The barycentric subdivision of a Δ-complex

A Δ-complex is glued from simplices, and two of them may have the same vertices. If no two vertices
of a simplex coincide, then the barycentric subdivisions of the simplices fit together to a
triangulation of the space.
-/

namespace Published2.DeltaComplex

open Topology BarycentricSubdivision Triangulation

variable {X : Type*} [TopologicalSpace X]

/-- The triangulation `T` of the space `X` is the *barycentric subdivision* of the Δ-complex
structure `K` on `X`: it is made of the barycentric subdivisions of the simplices of `K`. So the
characteristic map of a simplex of `K` takes the barycentre of each face `s` of the standard simplex
to a vertex `v s` of `T`, and it is linear on every simplex of the barycentric subdivision of the
standard simplex: the barycentric coordinates of a point with respect to this subdivision are those
of its image with respect to `T`.

Original citation: Hatcher, Algebraic Topology, Section 2.1.
See more: Ranicki, Weiss, On the algebraic L-theory of Δ-sets, arXiv:math/0701833, Definition 3.2 (i),
Lemma 3.3 -/
def IsBarycentricSubdivision (K : DeltaComplexStructure X) (T : TriangulationB X) : Prop :=
  ∀ (n : ℕ) (α : K.simplex n), ∃ v : Finset (Fin (n + 1)) → Fin T.numVertices,
    ∀ (t : stdSimplex ℝ (Fin (n + 1))) (i : Fin T.numVertices),
      barycentricCoord T (K.charMap n α t) i =
        ∑ s with v s = i, coordinate ⊤ (Finsupp.equivFunOnFinite.symm t) s

end Published2.DeltaComplex
