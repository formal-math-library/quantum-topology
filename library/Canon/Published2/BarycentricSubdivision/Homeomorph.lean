/-
The homeomorphism between a finite polyhedron and its barycentric subdivision.
-/
import Canon.DefectTQFT.Orbifold.DualStratification
import Canon.Triangulation.Basic
import Mathlib.LinearAlgebra.AffineSpace.Centroid

/-!
# The homeomorphism of the barycentric subdivision

The barycentric subdivision of a simplicial complex is a complex of its own, whose vertices are the
simplices of the given one.  Its polyhedron is homeomorphic to that of the given complex: a simplex,
as a vertex, goes to its barycentre, and the map is linear on every simplex of the subdivision.

## Main definitions

* `Published2.BarycentricSubdivision.IsCanonicalHomeomorph h`: this describes the homeomorphism `h`.
-/

namespace Published2.BarycentricSubdivision

open AbstractSimplicialComplex DefectTQFT

/-- The homeomorphism `h` from the polyhedron of the barycentric subdivision of the finite
simplicial complex `K` onto the polyhedron of `K` is the **canonical** one: it sends every simplex
`s` of `K`, which is a vertex of the subdivision, to the barycentre of `s`, and it is linear on the
simplices of the subdivision, so that the point with coordinates `y s` goes to the combination of
the barycentres with these coefficients.

See more: Friedl, Algebraic topology I - VI, Lemma 62.3 (3); Edelsbrunner, Computational Topology course
notes (Duke CPS 296.1, 2006), III.1 Simplicial Complexes
Convention: the polyhedron of a finite complex is the union of the faces of the standard simplex that are spanned by its simplices. -/
def IsCanonicalHomeomorph {V : Type*} [Fintype V] [DecidableEq V] {K : AbstractSimplicialComplex V}
    (h : (⋃ c ∈ (barycentricSubdivision K.toPreAbstractSimplicialComplex).faces, closedFace c :
      Set (Finset V → ℝ)) ≃ₜ K.stdRealization) : Prop :=
  ∀ y, (h y).1 = ∑ s, y.1 s • s.centroid ℝ fun v => (Pi.single v 1 : V → ℝ)

end Published2.BarycentricSubdivision
