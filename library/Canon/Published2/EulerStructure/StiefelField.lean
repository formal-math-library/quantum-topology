/-
The Stiefel vector field of a triangulated manifold.
-/
import Canon.EulerStructure.Canonical

/-!
# The Stiefel vector field of a triangulation

The realisation of a finite simplicial complex carries a vector field that is tangent to every open
simplex and vanishes exactly at the barycentres of the simplices: at the barycentre of a simplex it
attracts inside the simplex and repels into the larger ones.  A triangulation of class `C¹` carries
it over to the manifold.  Turaev uses the field on the manifold to compare the combinatorial Euler
structures of the triangulation with the nonsingular vector fields.

## Main definitions

* `Published2.EulerStructure.simplexField`: the field on the realisation of a simplicial complex.
* `Published2.EulerStructure.stiefelField I T`: the field on a manifold with the triangulation `T`.
-/

open scoped Manifold

noncomputable section

namespace Published2.EulerStructure

/-- The standard vector field on the realisation of a finite simplicial complex with vertices `ι`:
at the point with barycentric coordinates `y` its component in the direction of the vertex `i` is
`y i * (∑ j, y j ^ 2 - y i)`.

Original citation: Turaev, Euler structures, nonsingular vector fields, and torsions of Reidemeister type.
See more: Nicolaescu, Notes on the Reidemeister Torsion, §3.2, proof of Theorem 3.5 (after Turaev, 1989)
Convention: the smooth formula `y i * (∑ j, y j ^ 2 - y i)`, in place of a field that is affine or quadratic on the simplices of the barycentric subdivision; the zeros and the directions of flow are the same. -/
def simplexField {ι : Type*} [Fintype ι] (y : ι → ℝ) : ι → ℝ :=
  TriangulationB.barycentreField y

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The **Stiefel vector field** of a triangulation `T` of the manifold `M`, for triangulations of
class `C¹` (`TriangulationB.IsOfClass I 1 T`).  Its value at a point `x` is the image of the value
of `simplexField` at the barycentric coordinates of `x`, under the differential of the map by which
`T` embeds the closed simplex that carries `x`, the smallest one containing it.

Original citation: Turaev, Euler structures, nonsingular vector fields, and torsions of Reidemeister type.
See more: Nicolaescu, Notes on the Reidemeister Torsion, §3.2, proof of Theorem 3.5 (after Turaev, 1989)
Convention: as in `simplexField`, the field of the simplices is the smooth one. -/
def stiefelField (T : TriangulationB M) (x : M) : TangentSpace I x :=
  mfderivWithin 𝓘(ℝ, Fin T.numVertices → ℝ) I
    (Function.extend Subtype.val T.toHomeomorph fun _ => x)
    (AbstractSimplicialComplex.closedFace
      (Finset.univ.filter fun i => (T.toHomeomorph.symm x : Fin T.numVertices → ℝ) i ≠ 0))
    (T.toHomeomorph.symm x : Fin T.numVertices → ℝ)
    (simplexField (T.toHomeomorph.symm x : Fin T.numVertices → ℝ))

end Published2.EulerStructure
