/-
Open simplices, barycentres and the cell structure of a triangulated space.
-/
import Canon.DefectTQFT.Orbifold.DualStratification
import Canon.Triangulation.Simplex
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.Centroid
import Mathlib.Topology.CWComplex.Classical.Basic

/-!
# The simplices of a triangulation as cells

A triangulation of a space gives every point of the space barycentric coordinates.  The open
simplices, on which exactly the coordinates of one simplex are positive, are the open cells of a
cell structure on the space.  The barycentres of the simplices are the vertices of a finer
triangulation, the barycentric subdivision.

## Main definitions

* `Published2.TriangulationCells.openSimplex T s`: the open simplex with vertex set `s`.
* `Published2.TriangulationCells.barycentres T`: the barycentres of the simplices of `T`.
* `Published2.TriangulationCells.IsCellStructure T`: a CW structure whose cells are the simplices
  of `T`.
* `Published2.TriangulationCells.IsBarycentricSubdivision S T`: the triangulation `S` is the
  barycentric subdivision of `T`.
-/

namespace Published2.TriangulationCells

open Set Topology

variable {X : Type*} [TopologicalSpace X]

/-- The **open simplex** of the triangulation `T` that is spanned by the vertices in `s`: the points
of the triangulated space whose barycentric coordinates at the vertices in `s` are positive, while
the other coordinates are zero.  It is the closed simplex without its proper faces; the open simplex
of a vertex is this vertex.

See more: Friedl, Algebraic topology I–VI, §61.3, definition before Lemma 61.11; Gallier, The
Classification Theorem for Compact Surfaces, arXiv:0805.0562; Ernst, Cell Complexes for Arrangements
with Group Actions, arXiv:0905.4434 -/
def openSimplex (T : TriangulationB X) (s : Finset (Fin T.numVertices)) : Set X :=
  {x | ∀ i, 0 < (T.toHomeomorph.symm x).1 i ↔ i ∈ s}

/-- The set of the **barycentres** of all simplices of the triangulation `T`, vertices included, as
points of the triangulated space: the barycentre of a simplex is the centroid of its vertices.

See more: Friedl, Algebraic topology I–VI, §62.1, definition before Lemma 62.1, and Lemma 62.2 -/
def barycentres (T : TriangulationB X) : Set X :=
  {x | ∃ s ∈ T.complex.faces,
    (T.toHomeomorph.symm x).1 = s.centroid ℝ fun i => (Pi.single i 1 : Fin T.numVertices → ℝ)}

/-- The CW structure on the triangulated space `X` is the **cell structure of the triangulation**
`T`: the cells of dimension `n` correspond to the simplices of dimension `n`, and every open cell is
the open simplex that corresponds to it.

See more: Friedl, Algebraic Topology I–VI, Lemma 61.24; Druţu, Kapovich, Geometric Group Theory -/
def IsCellStructure (T : TriangulationB X) [CWComplex (univ : Set X)] : Prop :=
  ∀ n, ∃ e : RelCWComplex.cell (univ : Set X) n ≃ T.Simplex n,
    ∀ c, RelCWComplex.openCell n c = openSimplex T (e c).1

/-- The triangulation `S` of the space `X` is the **barycentric subdivision** of the triangulation
`T`: the vertices of `S` correspond to the simplices of `T` and are their barycentres, a set of
vertices spans a simplex of `S` exactly when the corresponding simplices of `T` form a chain for
inclusion, and the simplices of `S` lie linearly in those of `T`.

See more: Friedl, Algebraic topology I–VI, §62.1, definition before Lemma 62.1, and Lemma 62.2 -/
def IsBarycentricSubdivision (S T : TriangulationB X) : Prop :=
  ∃ b : Fin S.numVertices ≃ T.complex.faces,
    (∀ s : Finset (Fin S.numVertices), s ∈ S.complex.faces ↔ s.image (fun i => (b i).1) ∈
      (DefectTQFT.barycentricSubdivision T.complex.toPreAbstractSimplicialComplex).faces) ∧
    ∀ x, (T.toHomeomorph.symm x).1 = ∑ i, (S.toHomeomorph.symm x).1 i •
      (b i).1.centroid ℝ fun v => (Pi.single v 1 : Fin T.numVertices → ℝ)

end Published2.TriangulationCells
