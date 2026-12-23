/-
The CW structure of a sphere as the boundary of a simplex.
-/
import Canon.Published2.TriangulationCells.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The sphere as the boundary of a simplex

The boundary of a simplex of dimension `n + 1` is homeomorphic to the sphere `Sⁿ`.  So the sphere
has a CW structure whose cells are the proper faces of the simplex.

## Main definitions

* `Published2.SphereCells.IsSimplexBoundary n`: a CW structure on `Sⁿ` whose cells are the simplices
  of the boundary of a simplex.
-/

namespace Published2.SphereCells

open Metric Set Topology

/-- A CW structure on the unit sphere `Sⁿ` of `ℝⁿ⁺¹` is that of the **boundary of a simplex** if its
cells are the simplices of a triangulation of the sphere by the boundary of a simplex: all nonempty
sets of vertices span simplices of the triangulation, except for the set of all vertices.

See more: standard textbooks -/
def IsSimplexBoundary (n : ℕ)
    [CWComplex (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))] : Prop :=
  ∃ T : TriangulationB (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
    (∀ s, s ∈ T.complex.faces ↔ s.Nonempty ∧ s ≠ Finset.univ) ∧ TriangulationCells.IsCellStructure T

end Published2.SphereCells
