import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.Triangulation
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.NormalSpanningDisc
import Canon.Other.Proofs.Complexity.Basic
import Canon.Other.Proofs.Complexity.DiagramEncoding
import Canon.Other.Proofs.Complexity.TriangulationEncoding
import Canon.Other.Proofs.Knot.Diagram.Projection
import Canon.Other.Proofs.Knot.Sphere.Unknot
import Canon.Other.Proofs.Manifold.NormalSurface
import Canon.Other.Proofs.Manifold.SmoothTube
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Size

/-!
# Proof of the bound on a normal spanning disc of the unknot
-/

namespace Canon

open Complexity

/-- The bound of Hass, Lagarias and Pippenger, proved.

Route: the source takes the disc from the vertex surface theorem of Jaco and Tollefson, which rests
on Haken's correspondence of admissible vectors and normal surfaces. Here the loop theorem gives a
disc with essential rim (`Triangulation.exists_essential_disc`); cut by the triangulation it leaves
an acyclic pattern of points on the edges (`Triangulation.exists_isOddSpanning`); such a pattern of
least weight gives a vertex of the admissible vectors (`TetraComplex.exists_vertex_isOddSpanning`),
whose surface is a normal spanning disc (`Triangulation.exists_normal_disc`). The size bound by a
determinant is `Triangulation.IsMinimalVertexSolution.le_two_pow_and_size_le`. The triangulation
comes from a lattice layout of the code (`UnorientedDiagram.exists_layout_runs`), whose exterior is
that of every smooth tube about a knot drawn
(`UnorientedDiagram.Represents.nonempty_homeomorph_exterior_layoutRuns`), triangulated by
`RunTube.exists_triangulation_exterior` and computed by
`Complexity.polyTimeComputableOn_faceList_layoutRuns`. Departures: parity of crossings with edges
dual to a mod 2 cocycle stands in for the homology class of the rim, the arguments on normal
surfaces are made on patterns, and a greedy layout with prisms over rectangles replaces the planar
embedding and the subdivided polyhedron of the source. -/
theorem exists_vertex_normal_spanning_disc_proved :
    (∀ τ : SolidTorus → SphereThree, IsTube τ → IsUnknotInSphere (tubeCore τ) →
      ∀ T : Triangulation (knotExterior τ),
        ∃ (D : Set (knotExterior τ)) (v : T.NormalDiscType → ℕ),
          IsSpanningDisc D ∧ T.IsNormalSurfaceWithCoordinates D v ∧
            T.IsMinimalVertexSolution v ∧
            ∀ d, v d ≤ 2 ^ (7 * T.numTetrahedra) ∧
              Nat.size (v d) ≤ 7 * T.numTetrahedra + 1) ∧
    ∃ (C : ℕ) (p : Polynomial ℕ)
      (f : {D : UnorientedDiagram // D.IsPlanar ∧ D.IsKnotDiagram} → ℕ × List (List ℕ)),
      PolyTimeComputableOn (fun D => D.1.code) faceListCode f ∧
        (∀ D : {D : UnorientedDiagram // D.IsPlanar ∧ D.IsKnotDiagram},
          D.1.code.length ≤ p.eval D.1.numCrossings) ∧
        ∀ (D : {D : UnorientedDiagram // D.IsPlanar ∧ D.IsKnotDiagram}) (L : Link)
          (τ : SolidTorus → SphereThree),
          D.1.Represents L → IsSmoothTube τ → tubeCore τ = L.sphereImage →
            ∃ T : Triangulation (knotExterior τ),
              T.IsListedBy (f D) ∧ T.numTetrahedra ≤ C * (D.1.numCrossings + 1) :=
  ⟨fun _ hτ hu T => hτ.exists_normal_spanning_disc hu T, exists_diagram_triangulation_program⟩

end Canon
