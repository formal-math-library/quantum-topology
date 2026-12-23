/-
Changes of a marked diagram inside a disc of the surface.
-/
import Canon.Diagram.MarkedMoves

/-!
# Local changes of marked diagrams

The moves of link diagrams on a surface are local: the diagrams before and after the move are
identical except in a disc of the surface, where they look as in the pictures of the move.  This
file names the relation "identical except in the disc" for the marked diagrams of
`Canon.Diagram.Marked`.

## Main definition

* `Published3.MarkedDiagram.IsLocalChange D D' e`: the marked diagrams `D` and `D'` are identical
  except in the closed disc of the chart `e`.
-/

open scoped Manifold ContDiff
open Diagram Diagram.MarkedDiagram

namespace Published3.MarkedDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {n : ℕ}

/-- The marked diagrams `D` and `D'` on the surface `F` are **identical except in a disc**: they
differ by a local change.  The disc is that of the chart `e`, a smooth chart of `F` onto an open
subset of the plane which contains the closed unit disc; it is the preimage of the closed unit disc.
Wherever one of the two diagrams is outside the disc, they have the same curves, run in the same
way, and the same marked corners.  Inside the disc nothing is asked.

See more: sawollek-alexander-conway-polynomials p.3
See more: piergallini-bobtcheva-four-dimensional-2 p.16
Convention: the components of the diagrams are numbered and parametrised and keep their numbers and their parameters outside the disc, as in the Reidemeister moves; the disc contains its boundary circle. -/
def IsLocalChange (D D' : MarkedDiagram J F n)
    (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) : Prop :=
  IsDiscChart J e ∧ ∀ i t, D i t ∉ disc e ∨ D' i t ∉ disc e →
    D' i t = D i t ∧ (D'.IsAhead i t ↔ D.IsAhead i t)

end Published3.MarkedDiagram
