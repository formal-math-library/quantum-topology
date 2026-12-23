/-
Plane diagrams of unoriented links.
-/
import Canon.Diagram.Projection

/-!
# Diagrams of unoriented links

A plane diagram consists of directed and numbered curves.  As a diagram of an unoriented link it is
taken without its arrows, and the numbers of its curves do not matter either: the directions may be
chosen anew on every curve, in the diagram and in the link.

## Main definitions

* `Published3.IsUnorientedDiagramOf D L`: the plane diagram `D` is a diagram of the unoriented
  link `L` in `ℝ³`.
-/

open scoped Manifold ContDiff

namespace Published3

/-- The plane diagram `D` is a diagram of the *unoriented* link `L` in `ℝ³`: it is the projection,
along the vertical direction and with the higher branch passing over at every crossing, of a link
that is equivalent to `L` as an unoriented link.  The directions of the curves of `D` and of `L` and
their numbering play no role.  For oriented links with numbered components the notion is
`Diagram.PlaneDiagram.IsDiagramOf`.

See more: cdm-vassiliev-book p.21
Convention: unoriented links are parametrized links up to isotopy, reversal of components and renumbering of the components (`Knot.Link.UnorientedEquivalent`), so the link that is projected may be any link equivalent to `L` in this sense; `n ≥ 0` components are allowed, a knot being the case `n = 1`. -/
def IsUnorientedDiagramOf {n : ℕ} (D : Diagram.PlaneDiagram n)
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  ∃ L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
    L.UnorientedEquivalent L' ∧ D.IsProjectionOf L'

end Published3
