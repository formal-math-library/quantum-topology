/-
The pointed Heegaard diagram of a grid diagram.
-/
import Canon.Published2.LinkFloer.Grid

/-!
# The pointed Heegaard diagram of a grid diagram

The Heegaard diagram `(T, α, β, w, z)` of the link of a grid diagram contains a pointed Heegaard
diagram `(T, α, β, w)`: a diagram of genus one whose circles are the horizontal and the vertical
circles of the grid and whose basepoints are the white dots.

## Main definitions

* `Published2.ToroidalGrid.torusDiagram`: the pointed Heegaard diagram of a grid diagram.
-/

namespace Published2.ToroidalGrid

/-- The multi-pointed *Heegaard diagram* `(T, α, β, w)` of a grid diagram: the pointed diagram that
the Heegaard diagram `(T, α, β, w, z)` of its link contains.  The surface is the torus, with the
horizontal circles as `α`-circles, the vertical ones as `β`-circles, and the white dots
as basepoints.

See more: manolescu-ozsvath-sarkar-combinatorial p.14
Convention: only the basepoints `w` are part of a `PointedDiagram`; the basepoints `z` of the page are the black dots `blackDot G`. -/
noncomputable def torusDiagram {n : ℕ} [NeZero n] (G : Grid.Diagram n) :
    FloerAnalysis.PointedDiagram :=
  (LinkFloer.gridDiagram G).toPointedDiagram

end Published2.ToroidalGrid
