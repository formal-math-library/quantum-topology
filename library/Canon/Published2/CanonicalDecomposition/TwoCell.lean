/-
The two-dimensional cells of the canonical decomposition of a cusped hyperbolic 3-manifold.
-/
import Canon.Hyperbolic.CanonicalDecomposition

/-!
# The 2-cells of the canonical decomposition

The canonical decomposition of Epstein and Penner cuts a cusped hyperbolic 3-manifold into convex
ideal polyhedra, its 3-cells, which meet in common faces.  The faces are ideal polygons, the 2-cells
of the decomposition.

## Main definitions

* `Published2.CanonicalDecomposition.IsTwoCell S g F`: the set `F` of points at infinity consists of
  the vertices of a 2-cell.
-/

open Hyperbolic

namespace Published2.CanonicalDecomposition

/-- `F` is the set of ideal vertices of a *2-cell* of the canonical decomposition of a cusped
hyperbolic 3-manifold, lifted to hyperbolic space: it has at least three elements, and they are the
common vertices of two different 3-cells.  Here `g` gives neighbourhoods of the cusps of equal
volume, as in `Hyperbolic.CompleteStructure.IsCanonicalCell`.

See more: purcell-hyperbolic-knot-theory p.320
See more: ghrs-1-efficient-triangulations p.31
Convention: a face of a 3-cell is given by its vertices, which it has in common with the 3-cell on the other side; the cusp neighbourhoods have equal volume. -/
def IsTwoCell {X : Type*} [TopologicalSpace X] (S : CompleteStructure X) {k : ℕ}
    (g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ) (F : Set (OnePoint ℂ)) : Prop :=
  3 ≤ F.ncard ∧ ∃ P P' : Set (OnePoint ℂ),
    S.IsCanonicalCell g P ∧ S.IsCanonicalCell g P' ∧ P ≠ P' ∧ F = P ∩ P'

end Published2.CanonicalDecomposition
