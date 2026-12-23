/-
Edge intersection coordinates of a multi-curve on a marked surface.
-/
import Canon.Skein.SurfaceDiagram
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Set.Card

/-!
# Edge intersection coordinates of a multi-curve

Let `(F, B)` be a marked surface and `E` the set of the edges of an ideal triangulation of `F`.
For a reduced multi-curve `C` in `(F, B)` and an edge `e`, the number `n_e(C)` is the minimal
geometric intersection number of `C` and `e`: the least number of common points of `e` and of a
multi-curve isotopic to `C`.  The numbers `n_e(C)`, one for each edge, are the intersection
coordinates `ρ(C)` of `C`.

Multi-curves are link diagrams on the marked surface, in the sense of `Skein.SurfaceDiagram`,
and their isotopies are those of `Skein.SurfaceDiagram.IsotopicB`: isotopies of the surface
that fix the marked points.

## Main definition

* `Skein.SurfaceDiagram.edgeCoordinates C e`: the intersection coordinates of the diagram `C`
  with respect to the family `e` of edges.
-/

open scoped Manifold ContDiff

namespace Skein.SurfaceDiagram

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The **edge intersection coordinates** `ρ(C) = (n_e(C))_{e ∈ E}` of a multi-curve `C` in the
marked surface `(F, B)` with respect to a family `E` of edges: the function on the edges whose
value at the edge `e` is `n_e(C)`, the minimal geometric intersection number of `C` and `e`,
that is, the least number of points that a multi-curve isotopic to `C` has in common with `e`.
The isotopies are those of the surface `F` that fix every marked point: the ends of the arcs of
`C` slide along the boundary of `F` without passing a marked point.

See more: przytycki-sikora-skein-algebras-surfaces p.7
See more: przytycki-sikora-skein-algebras-surfaces p.7
Convention: defined for any link diagram `C` and any family of subsets of `F`; the source takes a reduced multi-curve and the edges of an ideal triangulation. Only `C` moves: an isotopy of `e` is undone by one of `C`. Values are in `ℕ∞`: `⊤` if every diagram isotopic to `C` meets `e` infinitely often. -/
noncomputable def edgeCoordinates {B : Set F} {ι : Type*} (C : SurfaceDiagram B)
    (e : ι → Set F) : ι → ℕ∞ :=
  fun i => ⨅ (C' : SurfaceDiagram B) (_ : C.IsotopicB C'), (C'.carrier ∩ e i).encard

end Skein.SurfaceDiagram
