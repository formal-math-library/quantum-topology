/-
Graphs in a disc that are cones on their points on the boundary.
-/
import Canon.Published3.Surface.FlagSurfaceBoundary
import Mathlib.Data.Set.Card

/-!
# Cones in a disc

A graph that meets the boundary of a disc in finitely many points is the cone on these points if it
consists of arcs that join them to one point of the interior and have nothing else in common.  This
file says so for graphs made of edges of a surface given by flags.

## Main definitions

* `Published3.FlagSurface.valence`: the number of ends of a graph at a vertex.
* `Published3.FlagSurface.IsCone`: the graph is the cone on its points on the boundary.
-/

namespace Published3.FlagSurface

variable {Φ : Type*} [Finite Φ]

/-- The **valence** of the vertex `v` in the graph with the edges in `P`: the number of ends that
these edges have at `v`, so a loop counts twice.  An end of an edge consists of the flags that
`switch 2` exchanges.

Original citation: Mohar, Thomassen, Graphs on Surfaces.
See more: standard notion (Colin de Verdière, Computational topology of graphs on surfaces, arXiv:1702.05358,
§23.2, Glossary: Degree; Druţu, Kapovich, Geometric Group Theory; Friedl, Algebraic topology
I-VI) -/
noncomputable def valence (S : FlagSurface Φ) (P : Set (S.Cell 1)) (v : S.Cell 0) : ℕ :=
  ((fun x => ({x, S.switch 2 x} : Set Φ)) '' {x | S.cellOf 0 x = v ∧ S.cellOf 1 x ∈ P}).ncard

/-- The graph with the edges in `P`, in a disc `S`, is **the cone on its points on the boundary** of
`S`.  This means that it is empty or a tree, that its edges run inside `S` and at most one of them
ends at each vertex on the boundary, and that each vertex inside `S`, except perhaps one, is the end
of two edges or of none.

See more: standard notion (K. Johannson, Homotopy Equivalences of 3-Manifolds with Boundaries, 1979)
Convention: the cone on a single point is an arc that ends in the interior; the cone on no points is empty. -/
def IsCone (S : FlagSurface Φ) (P : Set (S.Cell 1)) : Prop :=
  P = ∅ ∨
    Subsingleton (Quot fun x y : {x // S.cellOf 1 x ∈ P} =>
      S.cellOf 0 x.1 = S.cellOf 0 y.1 ∨ S.cellOf 1 x.1 = S.cellOf 1 y.1) ∧
    {v | S.valence P v ≠ 0}.ncard = P.ncard + 1 ∧
    (∀ x ∈ S.boundary, S.cellOf 1 x ∉ P ∧ S.valence P (S.cellOf 0 x) ≤ 1) ∧
    {v | S.valence P v ≠ 0 ∧ S.valence P v ≠ 2 ∧ ∀ x ∈ S.boundary, S.cellOf 0 x ≠ v}.Subsingleton

end Published3.FlagSurface
