/-
The graph connection of a twisted decorated local system on a trivalent ribbon graph.
-/
import Canon.FockGoncharov.RibbonGraph
import Mathlib.CategoryTheory.Groupoid.FreeGroupoid
import Mathlib.CategoryTheory.SingleObj
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# Transport in lambda lengths

A twisted decorated `SL₂`-local system on the surface of a trivalent ribbon graph has one
coordinate for each edge, the lambda length of the dual edge of the ideal triangulation.  Fock and
Goncharov put a hexagon in the place of every vertex of the graph and describe the local system by
a graph connection on the new graph.  It has two kinds of matrices: one for the passage of a corner
of a triangle, the other for the passage from one side of an edge to the other.

## Main definitions

* `Published2.DecoratedTransport.corner`: the matrix of a corner.
* `Published2.DecoratedTransport.crossing`: the matrix of an edge.
* `Published2.DecoratedTransport.HexagonGraph`: the graph of the hexagons.
* `Published2.DecoratedTransport.connection`: the graph connection.
-/

namespace Published2.DecoratedTransport

open CategoryTheory FockGoncharov
open scoped MatrixGroups

variable {E K : Type*} [Field K]

/-- The matrix `u_ijk` of the corner between two edges `i` and `j` of `Γ` that meet at a vertex
with the third edge `k`: the unipotent matrix with the entry `A_k / (A_i A_j)`.  The corner lies
between the edge end `d`, of the edge `j`, and the next edge end at the vertex, of the edge `i`.

See more: fock-goncharov-moduli-local-systems p.184 -/
def corner (Γ : TrivalentRibbonGraph E) (a : E → Kˣ) (d : E × Bool) : Matrix (Fin 2) (Fin 2) K :=
  !![1, 0; a (Γ.rot (Γ.rot d)).1 / (a (Γ.rot d).1 * a d.1), 1]

/-- The matrix `d_k` of the passage from one side of the edge `k` to the other.

See more: fock-goncharov-moduli-local-systems p.184 -/
def crossing (a : E → Kˣ) (k : E) : Matrix (Fin 2) (Fin 2) K :=
  !![0, -a k; 1 / a k, 0]

/-- The vertices of the graph in which every vertex of `Γ` is replaced by a hexagon.  They are the
two sides of the edges of `Γ`: an edge end `d` stands for the side on the left of its edge, when
one leaves the vertex of `d` along this edge. -/
def HexagonGraph (_Γ : TrivalentRibbonGraph E) : Type _ :=
  E × Bool

/-- The graph in which every vertex of `Γ` is replaced by a hexagon.  The vertices of the hexagon
are the two sides of each of the three edges at the vertex of `Γ`.  Its sides run around this vertex
in the cyclic order of the edge ends.  In turn they lie at a corner, from the left side of an edge
to the right side of the next one, and across an edge, from its right side to its left side. -/
instance (Γ : TrivalentRibbonGraph E) : Quiver (HexagonGraph Γ) where
  Hom x y := PLift (y = otherEnd (Γ.rot x)) ⊕ PLift (x = otherEnd y)

/-- The **graph connection** of the decorated local system with the lambda lengths `a`, on the
graph in which every vertex of `Γ` is replaced by a hexagon.  The sides of a hexagon carry the
matrices `u_ijk` of the corners and `d_k` of the edges in turn.  A path on this graph may run along
the sides in both directions.  Its transport is the product of the matrices of its sides, with the
inverse for a side that it runs backwards.

See more: fock-goncharov-moduli-local-systems p.184
Convention: the sides of a hexagon run around the vertex in the order of `Γ.rot`; matrices act from
the left, so that the last side of a path stands first in the product. -/
def connection (Γ : TrivalentRibbonGraph E) (a : E → Kˣ) :
    Quiver.FreeGroupoid (HexagonGraph Γ) ⥤ SingleObj SL(2, K) :=
  Quiver.FreeGroupoid.lift
    { obj := fun _ => SingleObj.star _
      map := fun {x y} => Sum.elim (fun _ => ⟨corner Γ a x, by simp [corner]⟩)
        fun _ => ⟨crossing a y.1, by simp [crossing]⟩ }

end Published2.DecoratedTransport
