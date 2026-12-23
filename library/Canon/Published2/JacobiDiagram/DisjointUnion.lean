import Canon.Jacobi.Union

/-!
# Disjoint unions of uni-trivalent graphs

The disjoint union of two uni-trivalent graphs consists of both graphs side by side.  On the
diagrams modulo AS and IHX it is a commutative product, and the empty diagram is its unit.

## Main definitions

* `Published2.JacobiDiagram.empty`: the empty diagram.
* `Published2.JacobiDiagram.disjointUnion D E`: the disjoint union of the graphs `D` and `E`.
-/

namespace Published2.JacobiDiagram

open Jacobi

/-- The **empty diagram**: the uni-trivalent graph that has neither vertices nor legs, hence no
edges.

See more: chm-functorial-lmo-invariant p.15
Convention: the trivalent vertices and the legs are named by the empty type. -/
def empty : Diagram Empty Empty := Diagram.nil Empty Empty

/-- The **disjoint union** of two uni-trivalent graphs.  Its trivalent vertices are those of `D`
and those of `E`, with their cyclic orders, its legs are those of `D` and those of `E`, and its
edges are the edges of `D` and the edges of `E`.

See more: chm-functorial-lmo-invariant p.15
See more: bar-natan-le-thurston-wheels p.8
Convention: of graphs with named legs, the names of the legs of `D` and of `E` being kept apart; a graph without legs may be added to any graph. -/
def disjointUnion {V W L M : Type*} (D : Diagram V L) (E : Diagram W M) :
    Diagram (V ⊕ W) (L ⊕ M) :=
  D.sum E

end Published2.JacobiDiagram
