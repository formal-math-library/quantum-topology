import Canon.Lemmas.Links2.JacobiDiagram.SharedLegs
import Canon.Lemmas.Jacobi.GlueMap
import Canon.Published2.JacobiDiagram.DisjointUnion

/-!
# Gluing the legs of uni-trivalent graphs

Two legs of a uni-trivalent graph are glued by joining the two edges that end there into one edge.
This is the graphical form of the contraction of two indices of a tensor.  The legs of one graph
can be glued to each other in pairs, and two graphs can be glued along the legs whose names they
share.

## Main definitions

* `Published2.JacobiDiagram.joinLegs D m hm`: the fusion of the graph `D` along the pairs of legs
  that the involution `m` exchanges.
* `Published2.JacobiDiagram.glueLegs D E`: the fusion of the graphs `D` and `E` along their shared
  legs.
-/

namespace Published2.JacobiDiagram

open Jacobi

variable {V W J L M : Type*} [DecidableEq V] [DecidableEq W] [DecidableEq J] [DecidableEq L]
  [DecidableEq M] [Fintype J] [Fintype L] [Fintype M]

/-- The **fusion along pairs of legs**, the graphical form of a contraction of tensors.  Let `m` be
an involution of the legs of the uni-trivalent graph `D`.  Every leg `l` with `m l ≠ l` is glued to
the leg `m l`: both univalent vertices are removed, and the two edges that ended there become one
edge.  The legs that `m` fixes are the legs of the new graph; the trivalent vertices and the cyclic
orders at them are those of `D`.  When two diagrams are fused, `D` is their disjoint union.

See more: bgrt-aarhus-integral-rational p.11
Convention: edges from leg to leg whose ends are glued can close up to a circle without vertices; such a circle is dropped. -/
def joinLegs (D : Diagram V L) (m : L → L) (hm : ∀ l, m (m l) = l) :
    Diagram V {l : L // m l = l} :=
  haveI := D.finite_vertices
  D.glue m (D.glueValid_of_involutive hm)

/-- The **fusion of two diagrams along pairs of legs** with dual labels.  The graphs `D` and `E`
have legs with the shared names `J`, and further legs `L` and `M`.  For each `j` in `J` the leg `j`
of `D` and the leg `j` of `E` have dual labels and are glued to each other.  The result has the
trivalent vertices of both graphs, with their cyclic orders, and the legs `L` and `M`.

See more: bgrt-aarhus-integral-rational p.11
Convention: one way of gluing, for legs with names; a circle without vertices, which can arise when both graphs have edges from leg to leg, is dropped. -/
def glueLegs (D : Diagram V (J ⊕ L)) (E : Diagram W (J ⊕ M)) : Diagram (V ⊕ W) (L ⊕ M) :=
  (joinLegs (disjointUnion D E) (exchangeShared J L M)
    (exchangeShared_involutive J L M)).relabelLegs (unsharedEquiv J L M)

end Published2.JacobiDiagram
