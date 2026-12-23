import Canon.Jacobi.SupportDiagram
import Canon.Jacobi.TangleSpace
import Canon.Published2.JacobiDiagram.Degree

/-!
# The class of a Jacobi diagram

In the spaces of Jacobi diagrams that serve for links every connected component of a diagram has a
univalent vertex.  Operations on diagrams also produce closed components, and a diagram with such
a component is then counted as zero.

## Main definitions

* `Published2.JacobiDiagram.diagramClass k κ D`: the class of the diagram `D`.
-/

noncomputable section

namespace Published2.JacobiDiagram

open Classical in
/-- The **class of a Jacobi diagram** `D` in the space `Jacobi.TangleSpace k κ` of the Jacobi
diagrams without closed components, modulo the relations AS, IHX and STU and the link relations.
The sites `S` of `D`, of kinds `κ`, are the components of its skeleton and the colours of its free
legs.  A diagram without closed components is sent to its own class, and a diagram with a closed
component, a connected component of the graph without univalent vertices, is sent to zero.

See more: bar-natan-le-thurston-wheels p.24
See more: bar-natan-le-thurston-wheels p.24
See more: bar-natan-le-thurston-wheels p.8
Convention: free legs are allowed, and a component with free legs only counts as one that is not closed. -/
def diagramClass (k : Type*) [CommRing k] {S : Type} (κ : S → Jacobi.SiteKind)
    (D : Jacobi.ListedDiagram S) : Jacobi.TangleSpace k κ :=
  if h : HasNoClosedComponent D.graph then
    Jacobi.TangleSpace.of k κ
      { V := D.V
        L := D.L
        graph := D.graph
        legs := D.legs
        legs_nodup := D.legs_nodup
        legs_disjoint := D.legs_disjoint
        legs_cover := D.legs_cover
        linked_leg := h }
  else 0

end Published2.JacobiDiagram
