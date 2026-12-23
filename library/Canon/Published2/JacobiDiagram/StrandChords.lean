import Canon.Lemmas.Jacobi.StrandResolution.Algebra

/-!
# The algebra of chord diagrams on strands as the algebra of Jacobi diagrams

Chord diagrams on vertical strands are stacked, and so are Jacobi diagrams.  Reading a chord
diagram as a Jacobi diagram without trivalent vertices respects the two products.

## Main definition

* `Published2.JacobiDiagram.ofStrandChords k X`: the homomorphism from the algebra of chord
  diagrams on the strands `X` to the algebra of Jacobi diagrams on these strands.
-/

noncomputable section

namespace Published2.JacobiDiagram

open Jacobi StrandChord

/-- The **homomorphism from chord diagrams to Jacobi diagrams on strands**: the homomorphism of
algebras over `k` that sends the class of a chord diagram on the vertical strands `X`, modulo the
four-term relations, to the class of the same diagram as a Jacobi diagram without trivalent
vertices, modulo the STU relations.  The products are given by stacking.  It is an isomorphism.

See more: cdm-vassiliev-book p.155
See more: bar-natan-vassiliev-invariants p.7
Convention: in both algebras the first factor of a product is on top; the strands are met from the bottom to the top in a chord diagram and from the top to the bottom in a Jacobi diagram, so the diagram is read downwards; any commutative ring and any finite set of strands. -/
def ofStrandChords (k : Type*) [CommRing k] (X : Type) [Fintype X] [DecidableEq X] :
    ChordAlgebra k X →ₐ[k] TangleSpace k (fun _ : X => SiteKind.interval) :=
  (StrandResolution.downAlgEquiv k X).toAlgHom

end Published2.JacobiDiagram

end
