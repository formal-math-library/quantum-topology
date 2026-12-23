import Canon.Published2.JacobiDiagram.StrandChords

/-!
# Series of chord diagrams on strands as series of Jacobi diagrams

The homomorphism from chord diagrams on strands to Jacobi diagrams keeps the degree, and so it
extends to formal series, which are infinite sums with one term in every degree.

## Main definition

* `Published2.JacobiDiagram.ofStrandChordSeries k X`: the homomorphism of algebras from formal
  series of chord diagrams on the strands `X` to formal series of Jacobi diagrams.
-/

noncomputable section

namespace Published2.JacobiDiagram

open Jacobi StrandChord

/-- The homomorphism from chord diagrams to Jacobi diagrams on the strands `X`, extended to the
completed algebras: it sends a formal series of chord diagrams to the formal series of the same
diagrams, read as Jacobi diagrams without trivalent vertices.

See more: cdm-vassiliev-book p.155
See more: cdm-vassiliev-book p.310
Convention: both completions are by the degree, the number of chords and half the number of vertices; any commutative ring and any finite set of strands. -/
def ofStrandChordSeries (k : Type*) [CommRing k] (X : Type) [Fintype X] [DecidableEq X] :
    CompletedChordAlgebra k X →ₐ[k]
      GradedCompletion (TangleSpace.degreePart k fun _ : X => SiteKind.interval) :=
  GradedCompletion.map (ofStrandChords k X) StrandResolution.downAlgHom_mem_degreePart

end Published2.JacobiDiagram

end
