import Canon.Jacobi.Product

/-!
# The bare skeleton

Among the Jacobi diagrams on a skeleton there is one without vertices: the skeleton alone.  Its
class is the unit of the products of spaces of Jacobi diagrams, of the stacking product for `n`
strands and of the connected sum for a circle.

## Main definitions

* `Published2.JacobiDiagram.bare S`: the diagram without vertices on the skeleton `S`.
* `Published2.JacobiDiagram.bareClass k κ`: its class in the space of diagrams.
-/

noncomputable section

namespace Published2.JacobiDiagram

open Jacobi

/-- The **bare skeleton**: the Jacobi diagram on the skeleton with the components `S` that has no
vertices, so that nothing is attached to the skeleton.  For one circle it is the empty circle, and
for `n` strands the diagram without chords.

See more: bar-natan-vassiliev-invariants p.18
See more: cdm-vassiliev-book p.161
See more: cdm-vassiliev-book p.162 -/
def bare (S : Type) : TangleDiagram S :=
  TangleDiagram.empty S

/-- The **class of the bare skeleton** in the space of Jacobi diagrams with the components `S` of
the kinds `κ`, over `k`.  It is the unit of the algebra of diagrams on `n` strands, whose product
is stacking, and of the algebra of diagrams on a circle, whose product is the connected sum.

See more: bar-natan-vassiliev-invariants p.18
See more: cdm-vassiliev-book p.161
See more: cdm-vassiliev-book p.162
See more: cdm-vassiliev-book p.158 -/
def bareClass (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind) : TangleSpace k κ :=
  TangleSpace.of k κ (bare S)

end Published2.JacobiDiagram

end
