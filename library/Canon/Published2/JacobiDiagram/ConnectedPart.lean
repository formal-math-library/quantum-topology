import Canon.Jacobi.TangleSpace
import Canon.Jacobi.Operations

/-!
# The span of the connected Jacobi diagrams

The space of open Jacobi diagrams and the space of closed Jacobi diagrams are bialgebras, and over
a field of characteristic zero their primitive elements are the linear combinations of connected
diagrams.  This file has the span of the connected diagrams of a given degree, for Jacobi diagrams
with any skeleton and any colours of free legs.

## Main definition

* `Published2.JacobiDiagram.connectedPart k κ n`: the span of the classes of the connected
  diagrams of degree `n`.
-/

namespace Published2.JacobiDiagram

open Jacobi

/-- The **span of the connected diagrams** of degree `n`: the submodule of the space of Jacobi
diagrams with the sites `S` of the kinds `κ` that is spanned by the classes of the diagrams of
degree `n` whose internal graph, the diagram without its skeleton, is connected.

Over a field of characteristic zero it is the space of the primitive elements of degree `n`, for
one free colour, the open diagrams, and for one circle, the closed diagrams.

See more: cdm-vassiliev-book p.138
See more: cdm-vassiliev-book p.145
Convention: the coefficients are any commutative ring, where the source has a field of characteristic zero, and the sites any skeleton components and colours of free legs, where it has one circle or one colour; the empty diagram is not connected, so the span is zero for `n = 0`. -/
noncomputable def connectedPart (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind) (n : ℕ) :
    Submodule k (TangleSpace k κ) :=
  Submodule.span k {x | ∃ D : TangleDiagram S,
    D.graph.Connected ∧ D.degree = n ∧ x = TangleSpace.of k κ D}

end Published2.JacobiDiagram
