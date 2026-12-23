import Canon.Jacobi.TangleSpace

/-!
# The filtration by the number of legs

The classes of the Jacobi diagrams with a bounded number of legs span submodules of the space of
Jacobi diagrams, which increase with the bound.  For open diagrams they come from the grading by
the number of legs.  For closed diagrams there is no such grading, because the STU relation
changes the number of legs.

## Main definition

* `Published2.JacobiDiagram.atMostLegs k κ m`: the span of the diagrams with at most `m` legs.
-/

namespace Published2.JacobiDiagram

open Jacobi

/-- The **filtration by the number of legs**: the submodule of the space of Jacobi diagrams with
the sites `S` of the kinds `κ` that is spanned by the classes of the diagrams with at most `m`
legs.  The legs are the univalent vertices, those that lie on the skeleton and those that hang
free.

See more: cdm-vassiliev-book p.130
See more: cdm-vassiliev-book p.144
Convention: all degrees are taken together, and the sites are any skeleton components and colours of free legs; the source filters the part of each degree, for one circle, and grades the diagrams with one free colour by the number of legs. -/
noncomputable def atMostLegs (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind) (m : ℕ) :
    Submodule k (TangleSpace k κ) :=
  Submodule.span k {x | ∃ D : TangleDiagram S, Fintype.card D.L ≤ m ∧ x = TangleSpace.of k κ D}

end Published2.JacobiDiagram
