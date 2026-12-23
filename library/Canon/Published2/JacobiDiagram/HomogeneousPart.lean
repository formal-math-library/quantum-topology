import Canon.Lemmas.Jacobi.CompletedSymmetrization

/-!
# The homogeneous parts of a combination of Jacobi diagrams

The relations AS, IHX and STU and the link relations are between diagrams of one degree.  So a
combination of Jacobi diagrams has, in each degree, a well defined part of that degree.

## Main definition

* `Published2.JacobiDiagram.homogeneousPart k κ d`: the projection of the space of Jacobi diagrams
  onto its part of degree `d`.
-/

namespace Published2.JacobiDiagram

open Jacobi

/-- The **homogeneous part of degree `d`** of a combination of Jacobi diagrams, as a linear map of
the space of diagrams to itself: a diagram of degree `d` is kept and a diagram of any other degree
goes to zero.  The degree is half the number of all vertices.

The diagrams are those on the sites `S` of the kinds `κ`.  For the kinds `Jacobi.colourKinds p`
they are the open diagrams whose legs carry one of `p` colours.

See more: le-murakami-ohtsuki p.30
See more: bar-natan-vassiliev-invariants p.8
Convention: the coefficients lie in any commutative ring `k`; the sites are any skeleton components and colours of free legs. -/
noncomputable def homogeneousPart (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind) (d : ℕ) :
    TangleSpace k κ →ₗ[k] TangleSpace k κ :=
  TangleSpace.degreeComponent k κ d

end Published2.JacobiDiagram
