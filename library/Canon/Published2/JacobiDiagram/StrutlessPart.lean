import Canon.Jacobi.FullOpenSpace
import Canon.Published2.JacobiDiagram.Degree
import Canon.Published2.JacobiDiagram.Strut

/-!
# The strutless open Jacobi diagrams of one degree

The combinations of strutless open Jacobi diagrams of a fixed degree form a submodule of the space
of all open Jacobi diagrams, because a renaming of the vertices and the relations AS and IHX change
neither the number of vertices nor the edges at the legs.

## Main definition

* `Published2.JacobiDiagram.strutlessPart R d`: the span of the strutless diagrams of degree `d`.
-/

namespace Published2.JacobiDiagram

open Jacobi

/-- The **strutless part of degree `d`** of the space of open Jacobi diagrams over `R`: the
submodule spanned by the classes of the strutless diagrams of degree `d`, that is, of the
uni-trivalent graphs with `2 * d` vertices in which no component is a strut, so that the edge at
every leg ends at a trivalent vertex.

See more: bar-natan-le-thurston-wheels p.7
See more: bar-natan-le-thurston-wheels p.8
Convention: all legs carry the same label, and a component may have no legs.  The degree is half the number of all vertices, not the internal degree, which counts the trivalent ones only. -/
noncomputable def strutlessPart (R : Type*) [CommRing R] (d : ℕ) : Submodule R (FullOpenSpace R) :=
  Submodule.span R {x | ∃ (n m : ℕ) (D : Diagram (Fin n) (Fin m)),
    IsStrutless D ∧ degree D = d ∧ x = FullOpenSpace.of R n m D}

end Published2.JacobiDiagram
