/-
The empty graph and the ideal of the graphs of high degree in the algebra of trivalent graphs.
-/
import Canon.Jacobi.Truncation

/-!
# The empty graph and the graphs of high degree

In the algebra `A(∅; R)` of trivalent graphs, whose product is the disjoint union, the empty graph
is the unit and the graphs of degree greater than `n` span an ideal.

## Main definitions

* `Published2.TrivalentGraphs.emptyGraph R`: the class of the empty graph.
* `Published2.TrivalentGraphs.degreeIdeal R n`: the ideal `D_{>n}`.
-/

noncomputable section

namespace Published2.TrivalentGraphs

open Jacobi

/-- The class of the empty graph, which has neither vertices nor edges, in the algebra `A(∅; R)` of
trivalent graphs modulo the relations AS and IHX.

See more: chm-functorial-lmo-invariant p.15
See more: habiro-le-unified-simple-lie p.9
See more: le-murakami-ohtsuki p.3
See more: le-murakami-ohtsuki p.27
See more: le-murakami-ohtsuki p.25
See more: le-murakami-ohtsuki p.31 -/
def emptyGraph (R : Type*) [CommRing R] : Space R Empty :=
  Space.of R 0 (Diagram.nil (Fin 0) Empty)

/-- The ideal `D_{>n}` of the algebra `A(∅; R)` of trivalent graphs that the graphs of degree
greater than `n` span. The degree of a trivalent graph is half the number of its vertices.

See more: le-murakami-ohtsuki p.25
See more: le-murakami-ohtsuki p.27
See more: le-murakami-ohtsuki p.25
See more: le-murakami-ohtsuki p.31 -/
def degreeIdeal (R : Type*) [CommRing R] (n : ℕ) : Ideal (Space R Empty) :=
  Space.degreeGT R n

end Published2.TrivalentGraphs

end
