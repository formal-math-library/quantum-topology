/-
Vertex models on link diagrams.
-/
import Canon.Diagram.Circle

/-!
# Vertex models on link diagrams

A vertex model attaches an element of a commutative ring to a link diagram.  The edges of the
diagram carry labels.  A labelling has a local weight at every crossing, which depends on the
labels of the four ends of edges there, and a weight on every edge; the product of them all is the
weight of the labelling, and the sum over all labellings is the value of the model.  With the
entries of an R-matrix as weights of the crossings this is a quantum invariant of the link.

## Main definitions

* `Published3.vertexStateWeight`: the weight of one labelling.
* `Published3.vertexStateSum`: the sum of the weights of all labellings.
-/

open Diagram

namespace Published3

variable {R : Type*} (D : PD) {S : D.Edge → Type*}

/-- The weight of the labelling `ℓ` of the edges of a link diagram `D` in a vertex model: the
product of the weights of all crossings and all edges.  The edge `e` has its label in the set
`S e`.  At the crossing `c` the model has a weight `W c`, a function of the labels at the four
darts of `c`, which are numbered counterclockwise; for an invariant of links it is an entry of an
R-matrix.  On the edge `e` it has a weight `w e`, a function of the label of `e`.

See more: jones-planar-algebras-i p.38
See more: gaiotto-witten-knot-invariants-four p.70
See more: garoufalidis-le-nahm-sums p.13
Convention: the weights of all maxima and minima on an edge, which have one label, are multiplied into the weight of the edge; a component without crossings is an edge. -/
def vertexStateWeight [CommMonoid R] (W : ∀ c : D.Crossing, (∀ i : ZMod 4, S (D.edgeOf (c, i))) → R)
    (w : ∀ e, S e → R) (ℓ : ∀ e, S e) : R :=
  (∏ c, W c fun i => ℓ (D.edgeOf (c, i))) * ∏ e, w e (ℓ e)

/-- The state sum, or partition function, of a vertex model on a link diagram `D` whose edges have
finitely many labels: the sum of the weights of all labellings of the edges.

See more: jones-planar-algebras-i p.38
See more: gaiotto-witten-knot-invariants-four p.70
See more: garoufalidis-le-nahm-sums p.13 -/
def vertexStateSum [CommSemiring R] [∀ e, Fintype (S e)]
    (W : ∀ c : D.Crossing, (∀ i : ZMod 4, S (D.edgeOf (c, i))) → R) (w : ∀ e, S e → R) : R :=
  ∑ ℓ : ∀ e, S e, vertexStateWeight D W w ℓ

end Published3
