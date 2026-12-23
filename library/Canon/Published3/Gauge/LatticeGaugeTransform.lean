/-
Gauge transformations of the fields of a lattice gauge theory.
-/
import Mathlib.Algebra.Group.Defs

/-!
# Lattice gauge transformations

A field of a lattice gauge theory puts an element of the gauge group on every oriented link of a
graph: the parallel transport along the link.  A gauge transformation changes the frames at the
vertices.

* `Published3.latticeGaugeTransform source target h U`: the field `U`, transformed by `h`.
-/

namespace Published3

/-- The **gauge transformation** by `h` of a field `U` of a lattice gauge theory with the gauge
group `G`.  The lattice is a graph with the vertices `V` and the oriented links `L`; the link `i`
runs from the vertex `source i` to the vertex `target i`.  The field has a value in `G` on every
link and `h` has a value in `G` at every vertex. The transformed field is `U^h(i) = h(source i)⁻¹
U(i) h(target i)`.

See more: alekseev-grosse-schomerus-i p.13
Convention: any graph; values of a field along a path are multiplied from left to right, so gauge transformations act from the right. -/
def latticeGaugeTransform {V L G : Type*} [Group G] (source target : L → V) (h : V → G)
    (U : L → G) : L → G :=
  fun i => (h (source i))⁻¹ * U i * h (target i)

end Published3
