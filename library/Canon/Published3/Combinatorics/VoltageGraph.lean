import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Combinatorics.Quiver.Subquiver

/-!
# Voltage graphs

A voltage assignment labels the edges of a directed graph by elements of a group.  If the group
acts on a set `Ω`, the labels say how copies of the graph, one sheet for each element of `Ω`, are
joined to a covering graph, the derived graph.  A change of the names of the sheets above each
vertex switches the labels.

## Main definitions

* `Published3.switchVoltage g α`: the voltage assignment `α`, switched by the function `g` on the
  vertices.
* `Published3.DerivedGraph α Ω`: the derived graph of the voltage assignment `α`, with set of
  sheets `Ω`.
-/

namespace Published3

variable {V : Type*} [Quiver V] {G : Type*}

/-- The switching of a voltage assignment `α` on a directed graph by a function `g` from the
vertices to the group: the label of an edge `e` from `a` to `b` changes from `α e` to
`g b * α e * (g a)⁻¹`.  Voltage assignments that differ by a switching are equivalent.  In gauge
theory on a graph, where the labels are the parallel transports along the edges, this is a gauge
transformation.

Original citation: Gross, Tucker, Topological Graph Theory.
See more: standard notion (Dalfó, Fiol, Pavlíková and Širáň, Spectra and eigenspaces of arbitrary lifts of
graphs, arXiv:1903.10776, §2.1 (derived graph); switching: Cavaleri and Donno, On cospectrality of
gain graphs, arXiv:2111.12428, §3, (3.1))
Convention: the labels act from the left, so that the label of the second edge of a path is written to the left of the label of the first. -/
def switchVoltage [Group G] (g : V → G) (α : Quiver.Labelling V G) : Quiver.Labelling V G :=
  fun a b e => g b * α e * (g a)⁻¹

/-- The derived graph of a permutation voltage assignment `α`, that is, of a labelling of the edges
of a directed graph by elements of a group that permutes the set `Ω` of sheets.  Its vertices are
the pairs of a vertex `a` and a sheet `x`.  Each edge `e` from `a` to `b` gives, for every sheet
`x`, one edge from `(a, x)` to `(b, α e • x)`.  The derived graph covers the given one.

Original citation: Gross, Tucker, Topological Graph Theory.
See more: standard notion (Dalfó, Fiol, Pavlíková and Širáň, Spectra and eigenspaces of arbitrary lifts of
graphs, arXiv:1903.10776, §2.1 (derived graph); switching: Cavaleri and Donno, On cospectrality of
gain graphs, arXiv:2111.12428, §3, (3.1)) -/
@[ext]
structure DerivedGraph (α : Quiver.Labelling V G) (Ω : Type*) where
  /-- The vertex of the given graph beneath. -/
  vertex : V
  /-- The sheet. -/
  sheet : Ω

instance (α : Quiver.Labelling V G) (Ω : Type*) [SMul G Ω] : Quiver (DerivedGraph α Ω) where
  Hom x y := {e : x.vertex ⟶ y.vertex // α e • x.sheet = y.sheet}

end Published3
