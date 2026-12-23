/-
Lollipop trees without univalent vertices.
-/
import Canon.WRT.LollipopTree
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Closed lollipop trees

The univalent vertices of a lollipop tree are the coloured points of a surface.  For a surface
without coloured points the tree is closed, with no univalent vertex: in genus one it is a single
loop, and in higher genus a trivalent graph.  Such a tree needs no trunk.

## Main definitions

* `Published3.WRT.IsClosedLollipopShape ends loop`: the abstract graph given by the ends of its
  edges is a closed lollipop tree with the loops `loop i`.
* `Published3.WRT.IsClosedLollipopTree G loop`: the banded graph `G` is a closed lollipop tree in a
  disc with holes.
-/

namespace Published3.WRT

/-- The abstract graph with the vertices `Fin nV` and the edges `Fin nE`, where the edge `e` has the
ends `ends e false` and `ends e true`, is a **closed lollipop tree** of genus `g`, a lollipop tree
without univalent vertices.  It is connected and its first Betti number is `g`.  The edges with both
ends at one vertex are the `g` loops `loop i`, so that the others form a tree.  Every vertex is
trivalent, or the graph is a single loop.

See more: gilmer-masbaum-integral-lattices-tqft p.7
Convention: the case `c = 0` of no coloured points, in which the condition on the trunk says nothing; a single loop has one vertex, which is bivalent. -/
def IsClosedLollipopShape {nV nE g : ℕ} (ends : Fin nE → Bool → Fin nV) (loop : Fin g → Fin nE) :
    Prop :=
  ((SimpleGraph.fromRel fun v w => ∃ e, ends e false = v ∧ ends e true = w).Connected ∧
    nE + 1 = nV + g) ∧
  (Function.Injective loop ∧ ∀ e, ends e false = ends e true ↔ e ∈ Set.range loop) ∧
  ((∀ v, (Finset.univ.filter fun h : Fin nE × Bool => ends h.1 h.2 = v).card = 3) ∨
    nV = 1 ∧ nE = 1)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE g : ℕ} (G : Skein.StripGraph F nV nE) (loop : Fin g → Fin nE)

/-- The banded graph `G` with the distinguished edges `loop i` is a **closed lollipop tree** of
genus `g`: it is a lollipop tree, so that its surface is an open disc with `g` holes which retracts
by deformation onto it, and it has no univalent vertices.

See more: gilmer-masbaum-integral-lattices-tqft p.7
Convention: the case `c = 0` of no coloured points. -/
def IsClosedLollipopTree : Prop :=
  _root_.WRT.IsLollipopTree G loop ∧ ∀ v, (G.halfEdges v).card ≠ 1

end Published3.WRT
