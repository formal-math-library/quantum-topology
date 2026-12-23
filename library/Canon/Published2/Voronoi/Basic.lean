import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Voronoi cells

A set `S` of points of a metric space, the *sites*, divides the space, and every subset `X` of it,
into cells: the cell of a site consists of the points to which no other site is closer.

## Main definitions

* `Published2.Voronoi.cell`: the Voronoi cell of a site.
* `Published2.Voronoi.restrictedCell`: its part on a subset, for instance on a surface.
* `Published2.Voronoi.IsVertex`: the points of a surface at which at least three cells meet.
* `Published2.Voronoi.delaunayGraph`: the graph that joins two sites when their cells share a
  side.
-/

namespace Published2.Voronoi

variable {E : Type*} [PseudoMetricSpace E]

/-- The *Voronoi cell* of a site `p` in a set of sites `S`: the points whose distance from `p` is
at most their distance from every site. If the sites are the orbit of `p` under a group of
isometries, this is the *Dirichlet domain* of the group with centre `p`.

See more: marche-santharoubane-asymptotics p.20
Convention: the sites may be any set of points of any metric space, where the source takes an affine lattice in a Euclidean space. -/
def cell (S : Set E) (p : E) : Set E :=
  {x | ∀ q ∈ S, dist x p ≤ dist x q}

/-- The *restricted Voronoi cell* of a site `p` on a subset `X` of the metric space, for instance
on a surface in a Euclidean space: the part of its Voronoi cell that lies on `X`. The sites need
not lie on `X`.

See more: Shewchuk, Better Sampling Bounds for Restricted Delaunay Triangulations and a Star-Shaped
Property for Restricted Voronoi Cells, §2 (after Edelsbrunner and Shah, 1997) -/
def restrictedCell (X S : Set E) (p : E) : Set E :=
  X ∩ cell S p

/-- A *Voronoi vertex* of a set of sites `S` on a surface `X`: a point that lies in the restricted
Voronoi cells of at least three sites.

See more: standard textbooks -/
def IsVertex (X S : Set E) (x : E) : Prop :=
  ∃ p ∈ S, ∃ q ∈ S, ∃ r ∈ S, p ≠ q ∧ p ≠ r ∧ q ≠ r ∧
    x ∈ restrictedCell X S p ∧ x ∈ restrictedCell X S q ∧ x ∈ restrictedCell X S r

/-- The *Delaunay graph* of a set of sites `S` on a surface `X`: two sites are joined when their
restricted Voronoi cells share a side, that is when some point of `X` lies in these two cells and
in no other.

See more: standard textbooks -/
def delaunayGraph (X S : Set E) : SimpleGraph S where
  Adj p q := p ≠ q ∧ ∃ x ∈ restrictedCell X S p ∩ restrictedCell X S q,
    ∀ r : S, x ∈ restrictedCell X S r → r = p ∨ r = q
  symm := ⟨fun _ _ ⟨h, x, hx, hr⟩ => ⟨h.symm, x, hx.symm, fun r h' => (hr r h').symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end Published2.Voronoi
