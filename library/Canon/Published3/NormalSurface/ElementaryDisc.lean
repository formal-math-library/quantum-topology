/-
The elementary discs of a normal surface and their gluing.
-/
import Canon.Topology.PiecewiseLinear.PartialGluing
import Mathlib.Topology.Connected.Clopen

/-!
# Elementary discs

A normal surface meets every tetrahedron of a triangulation in finitely many disjoint discs, its
elementary discs, and it is put together from these discs by gluing them along normal arcs in the
faces.

## Main definitions

* `Published3.ElementaryDisc G S`: the elementary discs of the surface `S`.
* `Published3.ElementaryDisc.Adjacent D D'`: the discs `D` and `D'` are glued along an arc.
-/

namespace Published3

variable {n : ℕ} (G : PartialGluing n) (S : Set G.space)

/-- The **elementary discs** of a normal surface `S` in the space glued from tetrahedra by `G`: the
discs in which `S` meets the tetrahedra.  Such a disc is given by its tetrahedron and by a connected
component of the part of `S` in this tetrahedron, the preimage of `S` there.

See more: standard textbooks
See more: hass-lagarias-pippenger-complexity p.11
Convention: defined for every subset `S` of the glued space; the components are discs when `S` is a normal surface, and octagons occur for almost normal surfaces. -/
structure ElementaryDisc where
  /-- The tetrahedron that contains the disc. -/
  tetrahedron : Fin n
  /-- The disc, a connected component of the part of the surface in the tetrahedron. -/
  component : ConnectedComponents
    {y : stdSimplex ℝ (Fin 4) // Quot.mk G.Glued ⟨tetrahedron, y⟩ ∈ S}

variable {G S}

/-- The elementary discs `D` and `D'` are **adjacent**: the gluing of two faces takes a normal arc
on the boundary of `D` to one on the boundary of `D'`.  Since the normal arcs in a face are
disjoint, it is enough that it takes a point of `D` to a point of `D'`.

See more: standard textbooks
Convention: a disc with two arcs that are glued to each other is adjacent to itself. -/
def ElementaryDisc.Adjacent (D D' : ElementaryDisc G S) : Prop :=
  ∃ y y', ConnectedComponents.mk y = D.component ∧ ConnectedComponents.mk y' = D'.component ∧
    G.Glued ⟨D.tetrahedron, y⟩ ⟨D'.tetrahedron, y'⟩

end Published3
