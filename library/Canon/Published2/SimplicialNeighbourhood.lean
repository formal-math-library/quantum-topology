/-
Simplicial neighbourhoods of subcomplexes and their frontiers.
-/
import Mathlib.AlgebraicTopology.SimplicialComplex.Basic

/-!
# Simplicial neighbourhoods

The simplices of a complex `K` that meet a subcomplex `L`, with all their faces, form a
neighbourhood of `L` in the polyhedron of `K`.  Its frontier consists of those of these simplices
that do not meet `L` themselves.  For the barycentric subdivisions of a complex and a subcomplex
this is a derived neighbourhood.

## Main definitions

* `Published2.SimplicialNeighbourhood.neighbourhood K L`: the neighbourhood of `L` in `K`.
* `Published2.SimplicialNeighbourhood.frontier K L`: its frontier.
-/

namespace Published2.SimplicialNeighbourhood

variable {V : Type*}

/-- The **simplicial neighbourhood** `N(L, K)` of the subcomplex `L` in the simplicial complex `K`:
all simplices of `K` that meet `L`, which is to say that they have a vertex in `L`, together with
their faces.

Original citation: Rourke, Sanderson, Introduction to Piecewise-Linear Topology.
See more: Frigerio, Moraschini, Gromov's theory of multicomplexes, arXiv:1808.07307 -/
def neighbourhood (K L : PreAbstractSimplicialComplex V) : PreAbstractSimplicialComplex V where
  faces := {s | s.Nonempty ∧ ∃ t ∈ K.faces, s ⊆ t ∧ ∃ v ∈ t, {v} ∈ L.faces}
  isRelLowerSet_faces := fun _ ⟨hs, t, ht, hst, hv⟩ =>
    ⟨hs, fun _ hrs hr => ⟨hr, t, ht, hrs.trans hst, hv⟩⟩

/-- The **frontier** `Ṅ(L, K)` of the simplicial neighbourhood of `L` in `K`: the simplices of the
neighbourhood that do not meet `L`, having no vertex in it.

Original citation: Rourke, Sanderson, Introduction to Piecewise-Linear Topology.
See more: Frigerio, Moraschini, Gromov's theory of multicomplexes, arXiv:1808.07307 -/
def frontier (K L : PreAbstractSimplicialComplex V) : PreAbstractSimplicialComplex V where
  faces := {s | s ∈ (neighbourhood K L).faces ∧ ∀ v ∈ s, {v} ∉ L.faces}
  isRelLowerSet_faces := fun _ ⟨hs, hv⟩ =>
    ⟨hs.1, fun _ hrs hr => ⟨((neighbourhood K L).isRelLowerSet_faces hs).2 hrs hr,
      fun v hv' => hv v (hrs hv')⟩⟩

end Published2.SimplicialNeighbourhood
