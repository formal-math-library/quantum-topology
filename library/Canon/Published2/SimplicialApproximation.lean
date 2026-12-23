/-
Simplicial approximations of maps between polyhedra.
-/
import Canon.Published2.OpenStar

/-!
# Simplicial approximations

A map between the polyhedra of two simplicial complexes can be replaced by a simplicial map when
the first complex is fine enough: every open star of a vertex has to go into an open star.

## Main definitions

* `Published2.IsSimplicialApproximation K L φ f`: the simplicial map `φ` approximates the map `f`.
-/

namespace Published2

open Geometry OpenStar

/-- The map `φ` from the vertices of the simplicial complex `K` to those of the simplicial complex
`L` is a **simplicial approximation** of the map `f` from the polyhedron of `K` to that of `L`: for
every vertex `v` of `K`, the map `f` sends the open star of `v` into the open star of `φ v`.  Then
`φ` takes simplices to simplices.  If `K` is a subdivision of `L` and `f` is the identity, this
means that `φ v` is a vertex of every simplex of `L` on which `v` lies.

See more: Lackenby, Topology and Groups, Proposition II.24; Edelsbrunner, Computational Topology course
notes (Duke CPS 296.1, 2006), III.1 Simplicial Complexes
Convention: the maps `φ` and `f` may be defined on the whole space; only their values on the vertices and on the polyhedron of `K` count, and `f` need not be continuous. -/
def IsSimplicialApproximation {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] (K : SimplicialComplex ℝ E) (L : SimplicialComplex ℝ F) (φ f : E → F) : Prop :=
  ∀ v ∈ K.vertices, Set.MapsTo f (openStar K {v}) (openStar L {φ v})

end Published2
