import Mathlib.AlgebraicTopology.SimplicialComplex.Basic

/-!
# Contiguous maps of simplicial complexes

Two maps of the vertices of a simplicial complex to those of another one are contiguous when the
vertices of every simplex have their images under both maps in one simplex. The maps are then
simplicial, and the segments between the images of a point deform one into the other.

## Main definitions

* `Published3.SimplicialComplex.IsContiguous K L f g`: the maps `f` and `g` are contiguous.
-/

namespace Published3.SimplicialComplex

variable {V W : Type*} [DecidableEq W]

/-- The maps `f` and `g` from the vertices of the simplicial complex `K` to those of `L` are
**contiguous**: for every simplex `s` of `K` the vertices `f v` and `g v` with `v ∈ s` are together
the vertices of a simplex of `L`.

Original citation: Spanier, Algebraic Topology.
See more: standard notion (Lupton and Scott, The simplicial loop space of a simplicial complex,
arXiv:2504.11223, Definition 2.2) -/
def IsContiguous (K : PreAbstractSimplicialComplex V) (L : PreAbstractSimplicialComplex W)
    (f g : V → W) : Prop :=
  ∀ s ∈ K.faces, s.image f ∪ s.image g ∈ L.faces

end Published3.SimplicialComplex
