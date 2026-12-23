import Mathlib.AlgebraicTopology.SimplicialComplex.Basic

/-!
# Pure simplicial complexes

A `d`-dimensional simplicial complex is pure when each of its faces lies in a face of dimension
`d`. A pure complex is thus given by its faces of top dimension: a family of tetrahedra, say, is
the same as a pure complex of dimension three.

## Main definitions

* `Published2.PureComplex.facets K d`: the faces of dimension `d`.
* `Published2.PureComplex.ridges K d`: the faces of codimension one in a complex of dimension `d`.
* `Published2.PureComplex.IsPure K d`: the complex `K` is pure of dimension `d`.
-/

namespace Published2.PureComplex

variable {V : Type*} (K : PreAbstractSimplicialComplex V) (d : ℕ)

/-- The **facets** of a pure `d`-dimensional complex: its `d`-dimensional faces, which have `d + 1`
vertices.

See more: izmestiev-joswig-branched-coverings-triangulations p.4
Convention: a simplicial complex is Mathlib's `PreAbstractSimplicialComplex`: every non-empty subset of a face is a face; for a complex that is not pure of dimension `d` these are still its faces with `d + 1` vertices. -/
def facets : Set (Finset V) :=
  {s ∈ K.faces | s.card = d + 1}

/-- The **ridges** of a pure `d`-dimensional complex: its faces of codimension one. These are the
sets of `d` vertices of a facet; for tetrahedra, `d = 3`, they are the triangles.

See more: izmestiev-joswig-branched-coverings-triangulations p.4
Convention: a simplicial complex is Mathlib's `PreAbstractSimplicialComplex`: every non-empty subset of a face is a face; the face of codimension one of a point is the empty set, so this is the ridge of a complex of points, `d = 0`; for a complex that is not pure of dimension `d` only the faces of its faces with `d + 1` vertices count. -/
def ridges : Set (Finset V) :=
  {r | (∃ s ∈ facets K d, r ⊆ s) ∧ r.card = d}

/-- A complex is **pure** of dimension `d` when each of its faces lies in a face of dimension `d`.

See more: izmestiev-joswig-branched-coverings-triangulations p.4
Convention: a simplicial complex is Mathlib's `PreAbstractSimplicialComplex`: every non-empty subset of a face is a face; the source also takes its complexes locally finite, which is a separate condition; the complex without any face counts as pure of every dimension. -/
def IsPure : Prop :=
  ∀ s ∈ K.faces, ∃ t ∈ facets K d, s ⊆ t

end Published2.PureComplex
