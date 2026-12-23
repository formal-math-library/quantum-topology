/-
Rectilinear subdivisions of a simplicial complex.
-/
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Order

/-!
# Subdivisions of a simplicial complex

`Geometry.SimplicialComplex.Subdivision K E'` is the type of the rectilinear subdivisions of
the simplicial complex `K` by simplicial complexes in the real normed space `E'`. The
underlying spaces are taken as geometric realizations: they carry the weak topology
`Geometry.SimplicialComplex.weakTopology`.
-/

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The weak topology on the underlying space of a simplicial complex `K` of a real normed
space, the topology of the geometric realization of `K`: a set is open exactly when its trace
on every simplex of `K` is open in that simplex, a subset of the normed space. -/
abbrev weakTopology (K : SimplicialComplex ℝ E) : TopologicalSpace K.space :=
  ⨆ s : K.faces, .coinduced (fun x : convexHull ℝ (s.1 : Set E) =>
    (⟨x.1, convexHull_subset_space s.2 x.2⟩ : K.space)) inferInstance

/-- A (rectilinear) subdivision of a simplicial complex `K` of a real normed space `E`, by a
simplicial complex of a real normed space `E'`. It is a simplicial complex `K'` of `E'`
(`complex`) with a homeomorphism `s` (`toHomeomorph`) from the underlying space of `K'` onto
the underlying space of `K`, each with its weak topology, that is, a homeomorphism of the
geometric realizations; and `s` is simplexwise linear: every simplex of `K'` is carried by `s`
into one simplex of `K`, and on that simplex of `K'` the map `s` is the restriction of an
affine map `E' → E`, that is, `s` is linear in the barycentric coordinates there.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.59 -/
structure Subdivision (K : SimplicialComplex ℝ E) (E' : Type*) [NormedAddCommGroup E']
    [NormedSpace ℝ E'] where
  /-- The subdividing complex `K'`. -/
  complex : SimplicialComplex ℝ E'
  /-- The homeomorphism `s` of the geometric realizations. -/
  toHomeomorph : @Homeomorph complex.space K.space complex.weakTopology K.weakTopology
  /-- On every simplex of `K'` the map `s` is affine, with values in one simplex of `K`. -/
  exists_affineMap : ∀ s ∈ complex.faces, ∃ t ∈ K.faces, ∃ g : E' →ᵃ[ℝ] E,
    ∀ x : complex.space, (x : E') ∈ convexHull ℝ (s : Set E') →
      (toHomeomorph x : E) = g x ∧ g x ∈ convexHull ℝ (t : Set E)

end Geometry.SimplicialComplex
