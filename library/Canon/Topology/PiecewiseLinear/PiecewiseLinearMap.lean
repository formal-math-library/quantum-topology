import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.Logic.Equiv.Set
import Mathlib.Data.Real.Basic

/-!
# Simplexwise linear and piecewise linear maps between simplicial complexes

For simplicial complexes `K` in `E` and `L` in `F`, in the sense of Mathlib's
`Geometry.SimplicialComplex`, and a map between their polyhedra `K.space` and `L.space`:

* `Geometry.SimplicialComplex.IsSimplexwiseLinear K L g`: the map `g` takes every simplex of `K`
  linearly into a simplex of `L`;
* `Geometry.SimplicialComplex.IsPiecewiseLinear K L f`: the map `f` is simplexwise linear on the
  simplices of a subdivision of `K`.

Here the target complex is part of the notion: a simplex has to go into one simplex of `L`. The
piecewise linear maps with values in a vector space, which need no target complex, are
`Geometry.SimplicialComplex.IsPLMap`.
-/

namespace Geometry.SimplicialComplex

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- A map `g` between the polyhedra of two complexes, `K` in `E` and `L` in `F`, is simplexwise
linear when it takes every simplex of `K` linearly into a simplex of `L`: for every face `s` of
`K` there are a face `t` of `L` and an affine map `a : E → F` such that, on the convex hull of
`s`, the map `g` agrees with `a` and has its values in the convex hull of `t`. Linear on a simplex
is thus read as the restriction of an affine map of the ambient spaces, which is the same as
linear in the barycentric coordinates of the simplex. -/
def IsSimplexwiseLinear (K : SimplicialComplex ℝ E) (L : SimplicialComplex ℝ F)
    (g : K.space → L.space) : Prop :=
  ∀ s ∈ K.faces, ∃ t ∈ L.faces, ∃ a : E →ᵃ[ℝ] F, ∀ x : K.space,
    (x : E) ∈ convexHull ℝ (s : Set E) → (g x : F) = a x ∧ a x ∈ convexHull ℝ (t : Set F)

/-- A map `f` between the polyhedra of two complexes `K` and `L` is piecewise linear when `K` has
a subdivision on whose simplices `f` is simplexwise linear into `L`. The subdivision is given by
its image in the space of `K`: a complex `T` with the same polyhedron as `K` such that the
identity of this polyhedron, as a map from `T` to `K`, is simplexwise linear, so that every
simplex of `T` lies in a simplex of `K`, and such that every simplex of `K` contains only finitely
many simplices of `T`. The map `f`, read as a map from `T` to `L`, is then asked to be simplexwise
linear (`Geometry.SimplicialComplex.IsSimplexwiseLinear`).

Convention: the underlying space of a complex is its geometric realisation, with the weak topology; the subdivision `s : K' → K` is given by the image of `K'`, a complex with the polyhedron of `K`, so `s` is the identity; that `s` is a homeomorphism is the clause that a simplex of `K` holds finitely many simplices of `K'`; `f` is any function, and is then continuous for these topologies, for infinite complexes too.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.59
See more: douglas-reutter-fusion-2-categories-4-manifolds p.59 -/
def IsPiecewiseLinear (K : SimplicialComplex ℝ E) (L : SimplicialComplex ℝ F)
    (f : K.space → L.space) : Prop :=
  ∃ (T : SimplicialComplex ℝ E) (h : T.space = K.space),
    T.IsSimplexwiseLinear K (Equiv.setCongr h) ∧
    (∀ t ∈ K.faces,
      {s ∈ T.faces | convexHull ℝ (s : Set E) ⊆ convexHull ℝ (t : Set E)}.Finite) ∧
    T.IsSimplexwiseLinear L (f ∘ Equiv.setCongr h)

end Geometry.SimplicialComplex
