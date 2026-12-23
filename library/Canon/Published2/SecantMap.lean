/-
The secant map of a map on a simplicial complex.
-/
import Mathlib.Analysis.Convex.SimplicialComplex.Basic
import Mathlib.Data.Real.Basic

/-!
# Secant maps

The secant map of a map `f` on a simplicial complex replaces `f` on every simplex by the affine map
with the same values at the vertices.  Taken on finer and finer subdivisions of one complex the
secant maps are the standard piecewise linear approximations of `f`.

## Main definition

* `Published2.secantMap K f`: the secant map of `f` on the complex `K`.
-/

namespace Published2

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

open Classical in
/-- The *secant map* of the map `f` on the simplicial complex `K`: on each simplex of `K` it is the
affine map that agrees with `f` at the vertices.  So a point of the polyhedron of `K`, written as
the convex combination `∑ w v • v` of the vertices `v` of a simplex of `K`, goes to `∑ w v • f v`.
For a subdivision `K'` of a complex, `secantMap K' f` is the secant map of `f` on the subdivision.

See more: standard textbooks
Convention: `f` is given on the whole vector space, of which only the vertices of `K` matter; off the polyhedron of `K` the value is zero. -/
noncomputable def secantMap (K : Geometry.SimplicialComplex ℝ E) (f : E → F) (x : E) : F :=
  if h : ∃ s ∈ K.faces, ∃ w : E → ℝ,
      (∀ v ∈ s, 0 ≤ w v) ∧ ∑ v ∈ s, w v = 1 ∧ ∑ v ∈ s, w v • v = x then
    ∑ v ∈ h.choose, h.choose_spec.2.choose v • f v
  else 0

end Published2
