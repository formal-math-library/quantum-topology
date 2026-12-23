/-
Regular subdivisions of labelled point configurations.
-/
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.AffineSpace.Independent

/-!
# Regular subdivisions

A point configuration is a finite family `p` of points, whose indices are called labels. Heights `ω`
on the labels lift it to the points `(p j, ω j)`. The faces of the convex hull of the lifted points
that are visible from below project to a subdivision of the convex hull of the configuration. Such a
face lies on the graph of an affine function that is nowhere above the heights. All faces and cells
are given by the sets of their labels.

## Main definitions

* `Published3.PointConfiguration.contactSet p ω f`: the lower face on the graph of `f`.
* `Published3.PointConfiguration.regularSubdivision p ω`: the regular subdivision.
* `Published3.PointConfiguration.IsFacet p ω C`: the cell `C` has the dimension of the
  configuration.
* `Published3.PointConfiguration.IsSimplicial p ω`: the regular subdivision is a triangulation.
-/

namespace Published3.PointConfiguration

variable {J E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The labels of the points at which the affine function `f` takes the given heights `ω`. If `f` is
nowhere above the heights, and somewhere equal to them, this is the *lower face* of the lifted
configuration that lies on the graph of `f`.

See more: ghrs-1-efficient-triangulations p.34
Convention: the source gives the face by a linear functional on the lifted points that is negative on the last coordinate; up to a positive factor it is `f` without its constant term, minus the last coordinate. -/
def contactSet (p : J → E) (ω : J → ℝ) (f : E →ᵃ[ℝ] ℝ) : Set J :=
  {j | f (p j) = ω j}

/-- The *regular subdivision* of the configuration `p` produced by the heights `ω`: its cells are
the lower faces of the lifted configuration, of all dimensions.

See more: ghrs-1-efficient-triangulations p.34
Convention: the family of points may be infinite, where the source has a finite one. -/
def regularSubdivision (p : J → E) (ω : J → ℝ) : Set (Set J) :=
  {C | C.Nonempty ∧ ∃ f : E →ᵃ[ℝ] ℝ, (∀ j, f (p j) ≤ ω j) ∧ C = contactSet p ω f}

/-- The labels `C` are those of a *lower facet* of the lifted configuration: they form a cell of the
regular subdivision that has the affine span of the whole configuration.

See more: standard textbooks -/
def IsFacet (p : J → E) (ω : J → ℝ) (C : Set J) : Prop :=
  C ∈ regularSubdivision p ω ∧ affineSpan ℝ (p '' C) = affineSpan ℝ (Set.range p)

/-- The heights `ω` produce a *regular triangulation*: every cell of the regular subdivision is a
simplex, that is, its points are affinely independent.

See more: ghrs-1-efficient-triangulations p.34 -/
def IsSimplicial (p : J → E) (ω : J → ℝ) : Prop :=
  ∀ C ∈ regularSubdivision p ω, AffineIndependent ℝ fun j : C => p j

end Published3.PointConfiguration
