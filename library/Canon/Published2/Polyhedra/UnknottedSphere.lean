import Canon.StatementNotions.PLHomeo
import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
import Mathlib.Topology.Algebra.Support

/-!
# Unknotted piecewise-linear spheres

The boundary of a simplex is the standard piecewise-linear sphere in a vector space.  A sphere is
unknotted if the space can be moved so that it becomes the standard one.  By the theorem of
Alexander every piecewise-linear sphere of dimension two in three-space is unknotted.

## Main definitions

* `Published2.Polyhedra.IsUnknottedSphere n S`: the set `S` is an unknotted `n`-sphere.
-/

namespace Published2.Polyhedra

/-- A subset `S` of a real normed space `E`, such as three-space, is an *unknotted piecewise-linear
sphere* of dimension `n` if some piecewise-linear homeomorphism of `E` onto itself that has compact
support, that is, moves no point outside a compact set, carries `S` onto the boundary of a simplex
of dimension `n + 1`.  For `n = 2` this is the boundary of a tetrahedron.

See more: standard textbooks -/
def IsUnknottedSphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) (S : Set E) :
    Prop :=
  ∃ (h : PLBlob.PLHomeo (Set.univ : Set E) Set.univ) (t : Affine.Simplex ℝ E (n + 1)),
    HasCompactSupport (fun x : (Set.univ : Set E) => (h x).1 - x.1) ∧
      ∀ x, x.1 ∈ S ↔ (h x).1 ∈ t.closedInterior \ t.interior

end Published2.Polyhedra
