/-
The volume of an ideal tetrahedron from its dihedral angles.
-/
import Canon.Hyperbolic.Lobachevsky
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

/-!
# The volume of an ideal tetrahedron from its angles

Seen from the ideal vertex `∞`, the ideal tetrahedron with vertices `∞`, `0`, `1` and `z` is the
triangle with vertices `0`, `1` and `z`; the dihedral angles are the angles of this triangle.

* `Published2.IdealTetrahedron.angleVolume z`: the sum of the Lobachevsky function at the three
  angles.
-/

open scoped EuclideanGeometry

namespace Published2.IdealTetrahedron

/-- The sum `Λ(α) + Λ(β) + Λ(γ)` of the Lobachevsky function at the angles of the triangle with
vertices `0`, `1` and `z` of the complex plane. It is the volume of the ideal tetrahedron with the
vertices `∞`, `0`, `1` and `z`, which has the dihedral angles `α`, `β` and `γ`.

See more: purcell-hyperbolic-knot-theory p.186
Convention: the angles are not oriented, so that conjugate numbers have the same value; on the real line the triangle is flat, and the value is `0`. -/
noncomputable def angleVolume (z : ℂ) : ℝ :=
  Hyperbolic.lobachevsky (∠ 1 0 z) + Hyperbolic.lobachevsky (∠ 0 1 z) +
    Hyperbolic.lobachevsky (∠ 0 z 1)

end Published2.IdealTetrahedron
