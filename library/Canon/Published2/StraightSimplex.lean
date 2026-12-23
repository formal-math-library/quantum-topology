import Canon.Published2.LorentzModel.Hyperboloid
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Straight simplices of hyperbolic 3-space

In the hyperboloid model a point of hyperbolic 3-space spans a ray of the future cone of Minkowski
space, and a point at infinity is a ray of its boundary, the light cone. The rays of several such
points span a cone, which meets the hyperboloid in the straight simplex with these vertices.

## Main definitions

* `Published2.StraightSimplex.simplex v`: the straight simplex with the vertices `v i`.
* `Published2.StraightSimplex.signedVolume v`: its volume with the sign of its orientation.
-/

noncomputable section

open Published2.LorentzModel

namespace Published2.StraightSimplex

/-- The **straight simplex** of hyperbolic 3-space with the vertices `v i`, as a set of points of
the upper half-space: the points whose vectors on the hyperboloid are combinations of the vectors
`v i` with nonnegative coefficients. It is the projection to the hyperboloid, from the origin, of
the affine simplex with the vertices `v i`.

A vertex is given by any vector on its ray: by the vector `hyperboloidPoint p` for a point `p` of
hyperbolic space, and by a null vector with positive time coordinate for a point at infinity. When
all vertices are points of hyperbolic space, the simplex is the image of the parametrised straight
simplex `Published3.Hyperbolic.straightSimplex`, their convex hull.

See more: thurston-gt3m-notes p.137 ; thurston-gt3m-notes p.138 ; neumann-yang-bloch-invariants-hyperbolic p.9
Convention: the simplex is a set and not a parametrised simplex; its vertices at infinity do not belong to it. -/
def simplex {n : ℕ} (v : Fin n → Fin 4 → ℝ) : Set Hyperbolic.UpperHalfSpace :=
  {p | ∃ c : Fin n → ℝ, (∀ i, 0 ≤ c i) ∧ hyperboloidPoint p = ∑ i, c i • v i}

/-- The **signed volume** of the straight simplex of hyperbolic 3-space with the four vertices `v i`
in this order, which may be points at infinity: the hyperbolic volume of the simplex if its
orientation agrees with that of hyperbolic space, and minus this volume if it does not. For
vertices on one plane it is zero.

See more: neumann-yang-bloch-invariants-hyperbolic p.9 ; thurston-gt3m-notes p.139
Convention: hyperbolic space has the orientation of the coordinates `(Re z, Im z, t)` of the upper half-space, so the ideal simplex with the vertices `0, 1, i, ∞` is positive. -/
def signedVolume (v : Fin 4 → Fin 4 → ℝ) : ℝ :=
  SignType.sign (Matrix.of v).det * (MeasureTheory.volume (simplex v)).toReal

end Published2.StraightSimplex

end
