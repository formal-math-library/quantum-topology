import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Singular

/-!
# Incidence numbers in an oriented complex

An oriented simplex orients its faces of codimension one, as parts of its boundary. The incidence
number of a list of vertices in the simplex says whether the list is positive for this orientation.

* `Published2.SimplicialOrientation.incidence ω s w`: the incidence number of the list `w` in the
  simplex `s`.
-/

namespace Published2.SimplicialOrientation

open Geometry

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {K : SimplicialComplex ℝ E}

/-- The **incidence number** of a list `w₀, …, wₙ` of points in the `(n + 1)`-simplex `s` of an
oriented complex. If the points are the vertices of the face of `s` opposite to the vertex `v`, it
is the sign of the list `v, w₀, …, wₙ`. So it is `1` if the list `w₀, …, wₙ` is positive for the
orientation that the face has as a part of the boundary of `s`, and `-1` if it is negative. If the
points are not the vertices of a face of `s`, it is `0`.

See more: standard textbooks
Convention: a face of codimension one is oriented with the outward normal first, so that the boundary of the oriented simplex `v₀ … vₙ₊₁` is the sum of its faces `v₀ … vᵢ₋₁ vᵢ₊₁ … vₙ₊₁` with the signs `(-1)ⁱ`. -/
def incidence {n : ℕ} (ω : K.Orientation (n + 1)) (s : Finset E) (w : Fin (n + 1) → E) : ℤ :=
  ∑ v ∈ s, if insert v (Finset.univ.image w) = s then ω.toFun (Fin.cons v w) else 0

end Published2.SimplicialOrientation
