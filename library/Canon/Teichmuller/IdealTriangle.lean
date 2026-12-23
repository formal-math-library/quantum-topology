/-
The standard ideal triangle of the hyperbolic plane, and the lifted faces of an ideal
triangulation that a developing map sends onto it.
-/
import Canon.Surface.IdealTriangulation
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic

/-!
# The standard ideal triangle

An ideal triangle of the hyperbolic plane is a closed region bounded by three geodesics that
meet, two by two, at three points of the circle at infinity.  Any two ideal triangles are
exchanged by an orientation-preserving isometry, so that everything can be said on one of them:
in the upper half-plane `ℍ`, the ideal triangle with vertices `-1`, `0` and `∞`.

A face of an ideal triangulation of a surface is parametrised by the ideal triangle of
barycentric coordinates, a closed triangle without its three vertices.  The face is developed
onto the standard ideal triangle by a map from the triangle of barycentric coordinates to `ℍ`,
and the side of the face that goes to the half-line from `0` to `∞` is chosen by asking where
the map goes at each of the three missing vertices.

The neighbour of the standard ideal triangle across the half-line from `0` to `∞` is its mirror
image `z ↦ -z̄`, moved along this half-line by a hyperbolic translation `z ↦ t z`.

## Main definitions

* `Teichmuller.standardTriangle`: the ideal triangle with vertices `-1`, `0`, `∞`.
* `Teichmuller.shearedTriangle t`: its image under `z ↦ -t z̄`.
* `Teichmuller.IsStandardFace c k`: the map `c` parametrises the standard ideal triangle by the
  ideal triangle of barycentric coordinates, with the corners `k`, `k + 1`, `k + 2` at `0`, `∞`,
  `-1`.
* `Teichmuller.IsFaceLift T π f J`: the map `J` lifts the face `f` of the ideal triangulation
  `T` through the projection `π`.
-/

open UpperHalfPlane Topology

namespace Teichmuller

/-- The *standard ideal triangle* of the hyperbolic plane, with its vertices at the points `-1`,
`0` and `∞` of the circle at infinity: the closed region of the upper half-plane bounded by the
three geodesics that join these points, which are the vertical half-lines above `-1` and above
`0` and the half-circle from `-1` to `0`. -/
def standardTriangle : Set ℍ :=
  {z | -1 ≤ z.re ∧ z.re ≤ 0 ∧ 0 ≤ Complex.normSq (z : ℂ) + z.re}

/-- The image of the standard ideal triangle under the map `z ↦ -t z̄`: the hyperbolic
reflection `z ↦ -z̄` across the geodesic from `0` to `∞`, followed by the hyperbolic translation
`z ↦ t z` of length `log t` along this geodesic, in the direction from `0` to `∞`.  For `t > 0`
it is the ideal triangle with vertices `0`, `t` and `∞`; for the other `t` it is empty. -/
def shearedTriangle (t : ℝ) : Set ℍ :=
  {w | ∃ z ∈ standardTriangle, (w : ℂ) = -(t * (starRingEnd ℂ) (z : ℂ))}

/-- The map `c`, from the ideal triangle of barycentric coordinates to the hyperbolic plane, is a
parametrisation of the standard ideal triangle that puts the corner `k` at `0`: it is injective,
its image is `Teichmuller.standardTriangle`, and at the missing vertices `k`, `k + 1`, `k + 2`
it tends to the points `0`, `∞`, `-1` of the circle at infinity, where tending to `∞` means that
the imaginary part tends to infinity.  The vertices `k`, `k + 1`, `k + 2` follow each other
counterclockwise around the triangle of barycentric coordinates, and so do `0`, `∞`, `-1` around
the standard ideal triangle: such a map preserves the orientation, and it sends the side `k`,
from the vertex `k` to the vertex `k + 1`, to the half-line from `0` to `∞`. -/
def IsStandardFace (c : Surface.idealTriangle → ℍ) (k : Fin 3) : Prop :=
  Function.Injective c ∧ Set.range c = standardTriangle ∧
    Filter.Tendsto (fun y => (c y : ℂ))
      (Filter.comap (Subtype.val : Surface.idealTriangle → Fin 3 → ℝ) (𝓝 (Pi.single k 1)))
      (𝓝 0) ∧
    Filter.Tendsto (fun y => (c y).im)
      (Filter.comap (Subtype.val : Surface.idealTriangle → Fin 3 → ℝ) (𝓝 (Pi.single (k + 1) 1)))
      Filter.atTop ∧
    Filter.Tendsto (fun y => (c y : ℂ))
      (Filter.comap (Subtype.val : Surface.idealTriangle → Fin 3 → ℝ) (𝓝 (Pi.single (k + 2) 1)))
      (𝓝 (-1))

variable {S X F E : Type*} [TopologicalSpace S] [TopologicalSpace X]

/-- The map `J` is a lift of the face `f` of the ideal triangulation `T` through the projection
`π : X → S`: it is continuous and `π ∘ J` is the characteristic map of the face. -/
def IsFaceLift (T : Surface.IdealTriangulation S F E) (π : X → S) (f : F)
    (J : Surface.idealTriangle → X) : Prop :=
  Continuous J ∧ ∀ y, π (J y) = T.faceMap f y

end Teichmuller
