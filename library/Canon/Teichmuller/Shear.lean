/-
Thurston's shear parameters of a hyperbolic structure along an ideal triangulation.
-/
import Canon.Teichmuller.IdealTriangle
import Canon.Teichmuller.Uniformization
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Shear parameters

Let `S` be a surface with an ideal triangulation.  Bonahon and Wong attach to positive weights
on the edges of the triangulation an immersion of the universal covering space of `S` in the
hyperbolic plane.  Here the universal covering space is a simply connected space `X` with a
covering map `π : X → S` onto `S`, the hyperbolic plane is the upper half-plane `ℍ`, and the
immersion is a map `dev : X → ℍ` that is continuous and injective near every point.

The triangulation lifts to `X`, and the weights are the shear parameters of `dev` when two
conditions hold.  First, `dev` sends every lifted face onto an ideal triangle of the hyperbolic
plane: a closed region bounded by three geodesics that meet, two by two, at three points of the
circle at infinity.  Second, two lifted faces that meet along a lifted edge are sent to two
ideal triangles with a common side, the second one being the mirror image of the first across
the common side, moved along this side by a hyperbolic translation; the weight of the edge is
the exponential of the length of the translation.

All of this is written in a normal form.  An orientation-preserving isometry of the hyperbolic
plane, given by a matrix of `SL(2, ℝ)`, moves the first triangle onto the ideal triangle with
vertices `-1`, `0`, `∞` (`Teichmuller.standardTriangle`), the common side going to the half-line
from `0` to `∞`; the reflection across this half-line is `z ↦ -z̄`, and the translation of
length `log t` along it, towards `∞`, is `z ↦ t z`.

Nothing is asked of `dev` under the covering transformations of `X`.  The two conditions
determine the family of the developed triangles up to an isometry of the hyperbolic plane, so
a covering transformation permutes the developed triangles as an isometry does; a map `dev`
that is itself carried along by these isometries is a developing map in the sense of
`Teichmuller.IsDevelopment`.

## Main definitions

* `Teichmuller.IsShearCoordinates T π dev x`: the numbers `x e` are the shear parameters, along
  the edges of the triangulation `T`, of the immersion `dev` of the universal covering space.
-/

open UpperHalfPlane Topology
open scoped MatrixGroups

namespace Teichmuller

variable {S X F E : Type*} [TopologicalSpace S] [TopologicalSpace X]

/-- The positive numbers `x e` are the *shear parameters*, along the edges of the ideal
triangulation `T` of the surface `S`, of the immersion `dev : X → ℍ` of the universal covering
space `X` of `S`, with projection `π`, in the hyperbolic plane.

* The space `X` is simply connected and `π` is a covering map onto `S`: the universal covering
  of `S`.  So `S` is connected.
* The map `dev` is continuous and injective near every point.
* The numbers `x e` are positive, and equal to `1` on the boundary edges, to which the source
  attaches no number.

The faces of the triangulation are lifted to `X` (`Teichmuller.IsFaceLift`), and two conditions
are imposed on the lifted faces.

* The map `dev` sends every lifted face `J` onto an ideal triangle of the hyperbolic plane, the
  three corners of the face going to the three vertices of the triangle in the counterclockwise
  order: a Möbius transformation `g` with matrix in `SL(2, ℝ)` turns `dev ∘ J` into a
  parametrisation of the standard ideal triangle (`Teichmuller.IsStandardFace`).  So `dev`
  preserves the orientation.
* Let the side `k` of the face `f` and the side `k'` of the face `f'` be two different sides on
  the same edge `e`, and let `J`, `J'` be lifts of `f`, `f'` that meet along this edge: they
  agree at the points of the two sides that are glued in `S`.  Then the triangle developed from
  `J'` is the mirror image of the triangle developed from `J` across their common side, moved
  along this side by the hyperbolic translation of length `log (x e)`, the side being directed
  as a part of the boundary of the first triangle.  In the normal form where `g` puts the first
  triangle on the standard ideal triangle, its side `k` running from `0` to `∞`, the second
  triangle is `Teichmuller.shearedTriangle (x e)`, the image of the standard ideal triangle
  under `z ↦ -(x e) z̄`, with vertices `0`, `x e`, `∞`.

A map with a lifted face that is not sent onto an ideal triangle has no shear parameters, and
neither has a map on a covering space that is not simply connected.  No condition relates `dev`
to the covering transformations of `X`.

Convention: the universal covering is a simply connected space `X` with a covering map `π` onto `S`; an immersion is a continuous map injective near every point; boundary edges carry `1`; reflection `z ↦ -z̄`, translation `z ↦ t z`; the homomorphism r of the passage is `Teichmuller.IsShearHolonomy`.

See more: bonahon-wong-quantum-traces p.4 -/
def IsShearCoordinates (T : Surface.IdealTriangulation S F E) (π : X → S) (dev : X → ℍ)
    (x : E → ℝ) : Prop :=
  (SimplyConnectedSpace X ∧ IsCoveringMap π ∧ Function.Surjective π) ∧
    (Continuous dev ∧ ∀ a : X, ∃ U ∈ 𝓝 a, Set.InjOn dev U) ∧ (∀ e, 0 < x e) ∧
    (∀ e, T.IsBoundaryEdge e → x e = 1) ∧
    (∀ (f : F) (J : Surface.idealTriangle → X), IsFaceLift T π f J →
      ∃ g : SL(2, ℝ), IsStandardFace (fun y => g • dev (J y)) 0) ∧
    ∀ (f f' : F) (k k' : Fin 3), (f, k) ≠ (f', k') → T.side f k = T.side f' k' →
      ∀ J J' : Surface.idealTriangle → X, IsFaceLift T π f J → IsFaceLift T π f' J' →
        (∀ y y' : Surface.idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 →
          (y' : Fin 3 → ℝ) (k' + 2) = 0 → T.faceMap f y = T.faceMap f' y' → J y = J' y') →
        ∃ g : SL(2, ℝ), IsStandardFace (fun y => g • dev (J y)) k ∧
          Set.range (fun y => g • dev (J' y)) = shearedTriangle (x (T.side f k))

end Teichmuller
