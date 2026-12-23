/-
Smoothing the corners of a surface.
-/
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Smoothing corners

The corners of a surface with corners can be smoothed, or straightened: the surface has, as a
topological space, another smooth structure that is the old one away from the corners and for which
the corners are ordinary boundary points. Near a corner one passes from the quarter plane to the
half plane by doubling the angles.

* `Published3.SmoothsCorners I J C h`: the homeomorphism `h` identifies the surface `X` with a
  surface `Y` in which the corners `C` of `X` are smoothed.
-/

namespace Published3

open Topology
open scoped Manifold ContDiff

variable {E F H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace G] (I : ModelWithCorners ℝ E H)
  (J : ModelWithCorners ℝ F G) {X Y : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [TopologicalSpace Y] [ChartedSpace G Y]

/-- The homeomorphism `h` from the surface `X` with corners onto the surface `Y` *smooths the
corners* in the set `C` of points of `X`, so that `Y` is `X` with these corners smoothed:

* away from `C` the map `h` is a diffeomorphism;
* at each point `x` of `C` the surface `X` has smooth coordinates `(u, v)` in the quarter plane
  `u, v ≥ 0`, with `x` at its corner, and `Y` has at `h x` smooth coordinates in the half plane
  `s ≥ 0`, in which `h` doubles the angles: it takes `(u, v)` to a positive multiple of
  `(2 u v, v² - u²)`.

Convention: the usual formula `(r, θ) ↦ (r, 2 θ)` in polar coordinates is the multiple by `1 / r`; any other positive factor is allowed, such as that of `(r, θ) ↦ (r², 2 θ)`.

See more: standard textbooks -/
structure SmoothsCorners (C : Set X) (h : X ≃ₜ Y) : Prop where
  /-- Away from the corners `h` is a diffeomorphism. -/
  isLocalDiffeomorphAt : ∀ x ∉ C, IsLocalDiffeomorphAt I J ∞ h x
  /-- At a corner `h` doubles the angles, in suitable coordinates. -/
  exists_coordinates : ∀ x ∈ C, ∃ (φ : X → EuclideanQuadrant 2) (ψ : Y → EuclideanHalfSpace 2),
    IsLocalDiffeomorphAt I (modelWithCornersEuclideanQuadrant 2) ∞ φ x ∧ φ x = 0 ∧
      IsLocalDiffeomorphAt J (𝓡∂ 2) ∞ ψ (h x) ∧
        ∀ᶠ y in 𝓝 x, ∃ c > (0 : ℝ), (ψ (h y)).1 =
          c • !₂[2 * (φ y).1 0 * (φ y).1 1, (φ y).1 1 * (φ y).1 1 - (φ y).1 0 * (φ y).1 0]

end Published3
