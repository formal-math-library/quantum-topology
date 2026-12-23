/-
Totally normal neighbourhoods of a Riemannian metric in local coordinates.
-/
import Canon.Published3.Riemannian.Geodesic
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Totally normal neighbourhoods

The exponential map of a Riemannian metric sends a tangent vector `v` at a point `p` to the point
that the geodesic from `p` with the velocity `v` reaches at the time one.

* `Published3.Riemannian.IsTotallyNormal g U W δ Φ`: the set `W` is a totally normal neighbourhood:
  at each of its points the exponential map is a diffeomorphism from the tangent vectors of length
  less than `δ` onto an open set that contains `W`, and `Φ` is the map `(p, v) ↦ (p, exp_p v)`.
-/

open scoped Manifold ContDiff

namespace Published3.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The set `W` is a **totally normal neighbourhood** for the Riemannian metric `g`, written in
coordinates on the subset `U` of the normed space `E`, with the radius `δ` and the exponential map
`Φ (p, v) = (p, exp_p v)`. For every point `p` of `W` and every tangent vector `v` at `p` of length
less than `δ` there is a geodesic in `U` with `c 0 = p` and `c' 0 = v` that is defined up to the
time one, and `exp_p v = c 1`. The map `Φ` is a diffeomorphism from the set of these pairs onto an
open set that contains all pairs of points of `W`. So `exp_p` is, for each `p` in `W`, a
diffeomorphism from the ball of radius `δ` in the tangent space at `p` onto an open set containing
`W`.

See more: Gorodski, Riemannian geometry lecture notes, Chapter 2: Connections, Proposition 2.4.7 and the
remark after it
Convention: the manifold is the open subset U of E with the metric given by the function g; the length of v at p is √(g_p(v, v)); the exponential maps of the points of W are asked to be smooth together, as they are for a smooth metric. -/
def IsTotallyNormal (g : E → E →L[ℝ] E →L[ℝ] ℝ) (U W : Set E) (δ : ℝ)
    (Φ : OpenPartialHomeomorph (E × E) (E × E)) : Prop :=
  Φ ∈ contDiffGroupoid ∞ 𝓘(ℝ, E × E) ∧ Φ.source = {z | z.1 ∈ W ∧ √(g z.1 z.2 z.2) < δ} ∧
    W ×ˢ W ⊆ Φ.target ∧
      ∀ z ∈ Φ.source, ∃ (c : ℝ → E) (s : Set ℝ), Set.Icc 0 1 ⊆ s ∧ Set.MapsTo c s U ∧
        IsGeodesicOn g c s ∧ c 0 = z.1 ∧ deriv c 0 = z.2 ∧ Φ z = (z.1, c 1)

end Published3.Riemannian
