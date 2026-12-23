/-
Boundary twists of Whitney discs.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Boundary twists of Whitney discs

The framing of a Whitney disc can be changed near its boundary: the disc is cut along a short arc in
one of the two surfaces, turned round that surface, and attached again.  In the coordinates
`((t, u, v), r)` of the Whitney model, in which the surface is the plane `v = 0`, `r = 0` and the
disc lies in the half-plane `u = v = 0`, `r ≤ 0`, this is a map of the model to itself.

## Main definitions

* `Published3.FourManifold.IsBoundaryTwist j ε δ T`: the map `T` is a boundary twist with `j` turns.
-/

open Real
open scoped ContDiff Manifold Topology

namespace Published3.FourManifold

/-- The map `T` of the Whitney model is a **boundary twist** with `j` turns, which happens over the
interval `|t| < ε` of the edge.  It is a local diffeomorphism along the disc, which stays embedded,
and the identity outside the interval.  Near the edge it fixes the surface, and takes no other point
to it.  While `t` runs through the interval, the disc is turned `j` times round the surface at its
edge; at the depths `r ≤ -δ` the disc is kept, and its normal planes are turned `j` times.  So an
immersed Whitney disc `q` and the twisted one `q ∘ T` have framings that differ by `j`.

Original citation: Freedman, Quinn, Topology of 4-manifolds.
See more: standard notion (Conant–Schneiderman–Teichner, Geometric filtrations of classical link concordance,
arXiv:1101.3477, Figure 13; Ray, Direct and indirect constructions of locally flat surfaces in
4-manifolds, arXiv:2412.18423)
Convention: the map is not given by a formula between the edge and the depth `δ`, where the disc passes through the surface; the disc may turn round the surface in either direction, since each of the two directions can change the framing by `j`. -/
structure IsBoundaryTwist (j : ℤ) (ε δ : ℝ) (T : (ℝ × ℝ × ℝ) × ℝ → (ℝ × ℝ × ℝ) × ℝ) : Prop where
  /-- The model is immersed along the disc. -/
  isLocalDiffeomorphAt : ∀ t r,
    IsLocalDiffeomorphAt 𝓘(ℝ, (ℝ × ℝ × ℝ) × ℝ) 𝓘(ℝ, (ℝ × ℝ × ℝ) × ℝ) ∞ T ((t, 0, 0), r)
  /-- The disc stays embedded: it is changed by no interior twist. -/
  injOn : Set.InjOn (fun z : ℝ × ℝ => T ((z.1, 0, 0), z.2)) {z | z.2 ≤ 0}
  /-- Nothing happens outside the interval. -/
  eq_self : ∀ z, ε ≤ |z.1.1| → T z = z
  /-- Near the edge the surface is fixed, and no other point goes to it. -/
  eventually_eq_iff : ∀ t : ℝ, ∀ᶠ z in 𝓝 ((t, 0, 0), 0), ∀ s u,
    T z = ((s, u, 0), 0) ↔ z = ((s, u, 0), 0)
  /-- At the edge the disc is turned `j` times round the surface: there the direction in which it
  leaves the surface has turned through the angle `β t` in the plane of `v` and `r`. -/
  exists_edge_angle : ∃ β ρ : ℝ → ℝ, Continuous β ∧ β (-ε) = 0 ∧ |β ε| = |2 * π * j| ∧
    ∀ t, 0 < ρ t ∧ HasDerivAt (fun r => (T ((t, 0, 0), r)).1.2.2) (-(ρ t * sin (β t))) 0 ∧
      HasDerivAt (fun r => (T ((t, 0, 0), r)).2) (ρ t * cos (β t)) 0
  /-- At the depth `δ` the normal planes of the disc are turned `j` times. -/
  exists_angle : ∃ α : ℝ → ℝ, Continuous α ∧ α (-ε) = 0 ∧ α ε = 2 * π * j ∧
    ∀ t u v r, r ≤ -δ → T ((t, u, v), r) =
      ((t, cos (α t) * u - sin (α t) * v, sin (α t) * u + cos (α t) * v), r)

end Published3.FourManifold
