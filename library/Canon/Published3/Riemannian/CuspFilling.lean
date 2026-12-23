/-
Riemannian metrics on three-manifolds in which a cusp is filled by a solid torus.
-/
import Canon.Published3.Riemannian.WarpedMetric
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# Filling a cusp by a solid torus with a metric

A solid torus gets a metric `dr² + f(r)² dμ² + h(r)² dλ²` in cylindrical coordinates that fits the
metric of a cusp along the boundary torus. With it the Dehn fillings of a hyperbolic three-manifold
become Riemannian manifolds.

* `Published3.Riemannian.IsFillingProfile ℓ₁ ℓ₂ r₀ f h`: the functions `f` and `h` give such a
  metric.
* `Published3.Riemannian.IsWarpedTube g f h r₀ θ T V`: the set `V` in a Riemannian three-manifold is
  a solid torus with this metric.
-/

open scoped Manifold ContDiff Topology
open Bundle

namespace Published3.Riemannian

/-- The functions `f` and `h` are the warping functions of a **solid torus that fills a cusp**. The
core is at `r = r₀ < 0` and the boundary torus at `r = 0`. Near the core the metric
`dr² + f(r)² dμ² + h(r)² dλ²` is hyperbolic and has the cone angle `2π`, so it is not singular. Near
the boundary it is the metric of a cusp in which the meridians of the boundary torus have the length
`ℓ₁` and the curves orthogonal to them the length `ℓ₂`. Between the core and the boundary the two
functions are positive, increasing and strictly convex, so that the sectional curvature is negative.

See more: purcell-hyperbolic-knot-theory p.282 -/
def IsFillingProfile (ℓ₁ ℓ₂ r₀ : ℝ) (f h : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ h ∧ (∀ r ∈ Set.Ioc r₀ 0, 0 < f r ∧ 0 < h r) ∧ r₀ < 0 ∧
    (∃ b > 0, ∀ᶠ r in 𝓝 r₀,
      f r = 2 * Real.pi * Real.sinh (r - r₀) ∧ h r = b * Real.cosh (r - r₀)) ∧
    (∀ᶠ r in 𝓝 0, f r = ℓ₁ * Real.exp r ∧ h r = ℓ₂ * Real.exp r) ∧
    (∀ r ∈ Set.Ioc r₀ 0, 0 < deriv f r ∧ 0 < deriv (deriv f) r) ∧
    ∀ r ∈ Set.Ioc r₀ 0, 0 < deriv h r ∧ 0 < deriv (deriv h) r

/-- The set `V` in the three-manifold `N` with the Riemannian metric `g` is a **solid torus with the
metric** `dr² + f(r)² dμ² + h(r)² dλ²` in the cylindrical coordinates `(r, μ, λ)`, which the map `T`
parametrises. The radial coordinate `r` goes from `r₀` on the core to `0` on the boundary torus, a
meridian is run through once when `μ` grows by one, and the torus is run through once when `λ` grows
by one and `μ` by `θ`.

See more: purcell-hyperbolic-knot-theory p.280
Convention: the coordinates and the metric continue a little beyond the boundary torus. -/
def IsWarpedTube {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N]
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : N => TangentSpace (𝓡 3) x))
    (f h : ℝ → ℝ) (r₀ θ : ℝ) (T : EuclideanSpace ℝ (Fin 3) → N) (V : Set N) : Prop :=
  r₀ < 0 ∧ ContinuousOn T {y | y 0 ∈ Set.Icc r₀ 0} ∧ T '' {y | y 0 ∈ Set.Icc r₀ 0} = V ∧
  (∀ y y', y 0 ∈ Set.Icc r₀ 0 → y' 0 ∈ Set.Icc r₀ 0 → (T y = T y' ↔ y' 0 = y 0 ∧
    ∃ m n : ℤ, (y 0 = r₀ ∨ y' 1 = y 1 + m + n * θ) ∧ y' 2 = y 2 + n)) ∧
  ∃ ε > 0, ContMDiffOn (𝓡 3) (𝓡 3) ∞ T {y | y 0 ∈ Set.Ioo r₀ ε} ∧
    ∀ y, y 0 ∈ Set.Ioo r₀ ε → ∀ u v : EuclideanSpace ℝ (Fin 3),
      g.inner (T y) (mfderiv (𝓡 3) (𝓡 3) T y u) (mfderiv (𝓡 3) (𝓡 3) T y v) =
        warpedMetric f h y u v

end Published3.Riemannian
