import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Fold coordinates of a map to the plane

Where a surface is folded over a line, a map of the surface to the plane takes a simple form in
suitable coordinates: one function of the map is a coordinate, and the other one is a square, up to
sign, plus a function of the first.

## Main definitions

* `Published2.PlaneMap.IsFoldCoordinates I f x σ γ φ`: in the coordinates `φ` the map `f` has the
  normal form of a fold at the point `x`.
-/

open scoped Manifold ContDiff

namespace Published2.PlaneMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Smooth coordinates `φ = (x₀, x₁)` on an open part of a surface are **fold coordinates** at the
point `x` for the map `f = (y₀, y₁)` to the plane, with the sign `σ` and the profile `γ`: the point
`x` lies on the line `x₀ = 0`, and in these coordinates `y₀ = σ x₀² + γ(x₁)` and `y₁ = x₁`, where
`γ` is a smooth function.  The surface is folded along the line `x₀ = 0`, which `f` maps to the
graph of `γ` over the axis of `y₁`.

See more: schommer-pries-thesis-2d-extended-tqft p.52
Convention: `x₁` is the function `y₁` on the surface, so its value at `x` need not be `0`. -/
structure IsFoldCoordinates (f : M → ℝ × ℝ) (x : M) (σ : ℤˣ) (γ : ℝ → ℝ)
    (φ : OpenPartialHomeomorph M (ℝ × ℝ)) : Prop where
  /-- The coordinates are smooth, and so is their inverse. -/
  isLocalDiffeomorphOn : IsLocalDiffeomorphOn I 𝓘(ℝ, ℝ × ℝ) ∞ φ φ.source
  /-- The coordinates are defined at `x`. -/
  mem_source : x ∈ φ.source
  /-- The point `x` lies on the line `x₀ = 0`. -/
  fst_eq_zero : (φ x).1 = 0
  /-- The profile is smooth at all values of `x₁`. -/
  contDiffOn : ContDiffOn ℝ ∞ γ (Prod.snd '' φ.target)
  /-- The normal form of the map. -/
  eq_normalForm : ∀ z ∈ φ.source, f z = (((σ : ℤ) : ℝ) * (φ z).1 ^ 2 + γ (φ z).2, (φ z).2)

end Published2.PlaneMap
