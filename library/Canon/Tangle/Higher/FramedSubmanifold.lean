import Canon.Tangle.Higher.Framing

/-!
# Framed submanifolds of a framed manifold, as objects

`Canon.Tangle.Higher.Framing` describes the framings of a given subset of a framed manifold that
end at a given base plane.  Here the subset and the homotopy are put together, the base plane is
no longer named, and the index is the rank `k` of the framing rather than the codimension: a
`k`-framed submanifold of a manifold with an `n`-framing is a subset of codimension `n - k` with
a homotopy from its Gauss map to some constant map.

## Main definitions

* `HigherTangle.FramedSubmanifold τ k`: the `k`-framed submanifolds of a manifold with stable
  framing `τ`.
-/

open scoped Manifold ContDiff

namespace HigherTangle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A `k`-framed submanifold of the manifold `X`, possibly with boundary or corners, with the
`n`-framing `τ`, a stable framing valued in the Euclidean space `V` of dimension `n ≥ k`.  It
consists of a subset `M₀` of `X` and of a map `h` from `M₀ × [0, 1]` to the Grassmannian of
`(n - k)`-planes of `V`, a nullhomotopy of the Gauss map of `M₀`: the subset `M₀` is a smooth
submanifold of codimension `n - k` that meets the boundary and the corners transversely, `h` is
continuous, `h (x, 0)` is the Gauss plane of `M₀` at `x`, the orthogonal complement of what `τ_x`
makes of the stabilised tangent space, and `h (x, 1)` is the same plane for all `x`.

See more: lurie-classification-tft-cobordism-hypothesis p.105
See more: lurie-classification-tft-cobordism-hypothesis p.105
Convention: n is the dimension of V; the n-framing τ is a family of isomorphisms of T_x X × W with V, the Gauss map sends x to the orthogonal complement in V of τ_x(T_x M₀ × W), and the constant map at the end of the nullhomotopy is not part of the data. -/
structure FramedSubmanifold (τ : StableFraming I X W V) (k : ℕ) where
  /-- The underlying subset of the manifold. -/
  carrier : Set X
  /-- The index `k` is at most the dimension `n` of `V`. -/
  le : k ≤ Module.finrank ℝ V
  /-- The subset is a submanifold of codimension `n - k`: each of its points has, in the chart
  at the point, a local equation with values in `ℝ^(n - k)` that is transverse to the boundary
  and the corners. -/
  isSubmanifold : ∀ x ∈ carrier,
    ∃ F : E → Fin (Module.finrank ℝ V - k) → ℝ, IsLocalEquationAt I carrier x F
  /-- The nullhomotopy of the Gauss map: an `(n - k)`-plane of `V` for each point of the subset
  and each time. -/
  toFun : carrier → unitInterval → RealGrassmannian (Module.finrank ℝ V - k) V
  /-- The homotopy is continuous in the point and the time together. -/
  continuous_toFun : Continuous fun p : carrier × unitInterval => toFun p.1 p.2
  /-- At time `0` the plane at `x` is the Gauss plane of the subset at `x`: the orthogonal
  complement of the image under `τ_x` of the pairs of a vector tangent to the subset at `x` and a
  vector of the stabilising space. -/
  map_zero : ∀ x : carrier, (toFun x 0).toSubmodule =
    (((tangentSpaceAt I carrier x).prod ⊤).map
      (τ.equivAt x : TangentSpace I (x : X) × W →ₗ[ℝ] V))ᗮ
  /-- At time `1` the plane is the same at all points: the homotopy ends at a constant map. -/
  map_one : ∃ P₀ : Submodule ℝ V, ∀ x : carrier, (toFun x 1).toSubmodule = P₀

end HigherTangle
