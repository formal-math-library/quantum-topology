import Canon.Tangle.Higher.Framing

/-!
# Structures on the normal bundle of a submanifold

A submanifold `M₀` of codimension `c` of a framed manifold has a Gauss map to the Grassmannian of
`c`-planes of a Euclidean space, which sends a point to the normal plane.  For a space `P` with a
map `θ` to this Grassmannian, a `(P, θ)`-structure on `M₀` is a lift of the Gauss map to `P`.

## Main definitions

* `Published2.StructuredTangle.NormalStructure τ θ M₀`: the `(P, θ)`-structures on `M₀`.
-/

open HigherTangle

open scoped ContDiff

namespace Published2.StructuredTangle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A **`(P, θ)`-structure** on a subset `M₀` of a framed manifold, for a space `P` with a map `θ`
to the Grassmannian of `c`-planes: the subset is a submanifold of codimension `c`, and its Gauss
map, which sends a point to the normal plane, is lifted to a continuous map to `P`.

The Gauss map is that of Lurie for a submanifold of a framed manifold.  If `P` consists of the
planes with an isomorphism to a fibre of a vector bundle on `B`, a structure is a map to `B` with an
isomorphism of the normal bundle to the pullback of the bundle, the normal structures of the first
source.

See more: schommer-pries-invertible-tft p.20
See more: schommer-pries-invertible-tft p.22
See more: lurie-classification-tft-cobordism-hypothesis p.105
See more: lurie-classification-tft-cobordism-hypothesis p.109
Convention: normal planes, where the first source takes the tangent planes; the framing of the manifold puts all of them into one Euclidean space; the map θ need not be a fibration. -/
structure NormalStructure (τ : StableFraming I X W V) {c : ℕ} {P : Type*} [TopologicalSpace P]
    (θ : C(P, RealGrassmannian c V)) (M₀ : Set X) where
  /-- The subset is a submanifold of codimension `c`, transverse to the boundary and the corners. -/
  isSubmanifold : ∀ x ∈ M₀, ∃ F : E → Fin c → ℝ, IsLocalEquationAt I M₀ x F
  /-- The lift of the Gauss map. -/
  lift : C(M₀, P)
  /-- The lift lies over the Gauss map. -/
  lift_gauss : ∀ x : M₀, (θ (lift x)).toSubmodule = τ.gaussPlane M₀ x

end Published2.StructuredTangle
