import Canon.Lemmas.Tangle.Higher.TangentSpaceAtKer

/-!
# The normal Gauss map

A submanifold of a Euclidean space has a normal plane at each of its points. The same holds for a
submanifold of a manifold whose tangent bundle is framed, after stabilisation, by a Euclidean space.
The normal planes are the values of a map from the submanifold to a Grassmannian.

## Main definition

* `Published2.NormalGaussMap.gaussMap τ h`: the normal Gauss map of a submanifold.
-/

open HigherTangle

open scoped ContDiff

namespace Published2.NormalGaussMap

/-- The **normal Gauss map** of a submanifold `M₀` of codimension `c` of a framed manifold `X`: it
sends a point of `M₀` to the `c`-plane that the framing makes of the normal space of `M₀` there. The
framing `τ` identifies the stabilised tangent spaces of `X` with a Euclidean space `V`, and the
plane is the orthogonal complement of the image of the stabilised tangent space of `M₀`.

See more: lurie-classification-tft-cobordism-hypothesis p.105
See more: lurie-classification-tft-cobordism-hypothesis p.105 -/
noncomputable def gaussMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (τ : StableFraming I X W V) {c : ℕ} {M₀ : Set X}
    (h : ∀ x ∈ M₀, ∃ F : E → Fin c → ℝ, IsLocalEquationAt I M₀ x F) (x : M₀) :
    RealGrassmannian c V :=
  ⟨(τ.gaussPlane M₀ x).starProjection, isStarProjection_starProjection, by
    rw [Submodule.range_starProjection]
    exact τ.finrank_gaussPlane x.2 (h x x.2).choose_spec⟩

end Published2.NormalGaussMap
