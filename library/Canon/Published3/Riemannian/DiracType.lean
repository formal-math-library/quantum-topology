import Canon.Geometry.Manifold.DifferentialOperator.Symbol
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# Operators of Dirac type

The symbol of the classical Dirac operator satisfies the relations of a Clifford algebra. The
operators of first order with this property, between the sections of two vector bundles with inner
products over a Riemannian manifold, are said to be of Dirac type.

## Main definition

* `Published3.Riemannian.IsDiracType g D`: the operator `D` is of Dirac type for the metric `g`.
-/

open Bundle Manifold
open scoped Manifold ContDiff InnerProductSpace

namespace Published3.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace 𝕜 (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
  [IsScalarTower ℝ 𝕜 F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)] [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace 𝕜 (W x)] [FiberBundle F' W] [VectorBundle 𝕜 F' W]

/-- Let `V` and `W` be vector bundles with inner products over the manifold `M` with the Riemannian
metric `g`. An operator `D` from the smooth sections of `V` to those of `W` is **of Dirac type** if
it is a differential operator of first order with smooth coefficients and its principal symbol `σ`
satisfies the **Clifford relations** `σ(ξ)* σ(η) + σ(η)* σ(ξ) = 2 ⟨ξ, η⟩` and
`σ(ξ) σ(η)* + σ(η) σ(ξ)* = 2 ⟨ξ, η⟩` for all cotangent vectors `ξ` and `η`. These are written as the
inner products with two tangent vectors, whose inner product is `⟨ξ, η⟩`.

See more: standard notion (Bär–Ballmann, Guide to elliptic boundary value problems for Dirac-type operators)
Convention: the symbol carries no factor `i`, which does not matter for the relations; the inner products of the fibres are not asked to depend smoothly on the point; if the manifold has infinite dimension, the relations are asked only for the cotangent vectors that are inner products with tangent vectors. -/
def IsDiracType (g : ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
    (D : contMDiffSections I 𝕜 F V →ₗ[𝕜] contMDiffSections I 𝕜 F' W) : Prop :=
  IsDifferentialOperator 1 D ∧ ∃ σ, IsPrincipalSymbol 1 D σ ∧
    ∃ σ' : ∀ x : M, (TangentSpace I x →L[ℝ] ℝ) → (W x →ₗ[𝕜] V x),
      (∀ x ξ s t, ⟪σ x ξ s, t⟫_𝕜 = ⟪s, σ' x ξ t⟫_𝕜) ∧
      ∀ (x : M) (v w : TangentSpace I x),
        σ' x (g.inner x v) ∘ₗ σ x (g.inner x w) + σ' x (g.inner x w) ∘ₗ σ x (g.inner x v) =
          (2 * g.inner x v w : 𝕜) • LinearMap.id ∧
        σ x (g.inner x v) ∘ₗ σ' x (g.inner x w) + σ x (g.inner x w) ∘ₗ σ' x (g.inner x v) =
          (2 * g.inner x v w : 𝕜) • LinearMap.id

end Published3.Riemannian
