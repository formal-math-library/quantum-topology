import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Topology.Path

/-!
# Point-pushing diffeomorphisms

A point is pushed along a based loop by a diffeomorphism that some isotopy joins to the identity
through diffeomorphisms that move the point once along the loop and fix the boundary.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The diffeomorphism `φ` pushes the point `x₀` along `γ`: a smooth family of diffeomorphisms,
each fixing the boundary pointwise, starts at the identity and ends at `φ`, and the path that `x₀`
describes during it is a loop in the class `γ`.


-/
def IsPointPush (x₀ : M) (γ : FundamentalGroup M x₀) (φ : M ≃ₘ⟮I, I⟯ M) : Prop :=
  ∃ Φ : ℝ → (M ≃ₘ⟮I, I⟯ M), ContMDiff (𝓘(ℝ).prod I) I ∞ (fun p : ℝ × M => Φ p.1 p.2) ∧
    (∀ x, Φ 0 x = x) ∧ (∀ x, Φ 1 x = φ x) ∧ (∀ t, ∀ x ∈ I.boundary M, Φ t x = x) ∧
      ∃ p : Path x₀ x₀, (∀ t : unitInterval, p t = Φ t x₀) ∧
        FundamentalGroup.fromPath (.mk p) = γ

end Canon
