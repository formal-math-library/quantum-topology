/-
The facts from which the bound of the growth rates by the simplicial volume is assembled.
-/
import Canon.Hyperbolic.Manifold
import Canon.Manifold3.CutAlong
import Canon.Manifold3.Incompressible
import Canon.Manifold3.Irreducible
import Canon.Manifold3.SeifertFibred
import Canon.Manifold3.ToroidalBoundary
import Canon.TopManifold.PrimeDecomposition
import Canon.TopManifold.ROrientation
import Canon.TopManifold.SimplicialVolume
import Canon.TuraevViro.GrowthRate

/-!
# What the assembly uses

The bound of the growth rates by the simplicial volume needs, for compact oriented 3-manifolds
bounded by tori, bounds for gluing along a torus, for components, for connected sums and for the
pieces, and a decomposition of the irreducible manifolds.  Each is named here, to be a hypothesis
until it is proved.

## Main definitions

* `TuraevViro.Assembly.IsToralManifold`: compact oriented 3-manifolds bounded by tori.
* `TuraevViro.Assembly.CutTorusBound`, `TuraevViro.Assembly.ComponentsBound`,
  `TuraevViro.Assembly.SumBound`, `TuraevViro.Assembly.SphereBound`,
  `TuraevViro.Assembly.SeifertBound`, `TuraevViro.Assembly.HyperbolicBound`,
  `TuraevViro.Assembly.DecompositionExists`: the facts.
-/

noncomputable section

open Set Topology TopManifold
open scoped Manifold

namespace TuraevViro.Assembly

/-- A compact oriented topological 3-manifold whose boundary is empty or consists of tori. -/
structure IsToralManifold (M : Type) [TopologicalSpace M] : Prop where
  compactSpace : CompactSpace M
  manifold : IsTopologicalManifold 3 M
  tori : Manifold3.HasToroidalBoundary M
  oriented : Nonempty (ROrientation ℤ 3 ↥(TopManifold.boundary 3 M)ᶜ)

/-- The rate of the manifold cut along a torus bounds the rate of the manifold. -/
abbrev CutTorusBound : Prop :=
  ∀ (M : Type) [TopologicalSpace M], IsToralManifold M →
    ∀ c : (Circle × Circle) × ℝ → M, IsOpenEmbedding c → ∀ A : ℝ,
      (∀ T : GluedTetrahedra ↥(c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ,
        T.upperGrowthRate ≤ (A : EReal)) →
      ∀ T : GluedTetrahedra M, T.upperGrowthRate ≤ (A : EReal)

/-- The rates of the components add up to a bound for the rate. -/
abbrev ComponentsBound : Prop :=
  ∀ (M : Type) [TopologicalSpace M], IsToralManifold M → ∀ a : ConnectedComponents M → ℝ,
    (∀ x : M, ∀ T : GluedTetrahedra ↥(connectedComponent x),
      T.upperGrowthRate ≤ (a (ConnectedComponents.mk x) : EReal)) →
    ∀ T : GluedTetrahedra M, T.upperGrowthRate ≤ ((∑ᶠ C, a C : ℝ) : EReal)

/-- The rates of two manifolds add up to a bound for the rate of their connected sum. -/
abbrev SumBound : Prop :=
  ∀ A B P : OrientedManifold.{0} 3, IsToralManifold A.carrier → ConnectedSpace A.carrier →
    IsToralManifold B.carrier → ConnectedSpace B.carrier → IsToralManifold P.carrier →
    TopManifold.IsConnectedSum A B P →
    ∀ a b : ℝ, (∀ T : GluedTetrahedra A.carrier, T.upperGrowthRate ≤ (a : EReal)) →
      (∀ T : GluedTetrahedra B.carrier, T.upperGrowthRate ≤ (b : EReal)) →
      ∀ T : GluedTetrahedra P.carrier, T.upperGrowthRate ≤ ((a + b : ℝ) : EReal)

/-- The sphere and the product of a circle and a sphere do not grow. -/
abbrev SphereBound : Prop :=
  ∀ (M : Type) [TopologicalSpace M], IsToralManifold M →
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∨
      Nonempty (M ≃ₜ Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
    ∀ T : GluedTetrahedra M, T.upperGrowthRate ≤ 0

/-- Seifert fibred manifolds do not grow. -/
abbrev SeifertBound : Prop :=
  ∀ (M : Type) [TopologicalSpace M], IsToralManifold M → ConnectedSpace M →
    Manifold3.SeifertFibration M → ∀ T : GluedTetrahedra M, T.upperGrowthRate ≤ 0

/-- The rate of a manifold with hyperbolic interior of finite volume is at most `D` times the
volume. -/
abbrev HyperbolicBound (D : ℝ) : Prop :=
  ∀ (M : Type) [TopologicalSpace M], IsToralManifold M → ConnectedSpace M →
    ∀ S : Hyperbolic.CompleteStructure ↥(TopManifold.boundary 3 M)ᶜ, S.volume ≠ ⊤ →
      ∀ T : GluedTetrahedra M, T.upperGrowthRate ≤ ((D * S.volume.toReal : ℝ) : EReal)

/-- An irreducible manifold splits along injective tori into Seifert fibred pieces and pieces
with hyperbolic interior of finite volume. -/
abbrev DecompositionExists : Prop :=
  ∀ (M : Type) [TopologicalSpace M], IsToralManifold M → ConnectedSpace M →
    Manifold3.IsIrreducible M →
    ∃ (S N : Set M) (k : ℕ), Nonempty (↥S ≃ₜ Fin k × (Circle × Circle)) ∧
      (∀ y ∈ S, Manifold3.IsPi1Injective (connectedComponentIn S y) ∧
        Nonempty (↥(connectedComponentIn S y) ≃ₜ Circle × Circle)) ∧
      Manifold3.IsCutAlong S N ∧
      ∀ x ∈ N, Nonempty (Manifold3.SeifertFibration ↥(connectedComponentIn N x)) ∨
        ∃ T : Hyperbolic.CompleteStructure
          ↥(TopManifold.boundary 3 ↥(connectedComponentIn N x))ᶜ, T.volume ≠ ⊤

end TuraevViro.Assembly
