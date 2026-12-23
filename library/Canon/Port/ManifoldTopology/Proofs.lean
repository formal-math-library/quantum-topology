/-
Ported results on the topology of manifolds: proofs.
-/
import Canon.Lemmas.Manifold.RegularLevelTopology
import Canon.Lemmas.SingularHomology.EulerAdditivity
import Canon.Port.ManifoldTopology.Statements

/-!
# Euler characteristic and regular levels: proofs

## Main results

* `ManifoldTopology.eulerCharacteristic_eq_of_homotopyEquiv_proved`
* `ManifoldTopology.isTopologicalManifold_zeros_proved`
* `ManifoldTopology.exists_manifold_compactSide_proved`
-/

open scoped Manifold ContDiff

universe u v

namespace ManifoldTopology

/-- **Homotopy invariance of the Euler characteristic.**

Route: singular homology is homotopy invariant, so the Betti numbers agree
(`AlgebraicTopology.bettiNumber_eq_of_homotopyEquiv`); no departure. -/
theorem eulerCharacteristic_eq_of_homotopyEquiv_proved {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) :
    AlgebraicTopology.eulerCharacteristic X = AlgebraicTopology.eulerCharacteristic Y :=
  AlgebraicTopology.eulerCharacteristic_eq_of_homotopyEquiv e

/-- **A compact regular level is a surface.**

Route: the regular value theorem gives charts of the level in the plane
(`Manifold.isTopologicalManifold_regularLevel`), and a point with such a chart is not a boundary
point by invariance of domain (`Manifold.boundary_regularLevel_eq_empty`); no departure. -/
theorem isTopologicalManifold_zeros_proved {N : Type v} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    (hS : IsCompact {x | h x = 0}) :
    TopManifold.IsTopologicalManifold 2 {x | h x = 0} ∧
      TopManifold.boundary 2 {x | h x = 0} = ∅ :=
  ⟨Manifold.isTopologicalManifold_regularLevel hh hreg hS,
    Manifold.boundary_regularLevel_eq_empty hh hreg⟩

/-- **A compact regular side is a manifold with boundary.**

Route: slice charts of a regular level make the side `0 ≤ h` a manifold with boundary
(`Manifold.exists_manifold_superlevel_retraction`); departure: compactness is not used. -/
theorem exists_manifold_compactSide_proved {N : Type v} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    (_hM : IsCompact {x | 0 ≤ h x}) :
    ∃ _ : ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ h x},
      IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ h x} ∧
      ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : {x // 0 ≤ h x} → N) ∧
      (𝓡∂ 3).boundary {x // 0 ≤ h x} = {x : {x // 0 ≤ h x} | h x = 0} ∧
      ∀ r : N → {x // 0 ≤ h x}, (∀ x : {x // 0 ≤ h x}, r x = x) →
        ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ r {x | 0 ≤ h x} := by
  obtain ⟨c, h₁, h₂, h₃, -, h₄⟩ := Manifold.exists_manifold_superlevel_retraction hh hreg
  exact ⟨c, h₁, h₂, h₃, h₄⟩

end ManifoldTopology
