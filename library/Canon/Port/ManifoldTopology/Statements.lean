/-
Ported results on the topology of manifolds: statements.
-/
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.TopManifold.Basic
import Canon.TopManifold.Boundary
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Topology.Homotopy.Equiv

/-!
# Euler characteristic and regular levels

## Main statements

* `ManifoldTopology.eulerCharacteristic_eq_of_homotopyEquiv`: homotopy invariance of `χ`.
* `ManifoldTopology.isTopologicalManifold_zeros`: a compact regular zero level in a smooth
  three-manifold is a surface without boundary.
* `ManifoldTopology.exists_manifold_compactSide`: a compact regular side `0 ≤ h` is a smooth
  three-manifold with boundary the zero level.
-/

open scoped Manifold ContDiff

universe u v

namespace ManifoldTopology

/-- **Homotopy invariance of the Euler characteristic.**  If `f : X → Y` and `g : Y → X` are
continuous and both composites are homotopic to the identity maps, then `χ(X) = χ(Y)`.

Catalogue: qt-thm-w-port-eulercharacteristic-eq-of-homotopyequiv -/
theorem eulerCharacteristic_eq_of_homotopyEquiv {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) :
    AlgebraicTopology.eulerCharacteristic X = AlgebraicTopology.eulerCharacteristic Y :=
  sorry

/-- **A compact regular level is a surface.**  If `h` is a smooth function on a Hausdorff smooth
manifold of dimension three, its differential is not zero at the zeros of `h`, and the zero set
is compact, then the zero set is a two-dimensional topological manifold, and it has no boundary
points.

Catalogue: qt-thm-w-port-istopologicalmanifoldwithboundary-zeros -/
theorem isTopologicalManifold_zeros {N : Type v} [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    (hS : IsCompact {x | h x = 0}) :
    TopManifold.IsTopologicalManifold 2 {x | h x = 0} ∧
      TopManifold.boundary 2 {x | h x = 0} = ∅ :=
  sorry

/-- **A compact regular side is a manifold with boundary.**  If `h` is a smooth function on a
smooth three-manifold `N` without boundary, its differential is not zero at the zeros of `h`, and
the set `M` where `0 ≤ h` is compact, then `M` has the structure of a smooth three-manifold with
boundary for which the inclusion into `N` is smooth, the boundary is the zero set of `h`, and
every map from `N` to `M` that is the identity on `M` is smooth within the subset `M` of `N`.

Convention: the compact side is read as compactness of the set where h is nonnegative; N need not be Hausdorff.
Catalogue: qt-thm-w-port-iscompactside-exists-sidemanifold -/
theorem exists_manifold_compactSide {N : Type v} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {h : N → ℝ}
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    (hM : IsCompact {x | 0 ≤ h x}) :
    ∃ _ : ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ h x},
      IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ h x} ∧
      ContMDiff (𝓡∂ 3) (𝓡 3) ∞ (Subtype.val : {x // 0 ≤ h x} → N) ∧
      (𝓡∂ 3).boundary {x // 0 ≤ h x} = {x : {x // 0 ≤ h x} | h x = 0} ∧
      ∀ r : N → {x // 0 ≤ h x}, (∀ x : {x // 0 ≤ h x}, r x = x) →
        ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ r {x | 0 ≤ h x} :=
  sorry

end ManifoldTopology
