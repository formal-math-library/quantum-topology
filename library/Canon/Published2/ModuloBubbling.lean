/-
Convergence modulo bubbling of maps of a plane domain into a Riemannian manifold.
-/
import Canon.FloerAnalysis.Energy
import Canon.Geometry.Manifold.SmoothConvergence

/-!
# Convergence modulo bubbling

A sequence of holomorphic discs of bounded energy has a subsequence that converges smoothly except
near finitely many points.  At each of these a sphere or a disc bubbles off, which takes away a
fixed amount of energy at least.

## Main definitions

* `Published2.TendstoModuloBubbling g ħ Ω Z u v`: the maps `u n` of the plane domain `Ω` converge to
  `v` off the finite set `Z`, and energy `ħ` concentrates at each point of `Z`.
-/

open Filter Metric
open scoped Manifold ContDiff ENNReal

namespace Published2

/-- The maps `u n` of the subset `Ω` of the complex plane into the manifold `M` with the Riemannian
metric `g` *converge to `v` modulo bubbling at the points of the finite set `Z`*, with the energy
quantum `ħ`: on compact parts of `Ω` without `Z` they converge to `v` uniformly with all
derivatives, while at each of the finitely many points of `Z` energy at least `ħ` concentrates: on
every disc about the point, however small, the lower limit of the energies of the `u n` is at least
`ħ`.

Original citation: McDuff, Salamon, J-holomorphic Curves and Symplectic Topology.
See more: standard notion (Groeger, Compactness for Holomorphic Supercurves, arXiv:1103.1796, Theorem 4.5;
Frauenfelder, Zehmisch, Gromov compactness for holomorphic discs with totally real boundary
conditions, arXiv:1403.6139)
Convention: the maps need not be holomorphic; `Ω` is meant to be open or a closed domain such as a disc or a strip, then points of `Z` may lie on its boundary; only the values of `v` off `Z` matter; for `ħ = 0` the second condition is empty. -/
structure TendstoModuloBubbling {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M]
    (g : Bundle.ContMDiffRiemannianMetric I ∞ E fun x : M => TangentSpace I x) (ħ : ℝ≥0∞)
    (Ω : Set ℂ) (Z : Finset ℂ) (u : ℕ → ℂ → M) (v : ℂ → M) : Prop where
  /-- The bubbling points lie in the domain. -/
  subset : (Z : Set ℂ) ⊆ Ω
  /-- Off the bubbling points the maps converge with all derivatives. -/
  tendsto : Manifold.TendstoSmoothlyOn I u v atTop (Ω \ Z)
  /-- Energy concentrates at the bubbling points. -/
  le_energy : ∀ z ∈ Z, ∀ ε > 0,
    ħ ≤ liminf (fun n => FloerAnalysis.energy g (Ω ∩ ball z ε) (u n)) atTop

end Published2
