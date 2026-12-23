/-
Riemannian manifolds with cylindrical ends.
-/
import Canon.Manifold.LeviCivita

/-!
# Cylindrical ends

For gauge theory on a manifold with boundary one attaches to the boundary `Y` the half-infinite
cylinder `Y × [0, ∞)`, with the product of a metric of `Y` and the metric of the half-line.

## Main definition

* `Published3.SeibergWitten.HasCylindricalEnds g τ`: the manifold with the metric `g` has
  cylindrical ends, along which the length is `τ`.
-/

open scoped Manifold ContDiff
open Bundle Manifold

namespace Published3.SeibergWitten

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The manifold `M` with the Riemannian metric `g` has **cylindrical ends**, with the length
coordinate `τ`. The function `τ` is smooth, the ends are the open set where it is positive, and the
rest of `M` together with the ends up to any length is compact. On the ends the gradient of `τ` is a
parallel field of unit vectors. Its flow carries the level sets of `τ` isometrically into each
other, so that the ends are the Riemannian product of one of them, a closed manifold `Y`, and the
half-line `(0, ∞)`, with `τ` the coordinate of the half-line.

Original citation: Taubes, L² moduli spaces on 4-manifolds with cylindrical ends.
See more: standard notion (Nicolaescu, Notes on Seiberg-Witten Theory, §4.1.1; del Rio Guerra, Seiberg-Witten
invariants of non-simple type and Einstein metrics, arXiv:math/0002243, Definition 6)
See more: donaldson-casson-meng-taubes p.4
Convention: any dimension; `Y` need not be connected, so that there may be several ends, and there may be none. -/
structure HasCylindricalEnds
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) (τ : M → ℝ) : Prop where
  /-- The length coordinate is smooth. -/
  contMDiff : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ τ
  /-- The manifold is compact up to any length. -/
  isCompact_le (R : ℝ) : IsCompact {x | τ x ≤ R}
  /-- On the ends the length has a parallel gradient `X` of unit vectors. -/
  exists_gradient : ∃ X : (x : M) → TangentSpace (𝓡 n) x, ∀ x, 0 < τ x →
    (∀ v, g.inner x (X x) v = mfderiv (𝓡 n) 𝓘(ℝ) τ x v) ∧ g.inner x (X x) (X x) = 1 ∧
      ∀ v, leviCivita g X x v = 0

end Published3.SeibergWitten
