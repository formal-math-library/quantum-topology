/-
Metrics that are close to the round cylinder.
-/
import Canon.Published3.Riemannian.CovariantTensor
import Canon.Published3.Riemannian.TensorInner
import Canon.Published3.RicciFlow.Neck

/-!
# Closeness to the round cylinder

In logarithmic polar coordinates the round cylinder is a Euclidean space without the origin, with
the metric `2 |y|⁻² |dy|²`, and its translations are the homotheties. A metric on a region of these
coordinates is `C^k`-close to the cylinder when the difference of the two metrics and its covariant
derivatives up to the order `k` are small, for the connection and the norms of the cylinder. A neck
is a long region with such a metric.

* `Published3.RicciFlow.IsCloseToCylinder g U k ε`: the metric `g` on the region `U` is `ε`-close to
  the round cylinder together with its derivatives up to the order `k`.
-/

namespace Published3.RicciFlow

open Published3.Riemannian

/-- The metric `g` is **`ε`-close to the round cylinder** on the region `U`, together with its
derivatives up to the order `k`: at each point of `U` it is `k` times continuously differentiable,
`|g - g₀| ≤ ε`, and `|∇ʲg| ≤ ε` for `1 ≤ j ≤ k`. Here `g₀` is the metric of the round cylinder, `∇`
its Levi-Civita connection, and the norms are those of `g₀`. As `∇g₀ = 0`, the derivatives of `g`
are those of `g - g₀`.

Original citation: Hamilton, Four-manifolds with positive isotropic curvature.
See more: standard notion (Morgan, Tian, Ricci Flow and the Poincaré Conjecture, arXiv:math/0607607,
Definitions 2.16 and 2.18 (after Hamilton, 1997))
Convention: the metrics are given in the coordinates of the cylinder; the origin, which is no point of the cylinder, does not count. -/
def IsCloseToCylinder {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (U : Set (EuclideanSpace ℝ (Fin n))) (k : ℕ) (ε : ℝ) : Prop :=
  ∀ y ∈ U, y ≠ 0 → ContDiffAt ℝ k g y ∧ ∀ j ≤ k,
    √(tensorNormSq roundCylinder (iteratedCovariantDerivative roundCylinder
      (fun (I : Fin 2 → Fin n) z => (g z - roundCylinder z)
        (EuclideanSpace.single (I 0) 1) (EuclideanSpace.single (I 1) 1)) j) y) ≤ ε

end Published3.RicciFlow
