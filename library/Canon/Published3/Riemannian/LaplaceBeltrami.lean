/-
The Laplace–Beltrami operator and the norm of the gradient on a Riemannian manifold.
-/
import Canon.Published3.Riemannian.Laplacian
import Canon.Published3.Riemannian.ScalarCurvature

/-!
# The Laplace–Beltrami operator of a Riemannian manifold

Let `g` be a Riemannian metric on a manifold `M` of dimension `n` and `f` a real function on `M`.

* `Published3.Riemannian.laplaceBeltrami g f x`: the Laplacian `Δf` at the point `x`.
* `Published3.Riemannian.gradientNormSqAt g f x`: the squared norm `|∇f|²` of the gradient at `x`.

Both are computed in the preferred chart at `x`, and every other chart gives the same numbers.
-/

open scoped Manifold ContDiff
open Bundle

namespace Published3.Riemannian

open _root_.Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The **Laplace–Beltrami operator** of the Riemannian metric `g` on the `n`-manifold `M`, applied
to the function `f`, at the point `x`: the Laplacian `∑ g^{ij} ∇_i ∇_j f` of the coordinate
expression of `f` for the coordinate expression of `g` in the preferred chart at `x`, at the image
of `x`. For a function of class `C²` every chart of the atlas at `x` gives the same number.

See more: standard notion (Laplace–Beltrami operator)
Convention: the sign is that of analysis, Δ = div grad, so that on Euclidean space it is the sum of the second partial derivatives and on a closed manifold its eigenvalues are at most 0; derivatives that do not exist count as 0. -/
noncomputable def laplaceBeltrami
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) (f : M → ℝ) (x : M) : ℝ :=
  laplacian (chartMetric g.inner (chartAt (EuclideanSpace ℝ (Fin n)) x))
    (f ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x).symm) (chartAt (EuclideanSpace ℝ (Fin n)) x x)

/-- The **squared norm of the gradient** `|∇f|²` at the point `x` of a function `f` on a Riemannian
manifold `M` with the metric `g`. It is the value `df(∇f) = g(∇f, ∇f)` of the differential of `f` on
the gradient, in components `∑ g^{ij} ∂_i f ∂_j f`, computed in the preferred chart at `x`. For a
function that is differentiable at `x` every chart of the atlas at `x` gives the same number.

See more: standard notion (norm of the gradient of a function)
Convention: the value is 0 where f is not differentiable. -/
noncomputable def gradientNormSqAt
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) (f : M → ℝ) (x : M) : ℝ :=
  fderiv ℝ (f ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x).symm)
    (chartAt (EuclideanSpace ℝ (Fin n)) x x)
    (gradient (chartMetric g.inner (chartAt (EuclideanSpace ℝ (Fin n)) x))
      (f ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x).symm)
      (chartAt (EuclideanSpace ℝ (Fin n)) x x))

end Published3.Riemannian
