/-
The traceless part of the Ricci tensor.
-/
import Canon.Published3.Riemannian.ScalarCurvature
import Canon.Published3.Riemannian.TensorInner
import Canon.Published3.Riemannian.TwoTensor

/-!
# The traceless Ricci tensor

For a Riemannian metric `g` written in coordinates on `ℝⁿ`, with Ricci tensor `Ric` and scalar
curvature `R`:

* `Published3.Riemannian.tracelessRicci g`: the tensor `Ric − (R/n) g`, which has trace zero and
  vanishes exactly for the Einstein metrics.
* `Published3.Riemannian.tracelessRicciNormSq g`: its squared norm, as a function on `ℝⁿ`.
-/

namespace Published3.Riemannian

variable {n : ℕ}

/-- The **traceless Ricci tensor** of a metric `g` written in coordinates on `ℝⁿ`: the covariant
two-tensor `Ric − (R/n) g`, with the components `R_jk − (R/n) g_jk`, where `R` is the scalar
curvature.

See more: standard textbooks
Convention: Ric and R are positive on spheres. -/
noncomputable def tracelessRicci
    (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) : CovariantTensor n 2 :=
  fun I y => ricciComponents g I y -
    scalarCurvature g y / n * g y (EuclideanSpace.single (I 0) 1) (EuclideanSpace.single (I 1) 1)

/-- The squared norm `|Ric − (R/n) g|²` of the traceless Ricci tensor of the metric `g`, as a
function on `ℝⁿ`.

See more: standard textbooks
Convention: the norm is that of `tensorNormSq`, the sum of the squares of all n² components in an orthonormal basis. -/
noncomputable def tracelessRicciNormSq
    (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  tensorNormSq g (tracelessRicci g) y

end Published3.Riemannian
