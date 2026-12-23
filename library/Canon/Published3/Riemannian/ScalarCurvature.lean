/-
Gradient, Ricci endomorphism and scalar curvature of a Riemannian metric.
-/
import Canon.Riemannian.Ricci
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Gradient, Ricci endomorphism and scalar curvature

* `Published3.Riemannian.gradient g f x`: the gradient at the point `x` of a real function `f` on a
  Riemannian manifold.

For the curvature a Riemannian metric on an open subset of `ℝⁿ` is given in coordinates by a
function `g : E → E →L[ℝ] E →L[ℝ] ℝ`, as for `Riemannian.christoffel` and `Riemannian.ricci`.

* `Published3.Riemannian.ricciEndomorphism g y v`: the Ricci endomorphism, the Ricci tensor with
  one index raised.
* `Published3.Riemannian.scalarCurvature g y`: the scalar curvature, the trace of the Ricci
  endomorphism.
* `Published3.Riemannian.scalarCurvatureAt g x`: the scalar curvature of a Riemannian manifold at
  the point `x`.
-/

open scoped Manifold ContDiff
open Bundle

namespace Published3.Riemannian

section Gradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M]

/-- The gradient at the point `x` of a real function `f` on a manifold `M` with the Riemannian
metric `g`: the tangent vector `grad f` with `g_x(grad f, w) = df_x(w)` for all tangent vectors `w`
at `x`. The tangent spaces are the space `E` on which `M` is modelled. For a metric written in
coordinates `M` is this space itself; in a basis the gradient has the components
`∇^k f = ∑_l g^{kl} ∂_l f`.

See more: jtz-naturality-mapping-class p.30
Convention: M has no boundary; df is Mathlib's mfderiv, 0 where f is not differentiable; the value is 0 where g is not invertible. -/
noncomputable def gradient (g : M → E →L[ℝ] E →L[ℝ] ℝ) (f : M → ℝ) (x : M) : E :=
  ContinuousLinearMap.inverse (g x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x)

/-- The gradient on a normed space. -/
theorem gradient_eq_inverse (g : E → E →L[ℝ] E →L[ℝ] ℝ) (f : E → ℝ) (y : E) :
    gradient g f y = ContinuousLinearMap.inverse (g y) (fderiv ℝ f y) :=
  congrArg (ContinuousLinearMap.inverse (g y)) mfderiv_eq_fderiv

end Gradient

variable {n : ℕ}

/-- The Ricci endomorphism at `y` of a metric `g` written in coordinates on `ℝⁿ`, applied to `v`:
the vector `Ric♯ v` with `g_y(Ric♯ v, w) = Ric_y(v, w)` for all `w`. In the standard basis it has
the components `R_i^k = ∑_l g^{kl} R_{il}`, the Ricci tensor with one index raised.

See more: Bär, Differential Geometry (lecture notes, Summer Term 2013), Remark 3.3.6 (the Ricci
curvature as a (1,1)-tensor); Viaclovsky, Topics in Riemannian Geometry, (3.37); Nicolaescu,
Lectures on the Geometry of Manifolds
Convention: the linear form raised by g is w ↦ Ric(v, w), given by its values on the standard basis; the sign of Ric is that of Riemannian.ricci, positive on spheres; the value is 0 where g is not invertible. -/
noncomputable def ricciEndomorphism
    (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (y v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearMap.inverse (g y)
    (∑ j : Fin n, Riemannian.ricci g y v (EuclideanSpace.single j 1) •
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))

/-- The scalar curvature at `y` of a metric `g` written in coordinates on `ℝⁿ`: the trace of the
Ricci endomorphism, computed in the standard basis, that is `R = ∑_{i,l} g^{il} R_{il}`.

See more: standard textbooks
Convention: the trace is the full one, without a factor, so the unit sphere of dimension n has R = n (n − 1) and a surface has R = 2 K; the value is 0 where g is not invertible. -/
noncomputable def scalarCurvature
    (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, ricciEndomorphism g y (EuclideanSpace.single i 1) i

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The scalar curvature of the Riemannian metric `g` on the `n`-manifold `M` at the point `x`:
the scalar curvature of the coordinate expression of `g` in the preferred chart at `x`, at the
image of `x`. Every chart of the atlas at `x` gives the same number.

See more: standard textbooks
Convention: it is computed in the preferred chart at the point; the unit sphere has n (n − 1). -/
noncomputable def scalarCurvatureAt
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) (x : M) : ℝ :=
  scalarCurvature (Riemannian.AdmitsCompleteMetricWithCurvatureIn.chartMetric g.inner
      (chartAt (EuclideanSpace ℝ (Fin n)) x))
    (chartAt (EuclideanSpace ℝ (Fin n)) x x)

end Published3.Riemannian
