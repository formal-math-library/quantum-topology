/-
The tensor of the gradient shrinking solitons of the Ricci flow.
-/
import Canon.Published3.Riemannian.Hessian
import Canon.Riemannian.Ricci

/-!
# The tensor `Ric + ∇²f − g/(2τ)`

A Riemannian metric on an open subset of `ℝⁿ` is given in coordinates by a function `g` from `ℝⁿ` to
bilinear forms, as for `Riemannian.ricci`.

* `Published3.Riemannian.shrinkingSolitonTensor g f τ y`: the bilinear form `Ric + ∇²f − g/(2τ)` at
  the point `y`. The metric `g` with the potential `f` is a gradient shrinking soliton at the scale
  `τ` when it vanishes everywhere, and the square of its norm appears in Perelman's formula for the
  derivative of the entropy `W`.
-/

namespace Published3.Riemannian

variable {n : ℕ}

/-- The **tensor of the gradient shrinking solitons** at the point `y`, for a metric `g` written in
coordinates on `ℝⁿ`, a function `f` and a scale `τ`: the bilinear form
`R_ij + ∇_i∇_j f − g_ij / (2τ)`. It vanishes everywhere exactly when `g` is a gradient shrinking
soliton with the potential `f` at the scale `τ`.

See more: G. Perelman, The entropy formula for the Ricci flow and its geometric applications, (3.4)
Convention: the Ricci tensor is positive on round spheres; `g` and `f` are given in coordinates, and `τ` is any real number, positive in the source; at `τ = 0` the last term is `0`. -/
noncomputable def shrinkingSolitonTensor
    (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (τ : ℝ) (y v w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  _root_.Riemannian.ricci g y v w + hessian g f y v w - g y v w / (2 * τ)

end Published3.Riemannian
