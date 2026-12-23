/-
The norm of covariant tensors that a Riemannian metric induces.
-/
import Canon.Published3.Riemannian.TensorInner

/-!
# The norm of a covariant tensor

* `Published3.Riemannian.tensorNorm g S`: the function `|S|`, the square root of `⟨S, S⟩`.
-/

namespace Published3.Riemannian

/-- The pointwise **norm** `|S| = √⟨S, S⟩` of a covariant `m`-tensor field with respect to the
metric `g`, in local coordinates.

See more: standard textbooks
Convention: the inner product is `tensorInner`, with no factor for symmetries, so the metric itself has the norm √n; where ⟨S, S⟩ is negative, which does not happen for a Riemannian metric, the value is 0. -/
noncomputable def tensorNorm {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (S : CovariantTensor n m) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  √(tensorNormSq g S y)

end Published3.Riemannian
