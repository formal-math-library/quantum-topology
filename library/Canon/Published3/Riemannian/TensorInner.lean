/-
The inner product of covariant tensors that a Riemannian metric induces.
-/
import Canon.Published3.Riemannian.InverseMetric
import Canon.Published3.Riemannian.TensorComponents

/-!
# The inner product of covariant tensors

A Riemannian metric induces an inner product on the covariant tensors at each point, in which the
products of the forms of an orthonormal coframe are orthonormal. In coordinates all indices are
contracted with the inverse metric `g^{ij}`.

* `Published3.Riemannian.tensorInner g S T`: the function `⟨S, T⟩`.
* `Published3.Riemannian.tensorNormSq g S`: the function `|S|²`.
-/

namespace Published3.Riemannian

variable {n m : ℕ}

/-- The pointwise **inner product** of two covariant `m`-tensor fields that the metric `g` induces:
`⟨S, T⟩ = ∑ g^{i₁ j₁} ⋯ g^{iₘ jₘ} S_{i₁…iₘ} T_{j₁…jₘ}`, the sum over all families of indices, with
the inverse metric `g^{ij}`.

See more: standard textbooks
Convention: the metric is given in coordinates, as a function from ℝⁿ to bilinear forms; there is no factor for symmetries, so all components in an orthonormal basis count once; where the metric is degenerate the inverse matrix is 0. -/
noncomputable def tensorInner
    (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (S T : CovariantTensor n m) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ I : Fin m → Fin n, ∑ J : Fin m → Fin n,
    (∏ s, inverseMetric g y (I s) (J s)) * (S I y * T J y)

/-- The pointwise **squared norm** `|S|² = ⟨S, S⟩` of a covariant `m`-tensor field with respect to
the metric `g`.

See more: standard textbooks
Convention: the norm is the one of `tensorInner`, with no factor for symmetries. -/
noncomputable def tensorNormSq
    (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (S : CovariantTensor n m) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  tensorInner g S S y

end Published3.Riemannian
