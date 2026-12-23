/-
Hamilton's star notation for contractions of tensors.
-/
import Canon.Published3.Riemannian.InverseMetric
import Canon.Published3.Riemannian.TensorComponents
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Hamilton's star notation

The covariant derivatives of the curvature tensor of a Ricci flow satisfy evolution equations whose
terms of lower order matter only up to their form: they are linear combinations of contractions of a
product of two tensors `A` and `B`, for which Hamilton writes `A * B`. In local coordinates on `ℝⁿ`:

* `Published3.Riemannian.tensorProduct A B`: the tensor product `A ⊗ B`;
* `Published3.Riemannian.contraction g σ A`: the tensor formed from `A` by the contraction of pairs
  of indices with `g^{ij}`;
* `Published3.Riemannian.IsContractionOf g A C`: `C` is a linear combination of such tensors;
* `Published3.Riemannian.IsStarProduct g A B C`: `C` is of the form `A * B`.

In the last two the metric and the tensors may depend on a parameter, such as the time of a flow;
the coefficients of the linear combination do not.
-/

namespace Published3.Riemannian

variable {n : ℕ}

/-- The **tensor product** `A ⊗ B` of a covariant `a`-tensor field and a covariant `b`-tensor field
in local coordinates, with the components `(A ⊗ B)_{i₁…iₐj₁…j_b} = A_{i₁…iₐ} B_{j₁…j_b}`.

See more: standard textbooks -/
def tensorProduct {a b : ℕ} (A : CovariantTensor n a) (B : CovariantTensor n b) :
    CovariantTensor n (a + b) := fun I y =>
  A (fun s => I (Fin.castAdd b s)) y * B (fun s => I (Fin.natAdd a s)) y

/-- A **contraction** of the covariant `m`-tensor field `A` by the metric `g`. The bijection `σ`
says what becomes of each index of `A`: one of the `k` indices of the result, or the first or the
second member of one of `r` pairs. The result has the components `∑ g^{p₁q₁} ⋯ g^{pᵣqᵣ} A_{…}`, the
sum over all values of the indices `p₁, q₁, …, pᵣ, qᵣ` in the pairs.

See more: standard notion (contraction of a tensor with respect to a metric)
Convention: the metric is given in coordinates, as a function from ℝⁿ to bilinear forms; at a point where it is degenerate the matrix g^{ij} is 0. -/
noncomputable def contraction
    (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    {m k r : ℕ} (σ : Fin m ≃ Fin k ⊕ Fin r ⊕ Fin r) (A : CovariantTensor n m) :
    CovariantTensor n k := fun I y =>
  ∑ p : Fin r → Fin n, ∑ q : Fin r → Fin n,
    (∏ s, inverseMetric g y (p s) (q s)) * A (fun i => Sum.elim I (Sum.elim p q) (σ i)) y

/-- The tensor `C` is **formed from `A` by contraction**: it is a linear combination, with constant
coefficients, of contractions of `A` by the metric `g`, the indices in any order. In Hamilton's star
notation these are the terms that are linear in `A`. The metrics `g t` and the tensors `A t`, `C t`
may depend on a parameter `t`, such as the time of a flow; then the same linear combination serves
for all `t`.

Original citation: Hamilton, Three-manifolds with positive Ricci curvature.
See more: standard notion (Topping, Lectures on the Ricci flow, §2.1 (after Hamilton, 1982); Conrad, Tensor
products II)
Convention: a single metric is the case of a one-point set of parameters; the coefficients depend neither on the point nor on the parameter, and the number of contracted pairs may be zero. -/
def IsContractionOf {T : Type*}
    (g : T → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    {m k : ℕ} (A : T → CovariantTensor n m) (C : T → CovariantTensor n k) : Prop :=
  C ∈ Submodule.span ℝ {B | ∃ (r : ℕ) (σ : Fin m ≃ Fin k ⊕ Fin r ⊕ Fin r),
    B = fun t => contraction (g t) σ (A t)}

/-- **Hamilton's star notation**: the tensor `C` is of the form `A * B`, a linear combination of
tensors formed from `A ⊗ B` by contraction with the inverse metric `g^{ij}`. The metrics and the
tensors may depend on a parameter `t`, such as the time of a flow; the coefficients of the linear
combination do not.

Original citation: Hamilton, Three-manifolds with positive Ricci curvature.
See more: standard notion (Topping, Lectures on the Ricci flow, §2.1 (after Hamilton, 1982); Conrad, Tensor
products II)
Convention: the coefficients depend neither on the point nor on the parameter, and the number of contracted pairs may be zero. -/
def IsStarProduct {T : Type*}
    (g : T → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    {a b k : ℕ} (A : T → CovariantTensor n a) (B : T → CovariantTensor n b)
    (C : T → CovariantTensor n k) : Prop :=
  IsContractionOf g (fun t => tensorProduct (A t) (B t)) C

end Published3.Riemannian
