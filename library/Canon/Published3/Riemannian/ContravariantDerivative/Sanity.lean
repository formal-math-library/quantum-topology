/-
Tests for the covariant derivative of contravariant two-tensors.
-/
import Canon.Lemmas.Riemannian.Coordinate.MetricCompatibility
import Canon.Published3.Riemannian.ContravariantDerivative
import Canon.Published3.Riemannian.InverseMetric
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for the covariant derivative of contravariant two-tensors

* The product rule `∇_u (X ⊗ Y) = ∇_u X ⊗ Y + X ⊗ ∇_u Y` for vector fields `X`, `Y`.
* The inverse of a Riemannian metric is parallel for the Levi-Civita connection.
* A connection of the plane with torsion, and a tensor that is not symmetric, show which slots the
  symbols act on.
-/

namespace Published3.Riemannian.ContravariantDerivativeSanity

open _root_.Riemannian.Coord

variable {n : ℕ}

/-- The product rule: `∇_u (X ⊗ Y) = ∇_u X ⊗ Y + X ⊗ ∇_u Y`. -/
theorem contravariantDerivative_vecMulVec
    {Γ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n)} {X Y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin n)} (hX : DifferentiableAt ℝ X y) (hY : DifferentiableAt ℝ Y y)
    (u : EuclideanSpace ℝ (Fin n)) :
    contravariantDerivative (fun z a b => Γ z a b) (fun z => Matrix.vecMulVec (X z) (Y z)) y u =
      Matrix.vecMulVec (fderiv ℝ X y u + Γ y u (X y)) (Y y) +
        Matrix.vecMulVec (X y) (fderiv ℝ Y y u + Γ y u (Y y)) := by
  have hp : ∀ {Z : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}, DifferentiableAt ℝ Z y →
      ∀ b, HasFDerivAt (fun z => Z z b) ((EuclideanSpace.proj b).comp (fderiv ℝ Z y)) y :=
    fun hZ b => (EuclideanSpace.proj (𝕜 := ℝ) b).hasFDerivAt.comp y hZ.hasFDerivAt
  have hs : ∀ (Z : EuclideanSpace ℝ (Fin n)) b,
      ∑ d, Γ y u (EuclideanSpace.single d 1) b * Z d = Γ y u Z b := fun Z b => by
    have hZ : Z = ∑ d, Z d • EuclideanSpace.single d (1 : ℝ) := by
      ext k
      simp [Pi.single_apply]
    conv_rhs => rw [hZ]
    simp [mul_comm]
  ext b c
  have h1 : ∑ d, Γ y u (EuclideanSpace.single d 1) b * (X y d * Y y c) =
      Γ y u (X y) b * Y y c := by
    rw [← hs, Finset.sum_mul]
    exact Finset.sum_congr rfl fun d _ => (mul_assoc _ _ _).symm
  have h2 : ∑ d, Γ y u (EuclideanSpace.single d 1) c * (X y b * Y y d) =
      X y b * Γ y u (Y y) c := by
    rw [← hs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => mul_left_comm _ _ _
  have h3 : fderiv ℝ (fun z => X z b * Y z c) y u =
      X y b * fderiv ℝ Y y u c + Y y c * fderiv ℝ X y u b :=
    congrArg (· u) ((hp hX b).mul (hp hY c)).fderiv
  simp only [contravariantDerivative, Matrix.of_apply, Matrix.vecMulVec_apply, Matrix.add_apply,
    h1, h2, h3, PiLp.add_apply]
  ring

/-- The inverse of a Riemannian metric is parallel. -/
theorem contravariantDerivative_inverseMetric
    {g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}
    (hg : _root_.Riemannian.IsMetricOn g U) (hy : y ∈ U) (u : EuclideanSpace ℝ (Fin n)) :
    contravariantDerivative (_root_.Riemannian.christoffel g) (inverseMetric g) y u = 0 := by
  have hΓ : ∀ b d, _root_.Riemannian.christoffel g y u (EuclideanSpace.single d 1) b =
      ∑ i, u i * gamma g b i d y := fun b d => by
    change _root_.Riemannian.christoffelCLM g y u _ b = _
    conv_lhs => rw [← sum_smul_vec u]
    simp [gamma]
  ext b c
  simp only [contravariantDerivative, Matrix.of_apply, hΓ]
  have h1 : fderiv ℝ (fun z => inverseMetric g z b c) y u =
      ∑ i, u i * (-∑ m, gamma g b i m y * ginv g m c y - ∑ m, gamma g c i m y * ginv g b m y) :=
    (fderiv_apply_eq_sum (ginv g b c) y u).trans
      (Finset.sum_congr rfl fun i _ => congrArg (u i * ·) (pd_ginv hg hy i b c))
  have h2 : ∀ (A : Fin n → Fin n → ℝ) (B : Fin n → ℝ),
      ∑ d, (∑ i, u i * A i d) * B d = ∑ i, u i * ∑ d, A i d * B d := fun A B => by
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  rw [h1, h2, h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  change u i * (-∑ m, gamma g b i m y * ginv g m c y - ∑ m, gamma g c i m y * ginv g b m y) +
    u i * ∑ m, gamma g b i m y * ginv g m c y + u i * ∑ m, gamma g c i m y * ginv g b m y = 0
  ring

/-- For the connection of the plane with `∇₀ ∂₁ = ∂₀` and all other derivatives of the coordinate
fields zero, the tensor `∂₁ ⊗ ∂₀` has the derivative `∂₀ ⊗ ∂₀` in the direction `0` and the
derivative zero in the direction `1`. -/
theorem contravariantDerivative_torsion (y : EuclideanSpace ℝ (Fin 2)) :
    contravariantDerivative (fun _ u v => (u 0 * v 1) • EuclideanSpace.single 0 1)
        (fun _ => !![0, 0; 1, 0]) y (EuclideanSpace.single 0 1) = !![1, 0; 0, 0] ∧
      contravariantDerivative (fun _ u v => (u 0 * v 1) • EuclideanSpace.single 0 1)
        (fun _ => !![0, 0; 1, 0]) y (EuclideanSpace.single 1 1) = 0 := by
  constructor <;> ext b c <;> fin_cases b <;> fin_cases c <;> simp [contravariantDerivative]

end Published3.Riemannian.ContravariantDerivativeSanity
