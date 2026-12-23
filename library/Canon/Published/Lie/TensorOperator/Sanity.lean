import Canon.Lemmas.Lie.ClassicalRMatrix.TensorOperator
import Canon.Lie.Casimir.Sanity
import Canon.Published.Lie.TensorOperator
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Tests for the endomorphism of a tensor

For two forms on `ℚ²` the tensor of two vectors of the standard basis gives a matrix unit. For a
perfect form the map from tensors to endomorphisms is bijective, the Casimir tensor `Ω`
gives the identity, the tensor of an endomorphism `f` is `(1 ⊗ f)(Ω)`, and exchanging the factors
of the tensor gives the adjoint endomorphism.
-/

namespace Published.Lie

namespace TensorOperatorSanity

open TensorProduct

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- The endomorphism of `a ⊗ b` is `x ↦ B(a, x) b`. -/
theorem tensorOperator_tmul (B : LinearMap.BilinForm K V) (a b x : V) :
    tensorOperator B (a ⊗ₜ b) x = B a x • b := by
  simp [tensorOperator]

/-- The value of the endomorphism of `r` at `x` is the contraction of the first factor of `r` with
the form `B(·, x)`. -/
theorem tensorOperator_apply (B : LinearMap.BilinForm K V) (r : V ⊗[K] V) (x : V) :
    tensorOperator B r x = TensorProduct.lid K V ((B.flip x).rTensor V r) := by
  induction r with
  | zero => simp
  | tmul a b => simp [tensorOperator_tmul]
  | add r s hr hs => rw [map_add, LinearMap.add_apply, hr, hs, map_add, map_add]

/-- For the dot product on `ℚ²` the tensor of the two vectors of the standard basis is the matrix
unit with its entry `1` in the second row and the first column. -/
theorem toMatrix_tensorOperator_dotProduct :
    (tensorOperator (Matrix.toBilin' (1 : Matrix (Fin 2) (Fin 2) ℚ))
      (Pi.single 0 1 ⊗ₜ Pi.single 1 1)).toMatrix' = !![0, 0; 1, 0] := by
  ext i j
  rw [LinearMap.toMatrix'_apply, tensorOperator_tmul]
  fin_cases i <;> fin_cases j <;> simp [Matrix.toBilin'_apply]

/-- The vector of the tensor is the first argument of the form: for the alternating form `x₀ y₁ -
x₁ y₀` on `ℚ²` and the first vector `e₀` of the standard basis, `e₀ ⊗ e₀` sends `e₁` to `e₀`. -/
theorem toMatrix_tensorOperator_alternating :
    (tensorOperator (Matrix.toBilin' (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℚ))
      (Pi.single 0 1 ⊗ₜ Pi.single 0 1)).toMatrix' = !![0, 1; 0, 0] := by
  ext i j
  rw [LinearMap.toMatrix'_apply, tensorOperator_tmul]
  fin_cases i <;> fin_cases j <;> simp [Matrix.toBilin'_apply]

/-- Exchanging the factors of the tensor gives the adjoint endomorphism, for a symmetric form. -/
theorem apply_tensorOperator_comm (B : LinearMap.BilinForm K V) (hB : B.IsSymm) (r : V ⊗[K] V)
    (x y : V) :
    B (tensorOperator B r x) y = B x (tensorOperator B (TensorProduct.comm K V V r) y) := by
  induction r with
  | zero => simp
  | tmul a b =>
    simp only [TensorProduct.comm_tmul, tensorOperator_tmul, map_smul, LinearMap.smul_apply,
      smul_eq_mul, hB.eq x a]
    ring
  | add r s hr hs => simp only [map_add, LinearMap.add_apply, hr, hs]

/-- Two forms can give different endomorphisms: on a line the tensor `1 ⊗ 1` and the form `c x y`
give the multiplication by `c`. -/
theorem tensorOperator_line (c x : K) :
    tensorOperator (c • LinearMap.mul K K) (1 ⊗ₜ 1) x = c * x := by
  simp [tensorOperator_tmul]

variable [Module.Finite K V] [Module.Projective K V]

/-- The Casimir tensor of a perfect form gives the identity. -/
theorem tensorOperator_casimirTensor (B : LinearMap.BilinForm K V) (hB : Function.Bijective B) :
    tensorOperator B (LieAlgebra.casimirTensor B) = 1 :=
  LinearMap.ext fun x => by
    rw [tensorOperator_apply, LieAlgebra.contract_fst_casimirTensor B hB, Module.End.one_apply]

/-- An endomorphism `f` is given by the tensor `(1 ⊗ f)(Ω)`, where `Ω` is the Casimir tensor of a
perfect form. -/
theorem tensorOperator_lTensor_casimirTensor (B : LinearMap.BilinForm K V)
    (hB : Function.Bijective B) (f : Module.End K V) :
    tensorOperator B (f.lTensor V (LieAlgebra.casimirTensor B)) = f := by
  have h (r : V ⊗[K] V) : tensorOperator B (f.lTensor V r) = f * tensorOperator B r := by
    refine LinearMap.ext fun x => ?_
    induction r with
    | zero => simp
    | tmul a b => simp [tensorOperator_tmul]
    | add r s hr hs => simp only [map_add, LinearMap.add_apply, hr, hs, mul_add]
  rw [h, tensorOperator_casimirTensor B hB, mul_one]

/-- For a perfect form the tensors correspond one to one to the endomorphisms. -/
theorem bijective_tensorOperator (B : LinearMap.BilinForm K V) (hB : Function.Bijective B) :
    Function.Bijective (tensorOperator B) :=
  ((LinearEquiv.ofBijective B hB).rTensor V ≪≫ₗ dualTensorHomEquiv K V V).bijective

/-- Over a field it is the map `LinearMap.BilinForm.tensorOperator`. -/
theorem tensorOperator_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) : tensorOperator B = B.tensorOperator :=
  rfl

end TensorOperatorSanity

end Published.Lie
