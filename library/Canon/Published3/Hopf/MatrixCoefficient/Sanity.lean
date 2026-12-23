import Canon.Published3.Hopf.MatrixCoefficient
import Canon.Lemmas.Hopf.Representation
import Canon.RepresentationTheory.QuantumGroup.Forms.RankOne
import Canon.RepresentationTheory.QuantumGroup.Forms.StandardRep
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Tests for matrix coefficients

In a basis the matrix coefficients are the entries of the matrices of the representation, and the
coefficient of a product is given by the product of matrices.  For a bialgebra the coefficients of a
tensor product of representations are the convolution products of those of the factors.

The four coefficients `t i j` of the standard representation of `U_q(sl₂)` are computed on the
generators `E`, `F`, `K`.  They satisfy `t 0 0 * t 1 1 - q • t 0 1 * t 1 0 = ε` for the convolution:
the quantum determinant is one.
-/

namespace Published3.MatrixCoefficientSanity

open TensorProduct

section General

variable {k A V W : Type*} [CommRing k] [Ring A] [Algebra k A] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- Value. The matrix coefficient of `f` and `v` at `a` is `f (a v)`. -/
theorem matrixCoefficient_apply (ρ : A →ₐ[k] Module.End k V) (f : Module.Dual k V) (v : V) (a : A) :
    matrixCoefficient ρ f v a = f (ρ a v) :=
  rfl

/-- Value. At the unit the matrix coefficient is the value of the linear form at the vector. -/
theorem matrixCoefficient_one (ρ : A →ₐ[k] Module.End k V) (f : Module.Dual k V) (v : V) :
    matrixCoefficient ρ f v 1 = f v := by
  rw [matrixCoefficient_apply, map_one, Module.End.one_apply]

/-- Value. In a basis the matrix coefficients are the entries of the matrices by which the algebra
acts. -/
theorem matrixCoefficient_basis {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k V)
    (ρ : A →ₐ[k] Module.End k V) (i j : ι) (a : A) :
    matrixCoefficient ρ (b.coord i) (b j) a = LinearMap.toMatrix b b (ρ a) i j := by
  rw [LinearMap.toMatrix_apply]
  rfl

/-- Property. The matrix coefficients of a product are given by the product of matrices. -/
theorem matrixCoefficient_mul {ι : Type*} [Fintype ι] (b : Module.Basis ι k V)
    (ρ : A →ₐ[k] Module.End k V) (f : Module.Dual k V) (v : V) (a a' : A) :
    matrixCoefficient ρ f v (a * a') =
      ∑ i, matrixCoefficient ρ f (b i) a * matrixCoefficient ρ (b.coord i) v a' := by
  simp only [matrixCoefficient_apply]
  rw [map_mul, Module.End.mul_apply]
  conv_lhs => rw [← b.sum_repr (ρ a' v)]
  simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end General

section Bialgebra

variable {k A V W : Type*} [CommRing k] [Ring A] [Bialgebra k A] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- Property. The matrix coefficients of the tensor product of two representations are the
convolution products of the matrix coefficients of the factors. -/
theorem matrixCoefficient_tensorRep (ρ : A →ₐ[k] Module.End k V) (σ : A →ₐ[k] Module.End k W)
    (f : Module.Dual k V) (g : Module.Dual k W) (v : V) (w : W) (a : A) :
    matrixCoefficient (Hopf.tensorRep ρ σ) (TensorProduct.dualDistrib k V W (f ⊗ₜ g)) (v ⊗ₜ w) a =
      LinearMap.mul' k k (TensorProduct.map (matrixCoefficient ρ f v) (matrixCoefficient σ g w)
        (Coalgebra.comul a)) := by
  rw [matrixCoefficient_apply, Hopf.tensorRep_eq_extTensorRep]
  induction Coalgebra.comul (R := k) a using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | tmul x y => rfl

end Bialgebra

section QuantumSl2

open QuantumGroup

universe u

variable {k : Type u} [CommRing k] (q : kˣ)

/-- The matrix coefficient of the standard representation of `U_q(sl₂)` at row `i` and column
`j`. -/
noncomputable abbrev t (i j : Fin 2) : Module.Dual k (Uqsl2 q) :=
  matrixCoefficient (Uqsl2.standardRep q) (LinearMap.proj i) (Pi.single j 1)

/-- Value. On a generator of `U_q(sl₂)` the coefficient `t i j` is the entry of its matrix: `t 0 1`
is one at `E`, `t 1 0` is one at `F`, and `t 0 0`, `t 1 1` are `q`, `q⁻¹` at `K`. -/
theorem matrixCoefficient_standardRep_gen (g : Gen Unit) (i j : Fin 2) :
    t q i j (UqAt.gen _ 1 q g) = Uqsl2.standardMatrix q g i j := by
  have h (v : Fin 2 → k) : Uqsl2.standardRep q (UqAt.gen _ 1 q g) v =
      (Uqsl2.standardMatrix q g).mulVec v := by
    simp [Uqsl2.standardRep, UqAt.gen, RingQuot.liftAlgHom_mkAlgHom_apply]
  rw [matrixCoefficient_apply, h, Matrix.mulVec_single_one]
  rfl

/-- If `U_q(sl₂)` acts on `V` and on the vectors `x`, `y` of `V` as on the standard basis of the
standard representation, then `x ⊗ y - q y ⊗ x` is invariant. -/
theorem tensorRep_antisymmetric {V : Type*} [AddCommGroup V] [Module k V]
    (ρ : Uqsl2 q →ₐ[k] Module.End k V) {x y : V}
    (Ex : ρ (UqAt.gen _ 1 q (.E ())) x = 0) (Ey : ρ (UqAt.gen _ 1 q (.E ())) y = x)
    (Fx : ρ (UqAt.gen _ 1 q (.F ())) x = y) (Fy : ρ (UqAt.gen _ 1 q (.F ())) y = 0)
    (Kx : ρ (UqAt.gen _ 1 q (.K ())) x = (q : k) • x)
    (Ky : ρ (UqAt.gen _ 1 q (.K ())) y = ((q⁻¹ : kˣ) : k) • y)
    (Lx : ρ (UqAt.gen _ 1 q (.Kinv ())) x = ((q⁻¹ : kˣ) : k) • x)
    (Ly : ρ (UqAt.gen _ 1 q (.Kinv ())) y = (q : k) • y) (u : Uqsl2 q) :
    Hopf.tensorRep ρ ρ u (x ⊗ₜ y - (q : k) • y ⊗ₜ x) =
      Coalgebra.counit (R := k) u • (x ⊗ₜ y - (q : k) • y ⊗ₜ[k] x) := by
  obtain ⟨u, rfl⟩ := RingQuot.mkAlgHom_surjective k _ u
  induction u using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, Bialgebra.counit_algebraMap]
    rfl
  | grade1 g =>
    have hΔ : Coalgebra.comul (R := k) (UqAt.gen (.of fun _ _ => 2 : Matrix Unit Unit ℤ) 1 q g) =
      RankOneHopf.comulGen _ 1 q g := RankOneHopf.comulAlgHom_gen g
    have hε : Coalgebra.counit (R := k) (UqAt.gen (.of fun _ _ => 2 : Matrix Unit Unit ℤ) 1 q g) =
      RankOneHopf.counitGen g := RankOneHopf.counitAlgHom_gen g
    change Hopf.tensorRep ρ ρ (UqAt.gen _ 1 q g) _ = Coalgebra.counit (UqAt.gen _ 1 q g) • _
    rw [Hopf.tensorRep_eq_extTensorRep, hΔ, hε]
    cases g <;>
    simp [RankOneHopf.comulGen, RankOneHopf.counitGen, Hopf.extTensorRep_tmul, Ex, Ey, Fx, Fy, Kx,
      Ky, Lx, Ly, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
  | add a b ha hb =>
    rw [map_add, map_add, LinearMap.add_apply, ha, hb, map_add, add_smul]
  | mul a b ha hb =>
    rw [map_mul, map_mul, Module.End.mul_apply, hb, map_smul, ha, smul_smul, Bialgebra.counit_mul,
      mul_comm]

/-- Property. The quantum determinant of the coefficients of the standard representation is one:
`t 0 0 * t 1 1 - q • t 0 1 * t 1 0 = ε` for the convolution products. -/
theorem matrixCoefficient_standardRep_det (u : Uqsl2 q) :
    LinearMap.mul' k k (TensorProduct.map (t q 0 0) (t q 1 1) (Coalgebra.comul u)) -
        q * LinearMap.mul' k k (TensorProduct.map (t q 0 1) (t q 1 0) (Coalgebra.comul u)) =
      Coalgebra.counit (R := k) u := by
  have h (g : Gen Unit) (j : Fin 2) : Uqsl2.standardRep q (UqAt.gen _ 1 q g) (Pi.single j 1) =
      (Uqsl2.standardMatrix q g).col j := by
    simp [Uqsl2.standardRep, UqAt.gen, RingQuot.liftAlgHom_mkAlgHom_apply]
  have e : ∀ g : Gen Unit, ∀ j i : Fin 2, (Uqsl2.standardMatrix q g).col j i =
    Uqsl2.standardMatrix q g i j := fun _ _ _ => rfl
  have key := congrArg (TensorProduct.dualDistrib k (Fin 2 → k) (Fin 2 → k)
    (LinearMap.proj 0 ⊗ₜ LinearMap.proj 1)) (tensorRep_antisymmetric q (Uqsl2.standardRep q)
      (x := Pi.single 0 1) (y := Pi.single 1 1)
      (by rw [h]; ext i; rw [e]; fin_cases i <;> simp [Uqsl2.standardMatrix])
      (by rw [h]; ext i; rw [e]; fin_cases i <;> simp [Uqsl2.standardMatrix])
      (by rw [h]; ext i; rw [e]; fin_cases i <;> simp [Uqsl2.standardMatrix])
      (by rw [h]; ext i; rw [e]; fin_cases i <;> simp [Uqsl2.standardMatrix])
      (by rw [h]; ext i; rw [e]; fin_cases i <;> simp [Uqsl2.standardMatrix])
      (by rw [h]; ext i; rw [e]; fin_cases i <;> simp [Uqsl2.standardMatrix])
      (by rw [h]; ext i; rw [e]; fin_cases i <;> simp [Uqsl2.standardMatrix])
      (by rw [h]; ext i; rw [e]; fin_cases i <;> simp [Uqsl2.standardMatrix]) u)
  rw [← matrixCoefficient_tensorRep, ← matrixCoefficient_tensorRep, matrixCoefficient_apply,
    matrixCoefficient_apply]
  simpa using key

end QuantumSl2

end Published3.MatrixCoefficientSanity
