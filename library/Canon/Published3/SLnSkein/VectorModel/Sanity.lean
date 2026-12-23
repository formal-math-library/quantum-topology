/-
Tests for the braiding of the vector representation of quantum sl_n.
-/
import Canon.Published3.SLnSkein.VectorModel
import Canon.CategoryTheory.Monoidal.YangBaxterEquation
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Tests for the braiding of the vector representation of quantum `sl_n`
-/

namespace Published3.SLnVector.VectorModelSanity

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe u

variable {R : Type u} [CommRing R] {n : ℕ}

/-- The basis `e_i ⊗ e_j` of the square of the vector representation. -/
noncomputable def squareBasis (R : Type u) [CommRing R] (n : ℕ) :
    Module.Basis (Fin n × Fin n) R ((Fin n → R) ⊗[R] (Fin n → R)) :=
  (Pi.basisFun R (Fin n)).tensorProduct (Pi.basisFun R (Fin n))

/-- The basis `e_i ⊗ (e_j ⊗ e_k)` of the cube of the vector representation. -/
noncomputable def cubeBasis (R : Type u) [CommRing R] (n : ℕ) :
    Module.Basis (Fin n × Fin n × Fin n) R ((Fin n → R) ⊗[R] ((Fin n → R) ⊗[R] (Fin n → R))) :=
  (Pi.basisFun R (Fin n)).tensorProduct (squareBasis R n)

/-- The crossings of a strand braiding as morphisms of modules. -/
noncomputable def crossingHom {S : Type*} (B : StrandBraiding R S n) (a b : S) :
    ModuleCat.of R (Fin n → R) ⊗ ModuleCat.of R (Fin n → R) ⟶
      ModuleCat.of R (Fin n → R) ⊗ ModuleCat.of R (Fin n → R) :=
  ModuleCat.ofHom (Matrix.toLin (squareBasis R n) (squareBasis R n) (B.crossing a b).val)

private theorem cubeBasis_apply (i : Fin n) (x : Fin n × Fin n) :
    cubeBasis R n (i, x) = Pi.basisFun R (Fin n) i ⊗ₜ squareBasis R n x :=
  Module.Basis.tensorProduct_apply _ _ _ _

private theorem squareBasis_apply (i j : Fin n) :
    squareBasis R n (i, j) = Pi.basisFun R (Fin n) i ⊗ₜ Pi.basisFun R (Fin n) j :=
  Module.Basis.tensorProduct_apply _ _ _ _

private theorem toLin_leg23 (A : Matrix (Fin n × Fin n) (Fin n × Fin n) R) :
    Matrix.toLin (cubeBasis R n) (cubeBasis R n) (QuantumGroup.leg23 A) =
      LinearMap.lTensor (Fin n → R) (Matrix.toLin (squareBasis R n) (squareBasis R n) A) := by
  refine (cubeBasis R n).ext ?_
  rintro ⟨i, x⟩
  rw [Matrix.toLin_self, cubeBasis_apply, LinearMap.lTensor_tmul, Matrix.toLin_self,
    TensorProduct.tmul_sum, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [QuantumGroup.leg23, Matrix.of_apply, if_pos rfl, cubeBasis_apply, TensorProduct.tmul_smul]
  · intro j _ hj
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [QuantumGroup.leg23, Matrix.of_apply, if_neg hj, zero_smul]
  · simp

private theorem toLin_leg12 (A : Matrix (Fin n × Fin n) (Fin n × Fin n) R) :
    Matrix.toLin (cubeBasis R n) (cubeBasis R n) (QuantumGroup.leg12 A) =
      (TensorProduct.assoc R _ _ _).toLinearMap ∘ₗ
        LinearMap.rTensor (Fin n → R) (Matrix.toLin (squareBasis R n) (squareBasis R n) A) ∘ₗ
          (TensorProduct.assoc R _ _ _).symm.toLinearMap := by
  refine (cubeBasis R n).ext ?_
  rintro ⟨i, j, k⟩
  rw [Matrix.toLin_self, cubeBasis_apply, squareBasis_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul,
    LinearMap.rTensor_tmul, ← squareBasis_apply, Matrix.toLin_self, TensorProduct.sum_tmul,
    map_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← TensorProduct.smul_tmul', map_smul, squareBasis_apply, TensorProduct.assoc_tmul,
    ← squareBasis_apply, ← cubeBasis_apply, Finset.sum_eq_single k]
  · rw [QuantumGroup.leg12, Matrix.of_apply, if_pos rfl]
  · intro w _ hw
    rw [QuantumGroup.leg12, Matrix.of_apply, if_neg hw, zero_smul]
  · simp

/-- The field `yangBaxter` is the Yang–Baxter equation of the library for the crossings of all
letters. -/
theorem yangBaxterEquation {S : Type*} (B : StrandBraiding R S n) :
    YangBaxterEquation (fun _ : S => ModuleCat.of R (Fin n → R)) (crossingHom B) := by
  intro a b c
  have h := congrArg (fun M : (Matrix (Fin n × Fin n × Fin n) (Fin n × Fin n × Fin n) R)ˣ =>
    Matrix.toLin (cubeBasis R n) (cubeBasis R n) M.val) (B.yangBaxter a b c)
  simp only [Units.val_mul, onFirst_val, onLast_val, Matrix.toLin_mul (cubeBasis R n) (cubeBasis R n)
    (cubeBasis R n), toLin_leg12, toLin_leg23] at h
  exact ModuleCat.hom_ext h

/-- The exchange `(x, y) ↦ (x, x + y)` of the basis vectors is not the crossing of a braiding. -/
theorem not_exists_crossing : ¬ ∃ B : StrandBraiding ℤ Unit 2, (B.crossing () ()).val =
    Matrix.of fun p q => if p = (q.1, q.1 + q.2) then 1 else 0 := by
  rintro ⟨B, hB⟩
  have h := congrArg Units.val (B.yangBaxter () () ())
  simp only [Units.val_mul, onFirst_val, onLast_val, hB] at h
  have h1 := congrFun (congrFun h (1, 0, 1)) (1, 0, 0)
  revert h1
  decide

/-- The twist is the value of a curl: a strand crosses itself between a cup and a cap. -/
theorem twist_eq_curl (v : Rˣ) (b : Bool) (i m : Fin n) :
    ∑ l, ∑ k, ∑ j, cap v n (l, k) * ((vectorBraiding v n).crossing b b).val (m, l) (i, j) *
      cup v n (j, k) = if m = i then ((vectorBraiding v n).twist b : R) else 0 :=
  sum_cap_mul_crossing_mul_cup v b i m

/-- For `n = 2` and `q^(1/4) = 2` the twist is `-q^(3/2) = -64`, and the crossing of two strands
with the state `0` is `q^(1/2) = 4`. -/
theorem two_values :
    ((vectorBraiding (Units.mk0 (2 : ℚ) two_ne_zero) 2).twist true : ℚ) = -64 ∧
      ((vectorBraiding (Units.mk0 (2 : ℚ) two_ne_zero) 2).crossing true true).val (0, 0) (0, 0) =
        4 := by
  constructor
  · simp [vectorBraiding, twist]
    norm_num
  · simp only [vectorBraiding, crossing_apply, crossingMatrix_self_apply]
    norm_num

end Published3.SLnVector.VectorModelSanity
