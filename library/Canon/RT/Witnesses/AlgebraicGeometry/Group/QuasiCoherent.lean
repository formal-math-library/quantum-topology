import Canon.AlgebraicGeometry.Group.QuasiCoherent
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra


noncomputable section

open CategoryTheory MonoidalCategory Limits Opposite Functor
open scoped MonObj ComonObj HopfObj TensorProduct

namespace RT.Witnesses.AlgebraicGeometry.Group.QuasiCoherent

open _root_.AlgebraicGeometry.AffineGroupScheme

universe u

variable (k : Type u) [CommRing k] (A : Type u) [CommRing A] [HopfAlgebra k A]

abbrev mulHom : CommAlgCat.of k A ⊗ CommAlgCat.of k A ⟶ CommAlgCat.of k A :=
  CommAlgCat.ofHom (Algebra.TensorProduct.lmul' k (S := A))

abbrev oneHom : 𝟙_ (CommAlgCat.{u} k) ⟶ CommAlgCat.of k A :=
  CommAlgCat.ofHom (Algebra.ofId k A)

theorem tensorμ_mul_apply (u v : A ⊗[k] A) :
    (tensorμ (CommAlgCat.of k A) (CommAlgCat.of k A) (CommAlgCat.of k A) (CommAlgCat.of k A) ≫
      (mulHom k A ⊗ₘ mulHom k A)).hom (u ⊗ₜ v) = u * v := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [TensorProduct.add_tmul, _root_.map_add, hx, hy, add_mul]
  | tmul a b =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.tmul_add, _root_.map_add, hx, hy, mul_add]
    | tmul c d => simp [tensorμ]

instance hopfObj : HopfObj (CommAlgCat.of k A) where
  one := oneHom k A
  mul := mulHom k A
  one_mul := by
    ext : 1; apply Algebra.TensorProduct.ext'; intro (a : k) (b : A)
    change algebraMap k A a * b = Algebra.TensorProduct.lid k A (a ⊗ₜ b)
    simp [Algebra.smul_def]
  mul_one := by
    ext : 1; apply Algebra.TensorProduct.ext'; intro (a : A) (b : k)
    change a * algebraMap k A b = Algebra.TensorProduct.rid k k A (a ⊗ₜ b)
    simp [Algebra.smul_def, mul_comm]
  mul_assoc := by
    ext : 1; apply Algebra.TensorProduct.ext'; intro ab c
    induction ab using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [mul_assoc]
    | add x y hx hy => simp only [TensorProduct.add_tmul, _root_.map_add, hx, hy]
  toComonObj := Comon.MonOpOpToComonObjComon (Mon.mk (op (CommAlgCat.of k A)))
  mul_comul := by
    ext : 1; apply Algebra.TensorProduct.ext'; intro a b
    change Bialgebra.comulAlgHom k A (a * b) =
      (tensorμ _ _ _ _ ≫ (mulHom k A ⊗ₘ mulHom k A)).hom
        (Bialgebra.comulAlgHom k A a ⊗ₜ Bialgebra.comulAlgHom k A b)
    rw [tensorμ_mul_apply, map_mul]
  one_comul := (CommAlgCat.isInitialSelf (R := k)).hom_ext _ _
  mul_counit := by
    ext : 1; apply Algebra.TensorProduct.ext'; intro a b
    change Bialgebra.counitAlgHom k A (a * b) =
      Algebra.TensorProduct.lid k k
        (Bialgebra.counitAlgHom k A a ⊗ₜ Bialgebra.counitAlgHom k A b)
    simp
  one_counit := (CommAlgCat.isInitialSelf (R := k)).hom_ext _ _
  antipode := CommAlgCat.ofHom (HopfAlgebra.antipodeAlgHom k A)
  antipode_left := by
    ext : 1; ext x
    change Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.map
      (HopfAlgebra.antipodeAlgHom k A) (AlgHom.id k A) (Bialgebra.comulAlgHom k A x)) =
      Algebra.ofId k A (Bialgebra.counitAlgHom k A x)
    have h := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := k) x
    rw [← Algebra.TensorProduct.lmul'_toLinearMap] at h
    exact h
  antipode_right := by
    ext : 1; ext x
    change Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.map
      (AlgHom.id k A) (HopfAlgebra.antipodeAlgHom k A) (Bialgebra.comulAlgHom k A x)) =
      Algebra.ofId k A (Bialgebra.counitAlgHom k A x)
    have h := HopfAlgebra.mul_antipode_lTensor_comul_apply (R := k) x
    rw [← Algebra.TensorProduct.lmul'_toLinearMap] at h
    exact h

theorem isCommMonObj : IsCommMonObj (CommAlgCat.of k A) where
  mul_comm := by
    ext : 1; apply Algebra.TensorProduct.ext'; intro a b
    change b * a = a * b
    exact mul_comm b a

def qcohHopfId : QCohHopf A (𝟭 (CommAlgCat.{u} k)) where
  hopf := hopfObj k A
  mul_eq := (Category.id_comp _).symm
  one_eq := (Category.id_comp _).symm
  comul_eq := (Category.comp_id _).symm
  counit_eq := (Category.comp_id _).symm
  antipode_eq := rfl
  comm := isCommMonObj k A

def qcohHopfGm : QCohHopf (LaurentPolynomial ℚ) (𝟭 (CommAlgCat.{0} ℚ)) :=
  qcohHopfId ℚ (LaurentPolynomial ℚ)

end RT.Witnesses.AlgebraicGeometry.Group.QuasiCoherent
