import Canon.CategoryTheory.Bicategory.Morita
import Canon.CategoryTheory.Bicategory.Morita.Sanity
import Mathlib.Algebra.Category.CoalgCat.ComonEquivalence
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.RingTheory.Finiteness.Prod

open CategoryTheory MonoidalCategory MonObj ComonObj TensorProduct

namespace QT.Witnesses.CategoryTheory.Bicategory.Morita

attribute [local instance] Bimod.monBicategory

def twoPt : ModuleCat.{0} ℚ := ModuleCat.of ℚ (ℚ × ℚ)

noncomputable instance twoPtMonObj : MonObj twoPt :=
  ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of ℚ (ℚ × ℚ))

noncomputable instance twoPtComonObj : ComonObj twoPt :=
  (CoalgCat.toComonObj (CoalgCat.of ℚ (ℚ × ℚ))).comon

theorem twoPt_mul_apply (x y : ℚ × ℚ) : μ[twoPt].hom (x ⊗ₜ y) = x * y := rfl

theorem twoPt_counit_apply (x : ℚ × ℚ) : ε[twoPt].hom x = x.1 + x.2 := rfl

theorem twoPt_frobenius_aux (a b c d : ℚ) :
    ((1, 0) : ℚ × ℚ) ⊗ₜ[ℚ] ((a * c, 0) : ℚ × ℚ) +
        ((0, 1) : ℚ × ℚ) ⊗ₜ[ℚ] ((0, b * d) : ℚ × ℚ) =
      ((a, 0) : ℚ × ℚ) ⊗ₜ[ℚ] ((c, 0) : ℚ × ℚ) +
        ((0, b) : ℚ × ℚ) ⊗ₜ[ℚ] ((0, d) : ℚ × ℚ) := by
  rw [show ((a, 0) : ℚ × ℚ) = a • (1, 0) by simp, show ((0, b) : ℚ × ℚ) = b • (0, 1) by simp,
    TensorProduct.smul_tmul, TensorProduct.smul_tmul]
  simp

noncomputable instance twoPtFrobeniusObj : FrobeniusObj twoPt where
  mul_comul := by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun ⟨a, b⟩ ⟨c, d⟩ => ?_)
    change Coalgebra.comul (R := ℚ) (((a, b) : ℚ × ℚ) * (c, d)) =
      LinearMap.lTensor (ℚ × ℚ) (LinearMap.mul' ℚ (ℚ × ℚ))
        (TensorProduct.assoc ℚ (ℚ × ℚ) (ℚ × ℚ) (ℚ × ℚ)
          (LinearMap.rTensor (ℚ × ℚ) (Coalgebra.comul (R := ℚ) (A := ℚ × ℚ))
            (((a, b) : ℚ × ℚ) ⊗ₜ[ℚ] ((c, d) : ℚ × ℚ))))
    simp [TensorProduct.add_tmul, twoPt_frobenius_aux]
  mul_comul' := by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun ⟨a, b⟩ ⟨c, d⟩ => ?_)
    change Coalgebra.comul (R := ℚ) (((a, b) : ℚ × ℚ) * (c, d)) =
      LinearMap.rTensor (ℚ × ℚ) (LinearMap.mul' ℚ (ℚ × ℚ))
        ((TensorProduct.assoc ℚ (ℚ × ℚ) (ℚ × ℚ) (ℚ × ℚ)).symm
          (LinearMap.lTensor (ℚ × ℚ) (Coalgebra.comul (R := ℚ) (A := ℚ × ℚ))
            (((a, b) : ℚ × ℚ) ⊗ₜ[ℚ] ((c, d) : ℚ × ℚ))))
    simpa [TensorProduct.tmul_add] using twoPt_frobenius_aux a b c d

instance twoPt_isSymmetricFrobeniusObj : IsSymmetricFrobeniusObj twoPt where
  braiding_mul_counit := by
    refine ModuleCat.hom_ext (TensorProduct.ext' fun ⟨a, b⟩ ⟨c, d⟩ => ?_)
    change Coalgebra.counit (R := ℚ) (((c, d) : ℚ × ℚ) * (a, b)) =
      Coalgebra.counit (R := ℚ) (((a, b) : ℚ × ℚ) * (c, d))
    rw [mul_comm]

noncomputable def twoPtMoritaContext : MoritaContext (Mon.mk twoPt) (Mon.mk twoPt) :=
  MoritaSanity.reflContext _

noncomputable def twoPtMoritaHom : twoPtMoritaContext.Hom twoPtMoritaContext where
  f := 𝟙 _
  g := 𝟙 _
  unit_comp := by
    simp only [Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id, Category.comp_id]
  comp_counit := by
    simp only [Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id, Category.comp_id,
      Category.id_comp]

end QT.Witnesses.CategoryTheory.Bicategory.Morita
