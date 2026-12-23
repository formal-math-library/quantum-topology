import Canon.CategoryTheory.Monoidal.Fusion.FreeModuleCategory
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Internal.Module
import Mathlib.Algebra.Field.Rat

noncomputable section

universe v u

namespace QT.Witnesses.CategoryTheory.Monoidal.Fusion.FreeModuleCategory

open _root_.CategoryTheory _root_.CategoryTheory.MonoidalCategory _root_.CategoryTheory.MonObj
  _root_.CategoryTheory.BraidedCategory

section Braided

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]

/-- A commutative algebra `M` of a braided category `D` is a commutative algebra of `Z(D)`: the
half-braiding is the braiding `β_ M U`, and `μ`, `η` commute with it by naturality. -/
def ofBraided (M : D) [MonObj M] [IsCommMonObj M] : _root_.CategoryTheory.CentralCommAlgebra D where
  obj := Center.ofBraidedObj M
  monObj := inferInstanceAs (MonObj M)
  mul_central U := by
    show μ[M] ▷ U ≫ (β_ M U).hom = (α_ _ _ _).hom ≫ M ◁ (β_ M U).hom ≫ (α_ _ _ _).inv ≫
      (β_ M U).hom ▷ M ≫ (α_ _ _ _).hom ≫ U ◁ μ[M]
    rw [braiding_naturality_left, braiding_tensor_left_hom]
    simp only [Category.assoc]
  one_central U := by
    show η[M] ▷ U ≫ (β_ M U).hom = (λ_ U).hom ≫ (ρ_ U).inv ≫ U ◁ η[M]
    rw [braiding_naturality_left, braiding_tensorUnit_left, Category.assoc]
  mul_comm := by
    show (β_ M M).inv ≫ μ[M] = μ[M]
    rw [← IsCommMonObj.mul_comm M, Iso.inv_hom_id_assoc, IsCommMonObj.mul_comm M]

end Braided

section QQ

/-- The algebra `ℚ × ℚ` as an object of `ModuleCat ℚ`. -/
abbrev QQ : ModuleCat.{0} ℚ := ModuleCat.of ℚ (ℚ × ℚ)

/-- `ℚ × ℚ` is a monoid object of `ModuleCat ℚ` (the algebra structure of `ℚ × ℚ`). -/
instance monObjQQ : MonObj QQ :=
  ModuleCat.MonModuleEquivalenceAlgebra.inverseObj (AlgCat.of ℚ (ℚ × ℚ))

/-- `ℚ × ℚ` is commutative. -/
instance isCommMonObjQQ : IsCommMonObj QQ where
  mul_comm := by
    ext : 1
    refine TensorProduct.ext' fun x y => ?_
    change (y * x : ℚ × ℚ) = x * y
    exact _root_.mul_comm y x

/-- The commutative algebra `A = ℚ × ℚ` of `Z(ModuleCat ℚ)` with the symmetric half-braiding.
This is the fibre functor of `Rep ℤ/2`, with `A = Fun(ℤ/2)`. -/
def centralCommAlgebraQQ : _root_.CategoryTheory.CentralCommAlgebra (ModuleCat.{0} ℚ) :=
  ofBraided QQ

/-- The free module `A ⊗ ℚ²` over `A = ℚ × ℚ`. -/
def freeModuleQQ : _root_.CategoryTheory.FreeModules centralCommAlgebraQQ :=
  ⟨ModuleCat.of ℚ (ℚ × ℚ)⟩

/-- The idempotent `(1, 0) ∈ End(𝟙)` of free modules over `A = ℚ × ℚ`. It is the morphism
`𝟙 → A ⊗ 𝟙`, `r ↦ (r, 0) ⊗ 1`, and it has no splitting in `FreeModules`. -/
def idempotentQQ :
    _root_.CategoryTheory.FreeModules.Hom (𝟙_ (_root_.CategoryTheory.FreeModules
      centralCommAlgebraQQ)) (𝟙_ _) :=
  ⟨ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ (ℚ × ℚ) (1, 0)) ≫ (ρ_ QQ).inv⟩

/-- The underlying map of `idempotentQQ` sends `1` to `(1, 0) ⊗ 1`. -/
theorem idempotentQQ_hom_one :
    idempotentQQ.hom.hom (1 : ℚ) = ((1, 0) : ℚ × ℚ) ⊗ₜ[ℚ] (1 : ℚ) := by
  change (ρ_ QQ).inv.hom ((1 : ℚ) • ((1, 0) : ℚ × ℚ)) = _
  rw [one_smul]
  rfl

/-- The identity of `𝟙` in free modules over `ℚ × ℚ` sends `1` to `(1, 1) ⊗ 1`. -/
theorem id_unitQQ_hom_one :
    (𝟙 (𝟙_ (_root_.CategoryTheory.FreeModules centralCommAlgebraQQ)) :
      _root_.CategoryTheory.FreeModules.Hom _ _).hom.hom (1 : ℚ) =
      ((1, 1) : ℚ × ℚ) ⊗ₜ[ℚ] (1 : ℚ) := by
  change (algebraMap ℚ (ℚ × ℚ) 1) ⊗ₜ[ℚ] (1 : ℚ) = _
  rw [map_one]
  rfl

/-- `idempotentQQ` is not the identity of `𝟙`: `(1, 0) ≠ (1, 1)`. -/
theorem idempotentQQ_ne_id :
    idempotentQQ ≠ 𝟙 (𝟙_ (_root_.CategoryTheory.FreeModules centralCommAlgebraQQ)) := by
  intro h
  have h1 : idempotentQQ.hom.hom (1 : ℚ) =
      (𝟙 (𝟙_ (_root_.CategoryTheory.FreeModules centralCommAlgebraQQ)) :
        _root_.CategoryTheory.FreeModules.Hom _ _).hom.hom (1 : ℚ) := by rw [h]
  rw [idempotentQQ_hom_one, id_unitQQ_hom_one] at h1
  have h2 := congrArg (TensorProduct.rid ℚ (ℚ × ℚ)) h1
  simp only [TensorProduct.rid_tmul, one_smul, Prod.mk.injEq, true_and] at h2
  exact zero_ne_one h2

end QQ

end QT.Witnesses.CategoryTheory.Monoidal.Fusion.FreeModuleCategory
