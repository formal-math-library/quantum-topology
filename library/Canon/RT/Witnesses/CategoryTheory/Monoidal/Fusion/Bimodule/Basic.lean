import Canon.CategoryTheory.Monoidal.Fusion.Bimodule.Basic
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.FGModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

universe u

open CategoryTheory MonoidalCategory Limits Module

attribute [local instance] Abelian.hasFiniteBiproducts

namespace RT.Witnesses.CategoryTheory.Monoidal.Fusion.Bimodule.Basic

section Vec

variable (k : Type u) [Field k]

/-- `Vec_k` is rigid: right duals are the linear duals, left duals come from the symmetry. -/
@[instance_reducible]
noncomputable def fgModuleCatRigid : RigidCategory (FGModuleCat.{u} k) :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

attribute [local instance] fgModuleCatRigid

/-- The line `k` (the tensor unit) is a simple object of `Vec_k`. -/
theorem simple_tensorUnit : Simple (𝟙_ (FGModuleCat.{u} k)) := by
  have : Simple ((forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).obj (𝟙_ _)) :=
    show Simple (ModuleCat.of k k) from inferInstance
  exact Functor.simple_of_simple_obj (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)) _

/-- A linear map between finite-dimensional spaces, as a morphism of `Vec_k`. -/
noncomputable abbrev linHom {X Y : FGModuleCat.{u} k} (f : X →ₗ[k] Y) : X ⟶ Y :=
  ObjectProperty.homMk (ModuleCat.ofHom f)

@[simp]
lemma linHom_apply {X Y : FGModuleCat.{u} k} (f : X →ₗ[k] Y) (x : X) :
    (linHom k f).hom.hom x = f x :=
  rfl

/-- The bicone exhibiting `X` as `k ^ dim X` through a basis. -/
noncomputable def basisBicone (X : FGModuleCat.{u} k) :
    Bicone (fun _ : Fin (finrank k X) => 𝟙_ (FGModuleCat.{u} k)) where
  pt := X
  π i := linHom k ((Module.finBasis k X).coord i)
  ι i := linHom k (LinearMap.toSpanSingleton k X (Module.finBasis k X i))
  ι_π i j := by
    split_ifs with h
    · subst h
      ext
      simp
    · ext
      simp [h]

/-- Every object of `Vec_k` is a finite biproduct of copies of `k`. -/
noncomputable def basisBiconeIsBilimit (X : FGModuleCat.{u} k) : (basisBicone k X).IsBilimit :=
  isBilimitOfTotal _ (by
    apply (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).map_injective
    rw [Functor.map_sum, CategoryTheory.Functor.map_id]
    ext x
    rw [ModuleCat.hom_sum, LinearMap.sum_apply]
    exact (Module.finBasis k X).sum_repr x)

/-- `Vec_k` (finite-dimensional vector spaces over a field `k`) is a fusion category. -/
theorem isFusionCategory_fgModuleCat : IsFusionCategory k (FGModuleCat.{u} k) where
  finiteDimensional_hom X Y := inferInstance
  exists_iso_biproduct_simple X :=
    ⟨finrank k X, fun _ => 𝟙_ _, fun _ => simple_tensorUnit k,
      ⟨biproduct.uniqueUpToIso _ (basisBiconeIsBilimit k X)⟩⟩
  exists_simple_representatives := by
    refine ⟨1, fun _ => 𝟙_ _, fun X hX => ⟨0, ?_⟩⟩
    obtain ⟨x, hx⟩ : ∃ x : X, x ≠ 0 := by
      by_contra! H
      exact id_nonzero X (by ext y; simp [H y])
    let f : 𝟙_ (FGModuleCat.{u} k) ⟶ X := linHom k (LinearMap.toSpanSingleton k X x)
    have : Mono f := (forget₂ (FGModuleCat.{u} k) (ModuleCat.{u} k)).mono_of_mono_map (by
      rw [ModuleCat.mono_iff_injective]
      exact smul_left_injective k hx)
    have : IsIso f := isIso_of_mono_of_nonzero (fun h => hx (by
      have h1 := congrArg (fun g => g.hom.hom (1 : k)) h
      exact (one_smul k x).symm.trans (h1.trans rfl)))
    exact ⟨(asIso f).symm⟩
  finrank_end_tensorUnit := by
    let e : (𝟙_ (FGModuleCat.{u} k) ⟶ 𝟙_ (FGModuleCat.{u} k)) ≃ₗ[k] (k →ₗ[k] k) :=
      InducedCategory.homLinearEquiv.trans ModuleCat.homLinearEquiv
    rw [e.finrank_eq, Module.finrank_linearMap_self]
    exact finrank_self k

/-- `Vec_ℚ`, finite-dimensional rational vector spaces, is a fusion category. -/
theorem isFusionCategory_vecRat : IsFusionCategory ℚ (FGModuleCat.{0} ℚ) :=
  isFusionCategory_fgModuleCat ℚ

/-- `Vec_ℚ`, finite-dimensional rational vector spaces, is a multifusion category. -/
theorem isMultifusionCategory_vecRat : IsMultifusionCategory ℚ (FGModuleCat.{0} ℚ) :=
  isFusionCategory_vecRat.toIsMultifusionCategory

end Vec

section ModuleEndofunctor

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- `− ⊗ V` is a left `C`-module endofunctor of `C`, lineator `c ⊗ (m ⊗ V) ≅ (c ⊗ m) ⊗ V`. -/
@[instance_reducible]
def tensorRightLeftLinear (V : C) : (tensorRight V).LeftLinear C where
  μₗ c m := (α_ c m V).inv
  δₗ c m := (α_ c m V).hom
  μₗ_comp_δₗ c m := (α_ c m V).inv_hom_id
  δₗ_comp_μₗ c m := (α_ c m V).hom_inv_id

/-- `V ⊗ −` is a right `C`-module endofunctor of `C`, lineator `(V ⊗ m) ⊗ c ≅ V ⊗ (m ⊗ c)`. -/
@[instance_reducible]
def tensorLeftRightLinear (V : C) : (tensorLeft V).RightLinear C where
  μᵣ m c := (α_ V m c).hom
  δᵣ m c := (α_ V m c).inv
  μᵣ_comp_δᵣ m c := (α_ V m c).hom_inv_id
  δᵣ_comp_μᵣ m c := (α_ V m c).inv_hom_id

/-- The plane `ℚ²` as an object of `Vec_ℚ`. -/
abbrev ratPlane : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ (Fin 2 → ℚ)

/-- The left `Vec_ℚ`-module endofunctor `− ⊗ ℚ²` of `Vec_ℚ` (an object of `Fun_C(C, C) ≃ C`). -/
def leftModuleEndofunctor_tensorRight :
    LeftModuleEndofunctor (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) :=
  letI := tensorRightLeftLinear ratPlane
  ⟨tensorRight ratPlane⟩

/-- The right `Vec_ℚ`-module endofunctor `ℚ² ⊗ −` of `Vec_ℚ` (an object of `C*_C ≃ C`). -/
def rightModuleEndofunctor_tensorLeft :
    RightModuleEndofunctor (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ) :=
  letI := tensorLeftRightLinear ratPlane
  ⟨tensorLeft ratPlane⟩

end ModuleEndofunctor

end RT.Witnesses.CategoryTheory.Monoidal.Fusion.Bimodule.Basic
