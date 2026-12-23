import Canon.CategoryTheory.Monoidal.Ribbon.Coend
import Mathlib.Algebra.Category.FGModuleCat.Abelian
import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

namespace QT.Witnesses.CategoryTheory.Monoidal.Ribbon.Coend

open _root_.CategoryTheory MonoidalCategory Limits

/-- `Vect_ℂ`, finite-dimensional complex vector spaces. -/
abbrev V := FGModuleCat.{0} ℂ

/-- Left duals from the right duals and the braiding. -/
@[instance_reducible] noncomputable def rigidV : RigidCategory V :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

attribute [local instance] rigidV

/-- The trivial twist `θ = 𝟙` (`Vect_ℂ` is symmetric). -/
@[instance_reducible] noncomputable def ribbonV : RibbonCategory V where
  twist X := Iso.refl X
  twist_naturality f := by simp
  twist_tensor X Y := by simp
  twist_rightDual X := by simp

attribute [local instance] ribbonV

/-- Monomorphisms of `Vect_ℂ` are injective. -/
theorem injective_of_mono {A B : V} (f : A ⟶ B) [Mono f] : Function.Injective f.hom.hom :=
  (ModuleCat.mono_iff_injective ((forget₂ V (ModuleCat ℂ)).map f)).1 inferInstance

/-- The image of a subobject, as a subspace. -/
noncomputable def rangeSub {X : V} (S : Subobject X) : Submodule ℂ X :=
  LinearMap.range S.arrow.hom.hom

/-- Subobjects are ordered as their images. -/
theorem rangeSub_le_iff {X : V} (S T : Subobject X) : rangeSub S ≤ rangeSub T ↔ S ≤ T := by
  constructor
  · intro h
    have hT := injective_of_mono T.arrow
    let g : (S : V) ⟶ (T : V) := ⟨ModuleCat.ofHom
      ((LinearEquiv.ofInjective T.arrow.hom.hom hT).symm.toLinearMap ∘ₗ
        S.arrow.hom.hom.codRestrict (rangeSub T) (fun s => h ⟨s, rfl⟩))⟩
    refine Subobject.le_of_comm g ?_
    ext s
    change T.arrow.hom.hom ((LinearEquiv.ofInjective T.arrow.hom.hom hT).symm _) = _
    rw [LinearEquiv.ofInjective_symm_apply]
    rfl
  · intro h
    rintro _ ⟨s, rfl⟩
    rw [← Subobject.ofLE_arrow h]
    exact ⟨(Subobject.ofLE S T h).hom.hom s, rfl⟩

/-- Finite-dimensional spaces are noetherian objects. -/
theorem isNoetherianObjectV (X : V) : IsNoetherianObject X :=
  ObjectProperty.is_of_prop _
    (OrderEmbedding.ofMapLEIff rangeSub rangeSub_le_iff).strictMono.wellFoundedGT

/-- `(c • 𝟙) x = c x` on `𝟙 = ℂ`. -/
theorem smul_id_apply (c : ℂ) (x : ℂ) : (c • 𝟙 (𝟙_ V)).hom.hom x = c * x := by
  rw [show (c • 𝟙 (𝟙_ V)).hom = c • 𝟙 _ from rfl]
  simp

/-- `Vect_ℂ` is in the standing setting of Lyubashenko §1.2: a noetherian abelian ribbon category,
`ℂ`-linear with `End(𝟙) = ℂ` (every element a square), finite-dimensional Hom spaces, small. -/
theorem standingSettingVect : RibbonCategory.StandingSetting ℂ V where
  bijective_smul_id := by
    constructor
    · intro c d h
      have := congrArg (fun g : 𝟙_ V ⟶ 𝟙_ V => g.hom.hom (1 : ℂ)) h
      erw [smul_id_apply, smul_id_apply] at this
      simpa using this
    · intro f
      refine ⟨f.hom.hom (1 : ℂ), ?_⟩
      ext
      erw [smul_id_apply, mul_one]
  isSquare a := by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq a two_pos
    exact ⟨z, by rw [← hz, sq]⟩
  finiteDimensional_hom X Y := inferInstance
  isNoetherianObject := isNoetherianObjectV
  small_skeleton := ((essentiallySmall_iff V).1 inferInstance).1

/-- The standing setting is not the trivial category: `𝟙 = ℂ` is not a zero object. -/
theorem unit_not_isZero : ¬ IsZero (𝟙_ V) := by
  intro h
  have := congrArg (fun g : 𝟙_ V ⟶ 𝟙_ V => g.hom.hom (1 : ℂ)) (h.eq_of_src (𝟙 _) 0)
  exact one_ne_zero (α := ℂ) this

end QT.Witnesses.CategoryTheory.Monoidal.Ribbon.Coend

