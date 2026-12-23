import Canon.TensorCat.OppositeDualCategory
import Canon.Lemmas.TensorCat.ModuleEndRegular
import Canon.Lemmas.TensorCat.MoritaCentre.Bridge
import Canon.Lemmas.Bimod.ExactModule
import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.MoritaEquivalence
import Canon.TensorCat.ModuleEnd.Sanity

/-!
# Tests for the dual category with opposite composition

* Tensor product, unit and morphisms are those of module endofunctors in diagrammatic order.
* The dual of `C` over itself is `C`, as linear monoidal categories: every object is the right
  multiplication by an object, and the products agree without a reversal.
* A nonzero constant functor underlies no object.
* For fusion categories, equivalence with such a category for some indecomposable semisimple
  module category is categorical Morita equivalence.
-/

namespace TensorCat.OppositeDualCatSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open oppositeDualCat (toModuleEnd)

universe w v₁ u₁ v₂ u₂ v u

section Structure

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [ActionLinear k C M]

/-- Reading objects and morphisms as module endofunctors loses nothing. -/
theorem bijective_toModuleEnd :
    Function.Bijective (toModuleEnd k C M).obj ∧
      ∀ F G : oppositeDualCat k C M, Function.Bijective
        ((toModuleEnd k C M).map : (F ⟶ G) → ((toModuleEnd k C M).obj F ⟶ _)) :=
  ⟨⟨fun _ _ h => congrArg MonoidalOpposite.mop h, fun F => ⟨MonoidalOpposite.mop F, rfl⟩⟩,
    fun _ _ => ⟨fun _ _ h => Quiver.Hom.unmop_inj h, fun f => ⟨f.mop, rfl⟩⟩⟩

/-- The functor under `F ⊗ G` applies `F` first and then `G`. -/
theorem toFunctor_tensorObj (F G : oppositeDualCat k C M) (m : M) :
    ((toModuleEnd k C M).obj (F ⊗ G)).toFunctor.obj m =
      ((toModuleEnd k C M).obj G).toFunctor.obj (((toModuleEnd k C M).obj F).toFunctor.obj m) :=
  rfl

/-- The unit object is the identity functor. -/
theorem toFunctor_tensorUnit :
    ((toModuleEnd k C M).obj (𝟙_ (oppositeDualCat k C M))).toFunctor = 𝟭 M :=
  rfl

/-- The tensor product of two morphisms is the horizontal composite of the natural
transformations under them, the first factor being applied first. -/
theorem natTrans_tensorHom_app {F F' G G' : oppositeDualCat k C M} (ν : F ⟶ F') (ξ : G ⟶ G')
    (m : M) :
    (ModuleEnd.natTrans ((toModuleEnd k C M).map (ν ⊗ₘ ξ))).app m =
      (ModuleEnd.natTrans ((toModuleEnd k C M).map ξ)).app
          (((toModuleEnd k C M).obj F).toFunctor.obj m) ≫
        ((toModuleEnd k C M).obj G').toFunctor.map
          ((ModuleEnd.natTrans ((toModuleEnd k C M).map ν)).app m) :=
  rfl

/-- Sums and scalar multiples of morphisms are formed objectwise. -/
theorem natTrans_add_smul {F G : oppositeDualCat k C M} (r : k) (f g : F ⟶ G) (m : M) :
    (ModuleEnd.natTrans ((toModuleEnd k C M).map (f + r • g))).app m =
      (ModuleEnd.natTrans ((toModuleEnd k C M).map f)).app m +
        r • (ModuleEnd.natTrans ((toModuleEnd k C M).map g)).app m :=
  rfl

end Structure

section Regular

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]

/-- The dual category of `C` over itself, with opposite composition, is tensor equivalent to
`C`, with no reversal of the tensor product. -/
theorem isTensorEquivalent_regular : IsTensorEquivalent k C (oppositeDualCat k C C) :=
  isTensorEquivalent_mop_moduleEnd_self C

/-- Every object of the dual of `C` over itself is the tensor product on the right with an
object of `C`. -/
theorem exists_iso_rightMul (F : oppositeDualCat k C C) :
    ∃ X : C, Nonempty ((toModuleEnd k C C).obj F ≅ rightMul k C X) :=
  ⟨_, ⟨(rightMulObjIso k C ((toModuleEnd k C C).obj F)).symm⟩⟩

/-- In the dual of `C` over itself the product of right multiplication by `X` and by `Y` is
right multiplication by `X ⊗ Y`. -/
theorem nonempty_tensorObj_iso_rightMul (X Y : C) (F G : oppositeDualCat k C C)
    (hF : (toModuleEnd k C C).obj F = rightMul k C X)
    (hG : (toModuleEnd k C C).obj G = rightMul k C Y) :
    Nonempty ((toModuleEnd k C C).obj (F ⊗ G) ≅ rightMul k C (X ⊗ Y)) := by
  change Nonempty ((toModuleEnd k C C).obj G ⊗ (toModuleEnd k C C).obj F ≅ _)
  rw [hF, hG]
  exact ⟨rightMulTensorIso k C X Y⟩

end Regular

section Morita

/-- Between fusion categories, being equivalent to `(C*_M)^op` for an indecomposable finite
semisimple module category `M` is categorical Morita equivalence with `C`. -/
theorem exists_isTensorEquivalent_iff_categoricalMoritaEquivalent (k : Type w) [Field k]
    [IsAlgClosed k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [IsFusion k C] (D : Type u₂) [Category.{v₂} D] [Preadditive D]
    [Linear k D] [MonoidalCategory D] [IsFusion k D] :
    (∃ (M : Type max u₁ v₁) (_ : Category.{v₁} M) (_ : Preadditive M) (_ : Linear k M)
      (_ : MonoidalLeftAction C M) (_ : IsModuleCategory k C M),
      IsFiniteAbelian k M ∧ IsSemisimple M ∧ IsIndecomposableModuleCategory C M ∧
        IsTensorEquivalent k D (oppositeDualCat k C M)) ↔
      CategoricalMoritaEquivalent k C D := by
  constructor
  · rintro ⟨M, _, _, _, _, _, hfin, hss, -, he⟩
    have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
    have : MonoidalLinear k C := IsMultitensor.monoidalLinear
    have := isExactModuleCategory_of_isSemisimple k C M
    exact IsMoritaEquivalent.of_isExactModuleCategory_of_isFusion inferInstance M he
  · exact fun h => MoritaCentre.exists_indecomposable_of_isMoritaEquivalent h

end Morita

section Examples

/-- The constant functor at the unit object of the finite-dimensional rational vector spaces
underlies no object of the dual category of their regular module category. -/
theorem not_exists_toFunctor_eq_const_unit_rat :
    ¬ ∃ F : oppositeDualCat ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ),
      ((toModuleEnd ℚ (FGModuleCat.{0} ℚ) (FGModuleCat.{0} ℚ)).obj F).toFunctor =
        (Functor.const (FGModuleCat.{0} ℚ)).obj (𝟙_ (FGModuleCat.{0} ℚ)) :=
  fun ⟨F, hF⟩ => ModuleEndSanity.not_exists_moduleEnd_const_unit_rat ⟨_, hF⟩

end Examples

end TensorCat.OppositeDualCatSanity
