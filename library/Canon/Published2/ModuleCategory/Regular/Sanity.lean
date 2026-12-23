import Canon.Lemmas.Links2.BimoduleFunctor.TrivialAction
import Canon.Lemmas.Links2.ModuleCategory.Regular
import Canon.Published2.ModuleCategory.Regular
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Regular module categories: tests
-/

namespace Published2.ModuleCategory.RegularSanity

open CategoryTheory MonoidalCategory MonoidalLeftAction

universe v₁ u₁ v₂ u₂

/-- A monoidal category acting on itself by the tensor product is regular. -/
theorem isRegular_self (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] : IsRegular C C :=
  (isRegular_iff C C).2 ⟨𝟙_ C, Functor.isEquivalence_of_iso (F := 𝟭 C)
    (NatIso.ofComponents (fun c ↦ (ρ_ c).symm) fun f ↦ rightUnitor_inv_naturality f)⟩

/-- A module category `M` over `C` is regular exactly when it has a generator: an object `m` for
which the functor `c ↦ c ⊙ₗ m` is an equivalence of categories. -/
theorem isRegular_iff_exists_generator (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
    (M : Type u₂) [Category.{v₂} M] [MonoidalLeftAction C M] :
    IsRegular C M ↔ ∃ m : M, (actionRight C m).IsEquivalence :=
  isRegular_iff C M

/-- The category of types with the trivial action of itself is not regular. -/
theorem not_isRegular_trivialAction :
    ¬ @IsRegular Type _ _ Type _ (TrivialAction.left Type Type) := by
  let _ := TrivialAction.left Type Type
  intro h
  obtain ⟨m, hm⟩ := (isRegular_iff Type Type).1 h
  exact (((actionRight Type m).objObjPreimageIso PUnit).symm ≪≫
    (actionRight Type m).objObjPreimageIso PEmpty).hom PUnit.unit |>.elim

end Published2.ModuleCategory.RegularSanity
