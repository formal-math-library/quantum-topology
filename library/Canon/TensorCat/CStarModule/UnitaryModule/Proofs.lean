import Canon.Lemmas.ComparisonTheorems.CStarModule.FiniteSimples
import Canon.TensorCat.CStarModule.UnitaryModule.Statements

/-!
# The two definitions of a unitary module category agree

A C*-module category carries C*-norms and its unit constraint is unitary, so that the unit object
acts by a `*`-equivalence. Conversely a semisimple C*-category with finitely many simple objects is
a finite abelian category, every additive functor out of the acting category is exact, and the unit
constraint is unitary because the associativity constraint is.
-/

universe v₁ u₁ v₂ u₂

namespace ComparisonTheorems.CStarModule

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat DaggerCategory

/-- The unit object of `C` acts on a C*-module category by a `*`-equivalence: the unit constraint
is a unitary isomorphism of its action with the identity functor. -/
theorem isStarEquivalence_actionLeft_unit (C : Type u₁) [Category.{v₁} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]
    (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [DaggerCategory M]
    [MonoidalLeftAction C M] [IsCStarModuleCategory C M] :
    IsStarEquivalence (actionLeft M (𝟙_ C)) := by
  obtain ⟨G, η, ε, hadd, hlin, hG, hη, hε⟩ := Checks.CStarUnitAction.exists_starInverse C M
  refine ⟨Checks.CStarUnitAction.isDaggerFunctor_actionLeft _, G, ⟨hadd, hlin, hG⟩,
    ⟨η.symm, fun X => ?_⟩, ε, hε⟩
  change dagger (η.inv.app X) = η.hom.app X
  rw [← hη, dagger_dagger]

/-- **Unitary module categories and C*-module categories are the same.**

Route: the statement compares two definitions and has no published proof. A C*-module category is a
semisimple C*-category by `Checks.CStarUnitAction.isSemisimpleCStarCategory`, its simple objects are
those with scalar endomorphisms by `simple_iff_bijective_algebraMap_end`, and the unit object acts by
a `*`-equivalence by `isStarEquivalence_actionLeft_unit`. The converse is
`isCStarModuleCategory_of_isSemisimpleCStarCategory`, which does not use that the unit object acts by
a `*`-equivalence; the source notes that this condition is automatic. -/
theorem isCStarModuleCategory_iff_isUnitaryModuleCategory_proved (C : Type u₁) [Category.{v₁} C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [IsFusion ℂ C] [DaggerCategory C]
    [IsCStarFusion C] (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear ℂ M]
    [DaggerCategory M] [MonoidalLeftAction C M] :
    IsCStarModuleCategory C M ↔ IsUnitaryModuleCategory C M := by
  constructor
  · intro h
    obtain ⟨n, S, -, hS⟩ := exists_scalar_simples C M
    exact
      { actionLinear := h.toActionLinear
        isSemisimpleCStarCategory := Checks.CStarUnitAction.isSemisimpleCStarCategory C M
        finite_simples := ⟨n, S, hS⟩
        dagger_actionHom := h.dagger_actionHom
        isStarEquivalence_unit := isStarEquivalence_actionLeft_unit C M
        dagger_actionAssocIso := h.dagger_actionAssocIso }
  · intro h
    have := h.actionLinear
    have := h.isSemisimpleCStarCategory
    obtain ⟨n, S, hS⟩ := h.finite_simples
    exact isCStarModuleCategory_of_isSemisimpleCStarCategory S hS h.dagger_actionHom
      h.dagger_actionAssocIso

end ComparisonTheorems.CStarModule
