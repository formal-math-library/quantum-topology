import Canon.TensorCat.CStarModule
import Canon.TensorCat.CStarModule.UnitaryModule

/-!
# The two definitions of a unitary module category agree

Unitary module categories over a unitary fusion category can be given by norms on the spaces of
morphisms or by positivity laws on a finite abelian category.
-/

universe v₁ u₁ v₂ u₂

namespace ComparisonTheorems.CStarModule

open CategoryTheory MonoidalCategory TensorCat

/-- **Unitary module categories and C*-module categories are the same.** Let the unitary fusion
category `C` act on the `ℂ`-linear category `M` with a dagger. Then `M` is a C*-module category, that
is a finite semisimple abelian module category with two positivity laws and unitary constraints, if
and only if it is a unitary module category, that is a semisimple C*-category with finitely many
simple objects on which `C` acts by a `*`-functor, the unit object by a `*`-equivalence, and with a
unitary associativity constraint.

Catalogue: qt-thm-w-std-bridge-2-9-is-cstar-module-category
First proved or stated (we believe): This library.
See more: reutter-uniqueness-unitary-structure p.7 -/
theorem isCStarModuleCategory_iff_isUnitaryModuleCategory (C : Type u₁) [Category.{v₁} C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [IsFusion ℂ C] [DaggerCategory C]
    [IsCStarFusion C] (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear ℂ M]
    [DaggerCategory M] [MonoidalLeftAction C M] :
    IsCStarModuleCategory C M ↔ IsUnitaryModuleCategory C M := sorry

end ComparisonTheorems.CStarModule
