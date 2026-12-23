import Canon.CategoryTheory.Monoidal.Module.Transformation
import Canon.TensorCat.CStarModule
import Canon.TensorCat.Unitary.ModuleEquivalence

/-!
# Uniqueness of unitary module structures

Reutter's theorem that equivalences of unitary module categories over a unitary fusion category
can be made unitary.
-/

universe v₀ u₀ v₁ u₁ v₂ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- **Unitary module structures over a unitary fusion category are unique.** Let `M` and `N` be
unitary left module categories over the unitary fusion category `C`. Every `C`-module
equivalence `F : M ⥤ N`, `ℂ`-linear but not assumed to respect the daggers, is isomorphic, by a
module natural isomorphism, to a unitary `C`-module equivalence; consequently `M` and `N` are
unitarily `C`-module equivalent as soon as they are `C`-module equivalent.

Catalogue: qt-thm-w-reutter-unitary-module-structures-over-a-unitary
First proved or stated (we believe): Reutter (2023), Uniqueness of unitary structure for unitarizable fusion categories.
See more: reutter-uniqueness-unitary-structure p.3
Convention: unitary fusion and module categories are C*-categories, as on the source's pp.6-7: `f† ∘ f` is positive in addition to vanishing only for `f = 0`; without this the statement is false, for daggers with twisted signs. -/
theorem exists_moduleIso_isUnitaryModuleEquivalence {C : Type u₀} [Category.{v₀} C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [IsFusion ℂ C] [DaggerCategory C]
    [IsCStarFusion C] {M : Type u₁} [Category.{v₁} M] [Preadditive M] [Linear ℂ M]
    [DaggerCategory M] [MonoidalLeftAction C M] [IsCStarModuleCategory C M] {N : Type u₂}
    [Category.{v₂} N] [Preadditive N] [Linear ℂ N] [DaggerCategory N] [MonoidalLeftAction C N]
    [IsCStarModuleCategory C N] :
    (∀ (F : M ⥤ N) [F.LeftLinear C] [F.Additive] [F.Linear ℂ] [F.IsEquivalence],
      ∃ (G : M ⥤ N) (_ : G.LeftLinear C) (η : F ≅ G),
        IsUnitaryModuleEquivalence C G ∧ NatTrans.IsLeftModuleTransformation C η.hom) ∧
    ((∃ (F : M ⥤ N) (_ : F.LeftLinear C), F.Additive ∧ F.Linear ℂ ∧ F.IsEquivalence) →
      ∃ (G : M ⥤ N) (_ : G.LeftLinear C), IsUnitaryModuleEquivalence C G) := sorry

end TensorCat
