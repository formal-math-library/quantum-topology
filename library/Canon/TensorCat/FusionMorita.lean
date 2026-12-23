/-
Morita equivalence of fusion categories through indecomposable semisimple module categories.
-/
import Canon.CategoryTheory.Monoidal.Action.Indecomposable
import Canon.TensorCat.Functor
import Canon.TensorCat.ModuleCategory
import Canon.TensorCat.OppositeDualCategory

/-!
# Morita equivalence of fusion categories

* `TensorCat.IsFusionMoritaEquivalent k C D`: the fusion category `D` is the dual of the fusion
  category `C` with respect to an indecomposable semisimple module category, with opposite
  composition as tensor product.

For fusion categories this is categorical Morita equivalence of tensor categories,
`TensorCat.IsMoritaEquivalent`, whose module category is only asked to be exact; the tests prove
the equivalence of the two.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v₁ u₁ v₂ u₂

/-- Two fusion categories `C` and `D` over `k` are Morita equivalent when there is an
indecomposable finite semisimple left `C`-module category `M` such that `D` is equivalent, as a
`k`-linear monoidal category, to the category of `C`-module endofunctors of `M` with the
opposite composition as tensor product (`TensorCat.oppositeDualCat k C M`). That `C` and `D` are
fusion categories is part of the condition.

Convention: `M` lives in the universes of `C`, as `C` acting on itself does; a semisimple module category has finitely many simple objects; its module endofunctors are linear and right exact, and on a semisimple category every linear functor is right exact.

See more: eno-weakly-group-theoretical p.4 -/
def IsFusionMoritaEquivalent (k : Type w) [Field k]
    (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    (D : Type u₂) [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D] :
    Prop :=
  IsFusion k C ∧ IsFusion k D ∧
    ∃ (M : Type u₁) (_ : Category.{v₁} M) (_ : Preadditive M) (_ : Linear k M)
      (_ : MonoidalLeftAction C M) (_ : IsModuleCategory k C M),
      IsFiniteAbelian k M ∧ IsSemisimple M ∧ IsIndecomposableModuleCategory C M ∧
        IsTensorEquivalent k D (oppositeDualCat k C M)

end TensorCat
