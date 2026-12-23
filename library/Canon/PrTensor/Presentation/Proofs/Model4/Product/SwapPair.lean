import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Products.Basic

/-!
# Monoidal functors of pairs after the exchange of the pairs

The composite of the exchange of two factors with a monoidal functor of pairs is monoidal through
the comparisons of that functor, by definition.

## Main definitions

* `BraidedDualizability.BrTensModel.swapPairMonoidal`: the exchanged monoidal structure.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Prod

namespace BraidedDualizability.BrTensModel

/-- A monoidal functor of pairs after the exchange of the pairs is monoidal through the same
comparisons. -/
@[instance_reducible]
def swapPairMonoidal {A A' AA : Type*} [Category A] [MonoidalCategory A] [Category A']
    [MonoidalCategory A'] [Category AA] [MonoidalCategory AA] (T : A × A' ⥤ AA) [T.Monoidal] :
    (CategoryTheory.Prod.swap A' A ⋙ T).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Functor.Monoidal.εIso T
      μIso := fun X Y ↦ Functor.Monoidal.μIso T (X.2, X.1) (Y.2, Y.1)
      μIso_hom_natural_left := fun f _ ↦
        Functor.LaxMonoidal.μ_natural_left T ((CategoryTheory.Prod.swap _ _).map f) _
      μIso_hom_natural_right := fun _ f ↦
        Functor.LaxMonoidal.μ_natural_right T _ ((CategoryTheory.Prod.swap _ _).map f)
      associativity := fun _ _ _ ↦ Functor.LaxMonoidal.associativity T _ _ _
      left_unitality := fun _ ↦ Functor.LaxMonoidal.left_unitality T _
      right_unitality := fun _ ↦ Functor.LaxMonoidal.right_unitality T _ }

end BraidedDualizability.BrTensModel

end
