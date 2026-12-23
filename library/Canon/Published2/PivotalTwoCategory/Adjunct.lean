/-
The duality correspondence of 1-morphisms of a pivotal 2-category.
-/
import Canon.Published2.PivotalTwoCategory.Transpose

/-!
# Adjuncts under a dual object

Tensoring with the dual object `A#` is left adjoint to tensoring with `A`: a 1-morphism
`Y ⟶ A ⊠ X` of a pivotal 2-category corresponds to a 1-morphism `A# ⊠ Y ⟶ X`.

## Main definitions

* `Published2.PivotalTwoCategory.adjunct V A X Y`: the correspondence, as a functor on the
  categories of 1-morphisms.
-/

noncomputable section

namespace Published2.PivotalTwoCategory

open CategoryTheory Bicategory SemistrictMonoidal

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  {P : M.PlanarPivotal} (V : Pivotal P)

/-- The duality correspondence of an object `A`: the functor from the 1-morphisms `Y ⟶ A ⊠ X` to
the 1-morphisms `A# ⊠ Y ⟶ X` that tensors with `A#` on the left and composes with the evaluation
of `A`, so that `f` is sent to `(A# ⊠ f) ≫ (e ⊠ X)` with `e : A# ⊠ A ⟶ I`.

See more: standard textbooks -/
def adjunct (A X Y : B) : (Y ⟶ M.tensorObj A X) ⥤ (M.tensorObj (V.dualObj A) Y ⟶ X) :=
  M.tensorLeft (V.dualObj A) ⋙ postcomp _ (eqToHom (M.tensorObj_assoc (V.dualObj A) A X).symm ≫
    (M.tensorRight X).obj (evaluation V A) ≫ eqToHom (M.tensorObj_unit_left X))

end Published2.PivotalTwoCategory

end
