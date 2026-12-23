/-
The free module functor of a commutative algebra as a central functor.
-/
import Canon.CategoryTheory.Monoidal.CentralFunctor
import Canon.Lemmas.Published5.FreeCentral

/-!
# The free module functor as a central functor

Let `A` be a commutative algebra of a braided monoidal category `C`.  A right `A`-module `M` is a
bimodule through the inverse braiding `c_{M,A}⁻¹ : A ⊗ M ⟶ M ⊗ A`, and this gives a tensor product
of right modules (`Published5.minusMonoidal`).  For a free module `X ⊗ A` there are isomorphisms
`(X ⊗ A) ⊗_A M ≅ X ⊗ M` and `M ⊗_A (X ⊗ A) ≅ M ⊗ X`, and the braiding `c_{X,M}` lifts the free
module functor to the Drinfeld centre of the category of right modules.

## Main definitions

* `Published5.minusMonoidal A`: the tensor product of right modules over `A` given by the inverse
  braiding, with the projections `Published5.minusπ`.
* `Published5.freeCentralFunctor A`: the free module functor `X ↦ X ⊗ A` as a central functor.
-/

universe v u

open CategoryTheory MonoidalCategory Limits TensorCat

namespace Published5

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A commutative algebra is commutative for the reverse braiding. -/
theorem isCommMonObj_reverseBraiding (A : C) [MonObj A] [IsCommMonObj A] :
    @IsCommMonObj C _ _ (reverseBraiding C) A _ :=
  @IsCommMonObj.mk C _ _ (reverseBraiding C) A _
    ((Iso.inv_comp_eq (β_ A A)).2 (IsCommMonObj.mul_comm A).symm)

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The monoidal category of right modules over a commutative algebra `A` in which `A` acts on `M`
from the left through the inverse braiding `c_{M,A}⁻¹`. -/
@[instance_reducible]
noncomputable def minusMonoidal (A : C) [MonObj A] [IsCommMonObj A] :
    MonoidalCategory (RightMod A) :=
  @RightMod.monoidal C _ _ (reverseBraiding C) A _ (isCommMonObj_reverseBraiding A) _ _ _

/-- The projection from `M ⊗ N` onto the tensor product over `A` that `minusMonoidal` gives. -/
noncomputable def minusπ {A : C} [MonObj A] [IsCommMonObj A] (M N : RightMod A) :
    M.X ⊗ N.X ⟶
      (@tensorObj (RightMod A) _ (minusMonoidal A).toMonoidalCategoryStruct M N).X :=
  @RightMod.tensorπ C _ _ (reverseBraiding C) A _ (isCommMonObj_reverseBraiding A) _ _ _ M N

/-- The free module functor `X ↦ X ⊗ A` of a commutative algebra `A` as a central functor: the
half-braiding of `X ⊗ A` at a right module `M` is the isomorphism from `(X ⊗ A) ⊗_A M ≅ X ⊗ M` to
`M ⊗_A (X ⊗ A) ≅ M ⊗ X` given by the braiding `c_{X,M}`.

Convention: right modules carry `⊗_-` (left action through `c_{M,A}⁻¹`), half-braidings go from `F(X) ⊗_A M` to `M ⊗_A F(X)`, as in Mathlib; for the sources' direction `F` is braided with `⊗_+`. `C` has coequalizers preserved by tensoring, as fusion categories; `A` need not be étale or exact.

See more: dmno-witt-group-non p.12
See more: egno-tensor-categories p.229
See more: egno-tensor-categories p.230 -/
noncomputable def freeCentralFunctor (A : C) [MonObj A] [IsCommMonObj A] :
    @BraidedCategory.CentralFunctor C _ _ _ (RightMod A) _ (minusMonoidal A) :=
  @BraidedCategory.CentralFunctor.mk C _ _ _ (RightMod A) _ (minusMonoidal A)
    (@freeCenter C _ _ (reverseBraiding C) A _ (isCommMonObj_reverseBraiding A) _ _ _)
    (@freeCenterBraided C _ _ (reverseBraiding C) A _ (isCommMonObj_reverseBraiding A) _ _ _)

end Published5
