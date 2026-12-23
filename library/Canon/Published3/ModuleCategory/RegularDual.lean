/-
Right multiplication on the regular module category.
-/
import Canon.Lemmas.TensorCat.ModuleEndRegular

/-!
# The dual of the regular module category

A monoidal category `C` acts on itself by the tensor product.  Tensoring on the right with an object
`X` commutes with this action, by the associativity constraint, and every right exact module
endofunctor of `C` is of this form.  So the dual category of `C` relative to itself is `C` with the
tensor product in the other order.

## Main definition

* `Published3.ModuleCategory.regularDual k C`: the functor `X ↦ (- ⊗ X)` with values in the module
  endofunctors of `C`.
-/

namespace Published3.ModuleCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w v u

variable (k : Type w) [Ring k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]

/-- The functor `X ↦ (- ⊗ X)` from a linear monoidal category `C`, with the tensor product in the
other order, to its module endofunctors: `C` is the *regular module category*, on which `C` acts
by the tensor product, and `- ⊗ X` is a module functor by the associativity constraint
`(c ⊗ m) ⊗ X ≅ c ⊗ (m ⊗ X)`.  A morphism `f` goes to the transformation `m ↦ m ⊗ f`.

See more: egno-tensor-categories p.172
Convention: `C` is any linear monoidal category whose tensor product preserves finite colimits in the first variable, as it does when `C` has duals; the source has a multitensor category. -/
def regularDual : Cᴹᵒᵖ ⥤ ModuleEnd k C C where
  obj X := rightMul k C X.unmop
  map f := rightMulMap k C f.unmop
  map_id X := by
    ext m
    simp
  map_comp f g := by
    ext m
    simp

end Published3.ModuleCategory
