/-
The monoidal structure of right multiplication on the regular module category.
-/
import Canon.Published3.ModuleCategory.RegularDual

/-!
# Right multiplication is a monoidal functor

Tensoring on the right with `Y` and then with `X` is tensoring on the right with `Y ⊗ X`.  Hence
right multiplication sends the tensor product of the monoidal opposite of `C` to the composition of
module endofunctors, and `C` with the opposite tensor product is the dual category of the regular
module category also as a monoidal category.

## Main definition

* `Published3.ModuleCategory.regularDualMonoidal k C`: the monoidal structure of the functor
  `X ↦ (- ⊗ X)`.
-/

namespace Published3.ModuleCategory

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w v u

variable (k : Type w) [Ring k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]

/-- The monoidal structure of the functor `X ↦ (- ⊗ X)` from `C`, with the opposite tensor product,
to the module endofunctors of the regular module category, with composition as tensor product.  The
isomorphism of `(- ⊗ Y) ⊗ X` with `- ⊗ (Y ⊗ X)` is the associativity constraint, and that of the
identity functor with `- ⊗ 𝟙` is the unit constraint.

See more: egno-tensor-categories p.172 -/
def regularDualMonoidal : (regularDual k C).CoreMonoidal where
  εIso := rightMulUnitIso k C
  μIso X Y := rightMulTensorIso k C Y.unmop X.unmop
  μIso_hom_natural_left f Z := by
    ext m
    simp [regularDual]
  μIso_hom_natural_right Z f := by
    ext m
    simp [regularDual]
  associativity X Y Z := by
    ext m
    simp [regularDual]
  left_unitality X := by
    ext m
    simp [regularDual]
  right_unitality X := by
    ext m
    simp [regularDual]

end Published3.ModuleCategory
