/-
Étale algebras in a braided monoidal category.
-/
import Canon.TensorCat.SeparableAlgebra
import Mathlib.CategoryTheory.Monoidal.CommMon_

/-!
# Étale algebras in a braided monoidal category

An algebra object `A` of a braided monoidal category is commutative when its multiplication is
not changed by the braiding of `A` with itself, and separable when its multiplication
`A ⊗ A ⟶ A` has a section that is a morphism of `A`-`A`-bimodules.  An étale algebra is an
algebra object that is both commutative and separable.

## Main definition

* `TensorCat.IsEtaleAlgebra A`: the algebra object `A` is étale.  Commutativity is Mathlib's
  `IsCommMonObj A`, separability is `TensorCat.IsSeparableAlgebra A`.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- An algebra object `A` of a braided monoidal category (a monoid object, Mathlib's
`MonObj A`) is *étale* when it is commutative and separable: the braiding `A ⊗ A ⟶ A ⊗ A`
followed by the multiplication is the multiplication, and the multiplication `A ⊗ A ⟶ A` has a
section that is a morphism of `A`-`A`-bimodules.

See more: egno-tensor-categories p.280
See more: lan-kong-wen-modular-extensions p.9
See more: egno-tensor-categories p.280
Convention: wider than the source, whose ambient category is a braided fusion category over a field: `A` is an algebra object of any braided monoidal category. -/
def IsEtaleAlgebra {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    (A : C) [MonObj A] : Prop :=
  IsCommMonObj A ∧ IsSeparableAlgebra A

end TensorCat
