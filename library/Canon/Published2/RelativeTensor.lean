import Canon.TensorCat.RightModule

/-!
# Balanced morphisms

Let `A` be a commutative algebra in a braided monoidal category. The tensor product `M ⊗_A N` of two
`A`-modules is the universal target of the balanced morphisms out of `M ⊗ N`, those for which it
makes no difference whether `A` acts on `M` or on `N`.

## Main definitions

* `Published2.RelativeTensor.IsBalanced M N f`: the morphism `f` out of `M ⊗ N` is balanced.
-/

open CategoryTheory MonoidalCategory

namespace Published2.RelativeTensor

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- Let `M` and `N` be right modules over an algebra `A` in a braided monoidal category. A morphism
`f` from the product `M ⊗ N` of the underlying objects to an object `Z` is **balanced** over `A` if
the two composites `(M ⊗ A) ⊗ N ⟶ M ⊗ N ⟶ Z` agree: the one in which `A` acts on `M`, and the one in
which `A` passes `N` by the braiding `A ⊗ N ⟶ N ⊗ A` and then acts on `N`. The tensor product
`M ⊗_A N` over a commutative algebra is the largest quotient of `M ⊗ N` on which they agree.

See more: egno-tensor-categories p.162 ; egno-tensor-categories p.229
See more: kirillov-ostrik-ade p.7
Convention: right modules, where Kirillov and Ostrik have left ones; `N` is a left module by the braiding `A ⊗ N ⟶ N ⊗ A`, the first of the two ways of the other source; the braiding is the one of `A` with `N`, so that balanced morphisms belong to the tensor product of `TensorCat.RightMod.monoidal`. -/
def IsBalanced {A : C} [MonObj A] (M N : TensorCat.RightMod A) {Z : C} (f : M.X ⊗ N.X ⟶ Z) : Prop :=
  M.act ▷ N.X ≫ f = (α_ M.X A N.X).hom ≫ M.X ◁ ((β_ A N.X).hom ≫ N.act) ≫ f

end Published2.RelativeTensor
