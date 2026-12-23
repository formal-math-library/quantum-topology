/-
The product of induced objects of a monoidal category with an action of a finite group.
-/
import Canon.TensorCat.GroupAction
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# The product of induced objects

Let a finite group `G` act on an additive monoidal category by monoidal functors `T_g`. The induced
object of `X` is the sum `Ind X = ⨁ T_g X`.

## Main definitions

* `Published2.Induction.tensorMap T X Y`: the morphism `Ind X ⊗ Ind Y ⟶ Ind (X ⊗ Y)`.
-/

noncomputable section

namespace Published2.Induction

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open Functor.LaxMonoidal (μ)

universe w v u

variable {G : Type w} [Group G] [Finite G] {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] [HasFiniteBiproducts C] (T : GroupAction G C)

/-- The morphism `Ind X ⊗ Ind Y ⟶ Ind (X ⊗ Y)` that makes induction to the equivariantization a lax
monoidal functor. It is the monoidal structure `T_g X ⊗ T_g Y ⟶ T_g (X ⊗ Y)` on the products of two
summands with the same `g`, and zero on the products of summands with different ones.

See more: dgno-braided-fusion-i p.42
Convention: the morphism is given by its projections to the summands of the target, so that the tensor product need not be additive. -/
def tensorMap (X Y : C) :
    (⨁ fun g => (T.F g).obj X) ⊗ (⨁ fun g => (T.F g).obj Y) ⟶ ⨁ fun g => (T.F g).obj (X ⊗ Y) :=
  biproduct.lift fun g => (biproduct.π (fun g => (T.F g).obj X) g ⊗ₘ
    biproduct.π (fun g => (T.F g).obj Y) g) ≫ μ (T.F g) X Y

end Published2.Induction
