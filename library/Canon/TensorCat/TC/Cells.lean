/-
Finite tensor categories and finite bimodule categories between them, as bundled objects:
the objects and the 1-morphisms of the 3-category of finite tensor categories.
-/
import Canon.Lemmas.TensorCat.RigidBilinear
import Canon.TensorCat.Basic
import Canon.TensorCat.Bimodule
import Canon.TensorCat.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Finite tensor categories and finite bimodule categories

Douglas, Schommer-Pries and Snyder work in a 3-category whose objects are the finite tensor
categories over a field `k` and whose 1-morphisms are the finite bimodule categories. This
file bundles these two kinds of cells, so that one can quantify over them:

* `TensorCat.FinTensorCat k`: a finite tensor category over `k`;
* `TensorCat.FinBimodCat k C D`: a finite bimodule category with `C` acting on the left and
  `D` acting on the right;
* `TensorCat.FinBimodCat.regular C`: the tensor category `C` as a bimodule category over
  itself, the identity 1-morphism of `C`.

The unbundled notions that they package are `TensorCat.IsFiniteAbelian`,
`TensorCat.IsRightExactBilinear` and `TensorCat.BimoduleCategory`, together with Mathlib's
`RigidCategory`, `MonoidalLeftAction` and `MonoidalRightAction`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

set_option linter.checkUnivs false in
/-- A finite tensor category over a field `k`: a `k`-linear category that is abelian and
finite (finite-dimensional morphism spaces, all objects of finite length, enough
projectives, finitely many simple objects up to isomorphism), with a monoidal structure
whose tensor product is right exact and linear in each variable, and that is rigid: every
object has a right dual and a left dual.

Convention: nothing is asked of the endomorphisms of the unit object, which need not be simple.

See more: dsps-dualizable-tensor-categories p.39
See more: dsps-dualizable-tensor-categories p.38 -/
structure FinTensorCat (k : Type w) [Field k] where
  /-- The type of objects. -/
  carrier : Type u
  [category : Category.{v} carrier]
  [preadditive : Preadditive carrier]
  [linear : Linear k carrier]
  [monoidal : MonoidalCategory carrier]
  /-- The underlying linear category is abelian and finite. -/
  isFiniteAbelian : IsFiniteAbelian k carrier
  /-- The tensor product is right exact and linear in each variable. -/
  tensor_bilinear : IsRightExactBilinear k (curriedTensor carrier)
  /-- Every object has a right dual and a left dual. -/
  rigid : Nonempty (RigidCategory carrier)

namespace FinTensorCat

variable {k : Type w} [Field k]

instance instCategory (C : FinTensorCat.{w, v, u} k) : Category.{v} C.carrier :=
  C.category

instance instPreadditive (C : FinTensorCat.{w, v, u} k) : Preadditive C.carrier :=
  C.preadditive

instance instLinear (C : FinTensorCat.{w, v, u} k) : Linear k C.carrier :=
  C.linear

instance instMonoidalCategory (C : FinTensorCat.{w, v, u} k) : MonoidalCategory C.carrier :=
  C.monoidal

instance instIsFiniteAbelian (C : FinTensorCat.{w, v, u} k) : IsFiniteAbelian k C.carrier :=
  C.isFiniteAbelian

/-- The tensor product of a finite tensor category is additive in each variable. -/
instance instMonoidalPreadditive (C : FinTensorCat.{w, v, u} k) :
    MonoidalPreadditive C.carrier :=
  monoidalPreadditive_of_isRightExactBilinear k C.carrier C.tensor_bilinear

/-- The tensor product of a finite tensor category is `k`-linear in each variable. -/
instance instMonoidalLinear (C : FinTensorCat.{w, v, u} k) : MonoidalLinear k C.carrier :=
  monoidalLinear_of_isRightExactBilinear k C.carrier C.tensor_bilinear

end FinTensorCat

/-- A finite bimodule category between finite tensor categories `C` and `D` over `k`: a
`k`-linear category that is abelian and finite, with a left action of `C` and a right
action of `D`, each of them right exact and linear in each variable, and with a middle
associator `(c ⊙ₗ m) ⊙ᵣ d ≅ c ⊙ₗ (m ⊙ᵣ d)` making it a bimodule category. These are the
1-morphisms from `C` to `D` of the 3-category of finite tensor categories.

See more: dsps-dualizable-tensor-categories p.39
See more: dsps-dualizable-tensor-categories p.42 -/
structure FinBimodCat (k : Type w) [Field k] (C D : FinTensorCat.{w, v, u} k) where
  /-- The type of objects. -/
  carrier : Type u
  [category : Category.{v} carrier]
  [preadditive : Preadditive carrier]
  [linear : Linear k carrier]
  [leftAction : MonoidalLeftAction C.carrier carrier]
  [rightAction : MonoidalRightAction D.carrier carrier]
  [bimodule : BimoduleCategory C.carrier D.carrier carrier]
  /-- The underlying linear category is abelian and finite. -/
  isFiniteAbelian : IsFiniteAbelian k carrier
  /-- The left action is right exact and linear in each variable. -/
  leftAction_bilinear :
    IsRightExactBilinear k (MonoidalLeftAction.curriedAction C.carrier carrier)
  /-- The right action is right exact and linear in each variable. -/
  rightAction_bilinear :
    IsRightExactBilinear k (MonoidalRightAction.curriedAction D.carrier carrier)

namespace FinBimodCat

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k}

instance instCategory (M : FinBimodCat k C D) : Category.{v} M.carrier :=
  M.category

instance instPreadditive (M : FinBimodCat k C D) : Preadditive M.carrier :=
  M.preadditive

instance instLinear (M : FinBimodCat k C D) : Linear k M.carrier :=
  M.linear

instance instMonoidalLeftAction (M : FinBimodCat k C D) :
    MonoidalLeftAction C.carrier M.carrier :=
  M.leftAction

instance instMonoidalRightAction (M : FinBimodCat k C D) :
    MonoidalRightAction D.carrier M.carrier :=
  M.rightAction

instance instBimoduleCategory (M : FinBimodCat k C D) :
    BimoduleCategory C.carrier D.carrier M.carrier :=
  M.bimodule

instance instIsFiniteAbelian (M : FinBimodCat k C D) : IsFiniteAbelian k M.carrier :=
  M.isFiniteAbelian

/-- The identity bimodule category of a finite tensor category `C`: the category `C`
itself, with `C` acting on both sides by the tensor product and the associator as middle
associator. It is the identity 1-morphism of `C`. It bundles Mathlib's actions of a
monoidal category on itself with `TensorCat.regularBimoduleCategory`.

See more: dsps-dualizable-tensor-categories p.14 -/
def regular (C : FinTensorCat.{w, v, u} k) : FinBimodCat k C C where
  carrier := C.carrier
  isFiniteAbelian := C.isFiniteAbelian
  leftAction_bilinear := C.tensor_bilinear
  rightAction_bilinear := ⟨C.tensor_bilinear.2, C.tensor_bilinear.1⟩

end FinBimodCat

end TensorCat
