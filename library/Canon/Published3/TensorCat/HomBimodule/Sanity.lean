import Canon.Published3.TensorCat.HomBimodule
import Mathlib.CategoryTheory.Bicategory.SingleObj
import Mathlib.CategoryTheory.Category.Cat

/-!
# Tests for the 1-morphisms of a bicategory as bimodule categories

* For the bicategory with one object that a monoidal category gives, this is the monoidal category
  as a bimodule category over itself.
* The endofunctors of two categories act on the functors between them by composition.
-/

namespace Published3.HomBimodule

open CategoryTheory TensorCat

universe v u

section regular

open MonoidalCategory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- In the bicategory with one object of a monoidal category the left action is the tensor
product. -/
theorem actionObj_star_left (x f : C) :
    (homLeftAction (MonoidalSingleObj.star C) (MonoidalSingleObj.star C)).actionObj x f =
      (x ⊗ f : C) :=
  rfl

/-- In the bicategory with one object of a monoidal category the right action is the tensor
product. -/
theorem actionObj_star_right (f y : C) :
    (homRightAction (MonoidalSingleObj.star C) (MonoidalSingleObj.star C)).actionObj f y =
      (f ⊗ y : C) :=
  rfl

/-- In the bicategory with one object of a monoidal category the middle associator is that of the
regular bimodule category. -/
theorem middleAssocIso_star (x f y : C) :
    (homBimodule (MonoidalSingleObj.star C) (MonoidalSingleObj.star C)).middleAssocIso x f y =
      (regularBimoduleCategory C).middleAssocIso x f y :=
  rfl

end regular

/-- The endofunctors of a category act on the functors that start there by composition. -/
theorem actionObj_cat_left (A B : Cat.{v, u}) (x : A ⟶ A) (f : A ⟶ B) (a : A) :
    ((homLeftAction A B).actionObj x f).toFunctor.obj a = f.toFunctor.obj (x.toFunctor.obj a) :=
  rfl

/-- The endofunctors of a category act on the functors that end there by composition. -/
theorem actionObj_cat_right (A B : Cat.{v, u}) (f : A ⟶ B) (y : B ⟶ B) (a : A) :
    ((homRightAction A B).actionObj f y).toFunctor.obj a = y.toFunctor.obj (f.toFunctor.obj a) :=
  rfl

end Published3.HomBimodule
