import Canon.Other.Proofs.Category.Modular.Basic
import Canon.Other.Proofs.Category.TensorPower
import Mathlib.CategoryTheory.Abelian.Basic

/-!
# The Reshetikhin–Turaev space of a closed surface

For a fusion category with finitely many classes of simple objects, the handle object is the sum
of the products of the simple objects with their duals, and the space of a closed surface of
genus `g` in the Reshetikhin–Turaev theory is the space of morphisms from the unit to its `g`-th
tensor power.
-/

open CategoryTheory MonoidalCategory Limits

namespace Canon

universe v u

noncomputable section

variable (C : Type u) [Category.{v} C] [Abelian C] [MonoidalCategory C] [RightRigidCategory C]
  [Finite (SimpleClass C)]

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

/-- The handle object of a category with finitely many classes of simple objects: the direct sum,
over these classes, of a representative tensored with its dual.


-/
def handleObject : C :=
  ⨁ fun s : SimpleClass C => s.rep ⊗ (s.rep)ᘁ

/-- The space that the Reshetikhin–Turaev theory of a modular category assigns to a closed
surface of genus `g`: the morphisms from the unit object to the `g`-th tensor power of the handle
object. For `g = 0` it is the endomorphism space of the unit.


-/
def rtStateSpace (g : ℕ) : Type v :=
  𝟙_ C ⟶ tensorPow (handleObject C) g

instance (g : ℕ) : AddCommGroup (rtStateSpace C g) := by
  unfold rtStateSpace
  infer_instance

instance (k : Type*) [Field k] [Linear k C] (g : ℕ) : Module k (rtStateSpace C g) := by
  unfold rtStateSpace
  infer_instance

end

end Canon
