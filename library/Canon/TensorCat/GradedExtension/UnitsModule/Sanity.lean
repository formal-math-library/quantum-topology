/-
Tests for the coefficient module of the twists.
-/
import Canon.TensorCat.GradedExtension.UnitsModule
import Mathlib.Algebra.Field.ZMod
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Tests for `unitsModule`

* The action is trivial, and the sum of two coefficients is the product of the units.
* The first cohomology with these coefficients is the group of characters `G → k^×`.
* Over the fields with three and five elements there are two and four coefficients, the units.
-/

noncomputable section

namespace TensorCat.UnitsModuleSanity

universe w

variable {k : Type w} [Field k] {G : Type w} [Group G]

/-- The action on the coefficients is trivial. -/
theorem unitsModule_apply (g : G) (a : unitsModule k G) : (unitsModule k G).ρ g a = a :=
  rfl

/-- The coefficients are the units of the field, and their sum is the product of the units. -/
theorem exists_equiv_units : ∃ e : unitsModule k G ≃ kˣ, ∀ a b, e (a + b) = e a * e b :=
  ⟨Additive.toMul, fun _ _ => rfl⟩

/-- The first cohomology classes are the characters `G → k^×`, and their sum is the product. -/
theorem exists_H1_equiv : ∃ e : groupCohomology.H1 (unitsModule k G) ≃ (G →* kˣ),
    ∀ a b, e (a + b) = e a * e b := by
  let i := (groupCohomology.H1IsoOfIsTrivial (unitsModule k G)).toLinearEquiv
  let j : (Additive G →+ Additive kˣ) ≃ (G →* kˣ) := MonoidHom.toAdditive.symm
  exact ⟨i.toEquiv.trans j, fun a b => congrArg j (map_add i a b)⟩

/-- The field with three elements has two units. -/
theorem card_unitsModule_three : Nat.card (unitsModule (ZMod 3) PUnit.{1}) = 2 := by
  change Nat.card (Additive (ZMod 3)ˣ) = 2
  rw [Nat.card_congr Additive.toMul, Nat.card_units]
  simp

/-- The field with five elements has four units, not all of them square roots of one. -/
theorem card_unitsModule_five [Fact (Nat.Prime 5)] :
    Nat.card (unitsModule (ZMod 5) PUnit.{1}) = 4 := by
  change Nat.card (Additive (ZMod 5)ˣ) = 4
  rw [Nat.card_congr Additive.toMul, Nat.card_units]
  simp

end TensorCat.UnitsModuleSanity

end
