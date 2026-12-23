/-
The rotation of the morphisms from the unit object of a pivotal category.
-/
import Canon.FrobeniusSchur.Indicator

/-!
# Rotation of morphisms from the unit

In a pivotal category the first tensor factor of a morphism `𝟙 ⟶ V ⊗ W` can be carried round below
the morphism to the last place.  For a tensor power `V^{⊗n}` this gives the operator whose trace is
the `n`-th Frobenius–Schur indicator.

## Main definitions

* `Published3.rotateHom f`: the rotation of the morphism `f`.
* `Published3.rotateHomLinear k V W`: the rotation as a linear map.
* `Published3.tensorPowerRotation k X n`: the rotation of the morphisms `𝟙 ⟶ X^{⊗n}`.
-/

universe w v u

namespace Published3

open CategoryTheory MonoidalCategory

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The **rotation** of the morphism `f : 𝟙 ⟶ V ⊗ W` of a pivotal category: the morphism
`𝟙 ⟶ W ⊗ V` in which the first tensor factor has gone to the last place, round below `f`.

See more: gpt-modified-6j-symbols p.5
Convention: the source has three tensor factors; here `W` stands for the product of all factors but the first. -/
def rotateHom {V W : C} (f : 𝟙_ C ⟶ V ⊗ W) : 𝟙_ C ⟶ W ⊗ V :=
  FrobeniusSchur.rotate f

end

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The rotation as a linear map from the space of the morphisms `𝟙 ⟶ V ⊗ W` to that of the
morphisms `𝟙 ⟶ W ⊗ V`.

See more: gpt-modified-6j-symbols p.5
Convention: the source has three tensor factors; here `W` stands for the product of all factors but the first. -/
def rotateHomLinear (V W : C) : (𝟙_ C ⟶ V ⊗ W) →ₗ[k] (𝟙_ C ⟶ W ⊗ V) where
  toFun := rotateHom
  map_add' := FrobeniusSchur.rotate_add
  map_smul' := FrobeniusSchur.rotate_smul k

/-- The operator `E^{(n)}` of the object `X` on the space of the morphisms from the unit object to
the tensor power `X^{⊗n}`: it moves the first tensor factor to the last place.

See more: egno-tensor-categories p.289
See more: standard textbooks
Convention: any object of a pivotal category linear over a field; the tensor power is bracketed to the right and ends in the unit object, and for `n = 0` the operator is the identity. -/
def tensorPowerRotation (X : C) (n : ℕ) : Module.End k (𝟙_ C ⟶ BraidRep.tensorPow X n) :=
  FrobeniusSchur.rotation k X n

end Published3
