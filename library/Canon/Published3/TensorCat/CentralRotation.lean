/-
Rotation of morphisms around an object of the Drinfeld centre.
-/
import Canon.Lemmas.FrobeniusSchur.GenRotation
import Canon.Published3.TensorCat.PivotalDuality

/-!
# Rotation around an object of the Drinfeld centre

Let `X` be an object of the Drinfeld centre of a pivotal category, that is an object with a
half-braiding `X ⊗ U ≅ U ⊗ X`.  In a morphism from `X` to a tensor product `V ⊗ W` the first factor
can be led below the morphism, across `X`, to the last place.  For a tensor power of one object `V`
this is the rotation operator `E_{X,V}^{(n)}` of Ng and Schauenburg; the traces of its powers are
the generalized Frobenius–Schur indicators.

## Main definitions

* `Published3.centralRotate X f`: the morphism `f` with its first tensor factor in the last place.
* `Published3.centralRotateBack X g`: the morphism `g` with its last tensor factor in the first
  place.
* `Published3.centralRotation k X V n`: the rotation operator on the morphisms `X ⟶ V^{⊗(n+1)}`, as
  an invertible operator.
-/

universe w v u

namespace Published3

open CategoryTheory MonoidalCategory

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- The **rotation** of a morphism `f : X ⟶ V ⊗ W` around an object `X` of the Drinfeld centre of a
pivotal category: the morphism `X ⟶ W ⊗ V` in which the first tensor factor has gone to the last
place, below `f` and across `X`. It is the composite
`X ⟶ (V* ⊗ V) ⊗ X ⟶ V* ⊗ (X ⊗ V) ⟶ V* ⊗ ((V ⊗ W) ⊗ V) ⟶ W ⊗ V` of the right coevaluation of `V`, the
inverse of the half-braiding `X ⊗ V ≅ V ⊗ X`, the morphism `f`, and the evaluation of `V`.

See more: standard notion (Ng, Schauenburg, Congruence subgroups and generalized Frobenius-Schur indicators, Section 2) -/
def centralRotate (X : Center C) {V W : C} (f : X.1 ⟶ V ⊗ W) : X.1 ⟶ W ⊗ V :=
  (λ_ X.1).inv ≫ rightCoevaluation V ▷ X.1 ≫ (α_ (Vᘁ : C) V X.1).hom ≫
    (Vᘁ : C) ◁ ((X.2.β V).inv ≫ f ▷ V ≫ (α_ V W V).hom) ≫ (α_ (Vᘁ : C) V (W ⊗ V)).inv ≫
    ε_ V (Vᘁ : C) ▷ (W ⊗ V) ≫ (λ_ (W ⊗ V)).hom

/-- The **inverse rotation** of a morphism `g : X ⟶ W ⊗ V` around an object `X` of the Drinfeld
centre of a pivotal category: the morphism `X ⟶ V ⊗ W` in which the last tensor factor has gone to
the first place, below `g` and across `X`. It is the composite
`X ⟶ X ⊗ (V ⊗ V*) ⟶ (V ⊗ X) ⊗ V* ⟶ (V ⊗ (W ⊗ V)) ⊗ V* ⟶ V ⊗ W` of the coevaluation of `V`, the
half-braiding `X ⊗ V ≅ V ⊗ X`, the morphism `g`, and the right evaluation of `V`.

See more: standard notion (Ng, Schauenburg, Congruence subgroups and generalized Frobenius-Schur indicators, Section 2) -/
def centralRotateBack (X : Center C) {V W : C} (g : X.1 ⟶ W ⊗ V) : X.1 ⟶ V ⊗ W :=
  (ρ_ X.1).inv ≫ X.1 ◁ η_ V (Vᘁ : C) ≫ (α_ X.1 V (Vᘁ : C)).inv ≫
    ((X.2.β V).hom ≫ V ◁ g ≫ (α_ V W V).inv) ▷ (Vᘁ : C) ≫ (α_ (V ⊗ W) V (Vᘁ : C)).hom ≫
    (V ⊗ W) ◁ rightEvaluation V ≫ (ρ_ (V ⊗ W)).hom

end

/-- The **rotation operator** `E_{X,V}^{(n)}` of Ng and Schauenburg as an invertible operator, for
an object `X` of the Drinfeld centre of a pivotal category linear over a field `k` and a tensor
power of the object `V` with at least one factor. It takes a morphism from `X` to the tensor power
to the morphism in which the first tensor factor has gone to the last place, around `X`.

See more: standard notion (Ng, Schauenburg, Congruence subgroups and generalized Frobenius-Schur indicators, Section 2)
Convention: `n` counts the factors after the first; the tensor power is bracketed to the right and ends in the unit object. -/
def centralRotation (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RightRigidCategory C] [PivotalCategoryB C] (X : Center C) (V : C) (n : ℕ) :
    (Module.End k (X.1 ⟶ BraidRep.tensorPow V (n + 1)))ˣ where
  val := FrobeniusSchur.genIndicator.rotation k X V (n + 1)
  inv := FrobeniusSchur.genIndicator.rotationInv k X V (n + 1)
  val_inv := FrobeniusSchur.genIndicator.rotation_mul_rotationInv_succ k X V n
  inv_val := FrobeniusSchur.genIndicator.rotationInv_mul_rotation_succ k X V n

end Published3
