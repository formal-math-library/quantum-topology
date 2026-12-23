/-
Tests for the rotation of the morphisms from the unit object of a pivotal category.
-/
import Canon.FrobeniusSchur.Indicator.Sanity
import Canon.Lemmas.Links3.TensorCat.Rotation
import Canon.Lemmas.Links3.TensorCat.RotationVec
import Canon.Published3.TensorCat.PivotalDuality
import Canon.Published3.TensorCat.Rotation

/-!
# Tests for `Published3.rotateHom`, `rotateHomLinear` and `tensorPowerRotation`

For finite-dimensional vector spaces the rotation exchanges the two tensor factors, and on a triple
tensor power it carries `a ⊗ b ⊗ c` to `b ⊗ c ⊗ a`. In every pivotal category the rotation is
natural, it makes the right coevaluation from the coevaluation, and it is an involution. The `n`-th
power of the operator on the morphisms to the `n`-th tensor power is the identity, and its trace is
the Frobenius–Schur indicator.
-/

namespace Published3.RotationSanity

universe w v u

open CategoryTheory MonoidalCategory Links.Rotation

section VectorSpaces

attribute [local instance] vectorSpacePivotal

/-- Example. For finite-dimensional vector spaces the rotation exchanges the two tensor factors. -/
theorem rotateHom_vectorSpace {V W : FGModuleCat.{0} ℚ} (f : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ V ⊗ W) :
    rotateHom f = f ≫ (β_ V W).hom :=
  rotate_vectorSpace ℚ f

/-- Example. For finite-dimensional vector spaces the linear map exchanges the two tensor factors.
-/
theorem rotateHomLinear_vectorSpace {V W : FGModuleCat.{0} ℚ}
    (f : 𝟙_ (FGModuleCat.{0} ℚ) ⟶ V ⊗ W) : rotateHomLinear ℚ V W f = f ≫ (β_ V W).hom :=
  rotate_vectorSpace ℚ f

/-- Value. For vectors `a`, `b`, `c` of a finite-dimensional vector space `X`, given as linear maps
from the field, the operator `E^{(3)}` carries `a ⊗ b ⊗ c` to `b ⊗ c ⊗ a`. -/
theorem tensorPowerRotation_vectorSpace {X : FGModuleCat.{0} ℚ} (a b c : 𝟙_ _ ⟶ X) :
    tensorPowerRotation ℚ X 3 (tensorPoint a (tensorPoint b (tensorPoint c (𝟙 (𝟙_ _))))) =
      tensorPoint b (tensorPoint c (tensorPoint a (𝟙 (𝟙_ _)))) :=
  rotation_three ℚ a b c

end VectorSpaces

section

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- Property. The rotation is natural in both factors. -/
theorem rotateHom_comp_tensorHom {V V' W W' : C} (f : 𝟙_ C ⟶ V ⊗ W) (g : V ⟶ V') (h : W ⟶ W') :
    rotateHom (f ≫ (g ⊗ₘ h)) = rotateHom f ≫ (h ⊗ₘ g) :=
  rotate_comp_tensorHom f g h

/-- Value. The rotation of the coevaluation `𝟙 ⟶ V ⊗ V*` is the right coevaluation `𝟙 ⟶ V* ⊗ V`. -/
theorem rotateHom_coevaluation (V : C) : rotateHom (η_ V (Vᘁ : C)) = rightCoevaluation V :=
  rotate_coevaluation V

/-- Property. A second rotation gives the morphism back. -/
theorem rotateHom_rotateHom {V W : C} (f : 𝟙_ C ⟶ V ⊗ W) : rotateHom (rotateHom f) = f :=
  rotate_rotate f

end

section

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- Property. The linear maps of the pairs `V`, `W` and `W`, `V` are inverse to each other. -/
theorem rotateHomLinear_comp (V W : C) :
    rotateHomLinear k W V ∘ₗ rotateHomLinear k V W = LinearMap.id :=
  LinearMap.ext fun f => rotate_rotate f

/-- Property of the source. The `n`-th power of the operator `E^{(n)}` is the identity, so that it
gives an action of the cyclic group of order `n`. -/
theorem tensorPowerRotation_pow (X : C) (n : ℕ) : tensorPowerRotation k X n ^ n = 1 :=
  FrobeniusSchur.Sanity.rotation_pow_self k X n

/-- Property of the source. The trace of the operator `E^{(n)}` is the `n`-th Frobenius–Schur
indicator of the library. -/
theorem trace_tensorPowerRotation (X : C) (n : ℕ) :
    LinearMap.trace k _ (tensorPowerRotation k X n) = FrobeniusSchur.indicator k n X :=
  rfl

end

end Published3.RotationSanity
