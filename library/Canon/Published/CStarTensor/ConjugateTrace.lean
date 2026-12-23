import Canon.Lemmas.TensorCat.EndScalar
import Canon.TensorCat.Unitary.CStarTensor

/-!
# The two traces of a solution of the conjugate equations

Let `X` be an object of a C*-tensor category whose unit object is simple. A solution of the
conjugate equations for `X` is an object `Y`, the conjugate of `X`, with morphisms
`r : 𝟙 ⟶ Y ⊗ X` and `r̄ : 𝟙 ⟶ X ⊗ Y` such that `r†` and `r̄` are the evaluation and the
coevaluation of a duality of `X` and `Y`. It gives two positive functionals on the endomorphisms
of `X`, for which the strand of `X` is closed into a loop on its left or on its right.

## Main definitions

* `Published.CStarTensor.leftTrace`: the functional `f ↦ r† ∘ (1 ⊗ f) ∘ r`.
* `Published.CStarTensor.rightTrace`: the functional `f ↦ r̄† ∘ (f ⊗ 1) ∘ r̄`.
-/

universe v u

noncomputable section

namespace Published.CStarTensor

open CategoryTheory MonoidalCategory TensorCat DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsCStarTensorCategory C]

/-- The **left trace** on the endomorphisms of an object `X` of a C*-tensor category with simple
unit object, for a solution `r : 𝟙 ⟶ Y ⊗ X`, `r̄ : 𝟙 ⟶ X ⊗ Y` of the conjugate equations: the
linear functional that sends `f : X ⟶ X` to the scalar of `r† ∘ (1 ⊗ f) ∘ r`. The solution is
given as an exact pairing of `X` with `Y`, with evaluation `r†` and coevaluation `r̄`.

See more: chen-standard-lambda-lattices p.33
See more: jordans-sl-n-type p.4
Convention: any solution for the one object `X` is allowed; for a standard solution the left and the right trace agree and are the categorical trace. -/
def leftTrace (hunit : Function.Bijective (algebraMap ℂ (End (𝟙_ C)))) {X Y : C}
    (P : ExactPairing X Y) : (X ⟶ X) →ₗ[ℂ] ℂ where
  toFun f := endScalar ℂ (dagger P.evaluation' ≫ Y ◁ f ≫ P.evaluation')
  map_add' f g := by
    have := IsCStarTensorCategory.monoidalPreadditive (C := C)
    rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add,
      endScalar_add hunit]
  map_smul' c f := by
    have := IsCStarTensorCategory.monoidalLinear (C := C)
    rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
      endScalar_smul hunit, RingHom.id_apply, smul_eq_mul]

/-- The **right trace** on the endomorphisms of an object `X` of a C*-tensor category with simple
unit object, for a solution `r : 𝟙 ⟶ Y ⊗ X`, `r̄ : 𝟙 ⟶ X ⊗ Y` of the conjugate equations: the
linear functional that sends `f : X ⟶ X` to the scalar of `r̄† ∘ (f ⊗ 1) ∘ r̄`. The solution is
given as an exact pairing of `X` with `Y`, with evaluation `r†` and coevaluation `r̄`.

See more: chen-standard-lambda-lattices p.33
See more: jordans-sl-n-type p.4
Convention: any solution for the one object `X` is allowed; for a standard solution the left and the right trace agree and are the categorical trace. -/
def rightTrace (hunit : Function.Bijective (algebraMap ℂ (End (𝟙_ C)))) {X Y : C}
    (P : ExactPairing X Y) : (X ⟶ X) →ₗ[ℂ] ℂ where
  toFun f := endScalar ℂ (P.coevaluation' ≫ f ▷ Y ≫ dagger P.coevaluation')
  map_add' f g := by
    have := IsCStarTensorCategory.monoidalPreadditive (C := C)
    rw [MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add,
      endScalar_add hunit]
  map_smul' c f := by
    have := IsCStarTensorCategory.monoidalLinear (C := C)
    rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
      endScalar_smul hunit, RingHom.id_apply, smul_eq_mul]

end Published.CStarTensor
