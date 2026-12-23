/-
The self-duality of a Frobenius object in a monoidal category.
-/
import Canon.CategoryTheory.Monoidal.Frobenius
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The self-duality of a Frobenius object

A Frobenius object `X` of a monoidal category is its own dual, on both sides: its unit followed by
its comultiplication and its multiplication followed by its counit satisfy the two zigzag
identities. For a Frobenius algebra over a field the second map is the Frobenius pairing
`a ⊗ b ↦ ε (a * b)` and the first one is the copairing inverse to it.

* `Published.TensorCategory.frobeniusExactPairing` is this duality.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj

open scoped CategoryTheory.Obj

namespace Published.TensorCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The *self-duality of a Frobenius object* `X`, with structure maps `η`, `μ`, `ε` and `Δ`: the
coevaluation is `Δ ∘ η : 𝟙 ⟶ X ⊗ X` and the evaluation is `ε ∘ μ : X ⊗ X ⟶ 𝟙`.

See more: muger-subfactors-categories-i p.15 -/
@[instance_reducible]
def frobeniusExactPairing (X : C) [FrobeniusObj X] : ExactPairing X X where
  coevaluation' := η[X] ≫ Δ[X]
  evaluation' := μ[X] ≫ ε[X]
  coevaluation_evaluation' := by
    have h := FrobeniusObj.mul_comul' X
    calc
      X ◁ (η[X] ≫ Δ[X]) ≫ (α_ X X X).inv ≫ (μ[X] ≫ ε[X]) ▷ X =
          X ◁ η[X] ≫ (X ◁ Δ[X] ≫ (α_ X X X).inv ≫ μ[X] ▷ X) ≫ ε[X] ▷ X := by
        simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
      _ = (X ◁ η[X] ≫ μ[X]) ≫ Δ[X] ≫ ε[X] ▷ X := by simp only [← h, Category.assoc]
      _ = (ρ_ X).hom ≫ (λ_ X).inv := by rw [MonObj.mul_one, counit_comul]
  evaluation_coevaluation' := by
    have h := FrobeniusObj.mul_comul X
    calc
      (η[X] ≫ Δ[X]) ▷ X ≫ (α_ X X X).hom ≫ X ◁ (μ[X] ≫ ε[X]) =
          η[X] ▷ X ≫ (Δ[X] ▷ X ≫ (α_ X X X).hom ≫ X ◁ μ[X]) ≫ X ◁ ε[X] := by
        simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc]
      _ = (η[X] ▷ X ≫ μ[X]) ≫ Δ[X] ≫ X ◁ ε[X] := by simp only [← h, Category.assoc]
      _ = (λ_ X).hom ≫ (ρ_ X).inv := by rw [MonObj.one_mul, comul_counit]

end Published.TensorCategory
