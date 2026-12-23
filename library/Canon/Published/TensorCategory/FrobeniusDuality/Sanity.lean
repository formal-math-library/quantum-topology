/-
Tests for the self-duality of a Frobenius object.
-/
import Canon.Published.TensorCategory.FrobeniusDuality
import Canon.Lemmas.TensorCat.FRS.FGFrobenius
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Tests for the self-duality of a Frobenius object

* For a finite-dimensional Frobenius algebra the evaluation is the Frobenius pairing
  `a ⊗ b ↦ ε (a * b)`. On matrices with the trace it is `a ⊗ b ↦ tr (a * b)`, and the coevaluation
  is `∑ E i j ⊗ E j i`.
* The evaluation is associative. Evaluation and coevaluation give back the counit and the
  comultiplication.
* For a twisted trace the evaluation is not symmetric.
* In the category of types the two truth values are a monoid and a comonoid, but not their own
  dual.
-/

namespace Published.TensorCategory

namespace FrobeniusDualitySanity

open CategoryTheory MonoidalCategory MonObj ComonObj

open scoped CategoryTheory.Obj TensorProduct

universe v u

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (X : C) [FrobeniusObj X]

/-- Property. The evaluation is associative: `⟨a b, c⟩ = ⟨a, b c⟩`. -/
theorem mul_evaluation :
    μ[X] ▷ X ≫ (frobeniusExactPairing X).evaluation' =
      (α_ X X X).hom ≫ X ◁ μ[X] ≫ (frobeniusExactPairing X).evaluation' := by
  change μ[X] ▷ X ≫ μ[X] ≫ ε[X] = (α_ X X X).hom ≫ X ◁ μ[X] ≫ μ[X] ≫ ε[X]
  rw [← Category.assoc, MonObj.mul_assoc]
  simp only [Category.assoc]

/-- Property. The pairing with the unit is the counit: `⟨1, a⟩ = ε a = ⟨a, 1⟩`. -/
theorem one_evaluation :
    η[X] ▷ X ≫ (frobeniusExactPairing X).evaluation' = (λ_ X).hom ≫ ε[X] ∧
      X ◁ η[X] ≫ (frobeniusExactPairing X).evaluation' = (ρ_ X).hom ≫ ε[X] := by
  change η[X] ▷ X ≫ μ[X] ≫ ε[X] = _ ∧ X ◁ η[X] ≫ μ[X] ≫ ε[X] = _
  rw [← Category.assoc, MonObj.one_mul, ← Category.assoc, MonObj.mul_one]
  exact ⟨rfl, rfl⟩

/-- Property. The comultiplication is the product with the coevaluation, from either side. -/
theorem comul_eq :
    Δ[X] = (λ_ X).inv ≫ (frobeniusExactPairing X).coevaluation' ▷ X ≫ (α_ X X X).hom ≫ X ◁ μ[X] ∧
      Δ[X] =
        (ρ_ X).inv ≫ X ◁ (frobeniusExactPairing X).coevaluation' ≫ (α_ X X X).inv ≫ μ[X] ▷ X := by
  change Δ[X] = (λ_ X).inv ≫ (η[X] ≫ Δ[X]) ▷ X ≫ (α_ X X X).hom ≫ X ◁ μ[X] ∧
    Δ[X] = (ρ_ X).inv ≫ X ◁ (η[X] ≫ Δ[X]) ≫ (α_ X X X).inv ≫ μ[X] ▷ X
  rw [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc,
    ← FrobeniusObj.mul_comul X, ← FrobeniusObj.mul_comul' X, ← Category.assoc (η[X] ▷ X),
    ← Category.assoc (X ◁ η[X]), MonObj.one_mul, MonObj.mul_one]
  simp

end General

section Algebra

variable (k : Type u) [Field k] (A : Type u) [Ring A] [Algebra k A] [Module.Finite k A]
  [Coalgebra k A] [FrobeniusAlgebra k A]

attribute [local instance] FGModuleCat.frobeniusObj

/-- Example. For a finite-dimensional Frobenius algebra the evaluation is the Frobenius pairing
`a ⊗ b ↦ ε (a * b)`. -/
theorem evaluation_tmul (a b : A) :
    (frobeniusExactPairing (FGModuleCat.of k A)).evaluation'.hom.hom (a ⊗ₜ[k] b) =
      Coalgebra.counit (R := k) (a * b) :=
  rfl

/-- Example. For a finite-dimensional Frobenius algebra the coevaluation sends `1` to the
comultiplication of the identity. -/
theorem coevaluation_one :
    (frobeniusExactPairing (FGModuleCat.of k A)).coevaluation'.hom.hom (1 : k) =
      Coalgebra.comul (R := k) (1 : A) :=
  congrArg (Coalgebra.comul (R := k)) (map_one (algebraMap k A))

end Algebra

section Matrix

attribute [local instance] FGModuleCat.matrixFrobenius

/-- Value. On the rational `2 × 2` matrices with the trace as counit the evaluation is
`a ⊗ b ↦ tr (a * b)`. -/
theorem matrix_evaluation (a b : Matrix (Fin 2) (Fin 2) ℚ) :
    (frobeniusExactPairing (FGModuleCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))).evaluation'.hom.hom
      (a ⊗ₜ[ℚ] b) = Matrix.trace (a * b) :=
  rfl

/-- Value. On these matrices the coevaluation sends `1` to `∑ E i j ⊗ E j i`. -/
theorem matrix_coevaluation :
    (frobeniusExactPairing (FGModuleCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))).coevaluation'.hom.hom
      (1 : ℚ) = ∑ p : Fin 2 × Fin 2,
        Matrix.single p.1 p.2 (1 : ℚ) ⊗ₜ[ℚ] Matrix.single p.2 p.1 (1 : ℚ) := by
  let _ := Frobenius.matrixCoalgebra ℚ (Fin 2)
  have _ : FrobeniusAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
    FrobeniusAlgebra.of_copairing _ _ _ _ _ _
  refine (coevaluation_one ℚ (Matrix (Fin 2) (Fin 2) ℚ)).trans ?_
  refine (Frobenius.copairingComul_apply Finset.univ _ _ _).trans ?_
  simp only [_root_.one_mul]

end Matrix

section Shear

attribute [local instance] FGModuleCat.shearFrobenius

/-- Value. The evaluation need not be symmetric: with the counit `a ↦ tr (a * u)` for the shear
`u = !![1, 1; 0, 1]` it sends `E₁₀ ⊗ E₀₀` to `1`. -/
theorem shear_evaluation :
    (frobeniusExactPairing (FGModuleCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))).evaluation'.hom.hom
      (Matrix.single 1 0 (1 : ℚ) ⊗ₜ[ℚ] Matrix.single 0 0 (1 : ℚ)) = (1 : ℚ) := by
  change Matrix.trace ((Matrix.single 1 0 1 * Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℚ) *
      !![1, 1; 0, 1]) = 1
  simp [Matrix.trace, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two]

/-- Value. With the same counit the evaluation sends `E₀₀ ⊗ E₁₀` to `0`. -/
theorem shear_evaluation_swap :
    (frobeniusExactPairing (FGModuleCat.of ℚ (Matrix (Fin 2) (Fin 2) ℚ))).evaluation'.hom.hom
      (Matrix.single 0 0 (1 : ℚ) ⊗ₜ[ℚ] Matrix.single 1 0 (1 : ℚ)) = (0 : ℚ) := by
  change Matrix.trace ((Matrix.single 0 0 1 * Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) ℚ) *
      !![1, 1; 0, 1]) = 0
  simp

end Shear

section NonExample

/-- Non-example. The two truth values, with conjunction and the diagonal, are a monoid and a
comonoid in the category of types, but they are not their own dual. -/
theorem isEmpty_exactPairing_bool : IsEmpty (ExactPairing Bool Bool) := by
  refine ⟨fun p => ?_⟩
  have h (x : Bool) : (p.coevaluation' PUnit.unit).1 = x :=
    congrArg (fun q : Bool × PUnit => q.1)
      (ConcreteCategory.congr_hom p.evaluation_coevaluation' ((PUnit.unit, x) : PUnit × Bool))
  exact Bool.false_ne_true ((h false).symm.trans (h true))

end NonExample

end FrobeniusDualitySanity

end Published.TensorCategory
