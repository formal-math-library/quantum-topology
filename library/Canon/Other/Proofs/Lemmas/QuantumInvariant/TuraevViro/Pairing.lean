import Canon.Other.Proofs.Category.PartialTrace
import Canon.Other.Proofs.QuantumInvariant.TuraevViro.Invariants

/-!
# The pairing of the states of a single end

The functional given by a state of the reversed word, and the evaluation of a word of one end.
-/

open CategoryTheory MonoidalCategory ExactPairing

noncomputable section

namespace Canon.TuraevViro

universe w v u t

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] {κ : Type t} (F : κ → C)

omit [RightRigidCategory C] [PivotalCategory C] in
/-- The evaluation of a tensor product of two pairs is nested. -/
theorem tensor_eval {X₁ X₂ Y₁ Y₂ : C} [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂] :
    @ExactPairing.evaluation C _ _ (X₁ ⊗ X₂) (Y₂ ⊗ Y₁) ExactPairing.tensor =
      (α_ Y₂ Y₁ (X₁ ⊗ X₂)).hom ≫ Y₂ ◁ ((α_ Y₁ X₁ X₂).inv ≫ ε_ X₁ Y₁ ▷ X₂ ≫ (λ_ X₂).hom) ≫
        ε_ X₂ Y₂ := by
  change (𝟙 ((Y₂ ⊗ Y₁) ⊗ X₁ ⊗ X₂) ⊗≫ Y₂ ◁ (ε_ X₁ Y₁ ▷ X₂) ⊗≫ ε_ X₂ Y₂) = _
  monoidal

/-- The evaluation of one end that points along its colour. -/
theorem eval_singleton_true (c : κ) :
    letI := endsPairing F [(c, true)]
    ε_ (endsObject F (reverseEnds [(c, true)])) (endsObject F [(c, true)]) =
      (show (F c ⊗ 𝟙_ C) ⊗ ((F c)ᘁ ⊗ 𝟙_ C) ⟶ 𝟙_ C from
        (ρ_ (F c)).hom ▷ _ ≫ F c ◁ (ρ_ _).hom ≫ pivotalEvaluation (F c)) := by
  let _ : ExactPairing (endObject F (c, false)) (endObject F (c, true)) := endPairing F (c, true)
  let _ := endsPairing F ([] : List (TangleEnd κ))
  refine Eq.trans (congrArg (_ ◁ _ ≫ ·) (tensor_eval (X₁ := endsObject F (reverseEnds []))
    (Y₁ := endsObject F []) (X₂ := endObject F (c, false)) (Y₂ := endObject F (c, true)))) ?_
  change (F c ⊗ 𝟙_ C) ◁ ((λ_ ((F c)ᘁ ⊗ 𝟙_ C)).inv ≫ 𝟙_ C ◁ (ρ_ (F c)ᘁ).hom) ≫
    (α_ (F c) (𝟙_ C) (𝟙_ C ⊗ (F c)ᘁ)).hom ≫ F c ◁ ((α_ (𝟙_ C) (𝟙_ C) (F c)ᘁ).inv ≫
      (ρ_ (𝟙_ C)).hom ▷ (F c)ᘁ ≫ (λ_ (F c)ᘁ).hom) ≫
      ((PivotalCategory.pivotalIso (F c)).hom ▷ (F c)ᘁ ≫ ε_ (F c)ᘁ (F c)ᘁᘁ) = _
  simp only [pivotalEvaluation]
  monoidal

/-- The evaluation of one end that points against its colour. -/
theorem eval_singleton_false (c : κ) :
    letI := endsPairing F [(c, false)]
    ε_ (endsObject F (reverseEnds [(c, false)])) (endsObject F [(c, false)]) =
      (show ((F c)ᘁ ⊗ 𝟙_ C) ⊗ (F c ⊗ 𝟙_ C) ⟶ 𝟙_ C from
        (ρ_ (F c)ᘁ).hom ▷ _ ≫ (F c)ᘁ ◁ (ρ_ _).hom ≫ ε_ (F c) (F c)ᘁ) := by
  let _ : ExactPairing (endObject F (c, true)) (endObject F (c, false)) := endPairing F (c, false)
  let _ := endsPairing F ([] : List (TangleEnd κ))
  refine Eq.trans (congrArg (_ ◁ _ ≫ ·) (tensor_eval (X₁ := endsObject F (reverseEnds []))
    (Y₁ := endsObject F []) (X₂ := endObject F (c, true)) (Y₂ := endObject F (c, false)))) ?_
  change ((F c)ᘁ ⊗ 𝟙_ C) ◁ ((λ_ (F c ⊗ 𝟙_ C)).inv ≫ 𝟙_ C ◁ (ρ_ (F c)).hom) ≫
    (α_ (F c)ᘁ (𝟙_ C) (𝟙_ C ⊗ F c)).hom ≫ (F c)ᘁ ◁ ((α_ (𝟙_ C) (𝟙_ C) (F c)).inv ≫
      (ρ_ (𝟙_ C)).hom ▷ F c ≫ (λ_ (F c)).hom) ≫ ε_ (F c) (F c)ᘁ = _
  monoidal

variable [Preadditive C] (k : Type w) [Field k] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The functional of a state of the reversed word: put it to the right and evaluate. -/
theorem bendState_apply (L : List (TangleEnd κ)) (y : 𝟙_ C ⟶ endsObject F (reverseEnds L)) :
    letI := endsPairing F L
    bendState F k L y = (ρ_ (endsObject F L)).inv ≫ endsObject F L ◁ (y ≫ (ρ_ _).inv) ≫
      (α_ _ _ _).inv ≫ ε_ (endsObject F (reverseEnds L)) (endsObject F L) ▷ 𝟙_ C ≫ (λ_ _).hom := by
  let _ := endsPairing F L
  simp [bendState, Linear.homCongr_apply, HomFinrank.tensorLeftLinearEquiv, tensorLeftHomEquiv]


end Canon.TuraevViro
