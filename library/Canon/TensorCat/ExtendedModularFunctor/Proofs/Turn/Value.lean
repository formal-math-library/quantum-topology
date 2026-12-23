/-
The value of a turned coupon.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.GlueMor
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Turn.Expression

/-!
# The value of a turned coupon

With the twist, the braiding and the evaluation on the upper turn, the turned coupon of the mate
of a pairing has the value of the mate of the pairing turned round by the braiding and the twist.

## Main results

* `BordismPresentation.ModularFunctor.mate_whiskerRight_evaluation`.
* `BordismPresentation.ModularFunctor.eval_turnedExpr`.
-/

open CategoryTheory MonoidalCategory RibbonDiagramB

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The mate followed by the evaluation is the pairing. -/
theorem mate_whiskerRight_evaluation {p q : C} (c : q ⊗ p ⟶ 𝟙_ C) :
    mate c ▷ p ≫ ε_ p pᘁ = c := by
  refine Eq.trans ?_ ((tensorRightHomEquiv q p pᘁ (𝟙_ C)).symm_apply_apply c)
  show (tensorRightHomEquiv q p pᘁ (𝟙_ C) c ≫ (λ_ pᘁ).hom) ▷ p ≫ ε_ p pᘁ =
    tensorRightHomEquiv q p pᘁ (𝟙_ C) c ▷ p ≫ (α_ _ _ _).hom ≫ _ ◁ ε_ p pᘁ ≫ (ρ_ _).hom
  rw [comp_whiskerRight, Category.assoc]
  congr 1
  rw [← cancel_epi (α_ (𝟙_ C) pᘁ p).inv]
  simp [← unitors_equal]

variable [BraidedCategory C]

/-- The expression of a turned coupon composes with the unit, the coupon and the upper turn. -/
theorem eval_turnedExpr_eq (θ : 𝟭 C ≅ 𝟭 C) {p q : C} (g : p ⟶ qᘁ)
    {R : RibbonDiagramB C ((FreeMonoidalCategory.of (q, true)).tensor (.of (q, false))) .unit}
    {r : q ⊗ qᘁ ⟶ 𝟙_ C} (hR : RibbonDiagramB.eval θ R = r) :
    RibbonDiagramB.eval θ (turnedExpr g R) =
      (ρ_ q).inv ≫ q ◁ η_ p pᘁ ≫ (α_ q p pᘁ).inv ≫ (q ◁ g ≫ r) ▷ pᘁ ≫ (λ_ pᘁ).hom := by
  have h : RibbonDiagramB.eval θ (turnedExpr g R) =
      ((((λ_ q).inv ≫ (ρ_ (𝟙_ C ⊗ q)).inv) ≫ (𝟙 (𝟙_ C ⊗ q) ⊗ₘ η_ p pᘁ)) ≫
        (𝟙 (𝟙_ C ⊗ q) ⊗ₘ (g ⊗ₘ 𝟙 pᘁ)) ≫
          (((λ_ q).hom ⊗ₘ 𝟙 (qᘁ ⊗ pᘁ)) ≫ (α_ q qᘁ pᘁ).inv ≫
            (𝟙 (q ⊗ qᘁ) ⊗ₘ (ρ_ pᘁ).inv))) ≫
        ((RibbonDiagramB.eval θ R ⊗ₘ 𝟙 (pᘁ ⊗ 𝟙_ C)) ≫
          ((λ_ (pᘁ ⊗ 𝟙_ C)).hom ≫ (ρ_ pᘁ).hom)) ≫ 𝟙 pᘁ ≫ 𝟙 pᘁ := rfl
  rw [h, hR]
  simp only [MonoidalCategory.tensorHom_def]
  monoidal

/-- **The value of the turned coupon of a mate.** -/
theorem eval_turnedExpr (θ : 𝟭 C ≅ 𝟭 C) {p q : C} (c : p ⊗ q ⟶ 𝟙_ C)
    {R : RibbonDiagramB C ((FreeMonoidalCategory.of (q, true)).tensor (.of (q, false))) .unit}
    (hR : (RibbonDiagramB.eval θ R : q ⊗ qᘁ ⟶ 𝟙_ C) =
      (θ.hom.app q ▷ qᘁ) ≫ (β_ q qᘁ).hom ≫ ε_ q qᘁ) :
    (RibbonDiagramB.eval θ (turnedExpr (mate c) R) : q ⟶ pᘁ) =
      mate (θ.hom.app q ▷ p ≫ (β_ q p).hom ≫ c) := by
  have key : ∀ t : q ⟶ q, q ◁ mate c ≫ t ▷ qᘁ ≫ (β_ q qᘁ).hom ≫ ε_ q qᘁ =
      t ▷ p ≫ (β_ q p).hom ≫ c := fun t => by
    rw [← Category.assoc, whisker_exchange, Category.assoc,
      BraidedCategory.braiding_naturality_right_assoc, mate_whiskerRight_evaluation]
  rw [eval_turnedExpr_eq θ (mate c) hR]
  refine Eq.trans ?_ (congrArg mate (key (θ.hom.app q)))
  show _ = ((ρ_ q).inv ≫ q ◁ η_ p pᘁ ≫ (α_ q p pᘁ).inv ≫ _ ▷ pᘁ) ≫ (λ_ pᘁ).hom
  simp only [Category.assoc]

end BordismPresentation.ModularFunctor

end
