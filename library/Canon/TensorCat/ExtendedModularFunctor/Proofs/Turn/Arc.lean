/-
The cap against the elementary direction, carried onto a drawing.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Turn.Carry
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Turn.RightArc

/-!
# The cap against the elementary direction

The caps of the elementary graphs are directed one way.  The arc directed the other way is
carried by a diffeomorphism of the cube onto the drawing of an expression without coupons whose
value is the evaluation of the pairing twisted by the twist.

## Main results

* `BordismPresentation.ModularFunctor.exists_drawn_revCap`.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB
open scoped ContDiff Manifold

universe v u

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The reversed cap is carried onto a drawing** of value the twist, the braiding and the
evaluation. -/
theorem exists_drawn_revCap (hθ : TensorCat.IsRibbon θ) (q : C) :
    ∃ (D : RibbonDiagramB C
        ((FreeMonoidalCategory.of (q, true)).tensor (FreeMonoidalCategory.of (q, false)))
        FreeMonoidalCategory.unit)
      (Θ : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ))
      (K : Set (ℝ × ℝ × ℝ)), D.IsTangle ∧ IsCompact K ∧ K ⊆ openCube ∧ (∀ x ∉ K, Θ x = x) ∧
        (∀ x, 0 < det3 (fderiv ℝ Θ x (1, 0, 0)) (fderiv ℝ Θ x (0, 1, 0))
          (fderiv ℝ Θ x (0, 0, 1))) ∧
        D.figure = (Boundary.arcsFigure false 0 (point (q, false))).map Θ ∧
        (RibbonDiagramB.eval θ D : q ⊗ (qᘁ : C) ⟶ 𝟙_ C) =
          (θ.hom.app q ▷ (qᘁ : C)) ≫ (β_ q (qᘁ : C)).hom ≫ ε_ q (qᘁ : C) := by
  obtain ⟨D, hD, hval, Θ, K, hK, hKo, hfix, hdet, hfig⟩ := exists_drawn_carry hθ (rightArc q) rfl
  refine ⟨D, Θ, K, hD, hK, hKo, hfix, hdet,
    hfig.trans (congrArg (Figure.map Θ) (figure_rightArc q)), ?_⟩
  rw [presentedVal_rightArc hθ q] at hval
  exact ((cancel_mono _).1 ((cancel_epi _).1 hval)).symm

end BordismPresentation.ModularFunctor

end
