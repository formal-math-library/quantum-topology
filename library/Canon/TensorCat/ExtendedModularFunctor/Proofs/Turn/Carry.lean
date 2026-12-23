/-
Diffeomorphisms of space carrying a ribbon diagram without coupons along an isotopy.
-/
import Canon.Lemmas.RibbonGraph.AxisGerm
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Value
import Canon.Lemmas.RibbonGraph.RowSqueeze
import Canon.Lemmas.RibbonGraph.Surface.DiscWords.Drawn
import Canon.Lemmas.RibbonTangleFunctor.Proofs.Motion

/-!
# Carrying a diagram without coupons along isotopies

A diffeomorphism of space with compact support in the open cube carries the figure of a ribbon
diagram without coupons exactly onto the figure of an isotopic one. In particular every diagram
without coupons is carried in this way onto the drawing of an expression in elementary graphs,
which then has the value of the diagram.

## Main results

* `BordismPresentation.ModularFunctor.exists_carry`: isomorphic diagrams.
* `BordismPresentation.ModularFunctor.exists_drawn_carry`: diagrams carried onto drawings.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB ComparisonTheorems.RibbonTangleFunctor
open scoped ContDiff Manifold

universe v u

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **Isotopic diagrams without coupons are carried into each other.** If two diagrams without
coupons between centred boundaries are isomorphic, then a diffeomorphism of space which preserves
the orientation and moves points in a compact subset of the open cube only carries the figure of
the first exactly onto the figure of the second. -/
theorem exists_carry {A B : Boundary C} (hA : A.IsCentred) (hB : B.IsCentred) {D D' : Diagram A B}
    (h0 : D.graph.coupons = 0) (h : D.Isomorphic D') :
    ∃ (Θ : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ))
      (K : Set (ℝ × ℝ × ℝ)), IsCompact K ∧ K ⊆ openCube ∧ (∀ x ∉ K, Θ x = x) ∧
        (∀ x, 0 < det3 (fderiv ℝ Θ x (1, 0, 0)) (fderiv ℝ Θ x (0, 1, 0))
          (fderiv ℝ Θ x (0, 0, 1))) ∧
        D'.figure = D.figure.map Θ := by
  obtain ⟨Ψ, hΨ, hfig⟩ := exists_supportedFamily_of_isDeformableTo (h.isDeformableTo hA hB)
    ((Diagram.coupons_eq_zero_iff_figure D).1 h0)
  obtain ⟨K, hK, hKo, hfix⟩ := hΨ.2.2.2
  have hdet : ∀ x, 0 < det3 (fderiv ℝ (Ψ 1) x (1, 0, 0)) (fderiv ℝ (Ψ 1) x (0, 1, 0))
      (fderiv ℝ (Ψ 1) x (0, 0, 1)) := fun x => det3_eq_det _ ▸ hΨ.det_fderiv_pos 1 x
  obtain ⟨Θ, hΘ⟩ := exists_diffeomorph_of_det3_pos (hΨ.contDiff 1) (hΨ.bijective 1).1 hdet hK
    (hfix 1)
  exact ⟨Θ, K, hK, hKo, fun x hx => hΘ ▸ hfix 1 x hx, fun x => hΘ ▸ hdet x, hΘ ▸ hfig⟩

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C]

/-- Isomorphic diagrams have the same value. -/
private theorem presentedVal_eq_of_isomorphic {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)
    {A B : Boundary C} (hA : A.IsCentred) (hB : B.IsCentred) {D D' : Diagram A B}
    (h : D.Isomorphic D') : D.presentedVal hθ hA hB = D'.presentedVal hθ hA hB := by
  induction h with
  | rel _ _ h => exact h.presentedVal_eq hθ hA hB
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- **A diagram without coupons is carried onto a drawing of the same value.** -/
theorem exists_drawn_carry {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)
    {X Y : FreeMonoidalCategory (C × Bool)}
    (T : Diagram (RibbonDiagramB.boundary X) (RibbonDiagramB.boundary Y))
    (h0 : T.graph.coupons = 0) :
    ∃ D : RibbonDiagramB C X Y, D.IsTangle ∧
      T.presentedVal hθ (RibbonDiagramB.isCentred_boundary X)
          (RibbonDiagramB.isCentred_boundary Y) =
        (RibbonDiagramB.rowEval X).hom ≫ RibbonDiagramB.eval θ D ≫
          (RibbonDiagramB.rowEval Y).inv ∧
      ∃ (Θ : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ))
        (K : Set (ℝ × ℝ × ℝ)), IsCompact K ∧ K ⊆ openCube ∧ (∀ x ∉ K, Θ x = x) ∧
          (∀ x, 0 < det3 (fderiv ℝ Θ x (1, 0, 0)) (fderiv ℝ Θ x (0, 1, 0))
            (fderiv ℝ Θ x (0, 0, 1))) ∧
          D.figure = T.figure.map Θ := by
  obtain ⟨D, hD, E, hE, hiso⟩ := T.exists_isomorphic_drawn h0
  obtain ⟨Θ, K, hK, hKo, hfix, hdet, hfig⟩ := exists_carry (RibbonDiagramB.isCentred_boundary X)
    (RibbonDiagramB.isCentred_boundary Y) h0 hiso
  refine ⟨D, hD, ?_, Θ, K, hK, hKo, hfix, hdet, hE ▸ hfig⟩
  rw [presentedVal_eq_of_isomorphic hθ _ _ hiso]
  exact RibbonDiagramB.hasValue_presentedVal hθ D E hE

end BordismPresentation.ModularFunctor

end
