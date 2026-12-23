/-
The value of the cap directed from left to right.
-/
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Arcs
import Canon.TensorCat.TensorWord

/-!
# The cap from left to right

The arc over the centre with its ends on the bottom face, directed upwards on the left, has as
value the evaluation on the other side, `TensorCat.rightEval`.

## Main results

* `BordismPresentation.ModularFunctor.presentedVal_rightArc`: the value.
* `BordismPresentation.ModularFunctor.figure_rightArc`: the figure.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB TangleB.RibbonCat
  Autonomous Autonomous.WordCat
open scoped ContDiff

universe v u

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The two ends of the cap from left to right. -/
theorem pts_rightArc (q : C) :
    (if false then boundary (C := C) FreeMonoidalCategory.unit else
      boundary ((FreeMonoidalCategory.of (q, true)).tensor
        (FreeMonoidalCategory.of (q, false)))).pts = ⋃ _ : Fin 1,
      {(((1 / 2 : ℝ), (1 / 2 : ℝ) / 2), ((1 : ℝ), (0 : ℝ) / 2), q, false == false),
        (((1 / 2 : ℝ), (1 + (1 / 2 : ℝ)) / 2), ((1 : ℝ), (0 : ℝ) / 2), q, !false == false)} := by
  rw [iUnion_const]
  ext z
  simp only [Bool.false_eq_true, if_false, boundary]
  rw [Boundary.mem_tensor_pts_iff]
  simp [point]

/-- The cap from left to right. -/
abbrev rightArc (q : C) : Diagram (boundary ((FreeMonoidalCategory.of (q, true)).tensor
    (FreeMonoidalCategory.of (q, false)))) (boundary (C := C) FreeMonoidalCategory.unit) :=
  Diagram.centreArc false false q _ _ rfl (pts_rightArc q)

/-- The figure of the cap from left to right. -/
theorem figure_rightArc (q : C) :
    (rightArc q).figure = Boundary.arcsFigure false 0 (point (q, false)) := by
  refine (figure_arcsDiagram false le_rfl _ _ _ _ _ _ _ _ _ _ rfl (pts_rightArc q)).trans ?_
  simp [Boundary.arcsFigure, point]

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The value of the cap from left to right.** -/
theorem presentedVal_rightArc (hθ : TensorCat.IsRibbon θ) (q : C) :
    (rightArc q).presentedVal hθ (isCentred_boundary _) (isCentred_boundary _) =
      (rowEval _).hom ≫ TensorCat.rightEval θ q ≫ (rowEval _).inv := by
  rw [Diagram.presentedVal_centreArc false false q _ _ rfl (pts_rightArc q) hθ,
    if_neg Bool.false_ne_true,
    evalObjIso_conj_boundary (fun vb vt =>
      (genClass (Gen.cap (S := sig) false)).cval hθ vb vt)]
  refine congrArg (fun m => (rowEval _).hom ≫ m ≫ (rowEval _).inv) ?_
  refine (congrArg (fun m => (rowListIso _).hom ≫ m ≫ (rowListIso _).inv)
    (TangleB.FramedHom.cval_cap hθ false q)).trans ?_
  have er : rowListIso ((FreeMonoidalCategory.of (q, true)).tensor
      (FreeMonoidalCategory.of (q, false))) = whiskerLeftIso q (ρ_ (qᘁ : C)).symm := by
    ext
    show ((𝟙 q ⊗ₘ 𝟙 (qᘁ : C)) ≫ 𝟙 _) ≫ 𝟙 _ ≫
      𝟙 _ ≫ (q ◁ ((ρ_ (qᘁ : C)).inv ≫ ((qᘁ : C) ◁ 𝟙 (𝟙_ C)))) = q ◁ (ρ_ (qᘁ : C)).inv
    simp
  rw [er]
  show (q ◁ (ρ_ (qᘁ : C)).inv) ≫ ((q ◁ (ρ_ (qᘁ : C)).hom) ≫
    (θ.hom.app q ▷ (qᘁ : C)) ≫ (β_ q (qᘁ : C)).hom ≫ ε_ q (qᘁ : C)) ≫
    ((𝟙 (𝟙_ C) ≫ 𝟙 _) ≫ 𝟙 _) = _
  simp [TensorCat.rightEval]

end BordismPresentation.ModularFunctor

end
