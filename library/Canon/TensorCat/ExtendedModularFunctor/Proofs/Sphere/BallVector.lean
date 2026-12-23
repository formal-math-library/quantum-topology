/-
The linear map of the balls with one coupon.
-/
import Canon.Lemmas.RibbonDiagram.EmptyFigure
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.BallFamily
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Substitution

/-!
# Vectors of drawn balls

When the colours are projective and a theory respects evaluations, a ball drawn by an expression
under a fixed roof has a vector that depends linearly on the evaluation of the expression alone.

## Main definitions

* `BordismPresentation.ModularFunctor.ballVector`: the vector of the ball with one coupon.
* `BordismPresentation.ModularFunctor.ballMap`: the same as a linear map.

## Main results

* `BordismPresentation.ModularFunctor.vector_drawnBall`.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning RibbonGraphB Set

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {Y Y' : FreeMonoidalCategory (C × Bool)}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A row with an entry has a point. -/
theorem exists_mem_boundary {X : FreeMonoidalCategory (C × Bool)}
    (h : RibbonDiagramB.ends X ≠ []) : ∃ a, a ∈ (RibbonDiagramB.boundary X).pts :=
  nonempty_iff_ne_empty.2 fun e => h (RibbonDiagramB.ends_eq_nil_of_boundary_pts X e)

variable (C) in
/-- The colours are projective, as they are in a semisimple category. -/
abbrev AllProjective : Prop :=
  ∀ X : C, Projective X

/-- A drawing of an expression under a roof gives an admissible ball. -/
theorem isAdmissible_of_ballExpr (hproj : AllProjective C) (hY : RibbonDiagramB.ends Y ≠ [])
    (M : CGP.UnitBall.Model) {F : RibbonDiagramB C FreeMonoidalCategory.unit Y}
    {k : RibbonDiagramB C Y Y'}
    (D : Diagram (Boundary.empty : Boundary C) (RibbonDiagramB.boundary Y'))
    (hD : D.figure = (ballExpr F k).figure) : (drawnBall M D).IsAdmissible := by
  obtain ⟨a, ha⟩ := exists_mem_boundary hY
  let z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C :=
    ((a.1.1, a.1.2, 1 / 2), (0, 0, 1 * outward a.2.2.2), (1 * a.2.1.1, 1 * a.2.1.2, 0), a.2.2.1)
  refine isAdmissible_drawnBall M D
    ⟨(heightMap middleHeight z.1, fderiv ℝ (heightMap middleHeight) z.1 z.2.1,
      fderiv ℝ (heightMap middleHeight) z.1 z.2.2.1, z.2.2.2), ?_,
    ⟨(RibbonDiagramB.boundary Y).mem_openSquare a ha, ?_, ?_⟩, hproj _⟩
  · rw [hD, figure_ballExpr]
    exact Or.inl (Or.inr ⟨z, ⟨a, ha, 1 / 2, by norm_num, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩)
  · show (0 : ℝ) < 5 / 8 + 1 / 2 / 8
    norm_num
  · show 5 / 8 + 1 / 2 / 8 < (1 : ℝ)
    norm_num

variable (hproj : AllProjective C) (hY : RibbonDiagramB.ends Y ≠ []) (M : CGP.UnitBall.Model)
  (k : RibbonDiagramB C Y Y')

/-- A chosen drawing of the expression with one coupon under the roof. -/
def couponDrawing (g : 𝟙_ C ⟶ RibbonDiagramB.obj Y) :
    Diagram (Boundary.empty : Boundary C) (RibbonDiagramB.boundary Y') :=
  (RibbonDiagramB.isDrawn
    (ballExpr (RibbonDiagramB.coupon FreeMonoidalCategory.unit Y g) k)).choose

theorem figure_couponDrawing (g : 𝟙_ C ⟶ RibbonDiagramB.obj Y) :
    (couponDrawing k g).figure =
      (ballExpr (RibbonDiagramB.coupon FreeMonoidalCategory.unit Y g) k).figure :=
  (RibbonDiagramB.isDrawn
    (ballExpr (RibbonDiagramB.coupon FreeMonoidalCategory.unit Y g) k)).choose_spec

variable (Th : GraphTheory C)

/-- The vector of the ball with the coupon `g` under the roof `k`. -/
def ballVector (g : 𝟙_ C ⟶ RibbonDiagramB.obj Y) :
    Th.functor.obj ⟨faceSphere (RibbonDiagramB.boundary Y')⟩ :=
  Th.vector (Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C))) (drawnBall M (couponDrawing k g))
    (isAdmissible_of_ballExpr hproj hY M _ (figure_couponDrawing k g)))

variable [Preadditive C] [Linear ℂ C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {Th}
  (h : RespectsEval θ Th)

include h in
/-- Relations of the evaluations are relations of the vectors of drawn balls. -/
theorem sum_smul_vector_drawnBall {ι : Type} [Fintype ι]
    (F : ι → RibbonDiagramB C FreeMonoidalCategory.unit Y)
    (D : ι → Diagram (Boundary.empty : Boundary C) (RibbonDiagramB.boundary Y'))
    (hD : ∀ a, (D a).figure = (ballExpr (F a) k).figure) (c : ι → ℂ)
    (hsum : ∑ a, c a • RibbonDiagramB.eval θ (F a) = 0) :
    ∑ a, c a • Th.vector (Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C)))
      (T := ⟨faceSphere (RibbonDiagramB.boundary Y')⟩) (drawnBall M (D a))
      (isAdmissible_of_ballExpr hproj hY M _ (hD a))) = 0 :=
  h.sum_smul_vector_eq_zero c (by simpa [RibbonDiagramB.ends] using hY) hsum
    (T := ⟨faceSphere (RibbonDiagramB.boundary Y')⟩) (isCubeFamily_drawnBall M F k D hD) _

include h in
/-- **The vector of a drawn ball** is that of the coupon with the evaluation. -/
theorem vector_drawnBall (F : RibbonDiagramB C FreeMonoidalCategory.unit Y)
    (D : Diagram (Boundary.empty : Boundary C) (RibbonDiagramB.boundary Y'))
    (hD : D.figure = (ballExpr F k).figure) (hA : (drawnBall M D).IsAdmissible) :
    Th.vector (Cob.homMk (S := 𝟙_ (Cob (cobordismLaws C)))
      (T := ⟨faceSphere (RibbonDiagramB.boundary Y')⟩) (drawnBall M D) hA) =
      ballVector hproj hY M k Th (RibbonDiagramB.eval θ F) := by
  have := sum_smul_vector_drawnBall hproj hY M k h
    ![F, RibbonDiagramB.coupon FreeMonoidalCategory.unit Y (RibbonDiagramB.eval θ F)]
    ![D, couponDrawing k (RibbonDiagramB.eval θ F)]
    (Fin.forall_fin_two.2 ⟨hD, figure_couponDrawing k _⟩) ![1, -1]
    (by simp [Fin.sum_univ_two])
  simpa [Fin.sum_univ_two, add_neg_eq_zero, ballVector] using this

/-- **The linear map of balls**: a morphism goes to the ball with it on a coupon. -/
def ballMap : (𝟙_ C ⟶ RibbonDiagramB.obj Y) →ₗ[ℂ]
    Th.functor.obj ⟨faceSphere (RibbonDiagramB.boundary Y')⟩ where
  toFun := ballVector hproj hY M k Th
  map_add' f g := by
    have := sum_smul_vector_drawnBall hproj hY M k h
      (fun a => RibbonDiagramB.coupon FreeMonoidalCategory.unit Y (![f + g, f, g] a))
      (fun a => couponDrawing k (![f + g, f, g] a)) (fun a => figure_couponDrawing k _)
      (![1, -1, -1] : Fin 3 → ℂ) (by
        rw [Fin.sum_univ_three]
        show (1 : ℂ) • (f + g) + (-1 : ℂ) • f + (-1 : ℂ) • g = 0
        module)
    rw [Fin.sum_univ_three] at this
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_smul, neg_smul]
      at this
    rw [← sub_eq_zero, ← sub_sub, sub_eq_add_neg, sub_eq_add_neg]
    exact this
  map_smul' z f := by
    have := sum_smul_vector_drawnBall hproj hY M k h
      (fun a => RibbonDiagramB.coupon FreeMonoidalCategory.unit Y (![z • f, f] a))
      (fun a => couponDrawing k (![z • f, f] a)) (fun a => figure_couponDrawing k _) ![1, -z]
      (by
        rw [Fin.sum_univ_two]
        show (1 : ℂ) • (z • f) + (-z) • f = 0
        module)
    simpa [Fin.sum_univ_two, ballVector, add_neg_eq_zero] using this

@[simp]
theorem ballMap_apply (g : 𝟙_ C ⟶ RibbonDiagramB.obj Y) :
    ballMap hproj hY M k h g = ballVector hproj hY M k Th g :=
  rfl

end BordismPresentation.ModularFunctor

end
