/-
Balls read through the end of a motion of the sphere.
-/
import Canon.DGGPR.Proofs.Local.ImageFamily
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Recognition.Relabel
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.BallVector
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.MotionFigure

/-!
# Motions and the evaluation of their traces

When the trace of a motion in the cube is the figure of an expression, the end of the motion
carries the ball with a coupon `u` to the ball with `u` followed by the evaluation of the
expression.

## Main results

* `BordismPresentation.ModularFunctor.map_ofIso_ballMap`.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter
open DGGPR DGGPR.Spanning

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

variable {Y Y' : FreeMonoidalCategory (C × Bool)}

/-- The expression with a coupon and then `k`, under straight ribbons. -/
def motionExpr (u : 𝟙_ C ⟶ RibbonDiagramB.obj Y) {Z : FreeMonoidalCategory (C × Bool)}
    (k : RibbonDiagramB C Y Z) : RibbonDiagramB C FreeMonoidalCategory.unit Z :=
  ballExpr ((RibbonDiagramB.coupon FreeMonoidalCategory.unit Y u).comp k) (RibbonDiagramB.id Z)

/-- The motion on the heights of the cube over the face. -/
def ballTrace (φ : PlaneMotion) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  motionMap fun t => φ (motionTime t)

theorem contDiff_motionTime : ContDiff ℝ ∞ motionTime :=
  (contDiff_const.mul contDiff_id).sub contDiff_const

theorem contDiff_ballTrace (φ : PlaneMotion) : ContDiff ℝ ∞ (ballTrace φ) :=
  contDiff_motionMap (φ.contDiff_toFun.comp
    ((contDiff_motionTime.comp contDiff_fst).prodMk contDiff_snd))

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A change of heights after the moved cylinder is a moved change of heights near the points of
the cylinder, when the times agree. -/
theorem cylinder_map_heightMap (A : Boundary C) (φ : PlaneMotion) {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (ht : ∀ t ∈ Icc (0 : ℝ) 1, 11 / 12 < motionTime (h t)) :
    (A.cylinder.map (heightMap h)).map (ballTrace φ) =
      (A.cylinder.map (motionMap fun _ => φ 1)).map (heightMap h) := by
  have d1 : Differentiable ℝ (heightMap h) := (contDiff_heightMap hh).differentiable (by simp)
  have d2 : Differentiable ℝ (ballTrace φ) := (contDiff_ballTrace φ).differentiable (by simp)
  have d3 : Differentiable ℝ (motionMap fun _ => φ 1) :=
    (contDiff_motionMap ((φ.contDiff_apply 1).comp contDiff_snd)).differentiable (by simp)
  rw [Figure.map_map d1 d2, Figure.map_map d3 d1]
  refine Figure.map_congr (fun z hz => ?_) (by rintro w ⟨⟩)
  obtain ⟨-, hz'⟩ := mem_openSquare_of_mem_cylinder hz
  have ho : IsOpen {p : ℝ × ℝ × ℝ | 11 / 12 < motionTime (h p.2.2)} :=
    isOpen_lt continuous_const
      (contDiff_motionTime.continuous.comp (hh.continuous.comp
        (continuous_snd.comp continuous_snd)))
  filter_upwards [ho.mem_nhds (ht _ hz')] with p hp
  have hp' : (11 / 12 : ℝ) ≤ motionTime (h p.2.2) := le_of_lt hp
  simp [ballTrace, motionMap, heightMap, φ.of_ge _ hp']

/-- The figure of the moved expression. -/
theorem figure_motionExpr (u : 𝟙_ C ⟶ RibbonDiagramB.obj Y) (φ : PlaneMotion)
    (k : RibbonDiagramB C Y Y')
    (hk : k.figure = (RibbonDiagramB.boundary Y).cylinder.map (motionMap φ))
    (hend : (RibbonDiagramB.boundary Y').cylinder =
      (RibbonDiagramB.boundary Y).cylinder.map (motionMap fun _ => φ 1)) :
    (motionExpr u k).figure =
      (motionExpr u (RibbonDiagramB.id Y)).figure.map (ballTrace φ) := by
  have hd : ∀ top, Differentiable ℝ (squeeze top) := fun top =>
    (contDiff_squeeze top).differentiable (by simp)
  have hcube : Differentiable ℝ (heightMap cubeHeight) :=
    (contDiff_heightMap contDiff_cubeHeight).differentiable (by simp)
  have hroof : ContDiff ℝ ∞ roofHeight := contDiff_const.add (contDiff_id.div_const _)
  have hG : Differentiable ℝ (ballTrace φ) := (contDiff_ballTrace φ).differentiable (by simp)
  have hcyl : ∀ Z : FreeMonoidalCategory (C × Bool),
      (RibbonDiagramB.id Z : RibbonDiagramB C Z Z).figure =
        (RibbonDiagramB.boundary Z).cylinder := fun _ => rfl
  set cp := (RibbonDiagramB.coupon FreeMonoidalCategory.unit Y u).figure
  set A := (RibbonDiagramB.boundary Y).cylinder
  have hcomp : ∀ {Z : FreeMonoidalCategory (C × Bool)} (j : RibbonDiagramB C Y Z),
      ((RibbonDiagramB.coupon FreeMonoidalCategory.unit Y u).comp j).figure =
        cp.map (squeeze false) ⊔ j.figure.map (squeeze true) := fun _ => rfl
  simp only [motionExpr, figure_ballExpr, hcomp, hcyl, Figure.map_sup, hk, hend]
  -- the coupon rests
  have h1 : ((cp.map (squeeze false)).map (heightMap cubeHeight)).map (ballTrace φ) =
      (cp.map (squeeze false)).map (heightMap cubeHeight) := by
    rw [Figure.map_map (hd _) hcube, Figure.map_map (hcube.comp (hd _)) hG]
    obtain ⟨E, hE⟩ := RibbonDiagramB.isDrawn (RibbonDiagramB.coupon FreeMonoidalCategory.unit Y u)
    have key : ∀ p ∈ E.support,
        (ballTrace φ ∘ heightMap cubeHeight ∘ squeeze false) =ᶠ[𝓝 p]
          heightMap cubeHeight ∘ squeeze false := by
      intro p hp
      have ho : IsOpen {q : ℝ × ℝ × ℝ | motionTime (cubeHeight ((level false + q.2.2) / 2)) <
          1 / 12} :=
        isOpen_lt (contDiff_motionTime.continuous.comp (contDiff_cubeHeight.continuous.comp
          (by fun_prop : Continuous fun q : ℝ × ℝ × ℝ => (level false + q.2.2) / 2)))
          continuous_const
      filter_upwards [ho.mem_nhds (show motionTime (cubeHeight ((level false + p.2.2) / 2)) <
        1 / 12 by
          have := (E.mem_openSquare_and_mem_Icc_of_mem_support hp).2.2
          simp [motionTime, cubeHeight, level]
          linarith)] with q hq
      have hq' : motionTime (cubeHeight ((level false + q.2.2) / 2)) ≤ 1 / 12 := le_of_lt hq
      simp [ballTrace, motionMap, heightMap, squeeze, φ.of_le _ hq']
    rw [show cp = E.figure from hE.symm]
    exact Figure.map_congr (fun z hz => key _ (E.fst_mem_support_of_mem_figure hz))
      fun w hw q => (key _ (E.apply_mem_support_of_mem_figure hw q)).self_of_nhds
  -- the roof follows the motion
  have h2 : ((A.map (squeeze true)).map (heightMap cubeHeight)).map (ballTrace φ) =
      ((A.map (motionMap φ)).map (squeeze true)).map (heightMap cubeHeight) := by
    have hφ : Differentiable ℝ (motionMap φ) :=
      (contDiff_motionMap φ.contDiff_toFun).differentiable (by simp)
    rw [Figure.map_map (hd _) hcube, Figure.map_map (hcube.comp (hd _)) hG,
      Figure.map_map hφ (hd _), Figure.map_map ((hd _).comp hφ) hcube]
    congr 1
    funext p
    have ht : motionTime (cubeHeight ((level true + p.2.2) / 2)) = p.2.2 := by
      simp [motionTime, cubeHeight, level]
      ring
    simp [ballTrace, motionMap, heightMap, squeeze, ht]
  rw [h1, h2, cylinder_map_heightMap _ φ contDiff_middleHeight fun t ht => ?_,
    cylinder_map_heightMap _ φ hroof fun t ht => ?_]
  · unfold motionTime roofHeight
    linarith [ht.1]
  · unfold motionTime middleHeight
    linarith [ht.1]

variable (M : CGP.UnitBall.Model)

/-- The balls of two drawings, the one moved to the other, are diffeomorphic over the end of
the motion. -/
theorem isDiffeomorphic_relabelOut_drawnBall {B B' : Boundary C}
    (D₀ : Diagram (Boundary.empty : Boundary C) B) (D₁ : Diagram (Boundary.empty : Boundary C) B')
    (φ : PlaneMotion) (hD : D₁.figure = D₀.figure.map (ballTrace φ))
    (g : SurfaceIso (faceSphere B) (faceSphere B'))
    (hg : ∀ x, g.toDiffeomorph x = φ.sphereDiffeo 1 x) :
    ((drawnBall M D₀).relabelOut g).IsDiffeomorphic (drawnBall M D₁) := by
  obtain ⟨gd, gp, gi, gc⟩ := g
  obtain rfl : gd = φ.sphereDiffeo 1 := Diffeomorph.ext hg
  refine ⟨φ.ballDiffeo M, φ.isBordismEquiv_ballDiffeo M, ?_, rfl⟩
  show ((drawnGraph M D₀).figure).map (φ.ballDiffeo M) = (drawnGraph M D₁).figure
  rw [figure_drawnGraph, figure_drawnGraph]
  set cut : Figure C := ({z ∈ D₀.figure.1 | z.1 ∈ openCube}, D₀.figure.2) with hcut
  have hlate : ∀ p ∈ D₀.support, p.2.2 ∈ Ioo (0 : ℝ) 1 →
      ballTrace φ p ∈ D₁.support → ∀ᶠ q in 𝓝 p,
        φ.ballDiffeo M (faceChart M q) = faceChart M (ballTrace φ q) := by
    intro p hp ht hp'
    have hf : Continuous fun q : ℝ × ℝ × ℝ => faceCoord (q.1, q.2.1) :=
      contDiff_faceCoord.continuous.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    have h1 : ‖faceCoord (p.1, p.2.1)‖ < 2 :=
      norm_faceCoord_lt (D₀.mem_openSquare_and_mem_Icc_of_mem_support hp).1
    have h2 : ‖φ (motionTime p.2.2) (faceCoord (p.1, p.2.1))‖ < 2 := by
      have h := norm_faceCoord_lt (D₁.mem_openSquare_and_mem_Icc_of_mem_support hp').1
      simpa [ballTrace, motionMap] using h
    have hφ : Continuous fun q : ℝ × ℝ × ℝ =>
        φ (motionTime q.2.2) (faceCoord (q.1, q.2.1)) :=
      φ.contDiff_toFun.continuous.comp
        ((contDiff_motionTime.continuous.comp (continuous_snd.comp continuous_snd)).prodMk hf)
    filter_upwards [(isOpen_lt (continuous_norm.comp hf) continuous_const).mem_nhds h1,
      (isOpen_lt (continuous_norm.comp hφ) continuous_const).mem_nhds h2,
      isOpen_coneSlab.mem_nhds (show p ∈ coneSlab from ht)] with q hq1 hq2 hq3
    exact φ.ballDiffeo_faceChart M hq3 hq1.le hq2.le
  -- the drawings inside the cube correspond
  have hmap : ({z ∈ D₁.figure.1 | z.1 ∈ openCube}, D₁.figure.2) = cut.map (ballTrace φ) := by
    refine Prod.ext ?_ (congrArg Prod.snd hD :)
    have hD1 := congrArg Prod.fst hD
    ext z
    constructor
    · rintro ⟨hz, hc⟩
      rw [hD1] at hz
      obtain ⟨z₀, hz₀, rfl⟩ := hz
      obtain ⟨hq, -⟩ :=
        D₀.mem_openSquare_and_mem_Icc_of_mem_support (D₀.fst_mem_support_of_mem_figure hz₀)
      exact ⟨z₀, ⟨hz₀, hq, hc.2⟩, rfl⟩
    · rintro ⟨z₀, ⟨hz₀, hc⟩, rfl⟩
      have hz : (ballTrace φ z₀.1, fderiv ℝ (ballTrace φ) z₀.1 z₀.2.1,
          fderiv ℝ (ballTrace φ) z₀.1 z₀.2.2.1, z₀.2.2.2) ∈ D₁.figure.1 := by
        rw [hD1]
        exact ⟨z₀, hz₀, rfl⟩
      obtain ⟨hq, -⟩ :=
        D₁.mem_openSquare_and_mem_Icc_of_mem_support (D₁.fst_mem_support_of_mem_figure hz)
      exact ⟨hz, hq, hc.2⟩
  have hχ : ∀ p : ℝ × ℝ × ℝ, p ∈ coneSlab →
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (faceChart M) p := fun p hp =>
    ((contMDiffOn_faceChart M).contMDiffAt (isOpen_coneSlab.mem_nhds hp)).mdifferentiableAt
      (by simp)
  have himg : ∀ z ∈ D₀.figure.1, ballTrace φ z.1 ∈ D₁.support := fun z hz =>
    D₁.fst_mem_support_of_mem_figure (z := (ballTrace φ z.1,
      fderiv ℝ (ballTrace φ) z.1 z.2.1, fderiv ℝ (ballTrace φ) z.1 z.2.2.1, z.2.2.2))
      (by rw [hD]; exact ⟨z, hz, rfl⟩)
  rw [hmap, map_figureImage (faceChart M) (φ.ballDiffeo M) cut
      (fun z hz => hχ z.1 hz.2.2)
    (fun z _ => (φ.ballDiffeo M).mdifferentiable (by simp) _),
    figureImage_map (F := cut) (φ := faceChart M) (f := ballTrace φ)
      (fun z hz => hχ (ballTrace φ z.1) hz.2.2) ((contDiff_ballTrace φ).differentiable (by simp))]
  refine figureImage_congr (fun z hz => hlate _ (D₀.fst_mem_support_of_mem_figure hz.1) hz.2.2
    (himg z hz.1)) fun w hw q => ?_
  obtain ⟨c, rfl⟩ := id hw
  refine (hlate _ (D₀.apply_mem_support_of_mem_figure hw q)
    (D₀.plaque_mem_openCube c q q.2).2 ?_).self_of_nhds
  exact D₁.apply_mem_support_of_mem_figure
    (w := (ballTrace φ ∘ unitSquare.domRestrict (D₀.plaque c), Arrow.mk (D₀.colouring.coupon c)))
    (by rw [hD]; exact ⟨_, hw, rfl⟩) q

variable [Preadditive C] [Linear ℂ C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {Th : GraphTheory C}
  (h : RespectsEval θ Th) (hproj : AllProjective C)

/-- **Key lemma.** A motion whose trace is the figure of `k` takes the ball with the coupon `u`
to the ball with `u` followed by the evaluation of `k`. -/
theorem map_ofIso_ballMap (hY : RibbonDiagramB.ends Y ≠ []) (hY' : RibbonDiagramB.ends Y' ≠ [])
    (φ : PlaneMotion) (k : RibbonDiagramB C Y Y')
    (hk : k.figure = (RibbonDiagramB.boundary Y).cylinder.map (motionMap φ))
    (hend : (RibbonDiagramB.boundary Y').cylinder =
      (RibbonDiagramB.boundary Y).cylinder.map (motionMap fun _ => φ 1))
    (g : SurfaceIso (faceSphere (RibbonDiagramB.boundary Y))
      (faceSphere (RibbonDiagramB.boundary Y')))
    (hg : ∀ x, g.toDiffeomorph x = φ.sphereDiffeo 1 x) (u : 𝟙_ C ⟶ RibbonDiagramB.obj Y) :
    Th.functor.map (Cob.ofIso (S := ⟨faceSphere (RibbonDiagramB.boundary Y)⟩)
        (T := ⟨faceSphere (RibbonDiagramB.boundary Y')⟩) g)
        (ballMap hproj hY M (RibbonDiagramB.id Y) h u) =
      ballMap hproj hY' M (RibbonDiagramB.id Y') h (u ≫ RibbonDiagramB.eval θ k) := by
  obtain ⟨D₀, h₀⟩ := RibbonDiagramB.isDrawn (motionExpr u (RibbonDiagramB.id Y))
  obtain ⟨D₁, h₁⟩ := RibbonDiagramB.isDrawn (motionExpr u k)
  have hA₀ := isAdmissible_of_ballExpr hproj hY M D₀ h₀
  have hA₁ := isAdmissible_of_ballExpr hproj hY' M D₁ h₁
  have e₀ := vector_drawnBall hproj hY M (RibbonDiagramB.id Y) h _ D₀ h₀ hA₀
  have e₁ := vector_drawnBall hproj hY' M (RibbonDiagramB.id Y') h _ D₁ h₁ hA₁
  rw [RibbonDiagramB.eval_comp, RibbonDiagramB.eval_id, Category.comp_id] at e₀
  rw [RibbonDiagramB.eval_comp] at e₁
  rw [ballMap_apply, ballMap_apply]
  refine ((congrArg (fun x => Th.functor.map _ x) e₀).symm.trans ?_).trans e₁
  rw [Th.map_vector]
  refine congrArg Th.vector ((homMk_comp_ofIso_eq_relabelOut hA₀ g).trans ?_)
  exact Cob.homMk_congr _ _ (isDiffeomorphic_relabelOut_drawnBall M D₀ D₁ φ
    (h₁.trans ((figure_motionExpr u φ k hk hend).trans (h₀ ▸ rfl))) g hg)

end BordismPresentation.ModularFunctor

end
