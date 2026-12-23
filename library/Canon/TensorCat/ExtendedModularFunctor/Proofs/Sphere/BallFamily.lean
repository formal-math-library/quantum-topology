/-
The balls drawn with expressions in a cube under a common roof.
-/
import Canon.DGGPR.Proofs.Local.ColumnMaps
import Canon.Lemmas.DGGPR.PlainCobordism
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonGraph.HeightMaps
import Canon.Lemmas.RibbonGraph.StackIsotopy
import Canon.Lemmas.Skein.RibbonSkein.Local
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.DrawnBall

/-!
# Balls with a cube

An expression from the empty row, drawn above nothing, continued by straight ribbons and under a
fixed expression, gives a filling of the sphere.  All these fillings form a cube family in the
varying expression.

## Main definitions

* `BordismPresentation.ModularFunctor.ballExpr`: the expression under a fixed one.

## Main results

* `BordismPresentation.ModularFunctor.isCubeFamily_drawnBall`.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter
open DGGPR DGGPR.Spanning

noncomputable section

universe w v u

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {Y Y' : FreeMonoidalCategory (C × Bool)}

/-- The expression `F` at the heights `[1 / 2, 5 / 8]`, straight ribbons above it and `k` at the
heights `[3 / 4, 1]`. -/
def ballExpr (F : RibbonDiagramB C FreeMonoidalCategory.unit Y) (k : RibbonDiagramB C Y Y') :
    RibbonDiagramB C FreeMonoidalCategory.unit Y' :=
  (RibbonDiagramB.id FreeMonoidalCategory.unit).comp ((F.comp (RibbonDiagramB.id Y)).comp k)

/-- The heights of the cube of `F`. -/
def cubeHeight (t : ℝ) : ℝ := 1 / 2 + t / 8

/-- The heights of the straight ribbons above it. -/
def middleHeight (t : ℝ) : ℝ := 5 / 8 + t / 8

/-- The heights of `k`. -/
def roofHeight (t : ℝ) : ℝ := 3 / 4 + t / 4

theorem contDiff_cubeHeight : ContDiff ℝ ∞ cubeHeight :=
  contDiff_const.add (contDiff_id.div_const _)

theorem contDiff_middleHeight : ContDiff ℝ ∞ middleHeight :=
  contDiff_const.add (contDiff_id.div_const _)

theorem deriv_cubeHeight (t : ℝ) : deriv cubeHeight t = 1 / 8 := by
  exact (((hasDerivAt_id t).div_const (8 : ℝ)).const_add (1 / 2 : ℝ)).deriv

/-- The figure of the expression. -/
theorem figure_ballExpr (F : RibbonDiagramB C FreeMonoidalCategory.unit Y)
    (k : RibbonDiagramB C Y Y') :
    (ballExpr F k).figure = F.figure.map (heightMap cubeHeight) ⊔
      (RibbonDiagramB.boundary Y).cylinder.map (heightMap middleHeight) ⊔
        k.figure.map (heightMap roofHeight) := by
  have hd : ∀ top, Differentiable ℝ (squeeze top) := fun top =>
    (contDiff_squeeze top).differentiable (by simp)
  have he : (RibbonDiagramB.id (FreeMonoidalCategory.unit) :
      RibbonDiagramB C _ _).figure.map (squeeze false) = ⊥ := by
    refine Prod.ext (eq_empty_of_forall_notMem ?_) (eq_empty_of_forall_notMem ?_)
    · rintro _ ⟨z, ⟨a, ha, -⟩, -⟩
      exact ha.elim
    · rintro _ ⟨w, hw, -⟩
      exact hw.elim
  have h1 : squeeze true ∘ squeeze false ∘ squeeze false = heightMap cubeHeight := by
    funext p
    simp [squeeze, heightMap, cubeHeight, level]
    ring
  have h2 : squeeze true ∘ squeeze false ∘ squeeze true = heightMap middleHeight := by
    funext p
    simp [squeeze, heightMap, middleHeight, level]
    ring
  have h3 : squeeze true ∘ squeeze true = heightMap roofHeight := by
    funext p
    simp [squeeze, heightMap, roofHeight, level]
    ring
  change (RibbonDiagramB.id _).figure.map (squeeze false) ⊔
    (((F.figure.map (squeeze false) ⊔
        (RibbonDiagramB.boundary Y).cylinder.map (squeeze true)).map (squeeze false)) ⊔
      k.figure.map (squeeze true)).map (squeeze true) = _
  rw [he, bot_sup_eq]
  simp only [Figure.map_sup, Figure.map_map (hd _) (hd _),
    Figure.map_map ((hd _).comp (hd _)) (hd _), h1, h2, h3]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A coloured point of a figure moved by a change of heights. -/
theorem fst_mem_figureMap {T : Figure C} {h : ℝ → ℝ}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ (T.map (heightMap h)).1) :
    ∃ z₀ ∈ T.1, z.1 = (z₀.1.1, z₀.1.2.1, h z₀.1.2.2) := by
  obtain ⟨z₀, hz₀, rfl⟩ := hz
  exact ⟨z₀, hz₀, rfl⟩

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A point of straight ribbons. -/
theorem mem_openSquare_of_mem_cylinder {A : Boundary C}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ A.cylinder.1) :
    (z.1.1, z.1.2.1) ∈ openSquare ∧ z.1.2.2 ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨a, ha, t, ht, x, -, y, -, w, rfl⟩ := hz
  exact ⟨A.mem_openSquare a ha, ht⟩

/-- The chart of the cube of `F` and its column. -/
def cubeChart (M : CGP.UnitBall.Model) (p : ℝ × ℝ × ℝ) : M.W.carrier :=
  faceChart M (heightMap cubeHeight p)

/-- The domain of the chart. -/
def cubeDomain : Set (ℝ × ℝ × ℝ) :=
  heightMap cubeHeight ⁻¹' coneSlab

theorem column_subset_cubeDomain : column ⊆ cubeDomain := fun p hp =>
  ⟨show (0 : ℝ) < cubeHeight p.2.2 by unfold cubeHeight; linarith [hp.2.1],
    show cubeHeight p.2.2 < 1 by unfold cubeHeight; linarith [hp.2.2]⟩

theorem preservesAt_cubeChart (M : CGP.UnitBall.Model) {p : ℝ × ℝ × ℝ} (hp : p ∈ cubeDomain) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      M.W.orientation (cubeChart M) p := by
  refine (preservesAt_faceChart M hp).comp (preservesAt_space_of_det3_pos ?_)
    (((contMDiffOn_faceChart M).contMDiffAt
      (isOpen_coneSlab.mem_nhds hp)).mdifferentiableAt (by simp))
    ((contDiff_heightMap contDiff_cubeHeight).differentiable (by simp) p).mdifferentiableAt
  simp only [fderiv_heightMap (contDiff_cubeHeight.differentiable (by simp) _), det3_heightLin,
    deriv_cubeHeight]
  norm_num [det3]

/-- **Cube family.** The balls drawn with the expressions `F a` under a fixed `k` form a cube
family with these expressions. -/
theorem isCubeFamily_drawnBall (M : CGP.UnitBall.Model) {ι : Type w}
    (F : ι → RibbonDiagramB C FreeMonoidalCategory.unit Y) (k : RibbonDiagramB C Y Y')
    (D : ι → Diagram (Boundary.empty : Boundary C) (RibbonDiagramB.boundary Y'))
    (hD : ∀ a, (D a).figure = (ballExpr (F a) k).figure) :
    IsCubeFamily (fun a => drawnBall M (D a)) F := by
  obtain ⟨K, hK⟩ := RibbonDiagramB.isDrawn k
  set mid := (RibbonDiagramB.boundary Y).cylinder.map (heightMap middleHeight)
  set roof := k.figure.map (heightMap roofHeight)
  set R : Figure C := ({z ∈ mid.1 ∪ roof.1 | z.1 ∈ openCube ∧ 3 / 4 ≤ z.1.2.2}, roof.2) with hR
  have hd : Differentiable ℝ (heightMap cubeHeight) :=
    (contDiff_heightMap contDiff_cubeHeight).differentiable (by simp)
  have hsq : ∀ {x y : ℝ}, (x, y) ∈ openSquare → (x, y) ∈ unitSquare := fun {x y} h =>
    ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2⟩
  have hplaque : ∀ w ∈ k.figure.2, ∀ q : unitSquare, w.1 q ∈ openCube := by
    rw [← hK]
    rintro _ ⟨c, rfl⟩ q
    exact K.plaque_mem_openCube c q q.2
  refine ⟨M.W, cubeChart M, cubeDomain, Figure.image (𝓡∂ (2 + 1)) (faceChart M) R, 0,
    ⟨isOpen_coneSlab.preimage hd.continuous, column_subset_cubeDomain,
      (contMDiffOn_faceChart M).comp
        (contDiff_heightMap contDiff_cubeHeight).contMDiff.contMDiffOn fun _ h => h, ?_,
      fun p hp => preservesAt_cubeChart M hp, ?_, ?_, fun a => ?_⟩⟩
  · intro p hp q hq h
    refine heightMap_injective (fun s t h => ?_) (injOn_faceChart M hp hq h)
    simp [cubeHeight] at h
    linarith
  · rintro _ ⟨z, ⟨-, hz, hz'⟩, rfl⟩ ⟨p, hp, e⟩
    have h := injOn_faceChart M (column_subset_cubeDomain (columnSlab_subset_column hp)) hz.2 e
    rw [← h] at hz'
    have hz'' : (3 / 4 : ℝ) ≤ 1 / 2 + p.2.2 / 8 := hz'
    linarith [hp.2.2]
  · rintro w ⟨w₀, ⟨w₁, hw₁, rfl⟩, -, ρ, hρ, -⟩ q ⟨p, hp, e⟩
    have hq := hplaque w₁ hw₁ (ρ q)
    have hmem : heightMap roofHeight (w₁.1 (ρ q)) ∈ coneSlab :=
      ⟨show (0 : ℝ) < roofHeight _ by unfold roofHeight; linarith [hq.2.1],
        show roofHeight _ < 1 by unfold roofHeight; linarith [hq.2.2]⟩
    have h := congrArg (fun x : ℝ × ℝ × ℝ => x.2.2)
      (injOn_faceChart M (column_subset_cubeDomain hp) hmem (e.trans (hρ q)))
    simp [heightMap, cubeHeight, roofHeight] at h
    linarith [hp.2.2, hq.2.1]
  · refine ⟨Diffeomorph.refl _ M.W.carrier _, ⟨fun x => M.W.orientation.preservesAt_id x,
      ⟨1, one_pos, fun _ _ => rfl⟩, ⟨1, one_pos, fun _ _ => rfl⟩⟩, rfl, ?_⟩
    obtain ⟨E, hE⟩ := RibbonDiagramB.isDrawn (F a)
    -- the cube part of the drawing is the column
    have hcol : (({z ∈ (D a).figure.1 | z.1 ∈ openCube}, (D a).figure.2) : Figure C) =
        R ⊔ (columnFigure (F a)).map (heightMap cubeHeight) := by
      have hshift : ((RibbonDiagramB.boundary Y).cylinder.map (shift 1)).map
          (heightMap cubeHeight) = mid := by
        rw [Figure.map_map (fun p => ?_) hd]
        · congr 1
          funext p
          simp [shift, heightMap, cubeHeight, middleHeight]
          ring
        · exact (differentiable_id.fst.prodMk (differentiable_id.snd.fst.prodMk
            (differentiable_id.snd.snd.add_const _))) p
      have hFig : ∀ z ∈ (F a).figure.1, (z.1.1, z.1.2.1) ∈ openSquare ∧
          z.1.2.2 ∈ Icc (0 : ℝ) 1 := by
        rw [← hE]
        exact fun z hz =>
          Diagram.mem_openSquare_and_mem_Icc_of_mem_support E (E.fst_mem_support_of_mem_figure hz)
      rw [hD a, figure_ballExpr]
      refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) ?_
      · rintro ⟨(hz | hz) | hz, hc⟩
        · obtain ⟨z₀, hz₀, rfl⟩ := hz
          obtain ⟨h1, h2⟩ := hFig z₀ hz₀
          exact Or.inr ⟨z₀, ⟨Or.inl (Or.inr hz₀), hsq h1, by linarith [h2.1],
            by linarith [h2.2]⟩, rfl⟩
        · by_cases h : (3 / 4 : ℝ) ≤ z.1.2.2
          · exact Or.inl ⟨Or.inl hz, hc, h⟩
          · have hz' : z ∈ mid.1 := hz
            rw [← hshift] at hz'
            obtain ⟨z₁, hz₁, rfl⟩ := hz'
            obtain ⟨z₂, hz₂, rfl⟩ := id hz₁
            obtain ⟨h1, h2⟩ := mem_openSquare_of_mem_cylinder hz₂
            have h' : ¬ (3 / 4 : ℝ) ≤ 1 / 2 + (z₂.1.2.2 + 1) / 8 := h
            exact Or.inr ⟨_, ⟨Or.inr hz₁, hsq h1,
              show (-1 : ℝ) < z₂.1.2.2 + 1 by linarith [h2.1],
              show z₂.1.2.2 + 1 < 2 by linarith⟩, rfl⟩
        · obtain ⟨z₀, hz₀, e⟩ := fst_mem_figureMap hz
          rw [← hK] at hz₀
          obtain ⟨-, h2⟩ :=
            Diagram.mem_openSquare_and_mem_Icc_of_mem_support K
              (K.fst_mem_support_of_mem_figure hz₀)
          refine Or.inl ⟨Or.inr hz, hc, ?_⟩
          rw [e]
          show (3 / 4 : ℝ) ≤ 3 / 4 + z₀.1.2.2 / 4
          linarith [h2.1]
      · rintro (⟨hz | hz, hc, -⟩ | hz)
        · exact ⟨Or.inl (Or.inr hz), hc⟩
        · exact ⟨Or.inr hz, hc⟩
        · obtain ⟨z₀, ⟨(hz₀ | hz₀) | hz₀, hs⟩, rfl⟩ := hz
          · obtain ⟨z₁, ⟨b, hb, -⟩, -⟩ := hz₀
            exact hb.elim
          · obtain ⟨h1, h2⟩ := hFig z₀ hz₀
            exact ⟨Or.inl (Or.inl ⟨z₀, hz₀, rfl⟩), h1,
              show (0 : ℝ) < 1 / 2 + z₀.1.2.2 / 8 by linarith [h2.1],
              show 1 / 2 + z₀.1.2.2 / 8 < (1 : ℝ) by linarith [h2.2]⟩
          · obtain ⟨z₁, hz₁, rfl⟩ := id hz₀
            obtain ⟨h1, h2⟩ := mem_openSquare_of_mem_cylinder hz₁
            exact ⟨Or.inl (Or.inr (hshift.subst (motive := fun T : Figure C => _ ∈ T.1)
                ⟨_, hz₀, rfl⟩)), h1,
              show (0 : ℝ) < 1 / 2 + (z₁.1.2.2 + 1) / 8 by linarith [h2.1],
              show 1 / 2 + (z₁.1.2.2 + 1) / 8 < (1 : ℝ) by linarith [h2.2]⟩
      · show (_ ∪ mid.2) ∪ roof.2 =
          roof.2 ∪ (fun w => (heightMap cubeHeight ∘ w.1, w.2)) '' (F a).figure.2
        simp only [mid, Figure.map, Boundary.cylinder, image_empty, union_empty]
        exact union_comm _ _
    show ((drawnGraph M (D a)).figure).map id = _
    rw [BordismFigure.map_id_eq, figure_drawnGraph, hcol, Figure.image_sup]
    congr 1
    refine figureImage_map (fun z hz => ?_) hd
    exact ((contMDiffOn_faceChart M).contMDiffAt (isOpen_coneSlab.mem_nhds
      (column_subset_cubeDomain (columnSlab_subset_column hz.2)))).mdifferentiableAt (by simp)

end BordismPresentation.ModularFunctor

end
