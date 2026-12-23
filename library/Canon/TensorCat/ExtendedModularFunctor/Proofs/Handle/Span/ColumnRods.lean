/-
Coupons on the strands of the placed columns about the loop.
-/
import Canon.DGGPR.Proofs.Local.BentColumn
import Canon.DGGPR.Proofs.Local.ColumnMaps
import Canon.Lemmas.RibbonGraph.Juxtaposition
import Canon.Lemmas.RibbonGraph.Stacks
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Decorate.Arc
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Span.Places

/-!
# Coupons on the strands of the columns about the loop

The figures in a column of two coupons one above the other and of a row of two columns, and what
a placed column shows of them: ribbons in the coordinates about the loop.

## Main results

* `BordismPresentation.ModularFunctor.columnFigure_tensor`: a row of two columns.
* `BordismPresentation.ModularFunctor.columnFigure_comp_coupons`,
  `columnFigure_comp_coupons_unit`: two coupons one above the other.
* `BordismPresentation.ModularFunctor.image_axisPoints_place`: a placed strand is a rod.
* `BordismPresentation.ModularFunctor.IsHandleMap.rod_loopLine_add_period`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open RibbonGraphB Metric Set Filter Function Manifold

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

section Column

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The straight lines over a row of two rows lie in the two halves. -/
theorem rowLines_tensor (X Z : FreeMonoidalCategory (C × Bool)) (T : Set ℝ) :
    rowLines (FreeMonoidalCategory.tensor X Z) (fun a _ => a) T =
      (fun z => (Block.tube (fun _ => Block.lHalf) z.1,
        fderiv ℝ (Block.tube fun _ => Block.lHalf) z.1 z.2.1,
        fderiv ℝ (Block.tube fun _ => Block.lHalf) z.1 z.2.2.1, z.2.2.2)) ''
          rowLines X (fun a _ => a) T ∪
      (fun z => (Block.tube (fun _ => Block.rHalf) z.1,
        fderiv ℝ (Block.tube fun _ => Block.rHalf) z.1 z.2.1,
        fderiv ℝ (Block.tube fun _ => Block.rHalf) z.1 z.2.2.1, z.2.2.2)) ''
          rowLines Z (fun a _ => a) T := by
  ext z
  simp only [mem_union, mem_image, mem_rowLines_straight, Block.fderiv_tube_const]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩, t, ht, x, hx, y, hy, k, rfl⟩
    · refine Or.inl ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, k, rfl⟩, ?_⟩
      simp [Boundary.movePt, Block.tube, Block.lHalf, Block.linTube_apply, Block.app_rect,
        Block.lin_rect, Prod.ext_iff]
      ring
    · refine Or.inr ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, k, rfl⟩, ?_⟩
      simp [Boundary.movePt, Block.tube, Block.rHalf, Block.linTube_apply, Block.app_rect,
        Block.lin_rect, Prod.ext_iff]
      ring
  · rintro (⟨_, ⟨a, ha, t, ht, x, hx, y, hy, k, rfl⟩, rfl⟩ |
      ⟨_, ⟨a, ha, t, ht, x, hx, y, hy, k, rfl⟩, rfl⟩)
    · refine ⟨_, Or.inl ⟨a, ha, rfl⟩, t, ht, x, hx, y, hy, k, ?_⟩
      simp [Boundary.movePt, Block.tube, Block.lHalf, Block.linTube_apply, Block.app_rect,
        Block.lin_rect, Prod.ext_iff]
      ring
    · refine ⟨_, Or.inr ⟨a, ha, rfl⟩, t, ht, x, hx, y, hy, k, ?_⟩
      simp [Boundary.movePt, Block.tube, Block.rHalf, Block.linTube_apply, Block.app_rect,
        Block.lin_rect, Prod.ext_iff]
      ring

/-- **A row of two columns**: the two columns in the two halves. -/
theorem columnFigure_tensor {X Z : FreeMonoidalCategory (C × Bool)} (E : RibbonDiagramB C X X)
    (F : RibbonDiagramB C Z Z) :
    columnFigure (RibbonDiagramB.tensor E F) =
      (columnFigure E).map (Block.tube fun _ => Block.lHalf) ⊔
        (columnFigure F).map (Block.tube fun _ => Block.rHalf) := by
  refine Prod.ext ?_ rfl
  rw [columnFigure_fst]
  show _ ∪ (_ ∪ _) = _ ∪ _
  simp only [Figure.map, columnFigure_fst, image_union, rowLines_tensor]
  exact union_union_union_comm _ _ _ _

/-- The straight column of a row of two rows. -/
theorem columnFigure_id_tensor (X Z : FreeMonoidalCategory (C × Bool)) :
    columnFigure (RibbonDiagramB.id (FreeMonoidalCategory.tensor X Z)) =
      (columnFigure (RibbonDiagramB.id X)).map (Block.tube fun _ => Block.lHalf) ⊔
        (columnFigure (RibbonDiagramB.id Z)).map (Block.tube fun _ => Block.rHalf) := by
  simp only [columnFigure_id, Figure.map, rowLines_tensor, image_empty]
  refine Prod.ext rfl ?_
  simp

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The straight line over one point is the axis. -/
theorem rowLines_point (a : C × Bool) (T : Set ℝ) :
    rowLines (FreeMonoidalCategory.of a) (fun y _ => y) T = axisPoints a T := by
  ext z
  simp [mem_rowLines_straight, axisPoints, RibbonDiagramB.boundary, RibbonDiagramB.point]

/-- The figure of a coupon with one leg above. -/
theorem figure_coupon_from_unit (x : C × Bool)
    (f : RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) ⟶
      RibbonDiagramB.obj (.of x)) :
    (RibbonDiagramB.coupon FreeMonoidalCategory.unit (.of x) f).figure =
      (axisPoints x (Icc (2 / 3) 1), {(unitSquare.domRestrict RibbonDiagramB.square,
        Arrow.mk ((RibbonDiagramB.rowIso FreeMonoidalCategory.unit).hom ≫ f ≫
          (RibbonDiagramB.rowIso (.of x)).inv))}) := by
  refine Prod.ext ?_ ?_
  · have e₂ := legFigure_one true x (i := 2 / 3) rfl
    norm_num at e₂
    simp [RibbonDiagramB.figure, RibbonDiagramB.places, RibbonDiagramB.ends, e₂]
  · simp only [RibbonDiagramB.figure, RibbonDiagramB.legFigure, RibbonDiagramB.places,
      RibbonDiagramB.ends, List.zip_nil_left, List.zip_cons_cons, List.mem_singleton,
      List.not_mem_nil, iSup_false, iSup_bot, iSup_iSup_eq_left, bot_sup_eq,
      Prod.snd_sup, sup_eq_union, empty_union]

/-- The figure of a coupon with one leg below. -/
theorem figure_coupon_to_unit (x : C × Bool)
    (f : RibbonDiagramB.obj (.of x) ⟶
      RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))) :
    (RibbonDiagramB.coupon (.of x) FreeMonoidalCategory.unit f).figure =
      (axisPoints x (Icc 0 (1 / 3)), {(unitSquare.domRestrict RibbonDiagramB.square,
        Arrow.mk ((RibbonDiagramB.rowIso (.of x)).hom ≫ f ≫
          (RibbonDiagramB.rowIso FreeMonoidalCategory.unit).inv))}) := by
  refine Prod.ext ?_ ?_
  · have e₁ := legFigure_one false x (i := 0) rfl
    norm_num at e₁
    simp [RibbonDiagramB.figure, RibbonDiagramB.places, RibbonDiagramB.ends, e₁]
  · simp only [RibbonDiagramB.figure, RibbonDiagramB.legFigure, RibbonDiagramB.places,
      RibbonDiagramB.ends, List.zip_nil_left, List.zip_cons_cons, List.mem_singleton,
      List.not_mem_nil, iSup_false, iSup_bot, iSup_iSup_eq_left, sup_bot_eq,
      Prod.snd_sup, sup_eq_union, empty_union]

/-- The column of two expressions one above the other. -/
theorem columnFigure_comp {X W : FreeMonoidalCategory (C × Bool)} (E : RibbonDiagramB C X W)
    (F : RibbonDiagramB C W X) :
    columnFigure (E.comp F) =
      (rowLines X (fun a _ => a) (Ioc (-1) 0 ∪ Ico 1 2) ∪
        ((E.figure.map (squeeze false)).1 ∪ (F.figure.map (squeeze true)).1),
        (E.figure.map (squeeze false)).2 ∪ (F.figure.map (squeeze true)).2) :=
  Prod.ext (columnFigure_fst _) rfl

/-- The squares of two coupons one above the other, coloured. -/
def couponPair {X W Y : FreeMonoidalCategory (C × Bool)}
    (f : RibbonDiagramB.obj X ⟶ RibbonDiagramB.obj W)
    (g : RibbonDiagramB.obj W ⟶ RibbonDiagramB.obj Y) :
    Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow C) :=
  {(squeeze false ∘ unitSquare.domRestrict RibbonDiagramB.square,
      Arrow.mk ((RibbonDiagramB.rowIso X).hom ≫ f ≫ (RibbonDiagramB.rowIso W).inv)),
    (squeeze true ∘ unitSquare.domRestrict RibbonDiagramB.square,
      Arrow.mk ((RibbonDiagramB.rowIso W).hom ≫ g ≫ (RibbonDiagramB.rowIso Y).inv))}

/-- **Two coupons one above the other**: the strand `w` between them. -/
theorem columnFigure_comp_coupons (x w : C × Bool)
    (f : RibbonDiagramB.obj (.of x) ⟶ RibbonDiagramB.obj (.of w))
    (g : RibbonDiagramB.obj (.of w) ⟶ RibbonDiagramB.obj (.of x)) :
    columnFigure ((RibbonDiagramB.coupon (.of x) (.of w) f).comp
        (RibbonDiagramB.coupon (.of w) (.of x) g)) =
      (axisPoints x (Ioc (-1) (1 / 6) ∪ Ico (5 / 6) 2) ∪ axisPoints w (Icc (1 / 3) (2 / 3)),
        couponPair f g) := by
  rw [columnFigure_comp, rowLines_point, figure_coupon_arc, figure_coupon_arc]
  simp only [Figure.map, image_union, image_squeeze_axisPoints, level, image_singleton]
  refine Prod.ext ?_ rfl
  · show _ = _
    norm_num
    have e₁ : Ioc (-1 : ℝ) 0 ∪ Icc 0 (1 / 6) = Ioc (-1) (1 / 6) :=
      Ioc_union_Icc_eq_Ioc (by norm_num) (by norm_num)
    have e₂ : Icc (5 / 6 : ℝ) 1 ∪ Ico 1 2 = Ico (5 / 6) 2 :=
      Icc_union_Ico_eq_Ico (by norm_num) (by norm_num)
    have e₃ : Icc (1 / 3 : ℝ) (1 / 2) ∪ Icc (1 / 2) (2 / 3) = Icc (1 / 3) (2 / 3) :=
      Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
    rw [← e₁, ← e₂, ← e₃]
    simp only [axisPoints_union]
    ext z
    simp only [mem_union]
    tauto

/-- Two coupons with one strand between them. -/
theorem columnFigure_comp_coupons_unit (w : C × Bool)
    (f : RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) ⟶
      RibbonDiagramB.obj (.of w))
    (g : RibbonDiagramB.obj (.of w) ⟶
      RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))) :
    columnFigure ((RibbonDiagramB.coupon FreeMonoidalCategory.unit (.of w) f).comp
        (RibbonDiagramB.coupon (.of w) FreeMonoidalCategory.unit g)) =
      (axisPoints w (Icc (1 / 3) (2 / 3)), couponPair f g) := by
  rw [columnFigure_comp, figure_coupon_from_unit, figure_coupon_to_unit]
  simp only [Figure.map, image_squeeze_axisPoints, level, image_singleton]
  refine Prod.ext ?_ rfl
  · have h0 : ∀ T : Set ℝ, rowLines (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))
        (fun y _ => y) T = ∅ := fun T => by
      ext z
      simp only [mem_rowLines_straight, mem_empty_iff_false, iff_false]
      rintro ⟨a, ha, -⟩
      exact ha
    show _ ∪ (_ ∪ _) = _
    rw [h0, empty_union]
    norm_num
    rw [← axisPoints_union, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]


end Column

section Place

variable {C : Type u} {W : Type} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) W]

/-- **A placed strand is a rod**: the axis of a placed column is the line over `w`. -/
theorem image_axisPoints_place {Γ : ℂ × ℝ → W} {w sx sy : ℝ} (hx : 0 < sx) {η : ℝ → ℝ}
    {T : Set ℝ} (hη : ∀ z ∈ T, ∃ d > (0 : ℝ), HasDerivAt η d z)
    (hΓ : ∀ z ∈ T, MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) Γ ((w : ℂ), η z)) (V : C) :
    pushPoint (Γ ∘ loopCoord ∘ columnShape w sx sy (1 / 2) η) '' axisPoints (V, true) T =
      rod (fun p => Γ (p.1 + (w : ℂ), p.2)) (η '' T) V := by
  set K : ℝ × ℝ × ℝ → ℂ × ℝ := loopCoord ∘ columnShape w sx sy (1 / 2) η with hK
  have hKe : ∀ t, K (1 / 2, 1 / 2, t) = ((w : ℂ), η t) := fun t => by
    simp only [hK, comp_apply, loopCoord_apply, columnShape]
    refine Prod.ext ?_ rfl
    refine Complex.ext ?_ ?_ <;> simp
  let X : ℝ × ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let Y : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let Z : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hd : ∀ t ∈ T, ∃ d > (0 : ℝ), ∀ b x : ℝ,
      (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Γ ∘ K) (1 / 2, 1 / 2, t) (b, 0, x) :
          EuclideanSpace ℝ (Fin (2 + 1))) =
        mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) (fun p => Γ (p.1 + (w : ℂ), p.2)) ((0 : ℂ), η t)
          ((sx * b) • (-Complex.I : ℂ), d * x) := by
    intro t ht
    obtain ⟨d, hd0, hd⟩ := hη t ht
    refine ⟨d, hd0, fun b x => ?_⟩
    have h1 : HasFDerivAt (columnShape w sx sy (1 / 2) η) _ (1 / 2, 1 / 2, t) :=
      ((X.hasFDerivAt.sub_const (1 / 2)).const_mul sx).prodMk
        ((((Y.hasFDerivAt.sub_const (1 / 2)).const_mul sy).add_const w).prodMk
          (hd.comp_hasFDerivAt _ Z.hasFDerivAt))
    let A : ℝ × ℝ × ℝ →L[ℝ] ℂ × ℝ :=
      ((Complex.ofRealCLM.comp Y) - Complex.I • (Complex.ofRealCLM.comp X)).prod Z
    have h2 : HasFDerivAt loopCoord A (columnShape w sx sy (1 / 2) η (1 / 2, 1 / 2, t)) := by
      refine A.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
      rw [loopCoord_apply]
      refine Prod.ext ?_ rfl
      refine Complex.ext ?_ ?_ <;> simp [A, X, Y]
    have hK' : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℂ × ℝ) K (1 / 2, 1 / 2, t) _ :=
      (h2.comp (1 / 2, 1 / 2, t) h1).hasMFDerivAt
    have hm : HasMFDerivAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (fun p : ℂ × ℝ => (p.1 + (w : ℂ), p.2))
        ((0 : ℂ), η t) _ :=
      ((hasFDerivAt_fst.add_const (w : ℂ)).prodMk hasFDerivAt_snd).hasMFDerivAt
    have e : ((0 : ℂ) + (w : ℂ), η t) = ((w : ℂ), η t) := by rw [zero_add]
    have hΓ₁ := hΓ t ht
    have hL := (e ▸ hΓ₁ : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) Γ
      ((0 : ℂ) + (w : ℂ), η t)).hasMFDerivAt.comp ((0 : ℂ), η t) hm
    have hR := ((hKe t).symm ▸ hΓ₁ : MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) Γ
      (K (1 / 2, 1 / 2, t))).hasMFDerivAt.comp (1 / 2, 1 / 2, t) hK'
    rw [hR.mfderiv, show (fun p : ℂ × ℝ => Γ (p.1 + (w : ℂ), p.2)) =
      Γ ∘ fun p => (p.1 + (w : ℂ), p.2) from rfl, hL.mfderiv]
    show mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) Γ (K (1 / 2, 1 / 2, t)) _ =
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) Γ ((0 : ℂ) + (w : ℂ), η t) _
    rw [hKe, e]
    refine congrArg _ ?_
    show (((sy * 0 : ℝ) : ℂ) - Complex.I • ((sx * b : ℝ) : ℂ), d * x) =
      ((sx * b) • (-Complex.I : ℂ), d * x)
    refine Prod.ext ?_ rfl
    refine Complex.ext ?_ ?_ <;> simp
  have hpt : ∀ t, (Γ ∘ K) (1 / 2, 1 / 2, t) = Γ ((0 : ℂ) + (w : ℂ), η t) := fun t => by
    rw [comp_apply, hKe, zero_add]
  ext z
  constructor
  · rintro ⟨_, ⟨t, ht, x, hx', y, hy, k, rfl⟩, rfl⟩
    obtain ⟨d, hd0, hd'⟩ := hd t ht
    refine ⟨η t, ⟨t, ht, rfl⟩, d * x, by positivity, sx * y, by positivity, d * k,
      figurePoint_ext (hpt t) ?_ (hd' y k) _⟩
    refine (hd' 0 (x * outward true)).trans ?_
    simp [outward]
    rfl
  · rintro ⟨_, ⟨t, ht, rfl⟩, c, hc, e, he, k, rfl⟩
    obtain ⟨d, hd0, hd'⟩ := hd t ht
    refine ⟨_, ⟨t, ht, c / d, div_pos hc hd0, e / sx, div_pos he hx, k / d, rfl⟩,
      figurePoint_ext (hpt t) ?_ ?_ _⟩
    · refine (hd' 0 _).trans ?_
      simp [outward, mul_div_cancel₀ _ hd0.ne']
      rfl
    · refine (hd' _ _).trans ?_
      rw [mul_div_cancel₀ _ hx.ne', mul_div_cancel₀ _ hd0.ne']

end Place

variable {C : Type u} {S T : ParametrizedSurface} {a b : S.index} {G : Gluing S a b T}
  {X : SmoothModel S} {Y : SmoothModel T} {B : BordismB X.surface Y.surface}
  {Z : BordismB Y.surface Y.surface}
  {j₁ : (BordismB.reverse B).carrier → Z.carrier} {j₂ : B.carrier → Z.carrier}
  {q : X.surface.carrier × ℝ → B.carrier}
  (hg : IsGluing (BordismB.reverse B) B Z j₁ j₂) (hq : IsHandleMap G X Y B q (1 / 4))

include hg hq

/-- The line over `w` in the tube is differentiable on its axis. -/
theorem IsHandleMap.mdifferentiableAt_loopLine {w : ℝ} (hw : |w| < 1 / 4) (h : ℝ) :
    MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) (loopLine X a b q j₁ j₂) ((w : ℂ), h) :=
  (hq.regular_loopLine hg
    (mem_ball_zero_iff.2 (by rwa [Complex.norm_real, Real.norm_eq_abs]))).mdifferentiableAt
    (by simp)

/-- Rods on the lines about the loop have the period four. -/
theorem IsHandleMap.rod_loopLine_add_period {w : ℝ} (hw : |w| < 1 / 4) (n : ℤ) (I : Set ℝ)
    (V : C) :
    rod (fun p => loopLine X a b q j₁ j₂ (p.1 + (w : ℂ), p.2)) ((fun t => t + n * 4) '' I) V =
      rod (fun p => loopLine X a b q j₁ j₂ (p.1 + (w : ℂ), p.2)) I V := by
  have hd : ∀ h, MDifferentiableAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1))
      (fun p => loopLine X a b q j₁ j₂ (p.1 + (w : ℂ), p.2)) ((0 : ℂ), h) := fun h => by
    refine MDifferentiableAt.comp (I' := 𝓘(ℝ, ℂ × ℝ)) (g := loopLine X a b q j₁ j₂) ((0 : ℂ), h) ?_
      (f := fun p : ℂ × ℝ => (p.1 + (w : ℂ), p.2))
      ((by fun_prop : DifferentiableAt ℝ (fun p : ℂ × ℝ => (p.1 + (w : ℂ), p.2))
        ((0 : ℂ), h)).mdifferentiableAt)
    show MDifferentiableAt _ _ _ ((0 : ℂ) + (w : ℂ), h)
    rw [zero_add]
    exact hq.mdifferentiableAt_loopLine hg hw h
  exact (rod_comp (fun t _ => hd t) (fun t _ => hd _)
    (fun t _ => ⟨1, one_pos, (hasDerivAt_id' t).add_const _⟩)
    (fun t _ => Eventually.of_forall fun p => (loopLine_add_period _ _ n).symm)).symm

end BordismPresentation.ModularFunctor

end
