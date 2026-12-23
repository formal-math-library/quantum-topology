/-
The figure of the turned coupon as ribbons along the turning curve.
-/
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.RibbonDiagram.EmptyFigure
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Turn.Expression
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Turn.SpaceCurve

/-!
# The turned coupon along the turning curve

The figure of a turned coupon is the square of the coupon and the two parts of the turning curve
next to it, coloured by the two colours; the upper turn is the image of its figure in one block of
the cube.

## Main definitions

* `BordismPresentation.ModularFunctor.turnedRest`: the turned coupon without its upper turn.

## Main results

* `BordismPresentation.ModularFunctor.figure_turnedExpr`, `turnedFigure_eq`.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB RibbonDiagramB
open scoped ContDiff Topology

universe v u

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C]

/-- The affine maps compose. -/
private theorem map_placing_map (T : Figure C) (a b e k a' b' e' k' : ℝ) :
    (T.map (placing a b e k)).map (placing a' b' e' k') =
      T.map (placing (a' + b' * a) (b' * b) (e' + k' * e) (k' * k)) := by
  rw [Figure.map_map (by unfold placing; fun_prop) (by unfold placing; fun_prop)]
  congr 1
  funext z
  simp only [placing, Function.comp_apply]
  ext <;> simp <;> ring

/-- The left half of the square. -/
private theorem app_lHalf (x y : ℝ) : Block.lHalf.app (x, y) = (x, y / 2) := by
  ext <;> simp [Block.app, Block.lHalf, Block.rect]
  ring

/-- The right half of the square. -/
private theorem app_rHalf (x y : ℝ) : Block.rHalf.app (x, y) = (x, (1 + y) / 2) := by
  ext <;> simp [Block.app, Block.rHalf, Block.rect]
  ring

/-- The retraction onto a half of the cube is placing. -/
private theorem squeeze_eq_placing (top : Bool) :
    squeeze top = placing 0 1 (level top / 2) (1 / 2) := by
  funext z
  simp only [squeeze, placing]
  ext <;> simp
  ring

/-- The retractions onto the halves of the square are placings. -/
private theorem tube_lHalf_eq_placing :
    Block.tube (fun _ => Block.lHalf) = placing 0 (1 / 2) 0 1 := by
  funext z
  simp only [Block.tube, Block.lHalf, Block.app_rect, placing]
  ext <;> simp

/-- The retraction onto the right half of the square is placing. -/
private theorem tube_rHalf_eq_placing :
    Block.tube (fun _ => Block.rHalf) = placing (1 / 2) (1 / 2) 0 1 := by
  funext z
  simp only [Block.tube, Block.rHalf, Block.app_rect, placing]
  ext <;> simp

/-- The block of the upper turn is placing. -/
theorem turnBlock_eq_placing : turnBlock = placing 0 (1 / 2) (1 / 2) (1 / 8) := by
  funext z
  simp only [turnBlock, placing]
  ext <;> simp <;> ring

variable [MonoidalCategory C] [RightRigidCategory C]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The image of the empty figure is empty. -/
private theorem map_bot (f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) : (⊥ : Figure C).map f = ⊥ :=
  Prod.ext (image_empty _) (image_empty _)

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The cylinder over two boundaries side by side. -/
private theorem cylinder_halves (A B : Boundary C) :
    (A.tensor B).cylinder =
      A.cylinder.map (placing 0 (1 / 2) 0 1) ⊔ B.cylinder.map (placing (1 / 2) (1 / 2) 0 1) := by
  rw [Boundary.cylinder_eq_iSup ![A, B] ![Block.lHalf, Block.rHalf]
    (Boundary.tensor_pts_eq_iUnion A B), iSup_fin_two, ← tube_lHalf_eq_placing,
    ← tube_rHalf_eq_placing]
  rfl

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The cylinder over no points is empty. -/
private theorem cylinder_none : (Boundary.empty : Boundary C).cylinder = ⊥ :=
  (Boundary.cylinder_eq_bot_iff _).2 rfl

/-- The squares of coupons in the figure of the turned coupon. -/
def turnedSquare {q p : C} (g : p ⟶ qᘁ) : Figure C :=
  (∅, {(fun z : unitSquare =>
      ((1 / 2 : ℝ), 9 / 16 + (z : ℝ × ℝ).1 / 8, 7 / 24 + (z : ℝ × ℝ).2 / 24),
    Arrow.mk ((rowIso (FreeMonoidalCategory.of (p, true))).hom ≫ g ≫
      (rowIso (FreeMonoidalCategory.of (q, false))).inv))})

/-- The figure of the turned coupon without its upper turn. -/
def turnedRest {q p : C} (g : p ⟶ qᘁ) : Figure C :=
  planeRibbon turnCurve (Icc 0 (1 / 2)) 1 q ⊔ planeRibbon turnCurve (Icc (5 / 8) (19 / 24)) 1 q ⊔
    planeRibbon turnCurve (Icc (5 / 6) (7 / 4)) (-1) p ⊔ turnedSquare g

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A slide between two places, in a slab, runs along the turning curve. -/
private theorem slide_forwards (a : C × Bool) {m m' : Block} {y y' : ℝ}
    (hm : ∀ x, m.app (x, 1 / 2) = (x, y)) (hm' : ∀ x, m'.app (x, 1 / 2) = (x, y'))
    {A b e k v₀ v₁ : ℝ} (hv : v₀ < v₁)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, placing A b e k (1 / 2, (1 - turnStep s) * y + turnStep s * y', s) =
      turnCurve (v₀ + (v₁ - v₀) * s)) :
    ((RibbonDiagramB.point a).tubeFigure (Block.slide m m')).map (placing A b e k) =
      planeRibbon turnCurve (Icc v₀ v₁) (outward a.2) a.1 := by
  rw [tubeFigure_slide_point a (fun x => by rw [hm]) (fun x => by rw [hm'])
    (fun x => by rw [hm, hm]) (fun x => by rw [hm', hm'])]
  refine map_placing_forwards ?_ hv (fun s hs => ?_) _ _
  · have := contDiff_turnStep.differentiable (n := ∞) (by simp)
    unfold turnStep at this
    fun_prop
  · simpa only [hm, hm', turnStep] using h s hs

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A slide between two places, in a slab, runs back along the turning curve. -/
private theorem slide_backwards (a : C × Bool) {m m' : Block} {y y' : ℝ}
    (hm : ∀ x, m.app (x, 1 / 2) = (x, y)) (hm' : ∀ x, m'.app (x, 1 / 2) = (x, y'))
    {A b e k v₀ v₁ : ℝ} (hv : v₀ < v₁)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, placing A b e k (1 / 2, (1 - turnStep s) * y + turnStep s * y', s) =
      turnCurve (v₁ - (v₁ - v₀) * s)) :
    ((RibbonDiagramB.point a).tubeFigure (Block.slide m m')).map (placing A b e k) =
      planeRibbon turnCurve (Icc v₀ v₁) (-outward a.2) a.1 := by
  rw [tubeFigure_slide_point a (fun x => by rw [hm]) (fun x => by rw [hm'])
    (fun x => by rw [hm, hm]) (fun x => by rw [hm', hm'])]
  refine map_placing_backwards ?_ hv (fun s hs => ?_) _ _
  · have := contDiff_turnStep.differentiable (n := ∞) (by simp)
    unfold turnStep at this
    fun_prop
  · simpa only [hm, hm', turnStep] using h s hs

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A line in a slab runs along the turning curve. -/
private theorem line_forwards (a : C × Bool) {A b e k v₀ v₁ : ℝ} (hv : v₀ < v₁)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, placing A b e k (centreLine s) = turnCurve (v₀ + (v₁ - v₀) * s)) :
    (RibbonDiagramB.point a).cylinder.map (placing A b e k) =
      planeRibbon turnCurve (Icc v₀ v₁) (outward a.2) a.1 := by
  rw [cylinder_point_eq_planeRibbon]
  exact map_placing_forwards differentiable_centreLine hv h _ _

/-- The coupon of the turned coupon with its legs, in its block. -/
private theorem map_coupon_piece {q p : C} (g : p ⟶ qᘁ) :
    (RibbonDiagramB.coupon (.of (p, true)) (.of (q, false)) g).figure.map
        (placing (1 / 2) (1 / 4) (1 / 4) (1 / 8)) =
      planeRibbon turnCurve (Icc (5 / 6) (7 / 8)) (-1) p ⊔
        planeRibbon turnCurve (Icc (3 / 4) (19 / 24)) 1 q ⊔ turnedSquare g := by
  simp only [RibbonDiagramB.figure, places, ends, List.zip_cons_cons, List.zip_nil_left,
    List.mem_singleton, iSup_iSup_eq_left, Figure.map_sup, legFigure_eq_planeRibbon,
    Block.app_one]
  refine congrArg₂ (· ⊔ ·) (congrArg₂ (· ⊔ ·) ?_ ?_) ?_
  · refine map_placing_backwards (v₀ := 5 / 6) (v₁ := 7 / 8)
      ((contDiff_leg false _).differentiable (by simp)) (by norm_num) (fun s hs => ?_) _ _
    rw [turnCurve_middle ⟨by linarith [hs.2], by linarith [hs.1]⟩,
      turnStep_of_le (by linarith [hs.2])]
    simp [placing, leg]
    constructor <;> ring
  · rw [show planeRibbon turnCurve (Icc (3 / 4) (19 / 24)) 1 q =
        planeRibbon turnCurve (Icc (3 / 4) (19 / 24)) (-RibbonGraphB.outward false) q by
      simp [RibbonGraphB.outward]]
    refine map_placing_backwards (v₀ := 3 / 4) (v₁ := 19 / 24)
      ((contDiff_leg true _).differentiable (by simp)) (by norm_num) (fun s hs => ?_) _ _
    rw [turnCurve_middle ⟨by linarith [hs.2], by linarith [hs.1]⟩,
      turnStep_of_le (by linarith [hs.2])]
    simp [placing, leg]
    constructor <;> ring
  · refine Prod.ext (image_empty _) ((image_singleton ..).trans ?_)
    refine congrArg _ (Prod.ext (funext fun z => ?_) rfl)
    simp [placing, square, Function.comp_apply, Set.domRestrict_apply]
    constructor <;> ring

/-- The lower slide and the lower turn along the turning curve. -/
private theorem map_turnLowExpr (q p : C) :
    (turnLowExpr q p).figure.map (placing 0 1 0 (1 / 4)) =
      planeRibbon turnCurve (Icc 0 (1 / 8)) 1 q ⊔
        (planeRibbon turnCurve (Icc (1 / 8) (1 / 4)) 1 q ⊔
          planeRibbon turnCurve (Icc (7 / 8) 1) (-1) p) := by
  simp only [turnLowExpr, turnLowRow, RibbonDiagramB.figure, boundary, cylinder_halves,
    cylinder_none, Figure.map_sup, map_bot, bot_sup_eq, squeeze_eq_placing, level,
    tube_lHalf_eq_placing, tube_rHalf_eq_placing, map_placing_map, arcsFigure_point, places,
    ends, List.map_cons, List.map_nil, List.nil_append, List.append_nil, List.zip_cons_cons,
    List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false, iSup_iSup_eq_left]
  refine congrArg₂ (· ⊔ ·) ?_ (congrArg₂ (· ⊔ ·) ?_ ?_)
  · rw [slide_forwards (y := 1 / 2) (y' := 3 / 8) (v₀ := 0) (v₁ := 1 / 8) (q, true)
      (fun x => by simp) (fun x => by simp [Block.app_comp, app_lHalf, app_rHalf]; norm_num)
      (by norm_num) fun s hs => ?_]
    · simp [RibbonGraphB.outward]
    rw [turnCurve_first (by linarith [hs.2]), turnStep_of_le (s := 8 * _ - 3) (by linarith [hs.2]),
      show 8 * (0 + (1 / 8 - 0) * s) = s by ring]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [placing, Bool.false_eq_true, if_false] <;> ring
  · rw [line_forwards (v₀ := 1 / 8) (v₁ := 1 / 4) (q, true) (by norm_num) fun s hs => ?_]
    · simp [RibbonGraphB.outward]
    rw [turnCurve_first (by linarith [hs.2]), turnStep_of_le (s := 8 * _ - 3) (by linarith [hs.2]),
      turnStep_of_ge (by linarith [hs.1])]
    simp [placing, centreLine]
    constructor <;> ring
  · rw [map_placing_forwards (v₀ := 7 / 8) (v₁ := 1)
      (contDiff_arc true 0 _ |>.differentiable (by simp)) (by norm_num) fun s hs => ?_]
    · simp [RibbonGraphB.outward]
    rw [turnCurve_lower ⟨by linarith [hs.1], by linarith [hs.2]⟩,
      show 8 * (7 / 8 + (1 - 7 / 8) * s) - 7 = s by ring]
    simp [placing, arc, turnStep, RibbonGraphB.outward, level]
    constructor <;> ring

/-- The coupon between the turns and the rebracketing above it along the turning curve. -/
private theorem map_turnMidExpr {q p : C} (g : p ⟶ qᘁ) :
    (turnMidExpr g).figure.map (placing 0 1 (1 / 4) (1 / 4)) =
      (planeRibbon turnCurve (Icc (1 / 4) (3 / 8)) 1 q ⊔
        ((planeRibbon turnCurve (Icc (5 / 6) (7 / 8)) (-1) p ⊔
            planeRibbon turnCurve (Icc (3 / 4) (19 / 24)) 1 q ⊔ turnedSquare g) ⊔
          planeRibbon turnCurve (Icc 1 (9 / 8)) (-1) p)) ⊔
      (planeRibbon turnCurve (Icc (3 / 8) (1 / 2)) 1 q ⊔
        (planeRibbon turnCurve (Icc (5 / 8) (3 / 4)) 1 q ⊔
          planeRibbon turnCurve (Icc (9 / 8) (5 / 4)) (-1) p)) := by
  rw [← map_coupon_piece g]
  simp only [turnMidExpr, turnRow, turnHighRow, RibbonDiagramB.figure, boundary, cylinder_halves,
    cylinder_none, Figure.map_sup, map_bot, bot_sup_eq, squeeze_eq_placing, level,
    tube_lHalf_eq_placing, tube_rHalf_eq_placing, map_placing_map, places,
    ends, List.map_cons, List.map_nil, List.nil_append, List.cons_append, List.append_nil,
    List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false,
    iSup_iSup_eq_left, iSup_or, iSup_sup_eq, Bool.false_eq_true, if_false]
  refine congrArg₂ (· ⊔ ·) (congrArg₂ (· ⊔ ·) ?_ (congrArg₂ (· ⊔ ·) ?_ ?_))
    (congrArg₂ (· ⊔ ·) ?_ (congrArg₂ (· ⊔ ·) ?_ ?_))
  · rw [line_forwards (v₀ := 1 / 4) (v₁ := 3 / 8) (q, true) (by norm_num) fun s hs => ?_]
    · simp [RibbonGraphB.outward]
    rw [turnCurve_first (by linarith [hs.2]), turnStep_of_le (s := 8 * _ - 3) (by linarith [hs.2]),
      turnStep_of_ge (by linarith [hs.1])]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [placing, centreLine] <;> ring
  · norm_num
  · rw [line_forwards (v₀ := 1) (v₁ := 9 / 8) (p, false) (by norm_num) fun s hs => ?_]
    · simp [RibbonGraphB.outward]
    rw [turnCurve_last (by linarith [hs.1]), turnStep_of_le (s := 8 * _ - 11) (by linarith [hs.2]),
      turnStep_of_le (s := 8 * _ - 9) (by linarith [hs.2])]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [placing, centreLine] <;> ring
  · rw [slide_forwards (y := 3 / 8) (y' := 1 / 8) (v₀ := 3 / 8) (v₁ := 1 / 2) (q, true)
      (fun x => by simp [Block.app_comp, app_lHalf, app_rHalf]; norm_num)
      (fun x => by simp [Block.app_comp, app_lHalf]; norm_num) (by norm_num) fun s hs => ?_]
    · simp [RibbonGraphB.outward]
    rw [turnCurve_first (by linarith [hs.2]), turnStep_of_ge (s := 8 * _) (by linarith [hs.1]),
      show 8 * (3 / 8 + (1 / 2 - 3 / 8) * s) - 3 = s by ring]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [placing, if_true] <;> ring
  · rw [slide_backwards (y := 5 / 8) (y' := 3 / 8) (v₀ := 5 / 8) (v₁ := 3 / 4) (q, false)
      (fun x => by simp [Block.app_comp, app_lHalf, app_rHalf]; norm_num)
      (fun x => by simp [Block.app_comp, app_lHalf, app_rHalf]; norm_num) (by norm_num)
      fun s hs => ?_]
    · simp [RibbonGraphB.outward]
    rw [turnCurve_middle ⟨by linarith [hs.2], by linarith [hs.1]⟩,
      show 6 - 8 * (3 / 4 - (3 / 4 - 5 / 8) * s) = s by ring]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [placing, if_true] <;> ring
  · rw [slide_forwards (y := 7 / 8) (y' := 5 / 8) (v₀ := 9 / 8) (v₁ := 5 / 4) (p, false)
      (fun x => by simp [Block.app_comp, app_rHalf]; norm_num)
      (fun x => by simp [Block.app_comp, app_lHalf, app_rHalf]; norm_num) (by norm_num)
      fun s hs => ?_]
    · simp [RibbonGraphB.outward]
    rw [turnCurve_last (by linarith [hs.1]), turnStep_of_le (s := 8 * _ - 11) (by linarith [hs.2]),
      show 8 * (9 / 8 + (5 / 4 - 9 / 8) * s) - 9 = s by ring]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [placing, if_true] <;> ring

/-- The slabs above the upper turn, with anything for the turn. -/
private theorem map_top (p : C) (T : Figure C) :
    ((((T.map (Block.tube fun _ => Block.lHalf) ⊔
      (RibbonDiagramB.id ((FreeMonoidalCategory.of (p, false)).tensor .unit)).figure.map
        (Block.tube fun _ => Block.rHalf)).map (squeeze false) ⊔
    (RibbonDiagramB.struct
      ((λ_ _).hom ≫ (ρ_ (FreeMonoidalCategory.of (p, false))).hom :
        FreeMonoidalCategory.unit.tensor ((FreeMonoidalCategory.of (p, false)).tensor .unit) ⟶
          .of (p, false))).figure.map (squeeze true))).map (squeeze false) ⊔
    ((RibbonDiagramB.id (FreeMonoidalCategory.of (p, false))).comp
      (RibbonDiagramB.id _)).figure.map (squeeze true)).map (squeeze true) =
      T.map turnBlock ⊔ planeRibbon turnCurve (Icc (5 / 4) (11 / 8)) (-1) p ⊔
        planeRibbon turnCurve (Icc (11 / 8) (3 / 2)) (-1) p ⊔
        (planeRibbon turnCurve (Icc (3 / 2) (13 / 8)) (-1) p ⊔
          planeRibbon turnCurve (Icc (13 / 8) (7 / 4)) (-1) p) := by
  simp only [RibbonDiagramB.figure, boundary, cylinder_halves,
    cylinder_none, Figure.map_sup, map_bot, sup_bot_eq, squeeze_eq_placing, level,
    tube_lHalf_eq_placing, tube_rHalf_eq_placing, map_placing_map, turnBlock_eq_placing, places,
    ends, List.map_cons, List.map_nil, List.nil_append, List.append_nil,
    List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false,
    iSup_iSup_eq_left, Bool.false_eq_true, if_false, if_true]
  refine congrArg₂ (· ⊔ ·) (congrArg₂ (· ⊔ ·) (congrArg₂ (· ⊔ ·) ?_ ?_) ?_)
    (congrArg₂ (· ⊔ ·) ?_ ?_)
  · norm_num
  · rw [line_forwards (v₀ := 5 / 4) (v₁ := 11 / 8) (p, false) (by norm_num) fun s hs => ?_]
    · simp [RibbonGraphB.outward]
    rw [turnCurve_last (by linarith [hs.1]), turnStep_of_le (s := 8 * _ - 11) (by linarith [hs.2]),
      turnStep_of_ge (s := 8 * _ - 9) (by linarith [hs.1])]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [placing, centreLine] <;> ring
  · rw [slide_forwards (y := 5 / 8) (y' := 1 / 2) (v₀ := 11 / 8) (v₁ := 3 / 2) (p, false)
      (fun x => by simp [Block.app_comp, app_lHalf, app_rHalf]; norm_num)
      (fun x => by simp) (by norm_num) fun s hs => ?_]
    · simp [RibbonGraphB.outward]
    rw [turnCurve_last (by linarith [hs.1]), turnStep_of_ge (s := 8 * _ - 9) (by linarith [hs.1]),
      show 8 * (11 / 8 + (3 / 2 - 11 / 8) * s) - 11 = s by ring]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [placing] <;> ring
  · rw [line_forwards (v₀ := 3 / 2) (v₁ := 13 / 8) (p, false) (by norm_num) fun s hs => ?_]
    · simp [RibbonGraphB.outward]
    rw [turnCurve_last (by linarith [hs.1]), turnStep_of_ge (s := 8 * _ - 11) (by linarith [hs.1]),
      turnStep_of_ge (s := 8 * _ - 9) (by linarith [hs.1])]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [placing, centreLine] <;> ring
  · rw [line_forwards (v₀ := 13 / 8) (v₁ := 7 / 4) (p, false) (by norm_num) fun s hs => ?_]
    · simp [RibbonGraphB.outward]
    rw [turnCurve_last (by linarith [hs.1]), turnStep_of_ge (s := 8 * _ - 11) (by linarith [hs.1]),
      turnStep_of_ge (s := 8 * _ - 9) (by linarith [hs.1])]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [placing, centreLine] <;> ring

/-- The two ribbons of the turned coupon, cut at the slabs. -/
private theorem turnedRest_eq {q p : C} (g : p ⟶ qᘁ) (T : Figure C) :
    turnedRest g ⊔ T =
      (planeRibbon turnCurve (Icc 0 (1 / 8)) 1 q ⊔
        planeRibbon turnCurve (Icc (1 / 8) (1 / 4)) 1 q ⊔
        planeRibbon turnCurve (Icc (1 / 4) (3 / 8)) 1 q ⊔
        planeRibbon turnCurve (Icc (3 / 8) (1 / 2)) 1 q) ⊔
      (planeRibbon turnCurve (Icc (5 / 8) (3 / 4)) 1 q ⊔
        planeRibbon turnCurve (Icc (3 / 4) (19 / 24)) 1 q) ⊔
      (planeRibbon turnCurve (Icc (5 / 6) (7 / 8)) (-1) p ⊔
        planeRibbon turnCurve (Icc (7 / 8) 1) (-1) p ⊔
        planeRibbon turnCurve (Icc 1 (9 / 8)) (-1) p ⊔
        planeRibbon turnCurve (Icc (9 / 8) (5 / 4)) (-1) p ⊔
        planeRibbon turnCurve (Icc (5 / 4) (11 / 8)) (-1) p ⊔
        planeRibbon turnCurve (Icc (11 / 8) (3 / 2)) (-1) p ⊔
        planeRibbon turnCurve (Icc (3 / 2) (13 / 8)) (-1) p ⊔
        planeRibbon turnCurve (Icc (13 / 8) (7 / 4)) (-1) p) ⊔ turnedSquare g ⊔ T := by
  rw [turnedRest]
  repeat rw [planeRibbon_Icc_sup _ (by norm_num) (by norm_num)]

/-- The figure of the turned coupon, with anything for the upper turn. -/
private theorem figure_shape {q p : C} (g : p ⟶ qᘁ) (T : Figure C) :
    (((turnLowExpr q p).comp (turnMidExpr g)).figure.map (squeeze false)) ⊔
      ((((T.map (Block.tube fun _ => Block.lHalf) ⊔
        (RibbonDiagramB.id ((FreeMonoidalCategory.of (p, false)).tensor .unit)).figure.map
          (Block.tube fun _ => Block.rHalf)).map (squeeze false) ⊔
      (RibbonDiagramB.struct
        ((λ_ _).hom ≫ (ρ_ (FreeMonoidalCategory.of (p, false))).hom :
          FreeMonoidalCategory.unit.tensor ((FreeMonoidalCategory.of (p, false)).tensor .unit) ⟶
            .of (p, false))).figure.map (squeeze true))).map (squeeze false) ⊔
      ((RibbonDiagramB.id (FreeMonoidalCategory.of (p, false))).comp
        (RibbonDiagramB.id _)).figure.map (squeeze true)).map (squeeze true) =
      turnedRest g ⊔ T.map turnBlock := by
  have e : ((turnLowExpr q p).comp (turnMidExpr g)).figure.map (squeeze false) =
      (turnLowExpr q p).figure.map (placing 0 1 0 (1 / 4)) ⊔
        (turnMidExpr g).figure.map (placing 0 1 (1 / 4) (1 / 4)) := by
    rw [RibbonDiagramB.figure, Figure.map_sup]
    simp only [squeeze_eq_placing, map_placing_map]
    norm_num [level]
  rw [e, map_turnLowExpr, map_turnMidExpr, map_top p T, turnedRest_eq]
  ac_rfl

/-- **The figure of the turned coupon.** -/
theorem figure_turnedExpr {q p : C} (g : p ⟶ qᘁ)
    (R : RibbonDiagramB C ((FreeMonoidalCategory.of (q, true)).tensor (.of (q, false))) .unit) :
    (turnedExpr g R).figure = turnedRest g ⊔ R.figure.map turnBlock :=
  figure_shape g R.figure

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The arc in the block of the upper turn runs along the turning curve. -/
theorem map_turnBlock_arc (q : C) :
    (Boundary.arcsFigure false 0 (RibbonDiagramB.point (q, false))).map turnBlock =
      planeRibbon turnCurve (Icc (1 / 2) (5 / 8)) 1 q := by
  rw [arcsFigure_point, turnBlock_eq_placing,
    map_placing_forwards (v₀ := 1 / 2) (v₁ := 5 / 8) (contDiff_arc false 0 _ |>.differentiable
      (by simp)) (by norm_num) fun s hs => ?_]
  · simp [RibbonGraphB.outward]
  rw [turnCurve_upper ⟨by linarith [hs.1], by linarith [hs.2]⟩,
    show 8 * (1 / 2 + (5 / 8 - 1 / 2) * s) - 4 = s by ring]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [placing, arc, turnStep, RibbonGraphB.outward, level, Bool.false_eq_true,
      if_false] <;>
    ring

/-- **The turned coupon along the turning curve**, with the arc as upper turn. -/
theorem turnedFigure_eq {q p : C} (g : p ⟶ qᘁ) :
    turnedFigure g = turnedRest g ⊔ planeRibbon turnCurve (Icc (1 / 2) (5 / 8)) 1 q :=
  (figure_shape g _).trans (congrArg (turnedRest g ⊔ ·) (map_turnBlock_arc q))

end BordismPresentation.ModularFunctor

end
