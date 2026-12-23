/-
Handles with the coupon in one half of the column of the arc.
-/
import Canon.DGGPR.Proofs.LawsHold.Support
import Canon.Lemmas.RibbonGraph.LineSqueeze
import Canon.Lemmas.RibbonGraph.RowSqueeze
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.CohandleSquare
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Turned
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Decorate.Arc
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Swap

/-!
# The coupon of a handle in one half of its column

A change of heights supported in the column of the arc carries the coupon of a handle to the
lower or to the upper half of the column, so a handle with a coupon is diffeomorphic to one with
the coupon followed by a straight strand, and a reversed handle to one with a straight strand
followed by the coupon.

## Main definitions

* `BordismPresentation.ModularFunctor.halveColumn`: the change of heights.

## Main results

* `BordismPresentation.ModularFunctor.map_halveColumn_coupon`.
* `BordismPresentation.ModularFunctor.IsHandle.exists_halved`.
* `BordismPresentation.ModularFunctor.IsCohandle.exists_halved`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open RibbonGraphB Metric Set Filter
open CGP.UnitBall (flipHeight contDiff_flipHeight)

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

/-- A change of heights, supported in the column, which brings the cube over the middle of the
square, between the base of a coupon and the farther face, to one half of the cube. -/
def halveColumn (top : Bool) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  squeezeHeight (1 / 8) (1 / 4, 1 / 4, level top / 3) (3 / 4, 3 / 4, 2 / 3 + level top / 3)
    (1 / 2, 1 / 2, level top) (1 / 2)

/-- The heights over the middle of the square. -/
def halveLine (top : Bool) : ℝ → ℝ :=
  squeezeLine (1 / 8) (level top / 3) (2 / 3 + level top / 3) (level top) (1 / 2)

theorem level_mem (top : Bool) :
    level top / 3 ≤ level top ∧ level top ≤ 2 / 3 + level top / 3 := by
  cases top <;> norm_num [level]

theorem contDiff_halveColumn (top : Bool) : ContDiff ℝ ∞ (halveColumn top) :=
  contDiff_fst.prodMk (contDiff_snd.fst.prodMk ((contDiff_squeezeLine _ _ _ _).comp
    (((contDiff_const.mul ((contDiff_plateau _ _ _).comp contDiff_fst)).mul
      ((contDiff_plateau _ _ _).comp contDiff_snd.fst)).prodMk contDiff_snd.snd)))

theorem halveColumn_injective (top : Bool) : Function.Injective (halveColumn top) := by
  intro x y h
  simp only [halveColumn, squeezeHeight, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [h1, h2] at h3
  have hw := weight_mem (r := 1 / 8) (s := 1 / 2) ⟨by norm_num, by norm_num⟩
    (1 / 4) (3 / 4) (1 / 4) (3 / 4) y.1 y.2.1
  exact Prod.ext h1 (Prod.ext h2 ((strictMono_squeezeLine (by norm_num) (level_mem top).1
    (level_mem top).2 hw.1 hw.2).injective h3))

theorem det3_fderiv_halveColumn (top : Bool) (x : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ (halveColumn top) x (1, 0, 0)) (fderiv ℝ (halveColumn top) x (0, 1, 0))
      (fderiv ℝ (halveColumn top) x (0, 0, 1)) := by
  have hd := (contDiff_halveColumn top).differentiable (by simp) x
  have h1 : ∀ v, (fderiv ℝ (halveColumn top) x v).1 = v.1 := fun v => by
    have := (hasFDerivAt_fst (𝕜 := ℝ)).comp x hd.hasFDerivAt
    exact congrArg (fun L => L v) (this.unique
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ) (p := x)))
  have h2 : ∀ v, (fderiv ℝ (halveColumn top) x v).2.1 = v.2.1 := fun v => by
    have := ((hasFDerivAt_fst (𝕜 := ℝ)).comp _ (hasFDerivAt_snd (𝕜 := ℝ))).comp x hd.hasFDerivAt
    exact congrArg (fun L => L v) (this.unique
      ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := x.2)).comp x hasFDerivAt_snd))
  have hline : HasDerivAt (fun t => (halveColumn top (x.1, x.2.1, t)).2.2)
      (fderiv ℝ (halveColumn top) x (0, 0, 1)).2.2 x.2.2 :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
      |>.comp_hasDerivAt x.2.2 (HasFDerivAt.comp_hasDerivAt (l := halveColumn top) x.2.2
        hd.hasFDerivAt
        ((hasDerivAt_const _ x.1).prodMk ((hasDerivAt_const _ x.2.1).prodMk (hasDerivAt_id x.2.2))))
  have hw := weight_mem (r := 1 / 8) (s := 1 / 2) ⟨by norm_num, by norm_num⟩
    (1 / 4) (3 / 4) (1 / 4) (3 / 4) x.1 x.2.1
  have hpos : 0 < (fderiv ℝ (halveColumn top) x (0, 0, 1)).2.2 := by
    rw [← hline.deriv]
    exact deriv_squeezeLine_pos (r := 1 / 8) (t := x.2.2) (by norm_num) (level_mem top).1
      (level_mem top).2 hw.1 hw.2
  simp only [det3, h1, h2]
  linarith

/-- The compact part of the column where heights change. -/
def halvedBox : Set (ℝ × ℝ × ℝ) :=
  Icc (1 / 8 : ℝ) (7 / 8) ×ˢ Icc (1 / 8 : ℝ) (7 / 8) ×ˢ Icc (-(1 / 8) : ℝ) (9 / 8)

theorem isCompact_halvedBox : IsCompact halvedBox :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem halvedBox_subset : halvedBox ⊆ columnSlab := by
  rintro ⟨x, y, t⟩ ⟨hx, hy, ht⟩
  exact ⟨⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by linarith [hy.1], by linarith [hy.2]⟩,
    by linarith [ht.1], by linarith [ht.2]⟩

theorem halveColumn_of_notMem (top : Bool) {p : ℝ × ℝ × ℝ} (hp : p ∉ halvedBox) :
    halveColumn top p = p := by
  have hr : (0 : ℝ) < 1 / 8 := by norm_num
  simp only [halvedBox, mem_prod, mem_Icc, not_and_or, not_le] at hp
  have hl : level top / 3 ∈ Icc (0 : ℝ) (1 / 3) := by cases top <;> norm_num [level]
  simp only [halveColumn, squeezeHeight]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  rcases hp with (h | h) | (h | h) | h | h
  · simp [squeezeLine, -one_div, plateau_eq_zero hr (a := 1 / 4) (b := 3 / 4) (Or.inl (by linarith :
      p.1 ≤ 1 / 4 - 1 / 8))]
  · simp [squeezeLine, -one_div, plateau_eq_zero hr (a := 1 / 4) (b := 3 / 4) (Or.inr (by linarith :
      3 / 4 + 1 / 8 ≤ p.1))]
  · simp [squeezeLine, -one_div, plateau_eq_zero hr (a := 1 / 4) (b := 3 / 4) (Or.inl (by linarith :
      p.2.1 ≤ 1 / 4 - 1 / 8))]
  · simp [squeezeLine, -one_div, plateau_eq_zero hr (a := 1 / 4) (b := 3 / 4) (Or.inr (by linarith :
      3 / 4 + 1 / 8 ≤ p.2.1))]
  · exact squeezeLine_eq_self hr (Or.inl (by linarith [hl.1]))
  · exact squeezeLine_eq_self hr (Or.inr (by linarith [hl.2]))

/-- Turned over it is the change of heights to the other half. -/
theorem halveColumn_flipHeight (top : Bool) (p : ℝ × ℝ × ℝ) :
    halveColumn (!top) (flipHeight p) = flipHeight (halveColumn top p) := by
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only [halveColumn, squeezeHeight, flipHeight, squeezeLine, plateau]
  cases top <;> simp only [level, Bool.not_false, Bool.not_true, if_true, if_false,
    Bool.false_eq_true] <;> ring_nf

/-- Near the axis it is the change of heights `halveLine`. -/
theorem halveColumn_eventuallyEq (top : Bool) (t : ℝ) :
    halveColumn top =ᶠ[𝓝 ((1 / 2, 1 / 2, t) : ℝ × ℝ × ℝ)] heightMap (halveLine top) := by
  filter_upwards [prod_mem_nhds (Icc_mem_nhds (a := (1 / 4 : ℝ)) (b := 3 / 4) (by norm_num)
      (by norm_num)) (prod_mem_nhds (Icc_mem_nhds (a := (1 / 4 : ℝ)) (b := 3 / 4) (by norm_num)
      (by norm_num)) univ_mem)] with p hp
  simp only [halveColumn, squeezeHeight, heightMap, halveLine,
    plateau_eq_one (by norm_num : (0 : ℝ) < 1 / 8) hp.1.1 hp.1.2,
    plateau_eq_one (by norm_num : (0 : ℝ) < 1 / 8) hp.2.1.1 hp.2.1.2, mul_one]

/-- On the square of a coupon it is the squeeze to the half. -/
theorem halveColumn_square (top : Bool) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    halveColumn top (RibbonDiagramB.square q) = squeeze top (RibbonDiagramB.square q) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
  have hr : (0 : ℝ) < 1 / 8 := by norm_num
  have hl : level top / 3 ∈ Icc (0 : ℝ) (1 / 3) := by cases top <;> norm_num [level]
  simp only [halveColumn, squeezeHeight, squeeze, RibbonDiagramB.square]
  rw [plateau_eq_one hr (by norm_num) (by norm_num), plateau_eq_one hr (by linarith) (by linarith),
    mul_one, mul_one, squeezeLine_eq hr (by linarith [hl.2]) (by linarith [hl.1])]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  ring

variable {C : Type u} [Category.{v} C]

omit [Category.{v} C] in
/-- A change of heights moves the points of the axis along it. -/
theorem image_axisPoints {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {h : ℝ → ℝ} (x : C × Bool) {I : Set ℝ}
    (hf : ∀ t ∈ I, f =ᶠ[𝓝 ((1 / 2, 1 / 2, t) : ℝ × ℝ × ℝ)] heightMap h)
    (hd : ∀ t ∈ I, 0 < deriv h t) :
    (fun z => (f z.1, fderiv ℝ f z.1 z.2.1, fderiv ℝ f z.1 z.2.2.1, z.2.2.2)) '' axisPoints x I =
      axisPoints x (h '' I) := by
  have key : ∀ t ∈ I, ∀ α β γ : ℝ, fderiv ℝ f (1 / 2, 1 / 2, t) (β, 0, α) =
      (β, 0, deriv h t * α) ∧ f (1 / 2, 1 / 2, t) = (1 / 2, 1 / 2, h t) := fun t ht α β _ => by
    refine ⟨?_, (hf t ht).self_of_nhds⟩
    rw [(hf t ht).fderiv_eq, (hasFDerivAt_heightMap (p := ((1 / 2, 1 / 2, t) : ℝ × ℝ × ℝ))
      (differentiableAt_of_deriv_ne_zero (hd t ht).ne')).fderiv]
    rfl
  ext z
  constructor
  · rintro ⟨_, ⟨t, ht, a, ha, b, hb, w, rfl⟩, rfl⟩
    refine ⟨h t, ⟨t, ht, rfl⟩, deriv h t * a, mul_pos (hd t ht) ha, b, hb, deriv h t * w, ?_⟩
    obtain ⟨h1, h2⟩ := key t ht (a * outward x.2) 0 0
    obtain ⟨h3, -⟩ := key t ht w b 0
    simp only [h1, h2, h3, mul_assoc]
  · rintro ⟨_, ⟨t, ht, rfl⟩, a, ha, b, hb, w, rfl⟩
    refine ⟨_, ⟨t, ht, a / deriv h t, div_pos ha (hd t ht), b, hb, w / deriv h t, rfl⟩, ?_⟩
    obtain ⟨h1, h2⟩ := key t ht (a / deriv h t * outward x.2) 0 0
    obtain ⟨h3, -⟩ := key t ht (w / deriv h t) b 0
    simp only [h1, h2, h3, ← mul_assoc, mul_div_cancel₀ _ (hd t ht).ne']

variable [MonoidalCategory C] [RightRigidCategory C]

/-- An expression on the axis goes on straight in the column. -/
theorem columnFigure_of_axis {x₀ x₁ : C × Bool} {u v : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) {E : RibbonDiagramB C (.of x₀) (.of x₁)}
    {Q : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow C)}
    (hE : E.figure = (axisPoints x₀ (Icc 0 u) ∪ axisPoints x₁ (Icc v 1), Q)) :
    columnFigure E = (axisPoints x₀ (Ioc (-1) u) ∪ axisPoints x₁ (Ico v 2), Q) := by
  unfold columnFigure
  rw [shift_cylinder_point, shift_cylinder_point, hE]
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl
  · rintro ⟨(⟨t, ht, x, hx, y, hy, w, rfl⟩ | ⟨t, ht, x, hx, y, hy, w, rfl⟩ |
      ⟨t, ht, x, hx, y, hy, w, rfl⟩) | ⟨t, ht, x, hx, y, hy, w, rfl⟩, hz⟩
    · exact Or.inl ⟨t, ⟨hz.2.1, by linarith [ht.2, hu.1]⟩, x, hx, y, hy, w, rfl⟩
    · exact Or.inl ⟨t, ⟨hz.2.1, ht.2⟩, x, hx, y, hy, w, rfl⟩
    · exact Or.inr ⟨t, ⟨ht.1, hz.2.2⟩, x, hx, y, hy, w, rfl⟩
    · exact Or.inr ⟨t, ⟨by linarith [ht.1, hv.2], hz.2.2⟩, x, hx, y, hy, w, rfl⟩
  · rintro (⟨t, ht, x, hx, y, hy, w, rfl⟩ | ⟨t, ht, x, hx, y, hy, w, rfl⟩)
    · refine ⟨?_, axis_mem_columnSlab ⟨ht.1, by linarith [ht.2, hu.2]⟩⟩
      rcases le_or_gt t 0 with h | h
      · exact Or.inl (Or.inl ⟨t, ⟨ht.1.le, by linarith⟩, x, hx, y, hy, w, rfl⟩)
      · exact Or.inl (Or.inr (Or.inl ⟨t, ⟨h.le, ht.2⟩, x, hx, y, hy, w, rfl⟩))
    · refine ⟨?_, axis_mem_columnSlab ⟨by linarith [ht.1, hv.1], ht.2⟩⟩
      rcases le_or_gt t 1 with h | h
      · exact Or.inl (Or.inr (Or.inr ⟨t, ⟨ht.1, h⟩, x, hx, y, hy, w, rfl⟩))
      · exact Or.inr ⟨t, ⟨h.le, by linarith [ht.2]⟩, x, hx, y, hy, w, rfl⟩

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A straight strand is the axis. -/
theorem cylinder_point (x : C × Bool) :
    (RibbonDiagramB.boundary (FreeMonoidalCategory.of x)).cylinder =
      (axisPoints x (Icc 0 1), ∅) := by
  have e := shift_cylinder_point x 0
  rw [show shift (0 : ℝ) = id from funext fun q => by simp [shift]] at e
  simp only [Figure.map, fderiv_id, id_eq, ContinuousLinearMap.coe_id', image_id', add_zero] at e
  exact Prod.ext e rfl

/-- The figure of a coupon followed by a straight strand. -/
theorem columnFigure_coupon_comp_id (x₀ x₁ : C × Bool)
    (f : RibbonDiagramB.obj (.of x₀) ⟶ RibbonDiagramB.obj (.of x₁)) :
    columnFigure ((RibbonDiagramB.coupon (.of x₀) (.of x₁) f).comp (RibbonDiagramB.id _)) =
      (axisPoints x₀ (Ioc (-1) (1 / 6)) ∪ axisPoints x₁ (Ico (1 / 3) 2),
        {(squeeze false ∘ unitSquare.domRestrict RibbonDiagramB.square,
          Arrow.mk ((RibbonDiagramB.rowIso (.of x₀)).hom ≫ f ≫
            (RibbonDiagramB.rowIso (.of x₁)).inv))}) := by
  refine columnFigure_of_axis ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ?_
  rw [RibbonDiagramB.figure, RibbonDiagramB.figure.eq_1, figure_coupon_arc, cylinder_point]
  refine Prod.ext ?_ ?_
  · show _ '' (_ ∪ _) ∪ _ '' _ = _
    rw [image_union, image_squeeze_axisPoints, image_squeeze_axisPoints,
      image_squeeze_axisPoints, union_assoc, ← axisPoints_union]
    norm_num [level, Icc_union_Icc_eq_Icc]
  · show _ '' _ ∪ _ '' ∅ = _
    simp

/-- The figure of a straight strand followed by a coupon. -/
theorem columnFigure_id_comp_coupon (x₀ x₁ : C × Bool)
    (f : RibbonDiagramB.obj (.of x₀) ⟶ RibbonDiagramB.obj (.of x₁)) :
    columnFigure ((RibbonDiagramB.id _).comp (RibbonDiagramB.coupon (.of x₀) (.of x₁) f)) =
      (axisPoints x₀ (Ioc (-1) (2 / 3)) ∪ axisPoints x₁ (Ico (5 / 6) 2),
        {(squeeze true ∘ unitSquare.domRestrict RibbonDiagramB.square,
          Arrow.mk ((RibbonDiagramB.rowIso (.of x₀)).hom ≫ f ≫
            (RibbonDiagramB.rowIso (.of x₁)).inv))}) := by
  refine columnFigure_of_axis ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ?_
  rw [RibbonDiagramB.figure, RibbonDiagramB.figure.eq_1, figure_coupon_arc, cylinder_point]
  refine Prod.ext ?_ ?_
  · show _ '' _ ∪ _ '' (_ ∪ _) = _
    rw [image_union, image_squeeze_axisPoints, image_squeeze_axisPoints,
      image_squeeze_axisPoints, ← union_assoc, ← axisPoints_union]
    norm_num [level, Icc_union_Icc_eq_Icc]
  · show _ '' ∅ ∪ _ '' _ = _
    simp

/-- **The coupon moved to one half.** -/
theorem map_halveColumn_coupon (top : Bool) (x₀ x₁ : C × Bool)
    (f : RibbonDiagramB.obj (.of x₀) ⟶ RibbonDiagramB.obj (.of x₁)) :
    (columnFigure (RibbonDiagramB.coupon (.of x₀) (.of x₁) f)).map (halveColumn top) =
      (axisPoints x₀ (Ioc (-1) ((level top + 1 / 3) / 2)) ∪
          axisPoints x₁ (Ico ((level top + 2 / 3) / 2) 2),
        {(squeeze top ∘ unitSquare.domRestrict RibbonDiagramB.square,
          Arrow.mk ((RibbonDiagramB.rowIso (.of x₀)).hom ≫ f ≫
            (RibbonDiagramB.rowIso (.of x₁)).inv))}) := by
  have hr : (0 : ℝ) < 1 / 8 := by norm_num
  have hmono : StrictMono (halveLine top) :=
    strictMono_squeezeLine hr (level_mem top).1 (level_mem top).2 (by norm_num) (by norm_num)
  have hd : ∀ t, 0 < deriv (halveLine top) t := fun t =>
    deriv_squeezeLine_pos hr (level_mem top).1 (level_mem top).2 (by norm_num) (by norm_num)
  let o := hmono.orderIsoOfSurjective (halveLine top) (squeezeLine_surjective hr)
  have ho : ∀ t, o t = halveLine top t := fun _ => rfl
  have hout : halveLine top (-1) = -1 ∧ halveLine top 2 = 2 := by
    constructor <;> refine squeezeLine_eq_self hr ?_ <;> cases top <;> norm_num [level]
  have hin : ∀ t ∈ Icc (level top / 3) (2 / 3 + level top / 3),
      halveLine top t = (level top + t) / 2 := fun t ht => by
    rw [halveLine, squeezeLine_eq hr ht.1 ht.2]
    ring
  refine Prod.ext ?_ ?_
  · rw [columnFigure_coupon_arc]
    refine (image_union _ _ _).trans ?_
    rw [image_axisPoints x₀ (fun t _ => halveColumn_eventuallyEq top t) fun t _ => hd t,
      image_axisPoints x₁ (fun t _ => halveColumn_eventuallyEq top t) fun t _ => hd t]
    have e₁ : halveLine top '' Ioc (-1) (1 / 3) = Ioc (-1) ((level top + 1 / 3) / 2) := by
      refine (o.image_Ioc (-1) (1 / 3)).trans ?_
      rw [ho, ho, hout.1, hin _ (by cases top <;> norm_num [level])]
    have e₂ : halveLine top '' Ico (2 / 3) 2 = Ico ((level top + 2 / 3) / 2) 2 := by
      refine (o.image_Ico (2 / 3) 2).trans ?_
      rw [ho, ho, hout.2, hin _ (by cases top <;> norm_num [level])]
    rw [e₁, e₂]
  · rw [columnFigure_coupon_arc]
    show _ '' ({_} : Set _) = _
    rw [image_singleton]
    exact congrArg (fun g => ({(g, _)} : Set _)) (funext fun q => halveColumn_square top q.2)

/-- A figure in the column of a coupon of a handle lies in the domain of its chart. -/
theorem mem_arcDomain_of_mem_columnFigure {r : ℝ} (hr : 0 < r) {V V' : C × Bool}
    {E : RibbonDiagramB C (.of V) (.of V')} {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ (columnFigure E).1) : z.1 ∈ arcDomain r :=
  arcPlace_mem hr (columnSlab_subset_column hz.2)

variable {S T : ParametrizedSurface} {a b : S.index} {G : Gluing S a b T} {X : SmoothModel S}
  {Y : SmoothModel T} {lS : S.index → C} {l : T.index → C} {V V' : C}

/-- **A handle with the coupon in the lower half.** -/
theorem IsHandle.exists_halved {f : RibbonDiagramB.obj (.of (V, true)) ⟶
      RibbonDiagramB.obj (.of (V', false))}
    {W : DecoratedCobordism (X.decorate lS) (Y.decorate l)}
    (hW : IsHandle G X Y (RibbonDiagramB.coupon (.of (V, true)) (.of (V', false)) f) W) :
    ∃ W₂ : DecoratedCobordism (X.decorate lS) (Y.decorate l), W.IsDiffeomorphic W₂ ∧
      IsHandle G X Y ((RibbonDiagramB.coupon (.of (V, true)) (.of (V', false)) f).comp
        (RibbonDiagramB.id _)) W₂ := by
  obtain ⟨hV, hV', hl, hw, q, hq, hfig⟩ := hW
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_of_det3_pos (contDiff_halveColumn false)
    (halveColumn_injective false) (det3_fderiv_halveColumn false) isCompact_halvedBox
    fun p hp => halveColumn_of_notMem false hp
  have hdom : column ⊆ arcDomain (1 / 4) := fun p hp => arcPlace_mem (by norm_num) hp
  have hKU : halvedBox ⊆ arcDomain (1 / 4) :=
    (halvedBox_subset.trans columnSlab_subset_column).trans hdom
  have hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ (arcChart X a b q (1 / 4))
      (arcDomain (1 / 4)) := fun p hp =>
    (ContMDiffAt.comp p ((hq.regular_arc _ hp).contMDiffAt.of_le le_rfl)
      (contDiff_arcPlace _).contDiffAt.contMDiffAt).contMDiffWithinAt
  obtain ⟨H, hH, hHχ, hmem, hout⟩ := exists_chartDiffeo (isOpen_arcDomain _) hχ hq.injOn_arcChart
    (fun p hp => hq.preservesAt_arcChart hp) Φ (hΦ ▸ det3_fderiv_halveColumn false)
    isCompact_halvedBox hKU fun p hp => hΦ ▸ halveColumn_of_notMem false hp
  refine ⟨⟨W.toBordismB, W.graph.map H hH, W.weight⟩,
    ⟨H, hH, (W.graph.figure_map H hH).symm, rfl⟩, hV, hV', hl, hw, q, hq, ?_⟩
  show (W.graph.map H hH).figure = _
  rw [W.graph.figure_map, hfig, handleFigure]
  refine (map_sup_figureImage (isOpen_arcDomain _) hχ
    (Φ.contMDiff.contDiff.differentiable (by simp)) hmem isCompact_halvedBox hKU H hHχ hout _
    (fun z hz ⟨p, hp, he⟩ => hq.notMem_column_of_mem_verticals hz ⟨p, halvedBox_subset hp, he⟩)
    (fun w hw => by rcases hw with hw | hw <;> exact absurd hw (notMem_empty w)) _
    (fun z hz => mem_arcDomain_of_mem_columnFigure (by norm_num) hz)
    fun w hw s => hdom (mem_column_of_mem_coupon hw s)).trans ?_
  rw [hΦ, map_halveColumn_coupon, handleFigure, columnFigure_coupon_comp_id]
  norm_num [level]

/-- **A reversed handle with the coupon in the upper half.** -/
theorem IsCohandle.exists_halved {f : RibbonDiagramB.obj (.of (V', false)) ⟶
      RibbonDiagramB.obj (.of (V, true))}
    {W : DecoratedCobordism (Y.decorate l) (X.decorate lS)}
    (hW : IsCohandle G X Y (RibbonDiagramB.coupon (.of (V', false)) (.of (V, true)) f) W) :
    ∃ W₂ : DecoratedCobordism (Y.decorate l) (X.decorate lS), W.IsDiffeomorphic W₂ ∧
      IsCohandle G X Y ((RibbonDiagramB.id _).comp
        (RibbonDiagramB.coupon (.of (V', false)) (.of (V, true)) f)) W₂ := by
  obtain ⟨hV, hV', hl, hw, q, hq, hfig⟩ := hW
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_of_det3_pos (contDiff_halveColumn false)
    (halveColumn_injective false) (det3_fderiv_halveColumn false) isCompact_halvedBox
    fun p hp => halveColumn_of_notMem false hp
  have hdom : column ⊆ arcDomain (1 / 4) := fun p hp => arcPlace_mem (by norm_num) hp
  have hKU : halvedBox ⊆ arcDomain (1 / 4) :=
    (halvedBox_subset.trans columnSlab_subset_column).trans hdom
  set χ : ℝ × ℝ × ℝ → (BordismB.reverse W.toBordismB).carrier := arcChart X a b q (1 / 4)
  have hχd : ∀ p ∈ arcDomain (1 / 4), ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ p :=
    fun p hp => ContMDiffAt.comp p ((hq.regular_arc _ hp).contMDiffAt.of_le le_rfl)
      (contDiff_arcPlace _).contDiffAt.contMDiffAt
  have hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ (arcDomain (1 / 4)) :=
    fun p hp => (hχd p hp).contMDiffWithinAt
  obtain ⟨H, hH, hHχ, hmem, hout⟩ := exists_chartDiffeo (isOpen_arcDomain _) hχ hq.injOn_arcChart
    (fun p hp => hq.preservesAt_arcChart hp) Φ (hΦ ▸ det3_fderiv_halveColumn false)
    isCompact_halvedBox hKU fun p hp => hΦ ▸ halveColumn_of_notMem false hp
  have hH' : CGP.IsBordismEquiv W.toBordismB W.toBordismB H :=
    ⟨fun x => Manifold.Orientation.preservesAt_neg_neg_iff.1 (hH.1 x), hH.2.2, hH.2.1⟩
  have hd : Differentiable ℝ flipHeight := contDiff_flipHeight.differentiable (by simp)
  have himage : ∀ E : RibbonDiagramB C (.of (V', false)) (.of (V, true)),
      Figure.image (𝓡∂ (2 + 1)) (χ ∘ flipHeight) (columnFigure E) =
        Figure.image (𝓡∂ (2 + 1)) χ ((columnFigure E).map flipHeight) := fun E => by
    refine image_map_of_eventuallyEq hd _ (fun z _ => EventuallyEq.rfl) (fun z hz => ?_)
      fun w _ s => rfl
    exact (hχd _ (hdom (flipHeight_mem_column (columnSlab_subset_column hz.2)))).mdifferentiableAt
      (by simp)
  have hrest : ∀ z ∈ (verticalPart ((fun i => X.mark i (lS i)) '' range G.keep) (Ioo 0 1)
        (fun t x => q (x, 1 - t)) ⊔
      verticalPart {X.mark a V, X.mark b V'} (Ico (3 / 4) 1) fun t x => q (x, 1 - t) :
        BordismFigure C W.toBordismB.carrier).1, z.1 ∉ χ '' halvedBox := by
    rintro z hz ⟨p, hp, he⟩
    obtain ⟨z', hz', e⟩ : ∃ z' ∈ (verticalPart ((fun i => X.mark i (lS i)) '' range G.keep)
        (Ioo 0 1) (fun t x => q (x, t)) ⊔
        verticalPart {X.mark a V, X.mark b V'} (Ioc 0 (1 / 4)) fun t x => q (x, t)).1,
        z'.1 = z.1 := by
      rcases hz with ⟨m, hm, t, ht, -, -, -, -, -, rfl⟩ | ⟨m, hm, t, ht, -, -, -, -, -, rfl⟩
      · exact ⟨_, Or.inl ⟨m, hm, 1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, 1, one_pos, 1,
          one_pos, 0, rfl⟩, rfl⟩
      · exact ⟨_, Or.inr ⟨m, hm, 1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, 1, one_pos, 1,
          one_pos, 0, rfl⟩, rfl⟩
    exact hq.notMem_column_of_mem_verticals hz' ⟨p, halvedBox_subset hp, he.trans e.symm⟩
  refine ⟨⟨W.toBordismB, W.graph.map H hH', W.weight⟩,
    ⟨H, hH', (W.graph.figure_map H hH').symm, rfl⟩, hV, hV', hl, hw, q, hq, ?_⟩
  show (W.graph.map H hH').figure = _
  refine (CobordismGraph.figure_map W.graph H hH').trans ?_
  rw [hfig, cohandleFigure, cohandleFigure]
  refine ((congrArg (fun F => BordismFigure.map H (_ ⊔ F)) (himage _)).trans ?_).trans
    (congrArg (_ ⊔ ·) (himage _)).symm
  refine (map_sup_figureImage (B := BordismB.reverse W.toBordismB) (isOpen_arcDomain _) hχ
    (Φ.contMDiff.contDiff.differentiable (by simp)) hmem isCompact_halvedBox hKU H hHχ hout _
    hrest (fun w hw => by rcases hw with hw | hw <;> exact absurd hw (notMem_empty w)) _
    ?_ ?_).trans ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact hdom (flipHeight_mem_column (columnSlab_subset_column hz.2))
  · rintro _ ⟨w, hw, rfl⟩ s
    show flipHeight (w.1 s) ∈ arcDomain (1 / 4)
    rw [columnFigure_coupon_arc] at hw
    obtain rfl := hw
    refine hdom (flipHeight_mem_column ?_)
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := s.2
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
      simp only [Set.domRestrict_apply, RibbonDiagramB.square, mem_Icc] <;>
      constructor <;> linarith
  · have hd' : Differentiable ℝ (halveColumn true) :=
      (contDiff_halveColumn true).differentiable (by simp)
    have hd'' : Differentiable ℝ (halveColumn false) :=
      (contDiff_halveColumn false).differentiable (by simp)
    refine congrArg (fun F => _ ⊔ Figure.image (𝓡∂ (2 + 1)) χ F) ?_
    rw [hΦ, Figure.map_map hd hd'', show halveColumn false ∘ flipHeight =
        flipHeight ∘ halveColumn true from funext fun p => halveColumn_flipHeight true p,
      ← Figure.map_map hd' hd, map_halveColumn_coupon, columnFigure_id_comp_coupon]
    norm_num [level]

end BordismPresentation.ModularFunctor

end
