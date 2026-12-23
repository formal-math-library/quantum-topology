/-
The stack that draws the standard bent coupon.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Loop.CouponStack
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Arcs
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.BentModel

/-!
# The figure of the standard bent coupon

An arc over the centre, stacked with a strand beside a drawn coupon and with a slide of two
points, has the figure of the two curves of the standard bent coupon and of its rectangle.

## Main definitions

* `BordismPresentation.ModularFunctor.modelSlide`: the path of a point of the slide.

## Main results

* `BordismPresentation.ModularFunctor.figure_strand_tensor_coupon`: the middle layer.
* `BordismPresentation.ModularFunctor.figure_bentStack`: the three layers.
* `BordismPresentation.ModularFunctor.figure_of_bentModel`: the figure of the standard drawing.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB RibbonDiagramB
open scoped ContDiff Topology

universe v u

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C]

/-- The path of a point that slides between `p` at the side away from the face `top` and `y`
on it. -/
def modelSlide (top : Bool) (p y t : ℝ) : ℝ :=
  (1 - smoothStep (1 / 3) (2 / 3) t) * (if top then p else y) +
    smoothStep (1 / 3) (2 / 3) t * (if top then y else p)

/-- A curve that is another after a decreasing affine change of parameter of the unit interval
has the figure of that curve, with the opposite direction, over the image interval. -/
theorem curveFigure_eq_curveFigureOn_of_affine_neg {γ Γ : ℝ → ℝ × ℝ × ℝ} {k m a b : ℝ}
    (hk : k < 0) (ha : k + m = a) (hb : m = b) (hγ : Differentiable ℝ γ) (hΓ : Differentiable ℝ Γ)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, γ s = Γ (k * s + m)) (w : ℝ × ℝ × ℝ) (σ : ℝ) (X : C) :
    curveFigure γ (fun _ => w) σ X = curveFigureOn (Icc a b) Γ (fun _ => w) (-σ) X := by
  subst ha hb
  have hl : Differentiable ℝ fun s => Γ (k * s + m) :=
    hΓ.comp ((differentiable_id.const_mul k).add_const m)
  rw [curveFigure, curveFigureOn_congr zero_lt_one hγ hl h (fun _ _ => rfl),
    curveFigureOn_comp_affine_of_neg (Icc 0 1) Γ (fun _ => w) σ X hk m]
  congr 1
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    constructor <;> nlinarith [hs.1, hs.2]
  · rintro ⟨h0, h1⟩
    refine ⟨(x - m) / k, ⟨div_nonneg_of_nonpos (by linarith) hk.le,
      (div_le_one_of_neg hk).2 (by linarith)⟩, ?_⟩
    field_simp [hk.ne]
    ring

variable [MonoidalCategory C] [RightRigidCategory C]

/-- **A strand beside a drawn coupon with one leg on each base.** -/
theorem figure_strand_tensor_coupon (x : C) (a b : C × Bool)
    (g : obj (FreeMonoidalCategory.of a) ⟶ obj (FreeMonoidalCategory.of b)) :
    ((RibbonDiagramB.id (FreeMonoidalCategory.of (x, true))).tensor
        (RibbonDiagramB.coupon (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of b) g)).figure =
      curveFigure (fun t => (1 / 2, 1 / 4, t)) (fun _ => (1, 0, 0)) 1 x ⊔
        curveFigure (fun s => (1 / 2, 3 / 4, s / 3)) (fun _ => (1, 0, 0)) (outward a.2) a.1 ⊔
        curveFigure (fun s => (1 / 2, 3 / 4, 2 / 3 + s / 3)) (fun _ => (1, 0, 0))
          (outward b.2) b.1 ⊔
        (∅, {(unitSquare.domRestrict fun q => ((1 : ℝ) / 2, 5 / 8 + q.1 / 4, 1 / 3 + q.2 / 3),
          Arrow.mk g)}) := by
  have hleg : ∀ (top : Bool) (d : C × Bool),
      legFigure top Block.one d = curveFigure
        (fun s => ((1 / 2 : ℝ), (1 / 2 : ℝ), (if top then (2 : ℝ) / 3 else 0) + s / 3))
        (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward d.2) d.1 := fun top d => by
    have e : leg top (Block.one.app (1 / 2, 1 / 2)).2 =
        fun s => ((1 / 2 : ℝ), (1 / 2 : ℝ), (if top then (2 : ℝ) / 3 else 0) + s / 3) := by
      funext s
      rw [leg_apply, Block.app_one]
      norm_num
    rw [← e]
    rfl
  have hd : ∀ p q : ℝ, Differentiable ℝ fun s : ℝ => ((1 / 2 : ℝ), p, q + s / 3) := fun p q => by
    fun_prop
  show (boundary (FreeMonoidalCategory.of (x, true))).cylinder.map
      (Block.tube fun _ => Block.lHalf) ⊔
    ((⨆ z ∈ ([Block.one].zip [a]), legFigure false z.1 z.2) ⊔
      (⨆ z ∈ ([Block.one].zip [b]), legFigure true z.1 z.2) ⊔
      (∅, {(unitSquare.domRestrict square, Arrow.mk (𝟙 _ ≫ g ≫ 𝟙 _))})).map
        (Block.tube fun _ => Block.rHalf) = _
  rw [Boundary.cylinder_eq_iSup_curveFigure]
  simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton, iSup_iSup_eq_left, hleg,
    boundary, point, mem_singleton_iff, Category.id_comp, Category.comp_id]
  rw [Figure.map_sup, Figure.map_sup, curveFigure, curveFigure, curveFigure,
    curveFigureOn_map_tube_const _ (by fun_prop), curveFigureOn_map_tube_const _ (hd _ _),
    curveFigureOn_map_tube_const _ (hd _ _)]
  simp only [curveFigure, Block.lHalf, Block.rHalf, Block.lin_rect, Function.comp_def, Block.tube,
    Block.app_rect, Figure.map, image_singleton, image_empty, outward, if_true, Bool.false_eq_true,
    if_false, zero_add]
  norm_num [sup_assoc]
  refine congrArg₂ _ rfl (congrArg₂ _ rfl (congrArg₂ _ rfl (Prod.ext rfl ?_)))
  refine congrArg singleton (Prod.ext (funext fun q => ?_) rfl)
  simp [square]
  ring

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- **The three layers of the standard bent coupon** have its figure. -/
theorem figure_bentStack (top : Bool) (x x' : C) (g : Arrow C) (y₀ y₁ : ℝ) :
    ((curveFigure (arc top 0 (1 / 2, 1 / 2)) (fun _ => (1, 0, 0)) (-outward top) x).map
        (squeeze (!top))).map (squeeze (!top)) ⊔
      ((curveFigure (fun t => (1 / 2, 1 / 4, t)) (fun _ => (1, 0, 0)) 1 x ⊔
        curveFigure (fun s => (1 / 2, 3 / 4, s / 3)) (fun _ => (1, 0, 0)) (-outward top)
          (if top then x else x') ⊔
        curveFigure (fun s => (1 / 2, 3 / 4, 2 / 3 + s / 3)) (fun _ => (1, 0, 0)) (outward top)
          (if top then x' else x) ⊔
        (∅, {(unitSquare.domRestrict fun q => ((1 : ℝ) / 2, 5 / 8 + q.1 / 4, 1 / 3 + q.2 / 3),
          g)})).map (squeeze top)).map (squeeze (!top)) ⊔
      (curveFigure (fun t => (1 / 2, modelSlide top (1 / 4) y₀ t, t)) (fun _ => (1, 0, 0)) 1 x ⊔
        curveFigure (fun t => (1 / 2, modelSlide top (3 / 4) y₁ t, t)) (fun _ => (1, 0, 0))
          1 x').map (squeeze top) =
      curveFigureOn (Icc (-3) (4 / 3)) (fun s => (1 / 2, modelLeft top y₀ s))
          (fun _ => (1, 0, 0)) (-outward top) x ⊔
        curveFigureOn (Icc 0 1) (fun s => (1 / 2, modelRight top y₁ s))
          (fun _ => (1, 0, 0)) 1 x' ⊔
        (∅, {(unitSquare.domRestrict fun q =>
          ((1 : ℝ) / 2, 5 / 8 + q.1 / 4, (if top then (1 : ℝ) / 3 else 7 / 12) + 1 / 12 * q.2),
          g)}) := by
  have hL : Differentiable ℝ fun s => ((1 / 2 : ℝ), modelLeft top y₀ s) :=
    (contDiff_const.prodMk (contDiff_modelLeft top y₀)).differentiable (n := ∞) (by simp)
  have hR : Differentiable ℝ fun s => ((1 / 2 : ℝ), modelRight top y₁ s) :=
    (contDiff_const.prodMk (contDiff_modelRight top y₁)).differentiable (n := ∞) (by simp)
  have hA : Differentiable ℝ (arc top 0 (1 / 2, 1 / 2)) := fun s =>
    (hasDerivAt_arc top 0 (1 / 2, 1 / 2) s).differentiableAt
  have hslide : ∀ p y, Differentiable ℝ fun t => ((1 / 2 : ℝ), modelSlide top p y t, t) :=
    fun p y => (contDiff_const.prodMk ((((contDiff_const.sub (contDiff_smoothStep _ _)).mul
      contDiff_const).add ((contDiff_smoothStep _ _).mul contDiff_const)).prodMk
        contDiff_id)).differentiable (n := ∞) (by simp)
  have dsq : ∀ t {δ : ℝ → ℝ × ℝ × ℝ}, Differentiable ℝ δ → Differentiable ℝ (squeeze t ∘ δ) :=
    fun t _ h s => (hasDerivAt_squeeze_comp t (h s).hasDerivAt).differentiableAt
  have hone : ∀ {δ : ℝ → ℝ × ℝ × ℝ}, Differentiable ℝ δ → ∀ (σ : ℝ) (Z : C),
      (curveFigure δ (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) σ Z).map (squeeze top) =
        curveFigure (squeeze top ∘ δ) (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) σ Z := fun hδ σ Z => by
    rw [curveFigure, curveFigureOn_map_squeeze top hδ]
    simp [curveFigure, Function.comp_def]
  have hS0 : ∀ {t : ℝ}, t ≤ 1 / 3 → smoothStep (1 / 3) (2 / 3) t = 0 := fun ht =>
    smoothStep_of_le (by norm_num) ht
  have hS1 : ∀ {t : ℝ}, 2 / 3 ≤ t → smoothStep (1 / 3) (2 / 3) t = 1 := fun ht =>
    smoothStep_of_ge (by norm_num) ht
  have hsym : ∀ t : ℝ, smoothStep (1 / 3) (2 / 3) (1 - t) = 1 - smoothStep (1 / 3) (2 / 3) t :=
    fun t => by
      have := smoothStep_one_sub (show (1 / 3 : ℝ) < 2 / 3 by norm_num) t
      norm_num at this ⊢
      exact this
  have hsl0 := hslide (1 / 4) y₀
  have hsl1 := hslide (3 / 4) y₁
  have hv : ∀ p : ℝ, Differentiable ℝ fun t : ℝ => ((1 / 2 : ℝ), p, t) := fun p => by fun_prop
  have hlo : Differentiable ℝ fun s : ℝ => ((1 / 2 : ℝ), (3 / 4 : ℝ), s / 3) := by fun_prop
  have hhi : Differentiable ℝ fun s : ℝ => ((1 / 2 : ℝ), (3 / 4 : ℝ), 2 / 3 + s / 3) := by fun_prop
  have harc : ((curveFigure (arc top 0 (1 / 2, 1 / 2)) (fun _ => (1, 0, 0)) (-outward top) x).map
        (squeeze (!top))).map (squeeze (!top)) =
      curveFigureOn (Icc 0 1) (fun s => ((1 / 2 : ℝ), modelLeft top y₀ s))
        (fun _ => (1, 0, 0)) (-outward top) x := by
    rw [LatticeConjectures.Skein.curveFigure_map_squeeze_squeeze _ _ hA]
    refine LatticeConjectures.Skein.curveFigure_eq_curveFigureOn_of_affine (k := 1) (m := 0)
      one_pos rfl (by norm_num) (dsq _ (dsq _ hA)) hL (fun s hs => ?_) _ _ _
    simp only [one_mul, add_zero, Function.comp_apply, modelLeft, arc,
      hS0 (show -(1 / 2) - s / 2 ≤ 1 / 3 by linarith [hs.1])]
    cases top <;> simp [squeeze, level, outward] <;> constructor <;> ring
  have hsl : (curveFigure (fun t => (1 / 2, modelSlide top (1 / 4) y₀ t, t))
        (fun _ => (1, 0, 0)) 1 x).map (squeeze top) =
      curveFigureOn (Icc (-3) (-1)) (fun s => ((1 / 2 : ℝ), modelLeft top y₀ s))
        (fun _ => (1, 0, 0)) (-outward top) x := by
    rw [hone hsl0]
    cases top
    · rw [LatticeConjectures.Skein.curveFigure_eq_curveFigureOn_of_affine (k := 2) (m := -3)
        (a := -3) (b := -1) two_pos rfl (by norm_num) (dsq _ hsl0) hL (fun t ht => ?_)]
      · simp [outward]
      · simp only [Function.comp_apply, modelLeft, modelSlide,
          arcHeight_of_le (show 2 * t + -3 ≤ 1 / 3 by linarith [ht.2]),
          hS0 (show 2 * t + -3 ≤ 1 / 3 by linarith [ht.2]),
          show -(1 / 2) - (2 * t + -3) / 2 = 1 - t by ring, hsym]
        simp [squeeze, level, outward]
        constructor <;> ring
    · rw [curveFigure_eq_curveFigureOn_of_affine_neg (k := -2) (m := -1)
        (a := -3) (b := -1) (by norm_num) (by norm_num) rfl (dsq _ hsl0) hL (fun t ht => ?_)]
      · simp [outward]
      · simp only [Function.comp_apply, modelLeft, modelSlide,
          arcHeight_of_le (show -2 * t + -1 ≤ 1 / 3 by linarith [ht.1]),
          hS0 (show -2 * t + -1 ≤ 1 / 3 by linarith [ht.1]),
          show -(1 / 2) - (-2 * t + -1) / 2 = t by ring]
        simp [squeeze, level, outward]
        constructor <;> ring
  have hid : ((curveFigure (fun t => (1 / 2, 1 / 4, t)) (fun _ => (1, 0, 0)) 1 x).map
        (squeeze top)).map (squeeze (!top)) =
      curveFigureOn (Icc (-1) 0) (fun s => ((1 / 2 : ℝ), modelLeft top y₀ s))
        (fun _ => (1, 0, 0)) (-outward top) x := by
    rw [LatticeConjectures.Skein.curveFigure_map_squeeze_squeeze _ _ (hv _)]
    cases top
    · rw [LatticeConjectures.Skein.curveFigure_eq_curveFigureOn_of_affine (k := 1) (m := -1)
        (a := -1) (b := 0) one_pos rfl (by norm_num) (dsq _ (dsq _ (hv _))) hL (fun t ht => ?_)]
      · simp [outward]
      · simp only [Function.comp_apply, modelLeft,
          arcHeight_of_le (show 1 * t + -1 ≤ 1 / 3 by linarith [ht.2]),
          hS0 (show 1 * t + -1 ≤ 1 / 3 by linarith [ht.2]),
          hS0 (show -(1 / 2) - (1 * t + -1) / 2 ≤ 1 / 3 by linarith [ht.1])]
        simp [squeeze, level, outward]
        ring
    · rw [curveFigure_eq_curveFigureOn_of_affine_neg (k := -1) (m := 0)
        (a := -1) (b := 0) (by norm_num) (by norm_num) rfl (dsq _ (dsq _ (hv _))) hL
        (fun t ht => ?_)]
      · simp [outward]
      · simp only [Function.comp_apply, modelLeft,
          arcHeight_of_le (show -1 * t + 0 ≤ 1 / 3 by linarith [ht.1]),
          hS0 (show -1 * t + 0 ≤ 1 / 3 by linarith [ht.1]),
          hS0 (show -(1 / 2) - (-1 * t + 0) / 2 ≤ 1 / 3 by linarith [ht.2])]
        simp [squeeze, level, outward]
        ring
  rw [Figure.map_sup, Figure.map_sup, Figure.map_sup, Figure.map_sup, Figure.map_sup,
    Figure.map_sup, Figure.map_sup, harc, hsl, hid, hone hsl1,
    LatticeConjectures.Skein.curveFigure_map_squeeze_squeeze _ _ hlo,
    LatticeConjectures.Skein.curveFigure_map_squeeze_squeeze _ _ hhi,
    ← LatticeConjectures.Skein.curveFigureOn_Icc_sup (a := -3) (b := 1) (c := 4 / 3)
      (by norm_num) (by norm_num),
    ← LatticeConjectures.Skein.curveFigureOn_Icc_sup (a := -3) (b := 0) (c := 1)
      (by norm_num) (by norm_num),
    ← LatticeConjectures.Skein.curveFigureOn_Icc_sup (a := -3) (b := -1) (c := 0)
      (by norm_num) (by norm_num)]
  cases top
  · rw [curveFigure_eq_curveFigureOn_of_affine_neg (Γ := fun s => (1 / 2, modelLeft false y₀ s))
        (γ := squeeze (!false) ∘ squeeze false ∘ fun s => (1 / 2, 3 / 4, 2 / 3 + s / 3))
        (k := -(1 / 3)) (m := 4 / 3) (a := 1) (b := 4 / 3) (by norm_num) (by norm_num) rfl
        (dsq _ (dsq _ hhi)) hL (fun t ht => ?_),
      LatticeConjectures.Skein.curveFigure_eq_curveFigureOn_of_affine
        (Γ := fun s => (1 / 2, modelRight false y₁ s))
        (γ := squeeze (!false) ∘ squeeze false ∘ fun s => (1 / 2, 3 / 4, s / 3))
        (k := 1 / 7) (m := 6 / 7) (a := 6 / 7) (b := 1) (by norm_num) rfl (by norm_num)
        (dsq _ (dsq _ hlo)) hR (fun t ht => ?_),
      LatticeConjectures.Skein.curveFigure_eq_curveFigureOn_of_affine
        (Γ := fun s => (1 / 2, modelRight false y₁ s))
        (γ := squeeze false ∘ fun t => (1 / 2, modelSlide false (3 / 4) y₁ t, t))
        (k := 6 / 7) (m := 0) (a := 0) (b := 6 / 7) (by norm_num) rfl (by norm_num)
        (dsq _ hsl1) hR (fun t ht => ?_),
      ← LatticeConjectures.Skein.curveFigureOn_Icc_sup (a := 0) (b := 6 / 7) (c := 1)
        (by norm_num) (by norm_num) (fun s => (1 / 2, modelRight false y₁ s))]
    · simp only [outward, Bool.false_eq_true, if_false, neg_neg]
      rw [show (Figure.map (squeeze (!false)) (Figure.map (squeeze false)
          ((∅, {(unitSquare.domRestrict fun q => ((1 : ℝ) / 2, 5 / 8 + q.1 / 4, 1 / 3 + q.2 / 3),
            g)}) : Figure C))) = (∅, {(unitSquare.domRestrict fun q =>
            ((1 : ℝ) / 2, 5 / 8 + q.1 / 4, (7 : ℝ) / 12 + 1 / 12 * q.2), g)}) from ?_]
      · ac_rfl
      · refine Prod.ext (by simp [Figure.map]) ?_
        simp only [Figure.map, image_singleton]
        refine congrArg singleton (Prod.ext (funext fun q => ?_) rfl)
        simp [squeeze, level]
        ring
    · have hu : modelHeight false (6 / 7 * t + 0) = t / 2 := by simp [modelHeight]; ring
      simp only [Function.comp_apply, modelRight, modelSlide, hu, outward, Bool.false_eq_true,
        if_false, show -1 * (2 * (t / 2) - 1) = 1 - t by ring, hsym]
      simp [squeeze, level]
      ring
    · have hu : modelHeight false (1 / 7 * t + 6 / 7) = 1 / 2 + t / 12 := by
        simp [modelHeight]; ring
      simp only [Function.comp_apply, modelRight, hu, outward, Bool.false_eq_true, if_false,
        hS0 (show -1 * (2 * (1 / 2 + t / 12) - 1) ≤ 1 / 3 by linarith [ht.1])]
      simp [squeeze, level]
      ring
    · simp only [Function.comp_apply, modelLeft,
        arcHeight_of_ge (show 2 / 3 ≤ -(1 / 3) * t + 4 / 3 by linarith [ht.2]),
        hS1 (show 2 / 3 ≤ -(1 / 3) * t + 4 / 3 by linarith [ht.2]),
        hS0 (show -(1 / 2) - (-(1 / 3) * t + 4 / 3) / 2 ≤ 1 / 3 by linarith [ht.2])]
      simp [squeeze, level, outward]
      constructor <;> ring
  · rw [LatticeConjectures.Skein.curveFigure_eq_curveFigureOn_of_affine
        (Γ := fun s => (1 / 2, modelLeft true y₀ s))
        (γ := squeeze (!true) ∘ squeeze true ∘ fun s => (1 / 2, 3 / 4, s / 3))
        (k := 1 / 3) (m := 1) (a := 1) (b := 4 / 3) (by norm_num) rfl (by norm_num)
        (dsq _ (dsq _ hlo)) hL (fun t ht => ?_),
      LatticeConjectures.Skein.curveFigure_eq_curveFigureOn_of_affine
        (Γ := fun s => (1 / 2, modelRight true y₁ s))
        (γ := squeeze (!true) ∘ squeeze true ∘ fun s => (1 / 2, 3 / 4, 2 / 3 + s / 3))
        (k := 1 / 7) (m := 0) (a := 0) (b := 1 / 7) (by norm_num) rfl (by norm_num)
        (dsq _ (dsq _ hhi)) hR (fun t ht => ?_),
      LatticeConjectures.Skein.curveFigure_eq_curveFigureOn_of_affine
        (Γ := fun s => (1 / 2, modelRight true y₁ s))
        (γ := squeeze true ∘ fun t => (1 / 2, modelSlide true (3 / 4) y₁ t, t))
        (k := 6 / 7) (m := 1 / 7) (a := 1 / 7) (b := 1) (by norm_num) rfl (by norm_num)
        (dsq _ hsl1) hR (fun t ht => ?_),
      ← LatticeConjectures.Skein.curveFigureOn_Icc_sup (a := 0) (b := 1 / 7) (c := 1)
        (by norm_num) (by norm_num) (fun s => (1 / 2, modelRight true y₁ s))]
    · simp only [outward, if_true]
      rw [show (Figure.map (squeeze (!true)) (Figure.map (squeeze true)
          ((∅, {(unitSquare.domRestrict fun q => ((1 : ℝ) / 2, 5 / 8 + q.1 / 4, 1 / 3 + q.2 / 3),
            g)}) : Figure C))) = (∅, {(unitSquare.domRestrict fun q =>
            ((1 : ℝ) / 2, 5 / 8 + q.1 / 4, (1 : ℝ) / 3 + 1 / 12 * q.2), g)}) from ?_]
      · ac_rfl
      · refine Prod.ext (by simp [Figure.map]) ?_
        simp only [Figure.map, image_singleton]
        refine congrArg singleton (Prod.ext (funext fun q => ?_) rfl)
        simp [squeeze, level]
        ring
    · have hu : modelHeight true (6 / 7 * t + 1 / 7) = 1 / 2 + t / 2 := by
        simp [modelHeight]; ring
      simp only [Function.comp_apply, modelRight, modelSlide, hu, outward, if_true,
        show 1 * (2 * (1 / 2 + t / 2) - 1) = t by ring]
      simp [squeeze, level]
      constructor <;> ring
    · have hu : modelHeight true (1 / 7 * t + 0) = 5 / 12 + t / 12 := by
        simp [modelHeight]; ring
      simp only [Function.comp_apply, modelRight, hu, outward, if_true,
        hS0 (show 1 * (2 * (5 / 12 + t / 12) - 1) ≤ 1 / 3 by linarith [ht.2])]
      simp [squeeze, level]
      ring
    · simp only [Function.comp_apply, modelLeft,
        arcHeight_of_ge (show 2 / 3 ≤ 1 / 3 * t + 1 by linarith [ht.1]),
        hS1 (show 2 / 3 ≤ 1 / 3 * t + 1 by linarith [ht.1]),
        hS0 (show -(1 / 2) - (1 / 3 * t + 1) / 2 ≤ 1 / 3 by linarith [ht.1])]
      simp [squeeze, level, outward]
      constructor <;> ring

variable {A B : Boundary C}

/-- **The figure of the standard drawing** of a bent coupon. -/
theorem IsBentCoupon.figure_of_bentModel {D : Diagram A B} {top : Bool}
    {c : Fin D.graph.coupons} {r₀ r₁ : Fin D.graph.ribbons} {μ : ℝ}
    (h : IsBentCoupon D top c r₀ r₁ μ) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψ0 : ψ 0 = 0)
    (hψ1 : ψ 1 = 1) (hψd : ∀ s ∈ Icc (0 : ℝ) 1, 0 < deriv ψ s) {E : Diagram A B}
    (hE : E.shape = (bentModel D top r₀ r₁ ψ).shape D.colouring) :
    E.figure = curveFigureOn (Icc (-3) (4 / 3))
        (fun s => (1 / 2, modelLeft top (D.strand r₀ (level top)).2.1 s))
        (fun _ => (1, 0, 0)) (-outward top) (D.colouring.ribbon r₀) ⊔
      curveFigureOn (Icc 0 1) (fun s => (1 / 2, modelRight top (D.strand r₁ (level top)).2.1 s))
        (fun _ => (1, 0, 0)) 1 (D.colouring.ribbon r₁) ⊔
      (∅, {(unitSquare.domRestrict fun q =>
        ((1 : ℝ) / 2, 5 / 8 + q.1 / 4, (if top then (1 : ℝ) / 3 else 7 / 12) + 1 / 12 * q.2),
        Arrow.mk (D.colouring.coupon c))}) := by
  set P := bentModel D top r₀ r₁ ψ with hP
  have hfig : E.figure = (⨆ r, curveFigure (fun s => ((1 / 2 : ℝ), P.curve r s))
      (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) (outward (D.graph.dir r)) (D.colouring.ribbon r)) ⊔
      (∅, range fun c' => (unitSquare.domRestrict fun q => ((1 / 2 : ℝ), P.square c' q),
        Arrow.mk (D.colouring.coupon c'))) := by
    have key : ∀ F : Shape C, E.shape = F → E.figure =
        (⨆ r, curveFigure (F.strand r) (F.framing r) (outward (F.graph.dir r))
          (F.colouring.ribbon r)) ⊔ (∅, range fun c' => (unitSquare.domRestrict (F.plaque c'),
            Arrow.mk (F.colouring.coupon c'))) := by
      rintro F rfl
      refine Prod.ext (Set.ext fun z => ?_) ?_
      · simp [Diagram.figure, Diagram.strandFigure, Diagram.shape, Prod.fst_iSup, iSup_eq_iUnion,
          curveFigure, curveFigureOn]
      · simp [Diagram.figure, Diagram.couponFigure, Diagram.shape, Prod.snd_iSup, iSup_eq_iUnion,
          curveFigure, curveFigureOn]
    exact key _ hE
  have hr₀ : curveFigure (fun s => ((1 / 2 : ℝ), P.curve r₀ s))
      (fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) 1 (D.colouring.ribbon r₀) =
      curveFigureOn (Icc (-3) (4 / 3))
        (fun s => (1 / 2, modelLeft top (D.strand r₀ (level top)).2.1 s))
        (fun _ => (1, 0, 0)) (-outward top) (D.colouring.ribbon r₀) := by
    set Γ : ℝ → ℝ × ℝ × ℝ :=
      fun s => (1 / 2, modelLeft top (D.strand r₀ (level top)).2.1 s) with hΓ
    have hΓd : Differentiable ℝ Γ :=
      (contDiff_const.prodMk (contDiff_modelLeft top _)).differentiable (n := ∞) (by simp)
    cases top
    · have e : (fun s => ((1 / 2 : ℝ), P.curve r₀ s)) =
          (fun x => Γ (13 / 3 * x + -3)) ∘ ψ := by
        funext s
        simp only [hP, bentModel, if_pos, modelParam, Bool.false_eq_true, if_false,
          Function.comp_apply, hΓ]
        ring_nf
      have hk : Differentiable ℝ fun x => Γ (13 / 3 * x + -3) :=
        hΓd.comp ((differentiable_id.const_mul _).add_const _)
      rw [e]
      refine ((curveFigure_comp_of_deriv_pos (hψ.differentiable (by simp)) hψ0 hψ1 hψd hk
        (fun _ => (1, 0, 0)) 1 _).trans
        (LatticeConjectures.Skein.curveFigure_eq_curveFigureOn_of_affine (a := -3) (b := 4 / 3)
          (Γ := Γ) (by norm_num) rfl (by norm_num) hk hΓd (fun _ _ => rfl) _ _ _)).trans ?_
      simp [outward]
    · have e : (fun s => ((1 / 2 : ℝ), P.curve r₀ s)) =
          (fun x => Γ (-(13 / 3) * x + 4 / 3)) ∘ ψ := by
        funext s
        simp only [hP, bentModel, if_pos, modelParam, Function.comp_apply, hΓ]
        ring_nf
      have hk : Differentiable ℝ fun x => Γ (-(13 / 3) * x + 4 / 3) :=
        hΓd.comp ((differentiable_id.const_mul _).add_const _)
      rw [e]
      refine ((curveFigure_comp_of_deriv_pos (hψ.differentiable (by simp)) hψ0 hψ1 hψd hk
        (fun _ => (1, 0, 0)) 1 _).trans
        (curveFigure_eq_curveFigureOn_of_affine_neg (a := -3) (b := 4 / 3)
          (Γ := Γ) (by norm_num) (by norm_num) rfl hk hΓd (fun _ _ => rfl) _ _ _)).trans ?_
      simp [outward]
  have hr₁ : (fun s => ((1 / 2 : ℝ), P.curve r₁ s)) =
      fun s => (1 / 2, modelRight top (D.strand r₁ (level top)).2.1 s) := by
    funext s
    simp [hP, bentModel, h.r₁_ne]
  rw [hfig]
  congr 1
  · refine le_antisymm (iSup_le fun r => ?_) (sup_le ?_ ?_)
    · rw [h.dir r, show outward true = 1 by simp [outward]]
      rcases h.ribbon_eq r with rfl | rfl
      · rw [hr₀]; exact le_sup_left
      · rw [hr₁]; exact le_sup_right
    · rw [← hr₀]
      exact le_iSup_of_le r₀ (le_of_eq (by rw [h.dir r₀, show outward true = 1 by simp [outward]]))
    · exact le_iSup_of_le r₁ (le_of_eq (by
        rw [h.dir r₁, hr₁, show outward true = 1 by simp [outward]]; rfl))
  · refine Prod.ext rfl ?_
    ext w
    constructor
    · rintro ⟨c', rfl⟩
      rw [h.coupon_eq c']
      rfl
    · rintro rfl
      exact ⟨c, rfl⟩

end BordismPresentation.ModularFunctor

end
