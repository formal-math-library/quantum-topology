/-
Ribbons along curves of the plane of the centres.
-/
import Canon.Lemmas.RibbonGraph.StructureDiagrams
import Canon.Lemmas.RibbonGraph.TubeCalculus
import Canon.RibbonDiagram.Figure

/-!
# Ribbons framed across the plane of the centres

The drawings in the plane of the centres consist of ribbons along curves, all framed by the first
coordinate direction.  A map of space that near the curve keeps the first coordinate and does not
let it act on the others carries such a ribbon to the ribbon along the image curve.

## Main results

* `BordismPresentation.ModularFunctor.map_planeRibbon`: the image of a ribbon.
* `BordismPresentation.ModularFunctor.tubeFigure_slide_point`, `legFigure_eq_planeRibbon`,
  `arcsFigure_point`: the elementary ribbons.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open scoped ContDiff Topology

universe v u

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C]

/-- The ribbon of colour `X` along the curve `c` over the parameters in `I`, framed by the first
coordinate direction and directed along the parameter for `σ = 1`, against it for `σ = -1`. -/
def planeRibbon (c : ℝ → ℝ × ℝ × ℝ) (I : Set ℝ) (σ : ℝ) (X : C) : Figure C :=
  ({z | ∃ s ∈ I, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ e : ℝ,
    z = (c s, (a * σ) • deriv c s, b • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + e • deriv c s, X)}, ∅)

/-- Two ribbons along one curve are the ribbon over both sets of parameters. -/
theorem planeRibbon_sup (c : ℝ → ℝ × ℝ × ℝ) (I J : Set ℝ) (σ : ℝ) (X : C) :
    planeRibbon c I σ X ⊔ planeRibbon c J σ X = planeRibbon c (I ∪ J) σ X := by
  refine Prod.ext ?_ (union_empty _)
  ext z
  simp [planeRibbon, or_and_right, exists_or]

/-- Adjacent intervals of a ribbon. -/
theorem planeRibbon_Icc_sup (c : ℝ → ℝ × ℝ × ℝ) {a b d : ℝ} (h : a ≤ b) (h' : b ≤ d) (σ : ℝ)
    (X : C) :
    planeRibbon c (Icc a b) σ X ⊔ planeRibbon c (Icc b d) σ X = planeRibbon c (Icc a d) σ X := by
  rw [planeRibbon_sup, Icc_union_Icc_eq_Icc h h']

/-- A map keeps the first coordinate at a point: near it, along the first coordinate direction,
the map moves that coordinate alone, and by itself. -/
def KeepsFst (f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (p : ℝ × ℝ × ℝ) : Prop :=
  ∀ᶠ x in 𝓝 p.1, f (x, p.2) = (x, (f p).2)

/-- Maps that agree near a point keep the first coordinate together. -/
theorem KeepsFst.congr {f g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {p : ℝ × ℝ × ℝ} (h : KeepsFst g p)
    (hfg : f =ᶠ[𝓝 p] g) : KeepsFst f p := by
  have hc : ContinuousAt (fun x : ℝ => (x, p.2)) p.1 := by fun_prop
  filter_upwards [h, hc.eventually hfg] with x hx hx'
  rw [hx', hx, hfg.eq_of_nhds]

/-- Keeping the first coordinate passes to composites. -/
theorem KeepsFst.comp {f g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {p : ℝ × ℝ × ℝ} (hg : KeepsFst g (f p))
    (hf : KeepsFst f p) : KeepsFst (g ∘ f) p := by
  have e : (f p).1 = p.1 := (congrArg Prod.fst hf.self_of_nhds :)
  unfold KeepsFst at hg
  rw [e] at hg
  filter_upwards [hf, hg] with x hx hx'
  simp only [Function.comp_apply, hx, hx']

/-- A map that keeps the first coordinate fixes its direction. -/
theorem KeepsFst.fderiv_apply {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {p : ℝ × ℝ × ℝ} (h : KeepsFst f p)
    (hf : DifferentiableAt ℝ f p) :
    fderiv ℝ f p (1, 0, 0) = ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := by
  have h1 : HasDerivAt (fun x => f (x, p.2)) (fderiv ℝ f p (1, 0, 0)) p.1 :=
    hf.hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id _).prodMk (hasDerivAt_const _ p.2))
  have h2 : HasDerivAt (fun x => f (x, p.2)) ((1 : ℝ), (0 : ℝ × ℝ)) p.1 :=
    ((hasDerivAt_id _).prodMk (hasDerivAt_const _ (f p).2)).congr_of_eventuallyEq h
  exact h1.unique h2

/-- **The image of a ribbon.**  If a map carries the curve `c` over an interval onto the curve `d`
by the parameter change `ψ`, which runs in the sense `τ`, and keeps the first coordinate there,
it carries the ribbon onto the ribbon of the sign `σ * τ`. -/
theorem map_planeRibbon {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {c d : ℝ → ℝ × ℝ × ℝ} {ψ : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hc : Differentiable ℝ c) (hd : Differentiable ℝ d)
    (hψ : Differentiable ℝ ψ) {α β : ℝ} (hαβ : α < β) {τ : ℝ} (hτ : τ * τ = 1)
    (hψ' : ∀ s ∈ Icc α β, 0 < τ * deriv ψ s) (heq : ∀ s ∈ Icc α β, f (c s) = d (ψ s))
    (hk : ∀ s ∈ Icc α β, KeepsFst f (c s)) {J : Set ℝ} (hJ : ψ '' Icc α β = J) (σ : ℝ) (X : C) :
    (planeRibbon c (Icc α β) σ X).map f = planeRibbon d J (σ * τ) X := by
  have hv : ∀ s ∈ Icc α β, fderiv ℝ f (c s) (deriv c s) = deriv ψ s • deriv d (ψ s) := fun s hs =>
    (uniqueDiffOn_Icc hαβ s hs).eq_deriv _
      ((hf _).hasFDerivAt.comp_hasDerivWithinAt s (hc s).hasDerivAt.hasDerivWithinAt)
      ((((hd _).hasDerivAt.scomp s (hψ s).hasDerivAt)).hasDerivWithinAt.congr
        (fun u hu => heq u hu) (heq s hs))
  refine Prod.ext ?_ (image_empty _)
  ext z
  constructor
  · rintro ⟨_, ⟨s, hs, a, ha, b, hb, e, rfl⟩, rfl⟩
    refine ⟨ψ s, hJ ▸ mem_image_of_mem _ hs, a * (τ * deriv ψ s), mul_pos ha (hψ' s hs), b, hb,
      e * deriv ψ s, ?_⟩
    simp only [heq s hs, map_add, map_smul, hv s hs, (hk s hs).fderiv_apply (hf _), smul_smul,
      Prod.mk.injEq, and_true, true_and]
    refine congrArg (· • _) ?_
    linear_combination (-(a * σ * deriv ψ s)) * hτ
  · rintro ⟨u, hu, a, ha, b, hb, e, rfl⟩
    obtain ⟨s, hs, rfl⟩ := (hJ ▸ hu : u ∈ ψ '' Icc α β)
    have hne : deriv ψ s ≠ 0 := fun h => by simpa [h] using hψ' s hs
    refine ⟨_, ⟨s, hs, a / (τ * deriv ψ s), div_pos ha (hψ' s hs), b, hb, e / deriv ψ s, rfl⟩, ?_⟩
    simp only [heq s hs, map_add, map_smul, hv s hs, (hk s hs).fderiv_apply (hf _), smul_smul,
      Prod.mk.injEq, and_true, true_and, div_mul_cancel₀ _ hne]
    refine congrArg (· • _) ?_
    rcases mul_self_eq_one_iff.1 hτ with rfl | rfl <;> field_simp

/-- The vertical line over the centre of the square. -/
def centreLine (t : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, 1 / 2, t)

/-- The vertical line is differentiable. -/
theorem differentiable_centreLine : Differentiable ℝ centreLine := by
  unfold centreLine
  fun_prop

/-- The velocity of the vertical line. -/
theorem deriv_centreLine (t : ℝ) : deriv centreLine t = (0, 0, 1) :=
  ((hasDerivAt_const t (1 / 2 : ℝ)).prodMk
    ((hasDerivAt_const t (1 / 2 : ℝ)).prodMk (hasDerivAt_id t))).deriv

/-- The cylinder over one point is a ribbon along the vertical line. -/
theorem cylinder_point_eq_planeRibbon (a : C × Bool) :
    (RibbonDiagramB.point a).cylinder =
      planeRibbon centreLine (Icc 0 1) (outward a.2) a.1 := by
  refine Prod.ext ?_ rfl
  ext z
  simp [Boundary.cylinder, RibbonDiagramB.point, planeRibbon, deriv_centreLine, centreLine,
    mul_comm]

/-- A point sliding between two places of a row sweeps a ribbon. -/
theorem tubeFigure_slide_point (a : C × Bool) {m m' : Block} (hm : ∀ x, (m.app (x, 1 / 2)).1 = x)
    (hm' : ∀ x, (m'.app (x, 1 / 2)).1 = x) (hy : ∀ x, (m.app (x, 1 / 2)).2 = (m.app (0, 1 / 2)).2)
    (hy' : ∀ x, (m'.app (x, 1 / 2)).2 = (m'.app (0, 1 / 2)).2) :
    (RibbonDiagramB.point a).tubeFigure (Block.slide m m') =
      planeRibbon (fun t => (1 / 2, (1 - smoothStep (1 / 3) (2 / 3) t) * (m.app (0, 1 / 2)).2 +
        smoothStep (1 / 3) (2 / 3) t * (m'.app (0, 1 / 2)).2, t)) (Icc 0 1) (outward a.2) a.1 := by
  have hS := contDiff_smoothStep (1 / 3 : ℝ) (2 / 3)
  have hP : ContDiff ℝ ∞ (Block.slide m m') := by unfold Block.slide; fun_prop
  have key : ∀ x t, Block.tube (Block.slide m m') (x, 1 / 2, t) = (x,
      (1 - smoothStep (1 / 3) (2 / 3) t) * (m.app (0, 1 / 2)).2 +
        smoothStep (1 / 3) (2 / 3) t * (m'.app (0, 1 / 2)).2, t) := by
    intro x t
    have h1 := hm x; have h2 := hm' x; have h3 := hy x; have h4 := hy' x
    simp only [Block.app_fst, Block.app_snd] at h1 h2 h3 h4
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;>
      simp only [Block.tube, Block.slide, Block.app_fst, Block.app_snd, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · linear_combination
        (1 - smoothStep (1 / 3) (2 / 3) t) * h1 + smoothStep (1 / 3) (2 / 3) t * h2
    · linear_combination
        (1 - smoothStep (1 / 3) (2 / 3) t) * h3 + smoothStep (1 / 3) (2 / 3) t * h4
  rw [Boundary.tubeFigure, cylinder_point_eq_planeRibbon,
    map_planeRibbon ((Block.contDiff_tube hP).differentiable (by simp)) differentiable_centreLine
      (d := fun t => (1 / 2, (1 - smoothStep (1 / 3) (2 / 3) t) * (m.app (0, 1 / 2)).2 +
        smoothStep (1 / 3) (2 / 3) t * (m'.app (0, 1 / 2)).2, t))
      (by have := hS.differentiable (n := ∞) (by simp); fun_prop) differentiable_id one_pos
      (τ := 1) (mul_one _) (fun s _ => by simp) (fun s _ => key _ s)
      (fun s _ => Eventually.of_forall fun x => by
        show Block.tube _ (x, 1 / 2, s) = (x, (Block.tube _ (1 / 2, 1 / 2, s)).2)
        rw [key, key]) (image_id _), mul_one]

/-- A leg of a coupon is a ribbon. -/
theorem legFigure_eq_planeRibbon (top : Bool) (m : Block) (a : C × Bool) :
    RibbonDiagramB.legFigure top m a =
      planeRibbon (RibbonDiagramB.leg top (m.app (1 / 2, 1 / 2)).2) (Icc 0 1) (outward a.2) a.1 :=
  rfl

/-- The arc over one point is a ribbon. -/
theorem arcsFigure_point (top : Bool) (a : C × Bool) :
    Boundary.arcsFigure top 0 (RibbonDiagramB.point a) =
      planeRibbon (arc top 0 (1 / 2, 1 / 2)) (Icc 0 1) (-outward a.2) a.1 := by
  have h : ∀ s, arcFraming (1, 0) s = ((1 : ℝ), (0 : ℝ), (0 : ℝ)) := fun s => by
    simp [arcFraming]
  simp [Boundary.arcsFigure, RibbonDiagramB.point, arcFigure, planeRibbon, h]

end BordismPresentation.ModularFunctor

end
