/-
The arc of a handle space with a coupon on it, as a graph.
-/
import Canon.DGGPR.Proofs.Local.UnionInBordism
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Decorate.ArcDiagram
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.ArcFamily
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Decorate.ArcPlaces

/-!
# The arc of a handle space as a graph

The coupon on the arc of the cube, read through the column about the arc of a handle space, is a
graph of this space with its ends at the centres of the two glued discs below.  Its figure is the
two short verticals at the feet and the coupon with its legs in the column between.

## Main results

* `BordismPresentation.ModularFunctor.IsHandleMap.exists_arcGraph`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open RibbonGraphB Metric Set Filter Function Manifold

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {S T : ParametrizedSurface} {a b : S.index} {G : Gluing S a b T} {X : SmoothModel S}
  {Y : SmoothModel T} {B : BordismB X.surface Y.surface}
  {q : X.surface.carrier × ℝ → B.carrier}

/-- A width for which the column stays in a given neighbourhood of the axis of the arc. -/
theorem exists_width {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ((s, 0, 0) : ℝ × ℝ × ℝ) ∈ U) :
    ∃ ε ∈ Ioc (0 : ℝ) (1 / 8), ∀ c : ℝ × ℝ × ℝ, |c.1 - 1 / 2| < 1 → |c.2.1 - 1 / 2| < 1 →
      arcTime c.2.2 ∈ Icc (0 : ℝ) 1 → arcCoord ε c ∈ U := by
  obtain ⟨δ, hδ, hsub⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image
    (show Continuous fun s : ℝ =>
      ((s, 0, 0) : ℝ × ℝ × ℝ) by fun_prop)).exists_thickening_subset_open
    hU (by rintro _ ⟨s, hs, rfl⟩; exact h s hs)
  refine ⟨min δ (1 / 8), ⟨lt_min hδ (by norm_num), min_le_right _ _⟩, fun c hx hy ht => hsub ?_⟩
  refine mem_thickening_iff.2 ⟨_, mem_image_of_mem _ ht, ?_⟩
  have hε : 0 < min δ (1 / 8) := lt_min hδ (by norm_num)
  have key : ∀ x : ℝ, |x| < 1 → |min δ (1 / 8) * x| < δ := fun x hx => by
    rw [abs_mul, abs_of_pos hε]
    exact (mul_lt_of_lt_one_right hε hx).trans_le (min_le_left _ _)
  simp only [arcCoord, Prod.dist_eq, Real.dist_eq, sub_self, abs_zero, sub_zero]
  exact max_lt hδ (max_lt (key _ hx) (key _ hy))

/-- Points near the axis go to places near the arc. -/
theorem arcPlace_quarter_mem {c : ℝ × ℝ × ℝ} (hx : |c.1 - 1 / 2| < 1) (hy : |c.2.1 - 1 / 2| < 1)
    (ht : c.2.2 ∈ Ioo (-(3 / 2) : ℝ) (5 / 2)) :
    arcPlace (1 / 4) c ∈ ball (0 : ℂ) (1 / 4) ×ˢ Ioo (0 : ℝ) 2 := by
  refine ⟨mem_ball_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_), ?_, ?_⟩
  · simp [arcPlace, abs_mul] at hx hy ⊢
    linarith
  · show 0 < 1 + (c.2.2 - 1 / 2) / 2
    linarith [ht.1]
  · show 1 + (c.2.2 - 1 / 2) / 2 < 2
    linarith [ht.2]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The leg of a coupon with one point on this side is on the axis. -/
theorem legFigure_one (top : Bool) (W : C × Bool) {i : ℝ} (hi : i = (if top then 2 / 3 else 0)) :
    (RibbonDiagramB.legFigure top Block.one W).1 = axisPoints W (Icc i (i + 1 / 3)) := by
  have hy : (Block.one.app (1 / 2, 1 / 2)).2 = 1 / 2 := by simp [Block.one, Block.app]
  have hl : ∀ s, RibbonDiagramB.leg top (1 / 2) s = (1 / 2, 1 / 2, i + s / 3) := fun s => by
    rw [RibbonDiagramB.leg_apply, hi]
    norm_num
  have hd : ∀ s, deriv (RibbonDiagramB.leg top (1 / 2)) s = (0, 0, 1 / 3) := fun s => by
    rw [RibbonDiagramB.deriv_leg]
    norm_num
  ext z
  simp only [RibbonDiagramB.legFigure, hy, hl, hd, axisPoints, mem_ofPred_eq]
  constructor
  · rintro ⟨s, hs, x, hx, β, hβ, c, rfl⟩
    refine ⟨i + s / 3, ⟨by linarith [hs.1], by linarith [hs.2]⟩, x / 3, by positivity,
      β, hβ, c / 3, ?_⟩
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl)) <;>
      ext <;> simp <;> ring
  · rintro ⟨t, ht, x, hx, β, hβ, c, rfl⟩
    refine ⟨3 * (t - i), ⟨by linarith [ht.1], by linarith [ht.2]⟩, 3 * x, by positivity, β, hβ,
      3 * c, Prod.ext (Prod.ext rfl (Prod.ext rfl (by ring))) (Prod.ext ?_ (Prod.ext ?_ rfl))⟩ <;>
      ext <;> simp <;> ring

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The axis in one half of the cube. -/
theorem image_squeeze_axisPoints (top : Bool) (a : C × Bool) (p q : ℝ) :
    (fun z => (squeeze top z.1, fderiv ℝ (squeeze top) z.1 z.2.1,
      fderiv ℝ (squeeze top) z.1 z.2.2.1, z.2.2.2)) '' axisPoints a (Icc p q) =
      axisPoints a (Icc ((level top + p) / 2) ((level top + q) / 2)) := by
  ext z
  simp only [mem_image, axisPoints, mem_ofPred_eq, RibbonGraphB.fderiv_squeeze, squeezeL_apply]
  constructor
  · rintro ⟨_, ⟨t, ht, x, hx, y, hy, w, rfl⟩, rfl⟩
    exact ⟨(level top + t) / 2, ⟨by linarith [ht.1], by linarith [ht.2]⟩, x / 2, by positivity,
      y, hy, w / 2, by simp [squeeze]; ring⟩
  · rintro ⟨t, ht, x, hx, y, hy, w, rfl⟩
    exact ⟨_, ⟨2 * t - level top, ⟨by linarith [ht.1], by linarith [ht.2]⟩, 2 * x, by positivity,
      y, hy, 2 * w, rfl⟩, by simp [squeeze]; ring⟩

/-- The figure of a coupon with one leg below and one above. -/
theorem figure_coupon_arc (x₀ x₁ : C × Bool)
    (f : RibbonDiagramB.obj (.of x₀) ⟶ RibbonDiagramB.obj (.of x₁)) :
    (RibbonDiagramB.coupon (.of x₀) (.of x₁) f).figure =
      (axisPoints x₀ (Icc 0 (1 / 3)) ∪ axisPoints x₁ (Icc (2 / 3) 1),
        {(unitSquare.domRestrict RibbonDiagramB.square,
          Arrow.mk ((RibbonDiagramB.rowIso (.of x₀)).hom ≫ f ≫
            (RibbonDiagramB.rowIso (.of x₁)).inv))}) := by
  refine Prod.ext ?_ ?_
  · have e₁ := legFigure_one false x₀ (i := 0) rfl
    have e₂ := legFigure_one true x₁ (i := 2 / 3) rfl
    norm_num at e₁ e₂
    simp [RibbonDiagramB.figure, RibbonDiagramB.places, RibbonDiagramB.ends, e₁, e₂]
  · simp [RibbonDiagramB.figure, RibbonDiagramB.legFigure, RibbonDiagramB.places,
      RibbonDiagramB.ends]

/-- The figure in the column of a coupon with one leg below and one above. -/
theorem columnFigure_coupon_arc (x₀ x₁ : C × Bool)
    (f : RibbonDiagramB.obj (.of x₀) ⟶ RibbonDiagramB.obj (.of x₁)) :
    columnFigure (RibbonDiagramB.coupon (.of x₀) (.of x₁) f) =
      (axisPoints x₀ (Ioc (-1) (1 / 3)) ∪ axisPoints x₁ (Ico (2 / 3) 2),
        {(unitSquare.domRestrict RibbonDiagramB.square,
          Arrow.mk ((RibbonDiagramB.rowIso (.of x₀)).hom ≫ f ≫
            (RibbonDiagramB.rowIso (.of x₁)).inv))}) := by
  unfold columnFigure
  rw [shift_cylinder_point, shift_cylinder_point, figure_coupon_arc]
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl
  · rintro ⟨(⟨t, ht, x, hx, y, hy, w, rfl⟩ | ⟨t, ht, x, hx, y, hy, w, rfl⟩ |
      ⟨t, ht, x, hx, y, hy, w, rfl⟩) | ⟨t, ht, x, hx, y, hy, w, rfl⟩, hz⟩
    · exact Or.inl ⟨t, ⟨hz.2.1, by linarith [ht.2]⟩, x, hx, y, hy, w, rfl⟩
    · exact Or.inl ⟨t, ⟨hz.2.1, ht.2⟩, x, hx, y, hy, w, rfl⟩
    · exact Or.inr ⟨t, ⟨ht.1, hz.2.2⟩, x, hx, y, hy, w, rfl⟩
    · exact Or.inr ⟨t, ⟨by linarith [ht.1], hz.2.2⟩, x, hx, y, hy, w, rfl⟩
  · rintro (⟨t, ht, x, hx, y, hy, w, rfl⟩ | ⟨t, ht, x, hx, y, hy, w, rfl⟩)
    · refine ⟨?_, axis_mem_columnSlab ⟨ht.1, by linarith [ht.2]⟩⟩
      rcases le_or_gt t 0 with h | h
      · exact Or.inl (Or.inl ⟨t, ⟨ht.1.le, by linarith⟩, x, hx, y, hy, w, rfl⟩)
      · exact Or.inl (Or.inr (Or.inl ⟨t, ⟨h.le, ht.2⟩, x, hx, y, hy, w, rfl⟩))
    · refine ⟨?_, axis_mem_columnSlab ⟨by linarith [ht.1], ht.2⟩⟩
      rcases le_or_gt t 1 with h | h
      · exact Or.inl (Or.inr (Or.inr ⟨t, ⟨ht.1, h⟩, x, hx, y, hy, w, rfl⟩))
      · exact Or.inr ⟨t, ⟨h.le, by linarith [ht.2]⟩, x, hx, y, hy, w, rfl⟩

/-- The ribbons of the long column are those of the feet and those of the column. -/
theorem IsHandleMap.image_pushPoint_longLine (hq : IsHandleMap G X Y B q (1 / 4)) (lS : S.index → C)
    (f : lS a ⟶ (lS b)ᘁ) :
    pushPoint (arcChart X a b q (1 / 4)) '' longLine (lS a) (lS b) =
      (verticalPart {X.mark a (lS a), X.mark b (lS b)} (Ioc 0 (1 / 4))
          (fun t x => q (x, t))).1 ∪
        pushPoint (arcChart X a b q (1 / 4)) ''
          (columnFigure (RibbonDiagramB.coupon (.of (lS a, true)) (.of (lS b, false)) f)).1 := by
  rw [columnFigure_coupon_arc (lS a, true) (lS b, false) f]
  have hcol : ∀ upper, (bif upper then lS b else lS a) = lS (footIndex a b upper) := fun upper => by
    cases upper <;> rfl
  have hsq : ∀ upper : Bool, outward (!upper) * outward (!upper) = 1 := fun upper => by
    cases upper <;> simp [outward]
  ext z
  constructor
  · rintro ⟨_, hw, rfl⟩
    obtain ⟨upper, t, ht, x, hx, y, hy, w, rfl⟩ := mem_iUnion.1 hw
    by_cases hu : footHeight upper t ∈ Ioc (0 : ℝ) (1 / 4)
    · refine Or.inl ⟨X.mark (footIndex a b upper) (lS (footIndex a b upper)), ?_, _, hu, x / 2,
        by positivity, y / 16, by positivity, outward (!upper) / 2 * w, ?_⟩
      · cases upper
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rw [hq.pushPoint_foot upper ⟨hu.1, by linarith [hu.2]⟩, hcol]
        refine figurePoint_ext rfl ?_ rfl _
        refine congrArg (fun k : ℝ => k • _) ?_
        simp only [SmoothModel.mark, if_true]
        linear_combination (x / 2) * hsq upper
    · refine Or.inr (mem_image_of_mem _ ?_)
      cases upper <;> simp only [footHeight, cond, mem_Ioc, legRange] at hu ht
      · exact Or.inl ⟨t, ⟨by_contra fun h => hu ⟨by linarith [ht.1], by linarith⟩, ht.2⟩,
          x, hx, y, hy, w, rfl⟩
      · exact Or.inr ⟨t, ⟨ht.1, by_contra fun h => hu ⟨by linarith [ht.2], by linarith⟩⟩,
          x, hx, y, hy, w, rfl⟩
  · rintro (⟨p, hp, u, hu, c, hc, d, hd, e, rfl⟩ | ⟨_, hw, rfl⟩)
    · obtain ⟨upper, rfl⟩ :
          ∃ upper, p = X.mark (footIndex a b upper) (lS (footIndex a b upper)) := by
        rcases hp with rfl | rfl
        · exact ⟨false, rfl⟩
        · exact ⟨true, rfl⟩
      obtain ⟨t, ht, rfl⟩ : ∃ t ∈ legRange upper, footHeight upper t = u := by
        cases upper
        · exact ⟨2 * u - 3 / 2, ⟨by linarith [hu.1], by linarith [hu.2]⟩,
            by simp only [footHeight, cond]; ring⟩
        · exact ⟨5 / 2 - 2 * u, ⟨by linarith [hu.2], by linarith [hu.1]⟩,
            by simp only [footHeight, cond]; ring⟩
      refine ⟨((1 / 2, 1 / 2, t), (0, 0, 2 * c * outward (!upper)),
          (16 * d, 0, 2 * e * outward (!upper)), lS (footIndex a b upper)),
        mem_iUnion.2 ⟨upper, t, ht, 2 * c, by positivity, 16 * d, by positivity, _, by
          rw [hcol]⟩, ?_⟩
      rw [hq.pushPoint_foot upper ⟨hu.1, by linarith [hu.2]⟩]
      refine figurePoint_ext rfl ?_ ?_ _
      · refine congrArg (fun k : ℝ => k • _) ?_
        simp only [SmoothModel.mark, if_true]
        linear_combination c * hsq upper
      · refine congrArg₂ (fun k k' : ℝ => k • _ + k' • _) (by ring) ?_
        linear_combination e * hsq upper
    · rcases hw with ⟨t, ht, x, hx, y, hy, w, rfl⟩ | ⟨t, ht, x, hx, y, hy, w, rfl⟩
      · exact mem_image_of_mem _ (mem_iUnion.2 ⟨false, t, ⟨by linarith [ht.1], ht.2⟩, x, hx,
          y, hy, w, rfl⟩)
      · exact mem_image_of_mem _ (mem_iUnion.2 ⟨true, t, ⟨ht.1, by linarith [ht.2]⟩, x, hx,
          y, hy, w, rfl⟩)

/-- **The arc as a graph**: in a handle space the short verticals at the two feet and a coupon in
the column between form a graph, lying over the two glued discs. -/
theorem IsHandleMap.exists_arcGraph (hq : IsHandleMap G X Y B q (1 / 4)) (lS : S.index → C)
    (l : T.index → C) (f : lS a ⟶ (lS b)ᘁ) :
    ∃ K : CobordismGraph
        (S := (X.decorate lS).withMarks ((fun i => X.mark i (lS i)) '' {a, b})
          (image_mark_subset X lS _))
        (S' := (Y.decorate l).withMarks ∅ (empty_subset _)) B,
      K.figure = verticalPart {X.mark a (lS a), X.mark b (lS b)} (Ioc 0 (1 / 4))
            (fun t x => q (x, t)) ⊔
          Figure.image (𝓡∂ (2 + 1)) (arcChart X a b q (1 / 4))
            (columnFigure (RibbonDiagramB.coupon (.of (lS a, true)) (.of (lS b, false)) f)) ∧
        ∀ h, ∀ p ∈ K.nhd, ∃ i ∈ ({a, b} : Set S.index), ∃ z ∈ closedBall (0 : ℂ) 1,
          ∃ t ∈ Icc (0 : ℝ) 1, K.chart h p = q (X.disc i z, t) := by
  obtain ⟨U, κ, hU, hcore, hV, hκ, hleft, hor⟩ := exists_arcCoord false
  obtain ⟨ε, ⟨hε, hε₁⟩, hwidth⟩ := exists_width hU hcore
  obtain ⟨D, hD₁, hD₂, hD₃⟩ := exists_arcTubeDiagram hε hε₁ f
  obtain ⟨δ, hδ, hin⟩ := hq.eq_inCollar
  set Φ := arcChart X a b q (1 / 4)
  set O : Set (ℝ × ℝ × ℝ) := arcDomain (1 / 4)
  have hO : IsOpen O := isOpen_arcDomain _
  set H : Set (ℝ × ℝ × ℝ) := {x | 0 < 255 * x.1 + 1}
  have hH : IsOpen H := isOpen_lt continuous_const (by fun_prop)
  set N := arcPoint false '' U ∩ κ ⁻¹' (H ∩ arcUncoord ε ⁻¹' O)
  have hN : IsOpen N := hκ.continuousOn.isOpen_inter_preimage hV
    (ContinuousOn.isOpen_inter_preimage
      (fun x hx => (contDiffAt_arcUncoord ε hx).continuousAt.continuousWithinAt) hH hO)
  set ψ := Φ ∘ arcUncoord ε ∘ κ
  have hcN : ∀ c ∈ O, arcCoord ε c ∈ U → arcTube ε c ∈ N ∧ ψ (arcTube ε c) = Φ c := by
    intro c hc hcU
    have hk : κ (arcTube ε c) = arcCoord ε c := hleft _ hcU
    have ht : c.2.2 ∈ Ioo (-(3 / 2) : ℝ) (5 / 2) := by
      obtain ⟨h1, h2⟩ := (show (arcPlace (1 / 4) c).2 ∈ Ioo (0 : ℝ) 2 from hc.2)
      simp only [arcPlace] at h1 h2
      exact ⟨by linarith, by linarith⟩
    refine ⟨⟨mem_image_of_mem _ hcU, ?_, ?_⟩, ?_⟩
    · rw [hk]
      show 0 < 255 * arcTime c.2.2 + 1
      linarith [(arcTime_mem_Ioo.2 ht).1]
    · rw [mem_preimage, hk, arcUncoord_arcCoord hε.ne']
      exact hc
    · show Φ (arcUncoord ε (κ (arcTube ε c))) = Φ c
      rw [hk, arcUncoord_arcCoord hε.ne']
  have hnear : ∀ c : ℝ × ℝ × ℝ, |c.1 - 1 / 2| < 1 → |c.2.1 - 1 / 2| < 1 →
      c.2.2 ∈ Ioo (-(3 / 2) : ℝ) (5 / 2) → c ∈ O ∧ arcCoord ε c ∈ U := fun c hx hy ht =>
    ⟨arcPlace_quarter_mem hx hy ht, hwidth c hx hy (Ioo_subset_Icc_self (arcTime_mem_Ioo.2 ht))⟩
  have haxis : ∀ t ∈ Ioo (-(3 / 2) : ℝ) (5 / 2), (1 / 2, 1 / 2, t) ∈ O ∧
      arcCoord ε (1 / 2, 1 / 2, t) ∈ U := fun t ht =>
    hnear _ (by norm_num) (by norm_num) ht
  have hsquare : ∀ s ∈ unitSquare, RibbonDiagramB.square s ∈ O ∧
      arcCoord ε (RibbonDiagramB.square s) ∈ U := fun s hs =>
    hnear _ (by norm_num [RibbonDiagramB.square]) (by
      simp only [RibbonDiagramB.square, abs_lt]
      constructor <;> linarith [hs.1.1, hs.1.2]) (by
      simp only [RibbonDiagramB.square]
      constructor <;> linarith [hs.2.1, hs.2.2])
  have hΦd : ∀ c ∈ O, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ Φ c := fun c hc =>
    (hq.regular_arc _ hc).contMDiffAt.comp c (contDiff_arcPlace (1 / 4)).contDiffAt.contMDiffAt
  have hne : N.Nonempty := ⟨_, (hcN _ (haxis 0 (by norm_num)).1 (haxis 0 (by norm_num)).2).1⟩
  have hpush : ∀ c ∈ O, arcCoord ε c ∈ U → ∀ (v w : ℝ × ℝ × ℝ) (col : C),
      pushPoint ψ (arcTube ε c, fderiv ℝ (arcTube ε) c v, fderiv ℝ (arcTube ε) c w, col) =
        pushPoint Φ (c, v, w, col) := by
    intro c hc hcU v w col
    obtain ⟨hmem, hval⟩ := hcN c hc hcU
    have hev : ψ ∘ arcTube ε =ᶠ[𝓝 c] Φ := by
      filter_upwards [hO.mem_nhds hc,
        (contDiff_arcCoord ε).continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hcU)]
        with x hx hxU
      exact (hcN x hx hxU).2
    have hψd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ψ (arcTube ε c) := by
      have hk : ContDiffAt ℝ ∞ κ (arcTube ε c) := hκ.contDiffAt (hV.mem_nhds hmem.1)
      exact (ContMDiffAt.comp (f := arcUncoord ε ∘ κ) (arcTube ε c) (hΦd _ hmem.2.2)
        ((contDiffAt_arcUncoord ε hmem.2.1).comp _ hk).contMDiffAt
        ).mdifferentiableAt (by simp)
    have key : ∀ v, (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ψ (arcTube ε c)
        (fderiv ℝ (arcTube ε) c v) : EuclideanSpace ℝ (Fin (2 + 1))) =
          mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) Φ c v := fun v => by
      rw [← hev.mfderiv_eq, mfderiv_comp c hψd
        ((contDiff_arcTube ε).differentiable (by simp) c).mdifferentiableAt, mfderiv_eq_fderiv]
      rfl
    exact figurePoint_ext hval (key v) (key w) col
  -- the ends
  let L : ℝ × ℝ →L[ℝ] ℂ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (((16 * ε)⁻¹ : ℝ) • -Complex.I) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (((16 * ε)⁻¹ : ℝ) : ℂ)
  have hend : ∀ upper : Bool, IsProductEnd B.inCollar N ψ false
      ((1 / 2, bif upper then 3 / 4 else 1 / 4), ((16 * ε : ℝ), (0 : ℝ)),
        bif upper then lS b else lS a, true)
      (X.mark (footIndex a b upper) (lS (footIndex a b upper))) := by
    intro upper
    set a₀ : ℝ × ℝ := (1 / 2, bif upper then 3 / 4 else 1 / 4) with ha₀
    let k : ℝ → ℝ := fun u =>
      bif upper then 1 - arcTime (5 / 2 - 2 * u) else arcTime (2 * u - 3 / 2)
    have hkc : Continuous k := by
      cases upper
      · exact contDiff_arcTime.continuous.comp (by fun_prop)
      · exact continuous_const.sub (contDiff_arcTime.continuous.comp (by fun_prop))
    obtain ⟨η, hη, hη'⟩ : ∃ η > (0 : ℝ), ∀ u ∈ Ioo (0 : ℝ) η, upper = true →
        2 / 3 < arcTime (5 / 2 - 2 * u) := by
      have h1 : (2 / 3 : ℝ) < arcTime (5 / 2 - 2 * 0) := by norm_num [arcTime_top]
      obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1 ((contDiff_arcTime.continuous.comp
        (show Continuous fun u : ℝ => 5 / 2 - 2 * u by fun_prop)).continuousAt.eventually
          (eventually_gt_nhds h1))
      exact ⟨η, hη, fun u hu _ => h (by rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]; exact hu.2)⟩
    refine ⟨by cases upper <;> rfl, rfl, fun w => X.disc (footIndex a b upper) (L (w - a₀)), k,
      {w | |w.1 - a₀.1| < ε ∧ |w.2 - a₀.2| < ε}, min (min δ 1) η,
      (isOpen_lt (f := fun w : ℝ × ℝ => |w.1 - a₀.1|) (by fun_prop) continuous_const).inter
        (isOpen_lt (f := fun w : ℝ × ℝ => |w.2 - a₀.2|) (by fun_prop) continuous_const),
      by simp [hε], lt_min (lt_min hδ one_pos) hη, hkc.continuousOn, fun u hu => ?_, ?_, ?_, ?_,
      fun w hw u hu => ?_⟩
    · have hu1 : u < 1 := hu.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have h : ∀ t ∈ Ioo (-(3 / 2) : ℝ) (5 / 2), arcTime t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
        arcTime_mem_Ioo.2 ht
      cases upper
      · exact h _ ⟨by linarith [hu.1], by linarith⟩
      · obtain ⟨h1, h2⟩ := h (5 / 2 - 2 * u) ⟨by linarith, by linarith [hu.1]⟩
        exact ⟨sub_pos.2 h2, sub_lt_self _ h1⟩
    · have h0 : k 0 = level false := by
        cases upper <;> simp [k, level, arcTime_top, arcTime_bottom]
      exact h0 ▸ (hkc.tendsto 0).mono_left nhdsWithin_le_nhds
    · simp [SmoothModel.mark]
    · have hA : HasFDerivAt (fun w => L (w - a₀)) L a₀ :=
        (L.hasFDerivAt.comp a₀ ((hasFDerivAt_id a₀).sub_const a₀)).congr_fderiv L.comp_id
      have hd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) (X.disc (footIndex a b upper)) (L (a₀ - a₀)) := by
        rw [sub_self, map_zero]
        exact (X.smooth _ 0 (mem_ball_self (by norm_num))).mdifferentiableAt (n := ∞) (by simp)
      show mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (X.disc _ ∘ fun w => L (w - a₀)) a₀ (16 * ε, 0) = _
      rw [mfderiv_comp a₀ hd hA.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hA.fderiv,
        sub_self, map_zero]
      show mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (X.disc _) 0 (L (16 * ε, 0)) =
        mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (X.disc _) 0 (-Complex.I : ℂ)
      congr 1
      simp only [L, add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', zero_smul, add_zero, smul_smul,
        mul_inv_cancel₀ (mul_pos (by norm_num) hε : 0 < 16 * ε).ne']
      rw [one_smul]
    · obtain ⟨hw₁, hw₂⟩ := hw
      have hu' : u < min δ 1 := hu.2.trans_le (min_le_left _ _)
      have hu1 : u < 1 := hu'.trans_le (min_le_right _ _)
      set c : ℝ × ℝ × ℝ := (1 / 2 + (w.1 - a₀.1) / ε,
        1 / 2 + (bif upper then -1 else 1) * ((w.2 - a₀.2) / ε),
        bif upper then 5 / 2 - 2 * u else 2 * u - 3 / 2) with hc
      have hx : |c.1 - 1 / 2| < 1 := by
        simpa [hc, abs_div, abs_of_pos hε, div_lt_one hε] using hw₁
      have hy : |c.2.1 - 1 / 2| < 1 := by
        cases upper <;> simpa [hc, abs_div, abs_of_pos hε, div_lt_one hε] using hw₂
      have ht : c.2.2 ∈ Ioo (-(3 / 2) : ℝ) (5 / 2) := by
        cases upper <;> simp [hc] <;> constructor <;> linarith [hu.1]
      obtain ⟨hcO, hcU⟩ := hnear c hx hy ht
      have hcw : arcTube ε c = (w.1, w.2, k u) := by
        cases upper
        · rw [arcTube_of_lt (arcTime_lt_third (by simp [hc]; linarith))]
          simp [hc, ha₀, k, mul_div_cancel₀ _ hε.ne']
        · rw [arcTube_of_gt
            (by simpa [hc] using hη' u ⟨hu.1, hu.2.trans_le (min_le_right _ _)⟩ rfl)]
          simp [hc, ha₀, k, mul_div_cancel₀ _ hε.ne']
      rw [← hcw]
      refine ⟨(hcN c hcO hcU).1, (hcN c hcO hcU).2.trans ?_⟩
      have hz : L (w - a₀) = (if upper then seamReflection else id) (arcPlace (1 / 4) c).1 := by
        cases upper <;> refine Complex.ext ?_ ?_ <;>
          simp [L, hc, arcPlace, seamReflection, map_ofNat] <;> field_simp <;> ring
      have hzb : L (w - a₀) ∈ ball (0 : ℂ) (1 / 4) := by
        rw [hz]
        cases upper
        · exact hcO.1
        · rw [mem_ball_zero_iff]
          exact (norm_seamReflection _).trans_lt (mem_ball_zero_iff.1 hcO.1)
      refine Eq.trans ?_ (hin (footIndex a b upper) _ hzb u
        ⟨hu.1.le, hu'.trans_le (min_le_left _ _)⟩)
      show arcMap X a b q (arcPlace (1 / 4) c) = _
      cases upper
      · rw [arcMap, if_pos (by simp [hc, arcPlace]; linarith)]
        simp only [Bool.false_eq_true, if_false, id] at hz
        rw [hz]
        refine congrArg (fun s => q (_, s)) ?_
        simp [hc, arcPlace]
        ring
      · rw [arcMap, if_neg (by simp [hc, arcPlace]; linarith)]
        simp only [if_true] at hz
        rw [hz]
        refine congrArg (fun s => q (_, s)) ?_
        simp [hc, arcPlace]
        ring
  let K : CobordismGraph
      (S := (X.decorate lS).withMarks ((fun i => X.mark i (lS i)) '' {a, b})
        (image_mark_subset X lS _))
      (S' := (Y.decorate l).withMarks ∅ (empty_subset _)) B :=
    { bottom := _
      top := Boundary.empty
      diagram := D
      nhd := N
      chart := fun _ => ψ
      isOpen_nhd := hN
      support_subset_nhd := fun p hp => by
        rcases hD₃ p hp with ⟨t, ht, rfl⟩ | ⟨s, hs, rfl⟩
        · exact (hcN _ (haxis t ht).1 (haxis t ht).2).1
        · exact (hcN _ (hsquare s hs).1 (hsquare s hs).2).1
      contMDiffOn_chart := fun _ p hp => ((hΦd _ hp.2.2).comp p
        ((contDiffAt_arcUncoord ε hp.2.1).comp p
          (hκ.contDiffAt (hV.mem_nhds hp.1))).contMDiffAt).contMDiffWithinAt
      injOn_chart := by
        rintro - p ⟨⟨x, hx, rfl⟩, hp⟩ p' ⟨⟨x', hx', rfl⟩, hp'⟩ e
        simp only [mem_preimage, hleft x hx, hleft x' hx'] at hp hp'
        simp only [ψ, Function.comp_apply, hleft x hx, hleft x' hx'] at e
        have e'' := hq.injOn_arcChart hp.2 hp'.2 e
        rw [← arcCoord_arcUncoord hε.ne' hp.1, ← arcCoord_arcUncoord hε.ne' hp'.1, e'']
      preservesAt_chart := fun _ p hp =>
        Manifold.Orientation.PreservesAt.comp (f := arcUncoord ε ∘ κ)
          (hq.preservesAt_arcChart hp.2.2) ((preservesAt_arcUncoord hε hp.2.1).comp (hor p hp.1)
          ((contDiffAt_arcUncoord ε hp.2.1).differentiableAt (by simp)).mdifferentiableAt
          ((hκ.contDiffAt (hV.mem_nhds hp.1)).differentiableAt (by simp)).mdifferentiableAt)
          ((hΦd _ hp.2.2).mdifferentiableAt (by simp))
          (((contDiffAt_arcUncoord ε hp.2.1).comp p (hκ.contDiffAt (hV.mem_nhds hp.1))
            ).differentiableAt (by simp)).mdifferentiableAt
      bottom_end := by
        rintro _ (rfl | rfl)
        · exact ⟨_, mem_image_of_mem _ (Or.inl rfl), hne, hend false⟩
        · exact ⟨_, mem_image_of_mem _ (Or.inr rfl), hne, hend true⟩
      marks_bottom := by
        rintro _ ⟨i, rfl | rfl, rfl⟩
        · exact ⟨_, Or.inl rfl, hne, hend false⟩
        · exact ⟨_, Or.inr rfl, hne, hend true⟩
      top_end := fun x hx => absurd hx (notMem_empty x)
      marks_top := fun x hx => absurd hx (notMem_empty x) }
  refine ⟨K, Prod.ext (Eq.trans ?_ (hq.image_pushPoint_longLine lS f)) (Set.ext fun z => ?_),
    fun h p hp => exists_arcMap_eq q ⟨ball_subset_ball (by norm_num) hp.2.2.1, hp.2.2.2⟩⟩
  · have hline : ∀ z ∈ longLine (lS a) (lS b), z.1 ∈ O ∧ arcCoord ε z.1 ∈ U := by
      intro z hz
      obtain ⟨upper, t, ht, x, hx, y, hy, w, rfl⟩ := mem_iUnion.1 hz
      exact haxis t (legRange_subset upper ht)
    ext z
    constructor
    · intro hz
      obtain ⟨h, w, hw, hc, rfl⟩ := (K.mem_figure_fst_iff z).1 hz
      obtain ⟨z₀, hz₀, rfl⟩ := hD₁.le ⟨hw, hc⟩
      exact ⟨z₀, hz₀, (hpush _ (hline z₀ hz₀).1 (hline z₀ hz₀).2 _ _ _).symm⟩
    · rintro ⟨z₀, hz₀, rfl⟩
      obtain ⟨hw, hc⟩ := hD₁.ge (mem_image_of_mem _ hz₀)
      exact (K.mem_figure_fst_iff _).2
        ⟨hne, _, hw, hc, hpush _ (hline z₀ hz₀).1 (hline z₀ hz₀).2 _ _ _⟩
  · rw [columnFigure_coupon_arc (lS a, true) (lS b, false) f]
    have e : ψ ∘ (arcTube ε ∘ unitSquare.domRestrict RibbonDiagramB.square) =
        Φ ∘ unitSquare.domRestrict RibbonDiagramB.square :=
      funext fun s => (hcN _ (hsquare s.1 s.2).1 (hsquare s.1 s.2).2).2
    constructor
    · intro hz
      obtain ⟨h, w, hw, h₁, h₂⟩ := (K.mem_figure_snd_iff z).1 hz
      obtain rfl := hD₂.le hw
      exact Or.inr ⟨_, rfl, h₁, e ▸ h₂⟩
    · rintro (h | ⟨w, rfl, h₁, h₂⟩)
      · exact absurd h (notMem_empty z)
      · exact (K.mem_figure_snd_iff z).2 ⟨hne, _, hD₂.ge rfl, h₁, show IsSameCoupon (ψ ∘ _) _ by
          rw [e]; exact h₂⟩

end BordismPresentation.ModularFunctor

end
