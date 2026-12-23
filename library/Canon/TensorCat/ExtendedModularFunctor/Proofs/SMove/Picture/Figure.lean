/-
The picture of the S-move as the figure of five ribbons and four coupons.
-/
import Canon.Lemmas.RibbonGraph.CurveCalculus
import Canon.Lemmas.Skein.RibbonSkein.Local
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.HalfFigure
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Hopf.PictureCharts
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.Legs

/-!
# The figure of the picture

For one coupon in each ball and one coupon on each arc the picture `hopfFigure` is the image,
under the slabs of the two balls, of the five legs and, under the slabs and the columns, of the
four coupons: near the axis of a column the slab is the column read by an affine map, so the
ribbons on the arcs are pieces of the same legs.

## Main results

* `BordismPresentation.ModularFunctor.image_map_comp_eq`: a figure read through coordinates and
  shown again by the chart.
* `BordismPresentation.ModularFunctor.hopfFigure_eq_legs`: the picture by legs and coupons.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric CategoryTheory MonoidalCategory RibbonGraphB
open DGGPR.Spanning (column columnSlab columnFigure shift)

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

/-- The vertical line over the place `y` in the plane of the page. -/
def uprightLine (y t : ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, y, t)

/-- An affine map of the slab about a hole at `y₀` to the column of an arc. -/
def affineRead (y₀ a b e : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + 16 * (p.1 - 1 / 2), 1 / 2 + a * (p.2.1 - y₀), b * p.2.2 + e)

section Curves

variable {C : Type u} [Category.{v} C]

theorem differentiable_uprightLine (y : ℝ) : Differentiable ℝ (uprightLine y) := by
  unfold uprightLine
  fun_prop

/-- The figure of a curve depends on the germs of the curve at the parameters. -/
theorem curveFigureOn_congr_germ {I : Set ℝ} {γ γ' : ℝ → ℝ × ℝ × ℝ} (ν : ℝ → ℝ × ℝ × ℝ)
    (σ : ℝ) (X : C) (h : ∀ s ∈ I, γ =ᶠ[𝓝 s] γ') :
    curveFigureOn I γ ν σ X = curveFigureOn I γ' ν σ X := by
  refine Prod.ext (Set.ext fun z => ?_) rfl
  refine exists_congr fun s => and_congr_right fun hs => ?_
  rw [(h s hs).deriv_eq, (h s hs).eq_of_nhds]

/-- A positive factor does not change the figure of a framing. -/
theorem curveFigureOn_smul_framing (I : Set ℝ) (γ : ℝ → ℝ × ℝ × ℝ) (v : ℝ × ℝ × ℝ) {c : ℝ}
    (hc : 0 < c) (σ : ℝ) (X : C) :
    curveFigureOn I γ (fun _ => c • v) σ X = curveFigureOn I γ (fun _ => v) σ X := by
  refine Prod.ext (Set.ext fun z => ?_) rfl
  constructor
  · rintro ⟨s, hs, x, hx, y, hy, e, rfl⟩
    exact ⟨s, hs, x, hx, y * c, mul_pos hy hc, e, by rw [smul_smul]⟩
  · rintro ⟨s, hs, x, hx, y, hy, e, rfl⟩
    exact ⟨s, hs, x, hx, y / c, div_pos hy hc, e, by rw [smul_smul, div_mul_cancel₀ y hc.ne']⟩

/-- A map which takes a curve in the plane of the page affinely along another one and multiplies
its framing by a positive number. -/
theorem curveFigureOn_map_affine {h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hh : Differentiable ℝ h)
    {γ γ' : ℝ → ℝ × ℝ × ℝ} (hγ : Differentiable ℝ γ) {k m c : ℝ} (hk : k ≠ 0) (hc : 0 < c)
    (hcomp : ∀ s, h (γ s) = γ' (k * s + m))
    (hν : ∀ s, fderiv ℝ h (γ s) (1, 0, 0) = c • ((1, 0, 0) : ℝ × ℝ × ℝ)) {σ σ' : ℝ}
    (hσ : σ' = if 0 < k then σ else -σ) {I J : Set ℝ}
    (hI : (fun s => k * s + m) ⁻¹' J = I) (X : C) :
    (curveFigureOn I γ (fun _ => (1, 0, 0)) σ X).map h =
      curveFigureOn J γ' (fun _ => (1, 0, 0)) σ' X := by
  have hJ : (fun s => k * s + m) '' I = J := by
    rw [← hI]
    exact image_preimage_eq J fun z => ⟨(z - m) / k, by field_simp; ring⟩
  rw [curveFigureOn_map hh hγ, show h ∘ γ = fun s => γ' (k * s + m) from funext hcomp]
  simp only [hν]
  rw [curveFigureOn_smul_framing _ _ _ hc]
  split_ifs at hσ with hpos
  · rw [hσ, ← hJ]
    exact curveFigureOn_comp_affine_of_pos I γ' (fun _ => (1, 0, 0)) σ X hpos m
  · rw [hσ, ← hJ]
    exact curveFigureOn_comp_affine_of_neg I γ' (fun _ => (1, 0, 0)) σ X
      (lt_of_le_of_ne (not_lt.1 hpos) hk) m

/-- The part of a vertical curve on the axis of the column in the open slab. -/
theorem curveFigureOn_sep_columnSlab (I : Set ℝ) (ν : ℝ → ℝ × ℝ × ℝ) (σ : ℝ) (X : C) :
    {z ∈ (curveFigureOn I (uprightLine (1 / 2)) ν σ X).1 | z.1 ∈ columnSlab} =
      (curveFigureOn (I ∩ Ioo (-1) 2) (uprightLine (1 / 2)) ν σ X).1 := by
  ext z
  constructor
  · rintro ⟨⟨s, hs, h⟩, hz⟩
    obtain ⟨x, hx, y, hy, e, rfl⟩ := h
    exact ⟨s, ⟨hs, hz.2⟩, x, hx, y, hy, e, rfl⟩
  · rintro ⟨s, hs, x, hx, y, hy, e, rfl⟩
    refine ⟨⟨s, hs.1, x, hx, y, hy, e, rfl⟩, ?_, hs.2⟩
    exact ⟨⟨by norm_num [uprightLine], by norm_num [uprightLine]⟩,
      by norm_num [uprightLine], by norm_num [uprightLine]⟩

end Curves

section Image

variable {C : Type u} [Category.{v} C] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

/-- The image of a figure moved by a map of space, by a chart which carries that map to
another one. -/
theorem image_map_eq_of_eventuallyEq {χ χ' : ℝ × ℝ × ℝ → M} {τ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (F : Figure C) (hτ : ∀ z ∈ F.1, DifferentiableAt ℝ τ z.1)
    (hχ : ∀ z ∈ F.1, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I χ (τ z.1))
    (he : ∀ z ∈ F.1, χ' =ᶠ[𝓝 z.1] χ ∘ τ) (hs : ∀ w ∈ F.2, ∀ q, χ' (w.1 q) = χ (τ (w.1 q))) :
    Figure.image I χ (F.map τ) = Figure.image I χ' F := by
  refine Prod.ext ?_ ?_
  · show _ '' (_ '' F.1) = _ '' F.1
    rw [image_image]
    refine image_congr fun z hz => ?_
    rw [(he z hz).mfderiv_eq]
    refine sigma_tangent_ext (he z hz).eq_of_nhds.symm ?_
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;>
      rw [mfderiv_comp z.1 (hχ z hz) (hτ z hz).mdifferentiableAt, mfderiv_eq_fderiv] <;> rfl
  · ext w
    constructor
    · rintro ⟨_, ⟨w₀, hw₀, rfl⟩, hc, hsame⟩
      refine ⟨w₀, hw₀, hc, ?_⟩
      rwa [show χ' ∘ w₀.1 = χ ∘ (τ ∘ w₀.1) from funext fun q => hs w₀ hw₀ q]
    · rintro ⟨w₀, hw₀, hc, hsame⟩
      refine ⟨_, ⟨w₀, hw₀, rfl⟩, hc, ?_⟩
      rwa [show χ ∘ (τ ∘ w₀.1) = χ' ∘ w₀.1 from funext fun q => (hs w₀ hw₀ q).symm]

/-- **A figure read through coordinates.**  Where the chart `χ` takes the coordinates `σ` of the
points back to them, the figure moved by `σ ∘ g` shows under `χ` what the figure shows
under `g`. -/
theorem image_map_comp_eq {χ g : ℝ × ℝ × ℝ → M} {σ : M → ℝ × ℝ × ℝ} (F : Figure C)
    (hg : ∀ z ∈ F.1, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I g z.1)
    (hσ : ∀ z ∈ F.1, MDifferentiableAt I 𝓘(ℝ, ℝ × ℝ × ℝ) σ (g z.1))
    (hχ : ∀ z ∈ F.1, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I χ (σ (g z.1)))
    (hinv : ∀ z ∈ F.1, ∀ᶠ x in 𝓝 (g z.1), χ (σ x) = x)
    (hinv' : ∀ w ∈ F.2, ∀ q, χ (σ (g (w.1 q))) = g (w.1 q)) :
    Figure.image I χ (F.map (σ ∘ g)) = Figure.image I g F :=
  image_map_eq_of_eventuallyEq F
    (fun z hz => ((hσ z hz).comp z.1 (hg z hz)).differentiableAt) hχ
    (fun z hz => ((hg z hz).continuousAt.eventually (hinv z hz)).mono fun _ h => h.symm)
    fun w hw q => (hinv' w hw q).symm

end Image

section Reading

variable {Θ : ℝ → ℂ → ℂ}

theorem hasFDerivAt_affineRead (y₀ a b e : ℝ) (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (affineRead y₀ a b e)
      (((16 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        ((a • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
          (b • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) p :=
  (((hasFDerivAt_fst.sub_const (1 / 2 : ℝ)).const_mul (16 : ℝ)).const_add (1 / 2 : ℝ)).prodMk
    (((((hasFDerivAt_fst.comp p hasFDerivAt_snd).sub_const y₀).const_mul a).const_add
      (1 / 2 : ℝ)).prodMk (((hasFDerivAt_snd.comp p hasFDerivAt_snd).const_mul b).add_const e))

theorem flipHeight_affineRead (y₀ a b e : ℝ) (p : ℝ × ℝ × ℝ) :
    CGP.UnitBall.flipHeight (affineRead y₀ a b e (CGP.UnitBall.flipHeight p)) =
      affineRead y₀ a b (1 - b - e) p := by
  simp only [CGP.UnitBall.flipHeight, affineRead, Prod.mk.injEq, true_and]
  ring

/-- A property along the track of a hole holds about the vertical line over it. -/
theorem eventually_of_trackPlace (k : Fin 3) {t : ℝ} {P : ℝ × ℝ × ℝ → Prop}
    (h : ∀ᶠ q in 𝓝 ((0 : ℂ), t), P (trackPlace k q)) :
    ∀ᶠ p in 𝓝 (uprightLine (holePlace k) t), P p := by
  have e : uprightLine (holePlace k) t = trackPlace k (0, t) := (trackPlace_zero _ _).symm
  rw [e, show trackPlace k (0, t) = (trackDiffeo k).toHomeomorph (0, t) from rfl,
    ← Homeomorph.map_nhds_eq, eventually_map]
  exact h

/-- **Over the third hole the slab is the column read upwards.** -/
theorem eventually_hopfColumn_read_two (hΘ : Manifold.IsSupportedFamily holeSquare Θ) {t : ℝ}
    (ht : 19 / 16 < t) :
    ∀ᶠ p in 𝓝 (uprightLine (holePlace 2) t),
      hopfChart Θ p = hopfColumn (affineRead (holePlace 2) 1024 2 (-(7 / 2)) p) := by
  refine eventually_of_trackPlace (2 : Fin 3) ?_
  filter_upwards [eventually_norm_fst_le (r := 3 / 50) (by norm_num) t,
    (continuous_snd.tendsto ((0 : ℂ), t)).eventually (lt_mem_nhds ht)] with ⟨w, r⟩ hw hr
  have hw1 : ‖w‖ ≤ 1 := hw.trans (by norm_num)
  have e : arcPlace (1 / 4) (affineRead (holePlace 2) 1024 2 (-(7 / 2))
      (trackPlace (2 : Fin 3) (w, r))) = (w, r - 1) := by
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;>
      norm_num [arcPlace, affineRead, trackPlace, holePlace, wordPlacement] <;> ring
  rw [hopfColumn, e, ← solidPoint_hopfShell_four hΘ hw (t := r - 1) (by linarith [hr]), hopfChart,
    hopfSpace,
    if_neg (not_le.2 (show 1 < (trackPlace _ (w, r)).2.2 from show 1 < r by linarith [hr])),
    holePlane_trackPlace _ hw1]
  norm_num [trackPlace]

/-- **Over the second hole the slab is the column read downwards.** -/
theorem eventually_hopfColumn_read_one (hΘ : Manifold.IsSupportedFamily holeSquare Θ) {t : ℝ}
    (ht : 19 / 16 < t) :
    ∀ᶠ p in 𝓝 (uprightLine (holePlace 1) t),
      hopfChart Θ p = hopfColumn (affineRead (holePlace 1) (-512) (-2) (9 / 2) p) := by
  refine eventually_of_trackPlace (1 : Fin 3) ?_
  filter_upwards [eventually_norm_fst_le (r := 3 / 50) (by norm_num) t,
    (continuous_snd.tendsto ((0 : ℂ), t)).eventually (lt_mem_nhds ht)] with ⟨w, r⟩ hw hr
  have hw1 : ‖w‖ ≤ 1 := hw.trans (by norm_num)
  have hs : ‖seamReflection w‖ ≤ 3 / 50 := by rwa [seamReflection, norm_neg, Complex.norm_conj]
  have e : arcPlace (1 / 4) (affineRead (holePlace 1) (-512) (-2) (9 / 2)
      (trackPlace (1 : Fin 3) (w, r))) = (seamReflection w, 2 - (r - 1)) := by
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;>
      norm_num [arcPlace, affineRead, trackPlace, holePlace, wordPlacement, seamReflection] <;> ring
  rw [hopfColumn, e, ← solidPoint_hopfShell_two hΘ hs (t := r - 1) (by linarith [hr]), hopfChart,
    hopfSpace,
    if_neg (not_le.2 (show 1 < (trackPlace _ (w, r)).2.2 from show 1 < r by linarith [hr])),
    holePlane_trackPlace _ hw1,
    show seamReflection (seamReflection w) = w by simp [seamReflection]]
  norm_num [trackPlace]

/-- The same in the slab of the second ball. -/
theorem eventually_hopfCocolumn_read {y₀ a b e t : ℝ}
    (h : ∀ᶠ p in 𝓝 (uprightLine y₀ (1 - t)),
      hopfChart Θ p = hopfColumn (affineRead y₀ a b e p)) :
    ∀ᶠ p in 𝓝 (uprightLine y₀ t),
      hopfCochart Θ p = hopfCocolumn (affineRead y₀ a b (1 - b - e) p) := by
  have hf : Continuous CGP.UnitBall.flipHeight := CGP.UnitBall.contDiff_flipHeight.continuous
  refine ((hf.tendsto (uprightLine y₀ t)).eventually h).mono fun p hp => ?_
  rw [hopfCochart, hopfCocolumn, hp, ← flipHeight_affineRead,
    CGP.UnitBall.flipHeight_flipHeight]

variable {C : Type u} [Category.{v} C]

/-- A piece of a ribbon in a column is a piece of the leg that reaches it. -/
theorem image_uprightLine_affineRead
    {chart : ℝ × ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {col : ℝ × ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {γ : ℝ → ℝ × ℝ × ℝ} {y₀ a b e σ : ℝ} (hb : b ≠ 0) (hσ : σ = if 0 < b then (1 : ℝ) else -1)
    {I J : Set ℝ} (hI : (fun t => b * t + e) ⁻¹' J = I)
    (hγ : ∀ t ∈ I, γ =ᶠ[𝓝 t] uprightLine y₀)
    (he : ∀ t ∈ I, ∀ᶠ p in 𝓝 (uprightLine y₀ t), chart p = col (affineRead y₀ a b e p))
    (hcol : ∀ z ∈ J, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) col (uprightLine (1 / 2) z))
    (X : C) :
    Figure.image (𝓡 3) col (curveFigureOn J (uprightLine (1 / 2)) (fun _ => (1, 0, 0)) σ X) =
      Figure.image (𝓡 3) chart (curveFigureOn I γ (fun _ => (1, 0, 0)) 1 X) := by
  have hline : ∀ s, affineRead y₀ a b e (uprightLine y₀ s) = uprightLine (1 / 2) (b * s + e) :=
    fun s => by simp [affineRead, uprightLine]
  have hd : Differentiable ℝ (affineRead y₀ a b e) := fun p =>
    (hasFDerivAt_affineRead y₀ a b e p).differentiableAt
  rw [curveFigureOn_congr_germ _ _ X hγ, ← curveFigureOn_map_affine (γ' := uprightLine (1 / 2)) hd
    (differentiable_uprightLine y₀) hb (show (0 : ℝ) < 16 by norm_num) hline
    (fun s => by simp [(hasFDerivAt_affineRead y₀ a b e _).fderiv]) hσ hI X]
  refine image_map_eq_of_eventuallyEq _ (fun z _ => hd z.1) ?_ ?_ fun w hw => hw.elim
  · rintro _ ⟨s, hs, x, hx, y, hy, d, rfl⟩
    exact (hline s).symm ▸ hcol _ (show s ∈ (fun t => b * t + e) ⁻¹' J from hI.symm ▸ hs)
  · rintro _ ⟨s, hs, x, hx, y, hy, d, rfl⟩
    exact he s hs

end Reading

section Pieces

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Tracks are vertical curves. -/
theorem trackFigure_eq_curveFigureOn (k : ℕ) (I : Set ℝ) (V : C) :
    ((trackFigure k I V, ∅) : Figure C) =
      curveFigureOn I (uprightLine (holePlace k)) (fun _ => (1, 0, 0)) 1 V := by
  have hd : ∀ t, deriv (uprightLine (holePlace k)) t = (0, 0, 1) := fun t =>
    ((hasDerivAt_const t _).prodMk ((hasDerivAt_const t _).prodMk (hasDerivAt_id t))).deriv
  refine Prod.ext (Set.ext fun z => ?_) rfl
  constructor
  · rintro ⟨t, ht, c, hc, d, hd', e, rfl⟩
    refine ⟨t, ht, c, hc, d, hd', e, ?_⟩
    simp only [hd]
    simp [uprightLine, holePlace]
  · rintro ⟨t, ht, c, hc, d, hd', e, rfl⟩
    refine ⟨t, ht, c, hc, d, hd', e, ?_⟩
    simp only [hd]
    simp [uprightLine, holePlace]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The ribbon of a leg of a coupon is a curve. -/
theorem legFigure_eq_curveFigure (top : Bool) (m : Block) (a : C × Bool) :
    RibbonDiagramB.legFigure top m a = curveFigure
      (RibbonDiagramB.leg top (m.app (1 / 2, 1 / 2)).2) (fun _ => (1, 0, 0)) (outward a.2) a.1 :=
  rfl

theorem differentiable_leg (top : Bool) (y : ℝ) :
    Differentiable ℝ (RibbonDiagramB.leg top y) := by
  have hs : Differentiable ℝ (smoothStep (1 / 3) (2 / 3)) :=
    (contDiff_smoothStep _ _).differentiable (by simp)
  unfold RibbonDiagramB.leg
  cases top <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop

omit [MonoidalCategory C] [RightRigidCategory C] in
theorem iSup_fin_three_figure (f : Fin 3 → Figure C) : ⨆ i, f i = f 0 ⊔ f 1 ⊔ f 2 :=
  le_antisymm (iSup_le fun i => by
      fin_cases i
      exacts [le_sup_left.trans le_sup_left, le_sup_right.trans le_sup_left, le_sup_right])
    (sup_le (sup_le (le_iSup f 0) (le_iSup f 1)) (le_iSup f 2))

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The legs over a row of three colours. -/
theorem iSup_legFigure_wordRow (top : Bool) (A₀ A₁ A₂ : C) :
    (⨆ z ∈ (RibbonDiagramB.places (wordRow [A₀, A₁, A₂])).zip
        (RibbonDiagramB.ends (wordRow [A₀, A₁, A₂])), RibbonDiagramB.legFigure top z.1 z.2) =
      ⨆ k : Fin 3, curveFigure (RibbonDiagramB.leg top (holePlace k)) (fun _ => (1, 0, 0)) 1
        (![A₀, A₁, A₂] k) := by
  have e : (RibbonDiagramB.places (wordRow [A₀, A₁, A₂])).zip
      (RibbonDiagramB.ends (wordRow [A₀, A₁, A₂])) =
        [(Block.lHalf.comp Block.one, A₀, true),
          (Block.rHalf.comp (Block.lHalf.comp Block.one), A₁, true),
          (Block.rHalf.comp (Block.rHalf.comp (Block.lHalf.comp Block.one)), A₂, true)] := rfl
  rw [iSup_fin_three_figure, e]
  simp [legFigure_eq_curveFigure, iSup_or, iSup_sup_eq, Block.lHalf, Block.rHalf, holePlace,
    wordPlacement, wordPos, outward, Block.app_rect, Block.app_comp, sup_assoc]
  norm_num

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The vertical ribbons over a row of three colours. -/
theorem cylinder_threeRow (A₀ A₁ A₂ : C) :
    (RibbonDiagramB.boundary (wordRow [A₀, A₁, A₂])).cylinder =
      ⨆ k : Fin 3, curveFigureOn (Icc 0 1) (uprightLine (holePlace k)) (fun _ => (1, 0, 0)) 1
        (![A₀, A₁, A₂] k) := by
  rw [Boundary.cylinder_eq_iSup_curveFigure, boundary_wordRow_pts, iSup_range]
  refine iSup_congr fun (k : Fin 3) => ?_
  fin_cases k <;> simp [curveFigure, holePlace, wordPlacement, outward] <;> congr 1 <;> funext τ <;>
    simp [uprightLine]

omit [MonoidalCategory C] [RightRigidCategory C] in
theorem figureMap_single_coupon (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (w : (unitSquare → ℝ × ℝ × ℝ) × Arrow C) :
    Figure.map h ((∅, {w}) : Figure C) = (∅, {(h ∘ w.1, w.2)}) :=
  Prod.ext (image_empty _) image_singleton

/-- **The drawing of a coupon in the first ball is three legs.** -/
theorem figure_ballExpr_coupon {A₀ A₁ A₂ : C}
    (φ : RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) ⟶
      RibbonDiagramB.obj (wordRow [A₀, A₁, A₂])) :
    (ballExpr (RibbonDiagramB.coupon FreeMonoidalCategory.unit _ φ)
        (RibbonDiagramB.id (wordRow [A₀, A₁, A₂]))).figure =
      (⨆ k : Fin 3, curveFigureOn (Icc (7 / 12) 1) (legPath k) (fun _ => (1, 0, 0)) 1
        (![A₀, A₁, A₂] k)) ⊔
      (∅, {(unitSquare.domRestrict (heightMap cubeHeight ∘ RibbonDiagramB.square),
        Arrow.mk ((RibbonDiagramB.rowIso FreeMonoidalCategory.unit).hom ≫ φ ≫
          (RibbonDiagramB.rowIso (wordRow [A₀, A₁, A₂])).inv))}) := by
  have hν : ∀ h : ℝ → ℝ, Differentiable ℝ h → ∀ (γ : ℝ → ℝ × ℝ × ℝ) (s : ℝ),
      fderiv ℝ (heightMap h) (γ s) (1, 0, 0) = (1 : ℝ) • ((1, 0, 0) : ℝ × ℝ × ℝ) :=
    fun h hh γ s => by simp [fderiv_heightMap (hh _), heightLin_apply]
  have hroof : Differentiable ℝ roofHeight := by
    unfold roofHeight
    fun_prop
  have hmid : Differentiable ℝ middleHeight := contDiff_middleHeight.differentiable (by simp)
  have hcube : Differentiable ℝ cubeHeight := contDiff_cubeHeight.differentiable (by simp)
  have hd : ∀ {h : ℝ → ℝ}, Differentiable ℝ h → Differentiable ℝ (heightMap h) := fun hh =>
    fun p => (hasFDerivAt_heightMap (hh _)).differentiableAt
  have hleg : ∀ (k : Fin 3) (X : C),
      (curveFigure (RibbonDiagramB.leg true (holePlace k)) (fun _ => (1, 0, 0)) 1 X).map
          (heightMap cubeHeight) =
        curveFigureOn (Icc (7 / 12) (5 / 8)) (legPath k) (fun _ => (1, 0, 0)) 1 X := fun k X =>
    curveFigureOn_map_affine (hd hcube) (differentiable_leg _ _) (k := 1 / 24) (m := 7 / 12)
      (by norm_num) one_pos (fun s => by
        simp only [RibbonDiagramB.leg, heightMap, cubeHeight, legPath, if_true, Prod.mk.injEq,
          true_and]
        exact ⟨by ring_nf, by ring⟩)
      (hν _ hcube _) (by norm_num)
      (by ext; simp only [mem_preimage, mem_Icc]; constructor <;> intro h <;>
        constructor <;> linarith [h.1, h.2]) X
  have hup : ∀ (h : ℝ → ℝ) (m n : ℝ) (l r : ℝ), Differentiable ℝ h → 0 < m →
      (∀ t, h t = m * t + n) → (fun t => m * t + n) ⁻¹' Icc l r = Icc 0 1 → 11 / 18 < l →
      ∀ (k : Fin 3) (X : C),
      (curveFigureOn (Icc 0 1) (uprightLine (holePlace k)) (fun _ => (1, 0, 0)) 1 X).map
          (heightMap h) =
        curveFigureOn (Icc l r) (legPath k) (fun _ => (1, 0, 0)) 1 X :=
    fun h m n l r hh hm hmn hI hl k X => by
      rw [curveFigureOn_map_affine (γ' := uprightLine (holePlace k)) (hd hh)
        (differentiable_uprightLine _) hm.ne' one_pos
        (fun s => by simp [heightMap, uprightLine, hmn]) (hν _ hh _) (by rw [if_pos hm]) hI X]
      refine curveFigureOn_congr_germ _ _ _ fun s hs => ?_
      filter_upwards [lt_mem_nhds (hl.trans_le hs.1)] with t ht
      exact (legPath_of_ge k ht.le).symm
  have hmap : ∀ (h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (f : Fin 3 → Figure C),
      (⨆ i, f i).map h = ⨆ i, (f i).map h := fun h f => by
    simp only [iSup_fin_three_figure, Figure.map_sup]
  rw [figure_ballExpr]
  simp only [RibbonDiagramB.figure, Figure.map_sup, iSup_legFigure_wordRow, cylinder_threeRow, hmap,
    hleg, hup middleHeight (1 / 8) (5 / 8) (5 / 8) (3 / 4) hmid (by norm_num)
      (fun t => by rw [middleHeight]; ring)
      (by ext; simp only [mem_preimage, mem_Icc]; constructor <;> intro h <;>
        constructor <;> linarith [h.1, h.2]) (by norm_num),
    hup roofHeight (1 / 4) (3 / 4) (3 / 4) 1 hroof (by norm_num)
      (fun t => by rw [roofHeight]; ring)
      (by ext; simp only [mem_preimage, mem_Icc]; constructor <;> intro h <;>
        constructor <;> linarith [h.1, h.2]) (by norm_num)]
  rw [show (Icc (7 / 12 : ℝ) 1) = Icc (7 / 12) (5 / 8) ∪ Icc (5 / 8) (3 / 4) ∪ Icc (3 / 4) 1 by
    rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
      Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]]
  simp only [curveFigureOn_union, iSup_sup_eq]
  have hbot : (⨆ z ∈ ([] : List (Block × (C × Bool))),
      RibbonDiagramB.legFigure false z.1 z.2).map (heightMap cubeHeight) = ⊥ := by
    simp [Figure.map]; rfl
  simp only [RibbonDiagramB.places, RibbonDiagramB.ends, List.zip_nil_left, hbot, bot_sup_eq]
  rw [figureMap_single_coupon]
  ac_rfl

/-- **The drawing of a coupon in the second ball is three legs.** -/
theorem figure_coupon_unit {A₀ A₁ A₂ : C}
    (φ : RibbonDiagramB.obj (wordRow [A₀, A₁, A₂]) ⟶
      RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))) :
    (RibbonDiagramB.coupon (wordRow [A₀, A₁, A₂]) FreeMonoidalCategory.unit φ).figure =
      (⨆ k : Fin 3, curveFigureOn (Icc 0 (1 / 3)) (colegPath k) (fun _ => (1, 0, 0)) 1
        (![A₀, A₁, A₂] k)) ⊔
      (∅, {(unitSquare.domRestrict RibbonDiagramB.square,
        Arrow.mk ((RibbonDiagramB.rowIso (wordRow [A₀, A₁, A₂])).hom ≫ φ ≫
          (RibbonDiagramB.rowIso FreeMonoidalCategory.unit).inv))}) := by
  simp only [RibbonDiagramB.figure, iSup_legFigure_wordRow]
  simp only [RibbonDiagramB.places, RibbonDiagramB.ends, List.zip_nil_left, List.not_mem_nil,
    iSup_false, iSup_bot, sup_bot_eq]
  refine congrArg (· ⊔ _) (iSup_congr fun k => ?_)
  have e : RibbonDiagramB.leg false (holePlace k) = fun s => colegPath k (1 / 3 * s + 0) := by
    funext s
    simp only [RibbonDiagramB.leg, colegPath, Bool.false_eq_true, if_false, Prod.mk.injEq,
      true_and]
    exact ⟨by ring_nf, by ring⟩
  rw [curveFigure, e, curveFigureOn_comp_affine_of_pos _ _ (fun _ => (1, 0, 0)) _ _ (by norm_num)]
  congr 1
  rw [Set.image_affine_Icc' (by norm_num)]
  norm_num

omit [MonoidalCategory C] [RightRigidCategory C] in
theorem cylinder_point_eq_curveFigure (a : C × Bool) :
    (RibbonDiagramB.boundary (FreeMonoidalCategory.of a)).cylinder =
      curveFigureOn (Icc 0 1) (uprightLine (1 / 2)) (fun _ => (1, 0, 0)) (outward a.2) a.1 := by
  rw [Boundary.cylinder_eq_iSup_curveFigure]
  simp [RibbonDiagramB.boundary, RibbonDiagramB.point, curveFigure]
  congr 1
  funext τ
  simp [uprightLine]

/-- The coupon between two rows of one point. -/
theorem figure_coupon_point {a b : C × Bool}
    (f : RibbonDiagramB.obj (FreeMonoidalCategory.of a) ⟶
      RibbonDiagramB.obj (FreeMonoidalCategory.of b)) :
    (RibbonDiagramB.coupon (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of b) f).figure =
      curveFigureOn (Icc 0 (1 / 3)) (uprightLine (1 / 2)) (fun _ => (1, 0, 0)) (outward a.2)
          a.1 ⊔
        curveFigureOn (Icc (2 / 3) 1) (uprightLine (1 / 2)) (fun _ => (1, 0, 0)) (outward b.2)
          b.1 ⊔
        (∅, {(unitSquare.domRestrict RibbonDiagramB.square,
          Arrow.mk ((RibbonDiagramB.rowIso (FreeMonoidalCategory.of a)).hom ≫ f ≫
            (RibbonDiagramB.rowIso (FreeMonoidalCategory.of b)).inv))}) := by
  have e : ∀ top, RibbonDiagramB.leg top (1 / 2) =
      fun s => uprightLine (1 / 2) (1 / 3 * s + if top then 2 / 3 else 0) := fun top => by
    funext s
    simp only [RibbonDiagramB.leg, uprightLine, Prod.mk.injEq, true_and]
    exact ⟨by norm_num, by ring⟩
  have key : ∀ top (c : C × Bool) l r,
      (fun s : ℝ => 1 / 3 * s + if top then 2 / 3 else 0) '' Icc 0 1 = Icc l r →
      RibbonDiagramB.legFigure top Block.one c =
        curveFigureOn (Icc l r) (uprightLine (1 / 2)) (fun _ => (1, 0, 0)) (outward c.2) c.1 :=
    fun top c l r hI => by
      rw [legFigure_eq_curveFigure, Block.app_one, e, curveFigure, ← hI]
      exact curveFigureOn_comp_affine_of_pos _ _ (fun _ => (1, 0, 0)) _ _ (by norm_num) _
  simp only [RibbonDiagramB.figure, RibbonDiagramB.places, RibbonDiagramB.ends, List.zip_cons_cons,
    List.zip_nil_left, List.mem_singleton, iSup_iSup_eq_left]
  rw [key false a 0 (1 / 3) (by rw [Set.image_affine_Icc' (by norm_num)]; norm_num),
    key true b (2 / 3) 1 (by rw [Set.image_affine_Icc' (by norm_num)]; norm_num)]

omit [MonoidalCategory C] [RightRigidCategory C] in
theorem uprightLine_map_shift (e : ℝ) {I J : Set ℝ} (h : (fun s => 1 * s + e) ⁻¹' J = I) (σ : ℝ)
    (X : C) :
    (curveFigureOn I (uprightLine (1 / 2)) (fun _ => (1, 0, 0)) σ X).map (shift e) =
      curveFigureOn J (uprightLine (1 / 2)) (fun _ => (1, 0, 0)) σ X := by
  have hs : ∀ p, HasFDerivAt (shift e) (ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) p := fun p => by
    have : shift e = fun q => q + (0, 0, e) := funext fun q => by simp [shift, Prod.ext_iff]
    rw [this]
    exact (hasFDerivAt_id p).add_const _
  exact curveFigureOn_map_affine (fun p => (hs p).differentiableAt) (differentiable_uprightLine _)
    one_ne_zero one_pos (fun s => by simp [shift, uprightLine])
    (fun s => by simp [(hs _).fderiv]) (by norm_num) h X

omit [MonoidalCategory C] [RightRigidCategory C] in
theorem uprightLine_map_squeeze (top : Bool) {I J : Set ℝ}
    (h : (fun s => 1 / 2 * s + level top / 2) ⁻¹' J = I) (σ : ℝ) (X : C) :
    (curveFigureOn I (uprightLine (1 / 2)) (fun _ => (1, 0, 0)) σ X).map (squeeze top) =
      curveFigureOn J (uprightLine (1 / 2)) (fun _ => (1, 0, 0)) σ X :=
  curveFigureOn_map_affine (fun p => (hasFDerivAt_squeeze top p).differentiableAt)
    (differentiable_uprightLine _) (by norm_num) one_pos
    (fun s => by simp [squeeze, uprightLine]; ring)
    (fun s => by simp [(hasFDerivAt_squeeze top _).fderiv, squeezeL_apply]) (by norm_num) h X

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The part in the slab of ribbons along the axis of the column. -/
theorem sep_axis_figure {ν : ℝ → ℝ × ℝ × ℝ} {σ σ' : ℝ} {X X' : C} {I J I' J' : Set ℝ}
    (hI : I ∩ Ioo (-1) 2 = I') (hJ : J ∩ Ioo (-1) 2 = J') :
    {z ∈ (curveFigureOn I (uprightLine (1 / 2)) ν σ X ⊔
        curveFigureOn J (uprightLine (1 / 2)) ν σ' X').1 | z.1 ∈ columnSlab} =
      (curveFigureOn I' (uprightLine (1 / 2)) ν σ X ⊔
        curveFigureOn J' (uprightLine (1 / 2)) ν σ' X').1 := by
  simp only [Prod.fst_sup, sup_eq_union, ← hI, ← hJ, ← curveFigureOn_sep_columnSlab]
  ext z
  simp [or_and_right]

/-- **A coupon in the lower half of the column.** -/
theorem columnFigure_lower_coupon {a b : C × Bool}
    (f : RibbonDiagramB.obj (FreeMonoidalCategory.of a) ⟶
      RibbonDiagramB.obj (FreeMonoidalCategory.of b)) :
    columnFigure ((RibbonDiagramB.coupon (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of b)
        f).comp (RibbonDiagramB.id (FreeMonoidalCategory.of b))) =
      curveFigureOn (Ioc (-1) (1 / 6)) (uprightLine (1 / 2)) (fun _ => (1, 0, 0)) (outward a.2)
          a.1 ⊔
        curveFigureOn (Ico (1 / 3) 2) (uprightLine (1 / 2)) (fun _ => (1, 0, 0)) (outward b.2)
          b.1 ⊔
        (∅, {(unitSquare.domRestrict (squeeze false ∘ RibbonDiagramB.square),
          Arrow.mk ((RibbonDiagramB.rowIso (FreeMonoidalCategory.of a)).hom ≫ f ≫
            (RibbonDiagramB.rowIso (FreeMonoidalCategory.of b)).inv))}) := by
  have iv : ∀ {k m l r l' r' : ℝ}, 0 < k → k * l + m = l' → k * r + m = r' →
      (fun s => k * s + m) ⁻¹' Icc l' r' = Icc l r := fun hk hl hr => by
    subst hl hr
    ext s
    simp [hk]
  have hcomp : ∀ {P Q R : FreeMonoidalCategory (C × Bool)} (S : RibbonDiagramB C P Q)
      (T : RibbonDiagramB C Q R),
      (S.comp T).figure = S.figure.map (squeeze false) ⊔ T.figure.map (squeeze true) :=
    fun _ _ => rfl
  simp only [columnFigure, hcomp, figure_coupon_point, show ∀ X, (RibbonDiagramB.id X).figure =
      (RibbonDiagramB.boundary (C := C) X).cylinder from fun _ => rfl,
    cylinder_point_eq_curveFigure, Figure.map_sup]
  rw [uprightLine_map_shift (-1) (J := Icc (-1) 0) (iv one_pos (by ring) (by ring)),
    uprightLine_map_shift 1 (J := Icc 1 2) (iv one_pos (by ring) (by ring)),
    uprightLine_map_squeeze false (J := Icc 0 (1 / 6))
      (iv (by norm_num) (by simp [level]) (by norm_num [level])),
    uprightLine_map_squeeze false (J := Icc (1 / 3) (1 / 2))
      (iv (by norm_num) (by norm_num [level]) (by norm_num [level])),
    uprightLine_map_squeeze true (J := Icc (1 / 2) 1)
      (iv (by norm_num) (by norm_num [level]) (by norm_num [level]))]
  rw [figureMap_single_coupon]
  refine Prod.ext ?_ ?_
  swap
  · simp only [Prod.snd_sup, curveFigureOn_snd, sup_eq_union, empty_union, union_empty]
    rfl
  refine Eq.trans ?_ ((sep_axis_figure (I := Icc (-1) 0 ∪ Icc 0 (1 / 6))
    (J := Icc (1 / 3) (1 / 2) ∪ Icc (1 / 2) 1 ∪ Icc 1 2) ?_ ?_).trans
      (union_empty _).symm)
  · refine congrArg (fun S : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) =>
      {z ∈ S | z.1 ∈ columnSlab}) ?_
    simp only [curveFigureOn_union, Prod.fst_sup, sup_eq_union, union_empty]
    ac_rfl
  · ext s
    simp only [mem_inter_iff, mem_union, mem_Icc, mem_Ioo, mem_Ioc]
    constructor
    · rintro ⟨h | h, h'⟩ <;> constructor <;> linarith [h.1, h.2, h'.1]
    · intro h
      refine ⟨?_, h.1, by linarith [h.2]⟩
      rcases le_total s 0 with h0 | h0
      exacts [Or.inl ⟨h.1.le, h0⟩, Or.inr ⟨h0, h.2⟩]
  · rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
      Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
    ext s
    simp only [mem_inter_iff, mem_Icc, mem_Ioo, mem_Ico]
    exact ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, by linarith [h.1], h.2⟩⟩

/-- **A coupon in the upper half of the column.** -/
theorem columnFigure_upper_coupon {a b : C × Bool}
    (f : RibbonDiagramB.obj (FreeMonoidalCategory.of a) ⟶
      RibbonDiagramB.obj (FreeMonoidalCategory.of b)) :
    columnFigure ((RibbonDiagramB.id (FreeMonoidalCategory.of a)).comp
        (RibbonDiagramB.coupon (FreeMonoidalCategory.of a) (FreeMonoidalCategory.of b) f)) =
      curveFigureOn (Ioc (-1) (2 / 3)) (uprightLine (1 / 2)) (fun _ => (1, 0, 0)) (outward a.2)
          a.1 ⊔
        curveFigureOn (Ico (5 / 6) 2) (uprightLine (1 / 2)) (fun _ => (1, 0, 0)) (outward b.2)
          b.1 ⊔
        (∅, {(unitSquare.domRestrict (squeeze true ∘ RibbonDiagramB.square),
          Arrow.mk ((RibbonDiagramB.rowIso (FreeMonoidalCategory.of a)).hom ≫ f ≫
            (RibbonDiagramB.rowIso (FreeMonoidalCategory.of b)).inv))}) := by
  have iv : ∀ {k m l r l' r' : ℝ}, 0 < k → k * l + m = l' → k * r + m = r' →
      (fun s => k * s + m) ⁻¹' Icc l' r' = Icc l r := fun hk hl hr => by
    subst hl hr
    ext s
    simp [hk]
  have hcomp : ∀ {P Q R : FreeMonoidalCategory (C × Bool)} (S : RibbonDiagramB C P Q)
      (T : RibbonDiagramB C Q R),
      (S.comp T).figure = S.figure.map (squeeze false) ⊔ T.figure.map (squeeze true) :=
    fun _ _ => rfl
  simp only [columnFigure, hcomp, figure_coupon_point, show ∀ X, (RibbonDiagramB.id X).figure =
      (RibbonDiagramB.boundary (C := C) X).cylinder from fun _ => rfl,
    cylinder_point_eq_curveFigure, Figure.map_sup]
  rw [uprightLine_map_shift (-1) (J := Icc (-1) 0) (iv one_pos (by ring) (by ring)),
    uprightLine_map_shift 1 (J := Icc 1 2) (iv one_pos (by ring) (by ring)),
    uprightLine_map_squeeze false (J := Icc 0 (1 / 2))
      (iv (by norm_num) (by simp [level]) (by norm_num [level])),
    uprightLine_map_squeeze true (J := Icc (1 / 2) (2 / 3))
      (iv (by norm_num) (by norm_num [level]) (by norm_num [level])),
    uprightLine_map_squeeze true (J := Icc (5 / 6) 1)
      (iv (by norm_num) (by norm_num [level]) (by norm_num [level]))]
  rw [figureMap_single_coupon]
  refine Prod.ext ?_ ?_
  swap
  · simp only [Prod.snd_sup, curveFigureOn_snd, sup_eq_union, empty_union, union_empty]
    rfl
  refine Eq.trans ?_ ((sep_axis_figure (I := Icc (-1) 0 ∪ Icc 0 (1 / 2) ∪ Icc (1 / 2) (2 / 3))
    (J := Icc (5 / 6) 1 ∪ Icc 1 2) ?_ ?_).trans (union_empty _).symm)
  · refine congrArg (fun S : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) =>
      {z ∈ S | z.1 ∈ columnSlab}) ?_
    simp only [curveFigureOn_union, Prod.fst_sup, sup_eq_union, union_empty]
    ac_rfl
  · rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
      Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
    ext s
    simp only [mem_inter_iff, mem_Icc, mem_Ioo, mem_Ioc]
    exact ⟨fun h => ⟨h.2.1, h.1.2⟩, fun h => ⟨⟨h.1.le, h.2⟩, h.1, by linarith [h.2]⟩⟩
  · rw [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]
    ext s
    simp only [mem_inter_iff, mem_Icc, mem_Ioo, mem_Ico]
    exact ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, by linarith [h.1], h.2⟩⟩

end Pieces

section Picture

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {Θ Θ' : ℝ → ℂ → ℂ}

/-- The three legs in the slab of the first ball. -/
def legFigures (V X X' : C) : Figure C :=
  curveFigureOn (Icc (7 / 12) 2) (legPath 0) (fun _ => (1, 0, 0)) 1 V ⊔
    curveFigureOn (Icc (7 / 12) (25 / 12)) (legPath 1) (fun _ => (1, 0, 0)) 1 X ⊔
    curveFigureOn (Icc (7 / 12) (11 / 6)) (legPath 2) (fun _ => (1, 0, 0)) 1 X'

/-- The three legs in the slab of the second ball. -/
def colegFigures (V Y Y' : C) : Figure C :=
  curveFigureOn (Ioc (-1) (1 / 3)) (colegPath 0) (fun _ => (1, 0, 0)) 1 V ⊔
    curveFigureOn (Icc (-(13 / 12)) (1 / 3)) (colegPath 1) (fun _ => (1, 0, 0)) 1 Y ⊔
    curveFigureOn (Icc (-(5 / 6)) (1 / 3)) (colegPath 2) (fun _ => (1, 0, 0)) 1 Y'

/-- **The picture by legs and coupons.** -/
theorem hopfFigure_eq_legs (hΘ : Manifold.IsSupportedFamily holeSquare Θ)
    (hΘ' : Manifold.IsSupportedFamily holeSquare Θ') {B B' : Boundary C} {V X X' Y Y' : C}
    {Da : Diagram (Boundary.empty : Boundary C) B} {Db : Diagram B' (Boundary.empty : Boundary C)}
    (u : RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) ⟶
      RibbonDiagramB.obj (wordRow [V, X, X']))
    (hDa : Da.figure = (ballExpr (RibbonDiagramB.coupon FreeMonoidalCategory.unit _ u)
      (RibbonDiagramB.id (wordRow [V, X, X']))).figure)
    (φ : RibbonDiagramB.obj (wordRow [V, Y, Y']) ⟶
      RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)))
    (hDb : Db.figure =
      (RibbonDiagramB.coupon (wordRow [V, Y, Y']) FreeMonoidalCategory.unit φ).figure)
    (f : RibbonDiagramB.obj (FreeMonoidalCategory.of (X', true)) ⟶
      RibbonDiagramB.obj (FreeMonoidalCategory.of (X, false)))
    (g : RibbonDiagramB.obj (FreeMonoidalCategory.of (Y, false)) ⟶
      RibbonDiagramB.obj (FreeMonoidalCategory.of (Y', true))) :
    hopfFigure Θ Θ' Da Db V
        ((RibbonDiagramB.coupon (FreeMonoidalCategory.of (X', true))
          (FreeMonoidalCategory.of (X, false)) f).comp
            (RibbonDiagramB.id (FreeMonoidalCategory.of (X, false))))
        ((RibbonDiagramB.id (FreeMonoidalCategory.of (Y, false))).comp
          (RibbonDiagramB.coupon (FreeMonoidalCategory.of (Y, false))
            (FreeMonoidalCategory.of (Y', true)) g)) =
      Figure.image (𝓡 3) (hopfChart Θ) (legFigures V X X' ⊔
          (∅, {(unitSquare.domRestrict (heightMap cubeHeight ∘ RibbonDiagramB.square),
            Arrow.mk ((RibbonDiagramB.rowIso FreeMonoidalCategory.unit).hom ≫ u ≫
              (RibbonDiagramB.rowIso (wordRow [V, X, X'])).inv))})) ⊔
        Figure.image (𝓡 3) hopfColumn
          (∅, {(unitSquare.domRestrict (squeeze false ∘ RibbonDiagramB.square),
            Arrow.mk ((RibbonDiagramB.rowIso (FreeMonoidalCategory.of (X', true))).hom ≫ f ≫
              (RibbonDiagramB.rowIso (FreeMonoidalCategory.of (X, false))).inv))}) ⊔
      (Figure.image (𝓡 3) (hopfCochart Θ') (colegFigures V Y Y' ⊔
          (∅, {(unitSquare.domRestrict RibbonDiagramB.square,
            Arrow.mk ((RibbonDiagramB.rowIso (wordRow [V, Y, Y'])).hom ≫ φ ≫
              (RibbonDiagramB.rowIso FreeMonoidalCategory.unit).inv))})) ⊔
        Figure.image (𝓡 3) hopfCocolumn
          (∅, {(unitSquare.domRestrict (squeeze true ∘ RibbonDiagramB.square),
            Arrow.mk ((RibbonDiagramB.rowIso (FreeMonoidalCategory.of (Y, false))).hom ≫ g ≫
              (RibbonDiagramB.rowIso (FreeMonoidalCategory.of (Y', true))).inv))})) := by
  have hmem : ∀ z ∈ Icc (-1 : ℝ) 2, uprightLine (1 / 2) z ∈ column := fun z hz =>
    ⟨⟨⟨by norm_num [uprightLine], by norm_num [uprightLine]⟩,
      by norm_num [uprightLine], by norm_num [uprightLine]⟩, hz⟩
  have hc : ∀ z ∈ Icc (-1 : ℝ) 2, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) hopfColumn
      (uprightLine (1 / 2) z) := fun z hz =>
    (isLocalDiffeomorphAt_hopfColumn (hmem z hz)).mdifferentiableAt (by simp)
  have hc' : ∀ z ∈ Icc (-1 : ℝ) 2, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) hopfCocolumn
      (uprightLine (1 / 2) z) := fun z hz =>
    (isLocalDiffeomorphAt_hopfCocolumn (hmem z hz)).mdifferentiableAt (by simp)
  have hge : ∀ (k : ℕ) (t : ℝ), 11 / 18 < t → legPath k =ᶠ[𝓝 t] uprightLine (holePlace k) :=
    fun k t ht => (lt_mem_nhds ht).mono fun r hr => legPath_of_ge k hr.le
  have hle : ∀ (k : ℕ) (t : ℝ), t < 1 / 9 → colegPath k =ᶠ[𝓝 t] uprightLine (holePlace k) :=
    fun k t ht => (gt_mem_nhds ht).mono fun r hr => colegPath_of_le k hr.le
  have e1 := fun X : C => image_uprightLine_affineRead (chart := hopfChart Θ) (σ := -1)
    (b := -2) (I := Ioc (5 / 4) (25 / 12)) (J := Ico (1 / 3) 2) (by norm_num) (by norm_num)
    (by ext; simp only [mem_preimage, mem_Ico, mem_Ioc]; constructor <;> intro h <;>
      constructor <;> linarith [h.1, h.2])
    (fun t ht => hge 1 t (by linarith [ht.1]))
    (fun t ht => eventually_hopfColumn_read_one hΘ (by linarith [ht.1]))
    (fun z hz => hc z ⟨by linarith [hz.1], hz.2.le⟩) X
  have e2 := fun X : C => image_uprightLine_affineRead (chart := hopfChart Θ) (σ := 1)
    (b := 2) (I := Ioc (5 / 4) (11 / 6)) (J := Ioc (-1) (1 / 6)) (by norm_num) (by norm_num)
    (by ext; simp only [mem_preimage, mem_Ioc]; constructor <;> intro h <;>
      constructor <;> linarith [h.1, h.2])
    (fun t ht => hge 2 t (by linarith [ht.1]))
    (fun t ht => eventually_hopfColumn_read_two hΘ (by linarith [ht.1]))
    (fun z hz => hc z ⟨hz.1.le, by linarith [hz.2]⟩) X
  have e3 := fun X : C => image_uprightLine_affineRead (chart := hopfCochart Θ') (σ := -1)
    (b := -2) (I := Ico (-(13 / 12)) (-(1 / 4))) (J := Ioc (-1) (2 / 3)) (by norm_num)
    (by norm_num)
    (by ext; simp only [mem_preimage, mem_Ico, mem_Ioc]; constructor <;> intro h <;>
      constructor <;> linarith [h.1, h.2])
    (fun t ht => hle 1 t (by linarith [ht.2]))
    (fun t ht => eventually_hopfCocolumn_read
      (eventually_hopfColumn_read_one hΘ' (by linarith [ht.2])))
    (fun z hz => hc' z ⟨hz.1.le, by linarith [hz.2]⟩) X
  have e4 := fun X : C => image_uprightLine_affineRead (chart := hopfCochart Θ') (σ := 1)
    (b := 2) (I := Ico (-(5 / 6)) (-(1 / 4))) (J := Ico (5 / 6) 2) (by norm_num) (by norm_num)
    (by ext; simp only [mem_preimage, mem_Ico]; constructor <;> intro h <;>
      constructor <;> linarith [h.1, h.2])
    (fun t ht => hle 2 t (by linarith [ht.2]))
    (fun t ht => eventually_hopfCocolumn_read
      (eventually_hopfColumn_read_two hΘ' (by linarith [ht.2])))
    (fun z hz => hc' z ⟨by linarith [hz.1], hz.2.le⟩) X
  have ht : ∀ (k : ℕ) (I : Set ℝ) (A : C), (∀ t ∈ I, 11 / 18 < t) →
      ((trackFigure k I A, ∅) : Figure C) =
        curveFigureOn I (legPath k) (fun _ => (1, 0, 0)) 1 A := fun k I A h => by
    rw [trackFigure_eq_curveFigureOn]
    exact curveFigureOn_congr_germ _ _ _ fun t h' => (hge k t (h t h')).symm
  have ht' : ∀ (k : ℕ) (I : Set ℝ) (A : C), (∀ t ∈ I, t < 1 / 9) →
      ((trackFigure k I A, ∅) : Figure C) =
        curveFigureOn I (colegPath k) (fun _ => (1, 0, 0)) 1 A := fun k I A h => by
    rw [trackFigure_eq_curveFigureOn]
    exact curveFigureOn_congr_germ _ _ _ fun t h' => (hle k t (h t h')).symm
  have hsplit : ∀ S T U : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C),
      ((S ∪ T ∪ U, ∅) : Figure C) = (S, ∅) ⊔ (T, ∅) ⊔ (U, ∅) := fun S T U =>
    Prod.ext rfl (by simp)
  rw [hopfFigure, hDa, hDb, figure_ballExpr_coupon, figure_coupon_unit,
    columnFigure_lower_coupon, columnFigure_upper_coupon, hsplit, hsplit,
    ht 0 _ _ fun t h => by linarith [h.1], ht 1 _ _ fun t h => by linarith [h.1],
    ht 2 _ _ fun t h => by linarith [h.1], ht' 0 _ _ fun t h => by linarith [h.2],
    ht' 1 _ _ fun t h => by linarith [h.2], ht' 2 _ _ fun t h => by linarith [h.2]]
  simp only [legFigures, colegFigures, iSup_fin_three_figure, Figure.image_sup, outward,
    Bool.false_eq_true, if_false, if_true, e1, e2, e3, e4]
  rw [show Icc (7 / 12 : ℝ) 2 = Icc (7 / 12) 1 ∪ Ioc 1 2 by
      rw [Icc_union_Ioc_eq_Icc (by norm_num) (by norm_num)],
    show Icc (7 / 12 : ℝ) (25 / 12) = Icc (7 / 12) 1 ∪ Ioc 1 (5 / 4) ∪ Ioc (5 / 4) (25 / 12) by
      rw [Icc_union_Ioc_eq_Icc (by norm_num) (by norm_num),
        Icc_union_Ioc_eq_Icc (by norm_num) (by norm_num)],
    show Icc (7 / 12 : ℝ) (11 / 6) = Icc (7 / 12) 1 ∪ Ioc 1 (5 / 4) ∪ Ioc (5 / 4) (11 / 6) by
      rw [Icc_union_Ioc_eq_Icc (by norm_num) (by norm_num),
        Icc_union_Ioc_eq_Icc (by norm_num) (by norm_num)],
    show Ioc (-1 : ℝ) (1 / 3) = Ioo (-1) 0 ∪ Icc 0 (1 / 3) by
      rw [Ioo_union_Icc_eq_Ioc (by norm_num) (by norm_num)],
    show Icc (-(13 / 12) : ℝ) (1 / 3) =
        Ico (-(13 / 12)) (-(1 / 4)) ∪ Ico (-(1 / 4)) 0 ∪ Icc 0 (1 / 3) by
      rw [Ico_union_Ico_eq_Ico (by norm_num) (by norm_num),
        Ico_union_Icc_eq_Icc (by norm_num) (by norm_num)],
    show Icc (-(5 / 6) : ℝ) (1 / 3) =
        Ico (-(5 / 6)) (-(1 / 4)) ∪ Ico (-(1 / 4)) 0 ∪ Icc 0 (1 / 3) by
      rw [Ico_union_Ico_eq_Ico (by norm_num) (by norm_num),
        Ico_union_Icc_eq_Icc (by norm_num) (by norm_num)]]
  simp only [curveFigureOn_union, Figure.image_sup, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.val_zero, Fin.val_one, Fin.val_two]
  ac_rfl

end Picture

end BordismPresentation.ModularFunctor

end
