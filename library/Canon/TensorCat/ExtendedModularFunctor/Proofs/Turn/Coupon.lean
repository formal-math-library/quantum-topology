/-
The coupon on its line, turned round and carried onto the turned coupon.
-/
import Canon.Lemmas.RibbonGraph.Pushdown.PushMap
import Canon.Lemmas.RibbonGraph.RowSqueeze
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Turn.Pieces
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Turn.Rounding

/-!
# A coupon turned round, with the plain arc

A coupon `g : p ⟶ qᘁ` on one line, turned round about the first coordinate direction, is carried
by a diffeomorphism supported in the open cube onto the turning curve with the square of the
coupon between its turns.  The coupon is first squeezed into a small square, then the line is
moved onto the turning curve, and the small square is let grow there.

## Main definitions

* `BordismPresentation.ModularFunctor.turnRound`: the half turn about the first coordinate.

## Main results

* `BordismPresentation.ModularFunctor.exists_turned_plain`: the carrying diffeomorphism.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB RibbonDiagramB
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The half turn of the cube about the first coordinate direction. -/
def turnRound (z : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (z.1, 1 - z.2.1, 1 - z.2.2)

/-- The half turn is smooth. -/
theorem contDiff_turnRound : ContDiff ℝ ∞ turnRound := by
  unfold turnRound
  fun_prop

/-- A squeeze of the height followed by one of the second coordinate. -/
private def doubleSqueeze (r : ℝ) (a b c : ℝ × ℝ × ℝ) (s s' : ℝ) (z : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  squeezeSecond r a b c s' (squeezeHeight r a b c s z)

/-- The double squeeze is a diffeomorphism supported in the widened box. -/
private theorem exists_doubleSqueeze {r : ℝ} (hr : 0 < r) {a b c : ℝ × ℝ × ℝ} {s s' : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) (hs' : s' ∈ Ico (0 : ℝ) 1) (h2 : a.2.1 ≤ c.2.1 ∧ c.2.1 ≤ b.2.1)
    (h3 : a.2.2 ≤ c.2.2 ∧ c.2.2 ≤ b.2.2) :
    ∃ φ : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ),
      ⇑φ = doubleSqueeze r a b c s s' ∧
      (∀ x, 0 < det3 (fderiv ℝ φ x (1, 0, 0)) (fderiv ℝ φ x (0, 1, 0))
        (fderiv ℝ φ x (0, 0, 1))) ∧
      ∀ x, x ∉ Icc (a.1 - r) (b.1 + r) ×ˢ Icc (a.2.1 - r) (b.2.1 + r) ×ˢ
        Icc (a.2.2 - r) (b.2.2 + r) → φ x = x := by
  have d1 : Differentiable ℝ (squeezeHeight r a b c s) :=
    contDiff_squeezeHeight.differentiable (by simp)
  have d2 : Differentiable ℝ (squeezeSecond r a b c s') :=
    contDiff_squeezeSecond.differentiable (by simp)
  have hd : ∀ x, 0 < det3 (fderiv ℝ (doubleSqueeze r a b c s s') x (1, 0, 0))
      (fderiv ℝ (doubleSqueeze r a b c s s') x (0, 1, 0))
      (fderiv ℝ (doubleSqueeze r a b c s s') x (0, 0, 1)) := fun x =>
    Pushdown.det3_fderiv_comp_pos d2 d1 x (det3_squeezeHeight_pos hr hs h3 x)
      (det3_squeezeSecond_pos hr hs' h2 _)
  have hfix : ∀ x, x ∉ Icc (a.1 - r) (b.1 + r) ×ˢ Icc (a.2.1 - r) (b.2.1 + r) ×ˢ
      Icc (a.2.2 - r) (b.2.2 + r) → doubleSqueeze r a b c s s' x = x := fun x hx => by
    simp only [mem_prod, mem_Icc, not_and_or, not_le] at hx
    rcases hx with h | h | h <;>
      simp [doubleSqueeze, squeezeSecond, squeezeHeight, squeezeLine,
        plateau_eq_zero hr (h.imp le_of_lt le_of_lt)]
  obtain ⟨φ, hφ⟩ := exists_diffeomorph_of_det3_pos
    (contDiff_squeezeSecond.comp contDiff_squeezeHeight :
      ContDiff ℝ ∞ (doubleSqueeze r a b c s s'))
    ((squeezeSecond_injective hr hs' h2).comp (squeezeHeight_injective hr hs h3)) hd
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) hfix
  exact ⟨φ, hφ, hφ ▸ hd, hφ ▸ hfix⟩

/-- Inside the box in the first two coordinates and the squeezed height, the double squeeze is
affine. -/
private theorem doubleSqueeze_of_mem {r : ℝ} (hr : 0 < r) {a b c z : ℝ × ℝ × ℝ} {s s' : ℝ}
    (hx : z.1 ∈ Icc a.1 b.1) (hy : z.2.1 ∈ Icc a.2.1 b.2.1) (ht : z.2.2 ∈ Icc a.2.2 b.2.2)
    (ht' : c.2.2 + (1 - s) * (z.2.2 - c.2.2) ∈ Icc a.2.2 b.2.2) :
    doubleSqueeze r a b c s s' z = (z.1, c.2.1 + (1 - s') * (z.2.1 - c.2.1),
      c.2.2 + (1 - s) * (z.2.2 - c.2.2)) := by
  simp [doubleSqueeze, squeezeHeight, squeezeSecond, plateau_eq_one hr hx.1 hx.2,
    plateau_eq_one hr hy.1 hy.2, squeezeLine_eq hr ht.1 ht.2, plateau_eq_one hr ht'.1 ht'.2,
    squeezeLine_eq hr hy.1 hy.2]

/-- The inverse of an orientation preserving diffeomorphism keeps the orientation. -/
private theorem det3_symm_pos
    (φ : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ))
    (h : ∀ x, 0 < det3 (fderiv ℝ φ x (1, 0, 0)) (fderiv ℝ φ x (0, 1, 0))
      (fderiv ℝ φ x (0, 0, 1))) (x : ℝ × ℝ × ℝ) :
    0 < det3 (fderiv ℝ φ.symm x (1, 0, 0)) (fderiv ℝ φ.symm x (0, 1, 0))
      (fderiv ℝ φ.symm x (0, 0, 1)) := by
  have hd : Differentiable ℝ φ := φ.contMDiff.contDiff.differentiable (by simp)
  have hd' : Differentiable ℝ φ.symm := φ.symm.contMDiff.contDiff.differentiable (by simp)
  have e := ((hd (φ.symm x)).hasFDerivAt.comp x (hd' x).hasFDerivAt).fderiv
  rw [show φ ∘ φ.symm = id from funext φ.apply_symm_apply, fderiv_id] at e
  have hd1 := congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ =>
    det3 (L (1, 0, 0)) (L (0, 1, 0)) (L (0, 0, 1))) e
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_id',
    id_eq] at hd1
  rw [det3_map, show det3 (1, 0, 0) (0, 1, 0) (0, 0, 1) = 1 by simp [det3]] at hd1
  exact pos_of_mul_pos_right (hd1 ▸ one_pos) (h _).le

/-- The squeeze of the coupon into the small square. -/
private def shrink (ε : ℝ) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  doubleSqueeze (1 / 8) (1 / 4, 1 / 4, 1 / 3) (3 / 4, 3 / 4, 2 / 3) (1 / 2, 1 / 2, 1 / 2)
    (1 - ε) (1 - ε)

/-- The squeeze of the heights on the line. -/
private def shrinkTime (ε : ℝ) : ℝ → ℝ :=
  squeezeLine (1 / 8) (1 / 3) (2 / 3) (1 / 2) (1 - ε)

/-- The squeeze of the square between the turns into the image of the small square. -/
private def shrinkTurned (ε : ℝ) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  doubleSqueeze (1 / 64) (1 / 4, 9 / 16, 9 / 32) (3 / 4, 11 / 16, 11 / 32)
    (1 / 2, 5 / 8, 5 / 16) (1 - 8 * ε) (1 - 4 * ε)

/-- The squeeze of the parameters of the turning curve. -/
private def shrinkParam (ε v : ℝ) : ℝ :=
  9 / 8 - squeezeLine (1 / 64) (9 / 32) (11 / 32) (5 / 16) (1 - 8 * ε) (9 / 8 - v)

/-- Near the plane of the centres the first squeeze keeps the first coordinate. -/
private theorem keepsFst_doubleSqueeze {r : ℝ} (hr : 0 < r) {a b c z : ℝ × ℝ × ℝ} {s s' : ℝ}
    (ha : a.1 < z.1) (hb : z.1 < b.1) : KeepsFst (doubleSqueeze r a b c s s') z := by
  filter_upwards [Ioo_mem_nhds ha hb] with x hx
  simp [doubleSqueeze, squeezeHeight, squeezeSecond, plateau_eq_one hr hx.1.le hx.2.le,
    plateau_eq_one hr ha.le hb.le]

/-- The squeeze on the line. -/
private theorem shrink_line (ε t : ℝ) :
    shrink ε (centreLine t) = centreLine (shrinkTime ε t) := by
  simp only [shrink, doubleSqueeze, squeezeHeight, squeezeSecond, centreLine, shrinkTime,
    plateau_eq_one (show (0 : ℝ) < 1 / 8 by norm_num) (show (1 / 4 : ℝ) ≤ 1 / 2 by norm_num)
      (show (1 / 2 : ℝ) ≤ 3 / 4 by norm_num), squeezeLine, sub_self, mul_zero, sub_zero, mul_one]

/-- Above and below the coupon the squeeze of the square between the turns runs along the
turning curve. -/
private theorem shrinkTurned_curve {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) (1 / 64)) (v : ℝ) :
    shrinkTurned ε (turnCurve v) = turnCurve (shrinkParam ε v) := by
  have hr : (0 : ℝ) < 1 / 64 := by norm_num
  have hx : plateau (1 / 64) (1 / 4) (3 / 4) (1 / 2) = 1 :=
    plateau_eq_one hr (by norm_num) (by norm_num)
  have hw0 : 0 ≤ 1 - 8 * ε := by linarith [hε.2]
  have hmono := strictMono_squeezeLine (a := 9 / 32) (b := 11 / 32) (c := 5 / 16)
    hr (by norm_num) (by norm_num) hw0 (by linarith [hε.1] : 1 - 8 * ε < 1)
  by_cases hv : 49 / 64 < v ∧ v < 55 / 64
  · have hw : shrinkParam ε v ∈ Icc (49 / 64 : ℝ) (55 / 64) := by
      have e1 := hmono.monotone (show 17 / 64 ≤ 9 / 8 - v by linarith [hv.2])
      have e2 := hmono.monotone (show 9 / 8 - v ≤ 23 / 64 by linarith [hv.1])
      rw [squeezeLine_eq_self (t := 17 / 64) hr (Or.inl (by norm_num))] at e1
      rw [squeezeLine_eq_self (t := 23 / 64) hr (Or.inr (by norm_num))] at e2
      simp only [shrinkParam, mem_Icc]
      constructor <;> linarith
    rw [turnCurve_middle ⟨by linarith [hv.1], by linarith [hv.2]⟩,
      turnCurve_middle ⟨by linarith [hw.1], by linarith [hw.2]⟩,
      turnStep_of_le (by linarith [hv.1]), turnStep_of_le (by linarith [hw.1])]
    have hy : plateau (1 / 64) (9 / 16) (11 / 16) (5 / 8) = 1 :=
      plateau_eq_one hr (by norm_num) (by norm_num)
    simp only [shrinkTurned, doubleSqueeze, squeezeHeight, squeezeSecond, hx, hy, shrinkParam,
      squeezeLine, zero_div, sub_zero, sub_self, mul_zero, mul_one, sub_sub_cancel]
  have hv' : v ≤ 49 / 64 ∨ 55 / 64 ≤ v := by
    rw [not_and_or, not_lt, not_lt] at hv
    exact hv
  have e : shrinkParam ε v = v := by
    rw [shrinkParam, squeezeLine_eq_self hr (hv'.elim (fun h => Or.inr (by linarith))
      fun h => Or.inl (by linarith))]
    ring
  rw [e]
  have key : ((turnCurve v).2.1 ≤ 9 / 16 - 1 / 64 ∨ 11 / 16 + 1 / 64 ≤ (turnCurve v).2.1) ∨
      ((turnCurve v).2.2 ≤ 9 / 32 - 1 / 64 ∨ 11 / 32 + 1 / 64 ≤ (turnCurve v).2.2) := by
    rcases le_total v (1 / 2) with h1 | h1
    · rw [turnCurve_first h1]
      rcases le_or_gt v (17 / 64) with h | h
      · exact Or.inr (Or.inl (by norm_num; linarith))
      rcases le_or_gt (23 / 64) v with h' | h'
      · exact Or.inr (Or.inr (by norm_num; linarith))
      refine Or.inl (Or.inl ?_)
      rw [turnStep_of_ge (by linarith), turnStep_of_le (s := 8 * v - 3) (by linarith)]
      norm_num
    rcases le_total v (5 / 8) with h2 | h2
    · have := arcHeight_nonneg (s := 8 * v - 4) ⟨by linarith, by linarith⟩
      rw [turnCurve_upper ⟨h1, h2⟩]
      exact Or.inr (Or.inr (by norm_num; linarith))
    rcases le_total v (7 / 8) with h3 | h3
    · rw [turnCurve_middle ⟨h2, h3⟩]
      exact Or.inr (hv'.elim (fun h => Or.inr (by norm_num; linarith))
        fun h => Or.inl (by norm_num; linarith))
    rcases le_total v 1 with h4 | h4
    · have := arcHeight_nonneg (s := 8 * v - 7) ⟨by linarith, by linarith⟩
      rw [turnCurve_lower ⟨h3, h4⟩]
      exact Or.inr (Or.inl (by norm_num; linarith))
    rw [turnCurve_last h4]
    rcases le_or_gt v (65 / 64) with h | h
    · exact Or.inr (Or.inl (by norm_num; linarith))
    rcases le_or_gt (71 / 64) v with h' | h'
    · exact Or.inr (Or.inr (by norm_num; linarith))
    refine Or.inl (Or.inr ?_)
    rw [turnStep_of_le (s := 8 * v - 11) (by linarith),
      turnStep_of_le (s := 8 * v - 9) (by linarith)]
    norm_num
  rcases key with h | h <;>
    simp only [shrinkTurned, doubleSqueeze, squeezeHeight, squeezeSecond, squeezeLine,
      plateau_eq_zero hr h, mul_zero, zero_mul, sub_zero]

/-- Near the line the motion ends on the turning curve. -/
private theorem turnMotion_one_line (x t : ℝ) :
    turnMotion 1 (x, 1 / 2, t) = (x, (turnCurve (turnTime t)).2) := by
  simp [turnMotion, turnShear, stagePlace, stageHeight, turnCurve]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The square of the coupon after it is shrunk and turned round. -/
private def smallSquare {q p : C} (g : p ⟶ qᘁ) (ε : ℝ) : Figure C :=
  (∅, {(fun z : unitSquare => ((1 / 2 : ℝ), 5 / 8 + ε * ((z : ℝ × ℝ).1 / 2 - 1 / 4),
      5 / 16 + ε * ((z : ℝ × ℝ).2 / 3 - 1 / 6)),
    Arrow.mk ((rowIso (FreeMonoidalCategory.of (p, true))).hom ≫ g ≫
      (rowIso (FreeMonoidalCategory.of (q, false))).inv))})

/-- The coupon on its line, turned round. -/
private theorem map_turnRound_coupon {q p : C} (g : p ⟶ qᘁ) :
    (RibbonDiagramB.coupon (.of (p, true)) (.of (q, false)) g).figure.map turnRound =
      planeRibbon centreLine (Icc (2 / 3) 1) (-1) p ⊔ planeRibbon centreLine (Icc 0 (1 / 3)) 1 q ⊔
      (∅, {(fun z : unitSquare => ((1 / 2 : ℝ), 3 / 4 - (z : ℝ × ℝ).1 / 2,
          2 / 3 - (z : ℝ × ℝ).2 / 3),
        Arrow.mk ((rowIso (FreeMonoidalCategory.of (p, true))).hom ≫ g ≫
          (rowIso (FreeMonoidalCategory.of (q, false))).inv))}) := by
  simp only [RibbonDiagramB.figure, places, ends, List.zip_cons_cons, List.zip_nil_left,
    List.mem_singleton, iSup_iSup_eq_left, Figure.map_sup, legFigure_eq_planeRibbon,
    Block.app_one]
  refine congrArg₂ (· ⊔ ·) (congrArg₂ (· ⊔ ·) ?_ ?_) ?_
  · rw [map_planeRibbon (d := centreLine) (ψ := fun s => 1 - s / 3) (τ := -1)
      (J := Icc (2 / 3) 1) (contDiff_turnRound.differentiable (by simp))
      ((contDiff_leg false _).differentiable (by simp)) differentiable_centreLine (by fun_prop)
      one_pos (by norm_num) (fun s _ => by norm_num) ?_
      (fun s _ => Eventually.of_forall fun x => rfl) ?_]
    · simp [RibbonGraphB.outward]
    · intro s _
      simp [leg, turnRound, centreLine]
      norm_num
    · ext t
      exact ⟨by rintro ⟨s, hs, rfl⟩; constructor <;> linarith [hs.1, hs.2],
        fun h => ⟨3 * (1 - t), ⟨by linarith [h.2], by linarith [h.1]⟩, by ring⟩⟩
  · rw [map_planeRibbon (d := centreLine) (ψ := fun s => 1 / 3 - s / 3) (τ := -1)
      (J := Icc 0 (1 / 3)) (contDiff_turnRound.differentiable (by simp))
      ((contDiff_leg true _).differentiable (by simp)) differentiable_centreLine (by fun_prop)
      one_pos (by norm_num) (fun s _ => by norm_num) ?_
      (fun s _ => Eventually.of_forall fun x => rfl) ?_]
    · simp [RibbonGraphB.outward]
    · intro s _
      simp [leg, turnRound, centreLine]
      constructor <;> ring
    · ext t
      exact ⟨by rintro ⟨s, hs, rfl⟩; constructor <;> linarith [hs.1, hs.2],
        fun h => ⟨3 * (1 / 3 - t), ⟨by linarith [h.2], by linarith [h.1]⟩, by ring⟩⟩
  · refine Prod.ext (image_empty _) ((image_singleton ..).trans ?_)
    refine congrArg _ (Prod.ext (funext fun z => ?_) rfl)
    simp [turnRound, RibbonDiagramB.square, Function.comp_apply, Set.domRestrict_apply]
    constructor <;> ring

/-- The parts of the coupon after it is shrunk and turned round. -/
private def turnedParts {q p : C} (g : p ⟶ qᘁ) (ε : ℝ) : Figure C :=
  planeRibbon turnCurve (Icc 0 (13 / 16 - ε / 6)) 1 q ⊔
    planeRibbon turnCurve (Icc (13 / 16 + ε / 6) (7 / 4)) (-1) p ⊔ smallSquare g ε

/-- **The shrunk coupon is turned onto the turning curve.** -/
private theorem map_turning {q p : C} (g : p ⟶ qᘁ) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) (1 / 64))
    {Θ φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (dΘ : Differentiable ℝ Θ) (dφ : Differentiable ℝ φ)
    (hφ : φ = shrink ε) (hev : ∀ p ∈ ({1 / 2} : Set ℝ) ×ˢ ({1 / 2} : Set ℝ) ×ˢ Icc (0 : ℝ) 1 ∪
      middleSquare ε, Θ =ᶠ[𝓝 p] turnMotion 1) :
    ((RibbonDiagramB.coupon (.of (p, true)) (.of (q, false)) g).figure.map turnRound).map
      (Θ ∘ φ) = turnedParts g ε := by
  have hline : ∀ t ∈ Icc (0 : ℝ) 1, Θ (centreLine t) = turnCurve (turnTime t) ∧
      KeepsFst Θ (centreLine t) := by
    intro t ht
    have e := hev (centreLine t) (Or.inl ⟨rfl, rfl, ht⟩)
    refine ⟨e.self_of_nhds.trans ((turnMotion_one_line _ t).trans rfl), KeepsFst.congr ?_ e⟩
    exact Eventually.of_forall fun x => by
      show turnMotion 1 (x, 1 / 2, t) = (x, (turnMotion 1 (1 / 2, 1 / 2, t)).2)
      rw [turnMotion_one_line, turnMotion_one_line]
  have hr : (0 : ℝ) < 1 / 8 := by norm_num
  have hψ : ∀ t, 0 < deriv (shrinkTime ε) t := fun t =>
    deriv_squeezeLine_pos hr (by norm_num) (by norm_num) (by linarith [hε.2]) (by linarith [hε.1])
  have hψd : Differentiable ℝ (shrinkTime ε) := fun t =>
    differentiableAt_of_deriv_ne_zero (hψ t).ne'
  have hψ0 : shrinkTime ε 0 = 0 := squeezeLine_eq_self hr (Or.inl (by norm_num))
  have hψ1 : shrinkTime ε 1 = 1 := squeezeLine_eq_self hr (Or.inr (by norm_num))
  have hψa : shrinkTime ε (1 / 3) = 1 / 2 - ε / 6 := by
    rw [shrinkTime, squeezeLine_eq hr le_rfl (by norm_num)]; ring
  have hψb : shrinkTime ε (2 / 3) = 1 / 2 + ε / 6 := by
    rw [shrinkTime, squeezeLine_eq hr (by norm_num) le_rfl]; ring
  have hψm : ∀ t ∈ Icc (0 : ℝ) 1, shrinkTime ε t ∈ Icc (0 : ℝ) 1 := fun t ht => by
    have := (strictMono_of_deriv_pos hψ).monotone ht.1
    have := (strictMono_of_deriv_pos hψ).monotone ht.2
    exact ⟨by linarith, by linarith⟩
  -- the parts of the line become the parts of the turning curve
  have hrib : ∀ (X : C) (τ u w : ℝ), 0 ≤ u → u < w → w ≤ 1 →
      (planeRibbon centreLine (Icc u w) τ X).map (Θ ∘ φ) = planeRibbon turnCurve
        (Icc (turnTime (shrinkTime ε u)) (turnTime (shrinkTime ε w))) τ X := by
    intro X τ u w hu huw hw
    rw [map_planeRibbon (d := turnCurve) (ψ := turnTime ∘ shrinkTime ε) (τ := 1)
      (J := Icc (turnTime (shrinkTime ε u)) (turnTime (shrinkTime ε w))) (dΘ.comp dφ)
      differentiable_centreLine (contDiff_turnCurve.differentiable (by simp))
      ((contDiff_turnTime.differentiable (by simp)).comp hψd) huw (mul_one _)
      (fun s _ => by
        rw [one_mul, deriv_comp s (contDiff_turnTime.differentiable (by simp) _) (hψd s)]
        exact mul_pos (deriv_turnTime_pos _) (hψ s))
      (fun s hs => by
        show Θ (φ (centreLine s)) = _
        rw [hφ, shrink_line]
        exact (hline _ (hψm s ⟨hu.trans hs.1, hs.2.trans hw⟩)).1)
      (fun s hs => KeepsFst.comp
        (by
          rw [hφ, shrink_line]
          exact (hline _ (hψm s ⟨hu.trans hs.1, hs.2.trans hw⟩)).2)
        (hφ ▸ keepsFst_doubleSqueeze hr (by norm_num [centreLine]) (by norm_num [centreLine])))
      ?_, mul_one]
    exact (contDiff_turnTime.continuous.comp
      hψd.continuous).continuousOn.image_Icc_of_monotoneOn huw.le
      ((strictMono_turnTime.comp (strictMono_of_deriv_pos hψ)).monotone.monotoneOn _)
  rw [map_turnRound_coupon, Figure.map_sup, Figure.map_sup,
    hrib _ _ _ _ (by norm_num) (by norm_num) le_rfl,
    hrib _ _ _ _ le_rfl (by norm_num) (by norm_num), sup_comm (planeRibbon turnCurve _ (-1) p),
    hψ0, hψ1, hψa, hψb, turnTime_of_le (by norm_num), turnTime_of_ge (t := 1) (by norm_num),
    turnTime_middle ⟨by linarith [hε.2], by linarith [hε.1]⟩,
    turnTime_middle ⟨by linarith [hε.1], by linarith [hε.2]⟩, turnedParts]
  refine congrArg₂ (· ⊔ ·) (congrArg₂ (· ⊔ ·) (by ring_nf) (by ring_nf)) ?_
  refine Prod.ext (image_empty _) ((image_singleton ..).trans ?_)
  refine congrArg _ (Prod.ext (funext fun z => ?_) rfl)
  obtain ⟨⟨u, w⟩, hu, hw⟩ := z
  simp only [mem_Icc] at hu hw
  show Θ (φ (1 / 2, 3 / 4 - u / 2, 2 / 3 - w / 3)) = _
  have hz : φ ((1 / 2 : ℝ), 3 / 4 - u / 2, 2 / 3 - w / 3) =
      (1 / 2, 1 / 2 + ε * (1 / 4 - u / 2), 1 / 2 + ε * (1 / 6 - w / 3)) := by
    rw [hφ, shrink, doubleSqueeze_of_mem hr (by norm_num) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩ ⟨by nlinarith [hε.1, hε.2], by nlinarith [hε.1, hε.2]⟩]
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> ring
  rw [hz, (hev (1 / 2, 1 / 2 + ε * (1 / 4 - u / 2), 1 / 2 + ε * (1 / 6 - w / 3))
    (Or.inr ⟨rfl, ⟨by nlinarith [hε.1], by nlinarith [hε.1]⟩, by nlinarith [hε.1],
      by nlinarith [hε.1]⟩)).self_of_nhds,
    turnMotion_one_middle ⟨by nlinarith [hε.1, hε.2], by nlinarith [hε.1, hε.2]⟩]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> ring

/-- **The square between the turns is shrunk.** -/
private theorem map_shrinkTurned {q p : C} (g : p ⟶ qᘁ) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) (1 / 64))
    {σ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (dσ : Differentiable ℝ σ) (hσ : σ = shrinkTurned ε) :
    (turnedFigure g).map σ = turnedParts g ε := by
  have hr' : (0 : ℝ) < 1 / 64 := by norm_num
  have hχd : Differentiable ℝ (shrinkParam ε) := by
    have := (contDiff_squeezeLine (1 / 64) (9 / 32) (11 / 32) (5 / 16)).differentiable
      (n := ∞) (by simp)
    unfold shrinkParam
    fun_prop
  have hχ : ∀ v, 0 < deriv (shrinkParam ε) v := fun v => by
    have h := deriv_squeezeLine_pos (a := 9 / 32) (b := 11 / 32) (c := 5 / 16) hr'
      (t := 9 / 8 - v) (by norm_num) (by norm_num) (by linarith [hε.2] : 0 ≤ 1 - 8 * ε)
      (by linarith [hε.1])
    have e := ((differentiableAt_of_deriv_ne_zero h.ne').hasDerivAt.comp v
      ((hasDerivAt_id v).const_sub (9 / 8))).const_sub (9 / 8)
    rw [show deriv (shrinkParam ε) v = _ from e.deriv]
    linarith
  -- the parts of the turning curve are moved along it
  have hcur : ∀ (X : C) (τ u w : ℝ), u < w →
      (planeRibbon turnCurve (Icc u w) τ X).map σ = planeRibbon turnCurve
        (Icc (shrinkParam ε u) (shrinkParam ε w)) τ X := by
    intro X τ u w huw
    rw [map_planeRibbon (d := turnCurve) (ψ := shrinkParam ε) (τ := 1)
      (J := Icc (shrinkParam ε u) (shrinkParam ε w)) dσ
      (contDiff_turnCurve.differentiable (by simp)) (contDiff_turnCurve.differentiable (by simp))
      hχd huw (mul_one _) (fun s _ => by rw [one_mul]; exact hχ s)
      (fun s _ => by rw [hσ]; exact shrinkTurned_curve hε s)
      (fun s _ => hσ ▸ keepsFst_doubleSqueeze hr' (by norm_num [turnCurve])
        (by norm_num [turnCurve])) ?_, mul_one]
    exact hχd.continuous.continuousOn.image_Icc_of_monotoneOn huw.le
      ((strictMono_of_deriv_pos hχ).monotone.monotoneOn _)
  have hq : turnedFigure g = planeRibbon turnCurve (Icc 0 (19 / 24)) 1 q ⊔
      planeRibbon turnCurve (Icc (5 / 6) (7 / 4)) (-1) p ⊔ turnedSquare g := by
    rw [turnedFigure_eq, turnedRest, ← planeRibbon_Icc_sup turnCurve (a := 0) (b := 1 / 2)
      (d := 19 / 24) (by norm_num) (by norm_num) 1 q, ← planeRibbon_Icc_sup turnCurve
      (a := 1 / 2) (b := 5 / 8) (d := 19 / 24) (by norm_num) (by norm_num) 1 q]
    ac_rfl
  have s1 : shrinkParam ε 0 = 0 := by
    rw [shrinkParam, squeezeLine_eq_self hr' (Or.inr (by norm_num))]; ring
  have s2 : shrinkParam ε (7 / 4) = 7 / 4 := by
    rw [shrinkParam, squeezeLine_eq_self hr' (Or.inl (by norm_num))]; ring
  have s3 : shrinkParam ε (19 / 24) = 13 / 16 - ε / 6 := by
    rw [shrinkParam, squeezeLine_eq hr' (by norm_num) (by norm_num)]; ring
  have s4 : shrinkParam ε (5 / 6) = 13 / 16 + ε / 6 := by
    rw [shrinkParam, squeezeLine_eq hr' (by norm_num) (by norm_num)]; ring
  rw [hq, Figure.map_sup, Figure.map_sup, hcur _ _ _ _ (by norm_num), hcur _ _ _ _ (by norm_num),
    s1, s2, s3, s4, turnedParts]
  refine congrArg _ (Prod.ext (image_empty _) ((image_singleton ..).trans ?_))
  refine congrArg _ (Prod.ext (funext fun z => ?_) rfl)
  obtain ⟨⟨u, w⟩, hu, hw⟩ := z
  simp only [mem_Icc] at hu hw
  show σ (1 / 2, 9 / 16 + u / 8, 7 / 24 + w / 24) = _
  rw [hσ, shrinkTurned, doubleSqueeze_of_mem hr' (by norm_num) ⟨by linarith, by linarith⟩
    ⟨by linarith, by linarith⟩ ⟨by nlinarith [hε.1, hε.2], by nlinarith [hε.1, hε.2]⟩]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> ring

/-- **A coupon turned round is carried onto the turned coupon with the plain arc.** -/
theorem exists_turned_plain {q p : C} (g : p ⟶ qᘁ) :
    ∃ (Φ : (ℝ × ℝ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℝ × ℝ × ℝ), 𝓘(ℝ, ℝ × ℝ × ℝ)⟯ (ℝ × ℝ × ℝ))
      (K : Set (ℝ × ℝ × ℝ)), IsCompact K ∧ K ⊆ openCube ∧ (∀ x ∉ K, Φ x = x) ∧
        (∀ x, 0 < det3 (fderiv ℝ Φ x (1, 0, 0)) (fderiv ℝ Φ x (0, 1, 0))
          (fderiv ℝ Φ x (0, 0, 1))) ∧
        (((RibbonDiagramB.coupon (.of (p, true)) (.of (q, false)) g).figure.map turnRound).map Φ) =
          turnedFigure g := by
  obtain ⟨Θ, K, ε, hε, hK, hKo, hfix, hdet, hev⟩ := exists_turnRounding
  obtain ⟨φ, hφ, hφd, hφf⟩ := exists_doubleSqueeze (r := 1 / 8) (by norm_num)
    (a := (1 / 4, 1 / 4, 1 / 3)) (b := (3 / 4, 3 / 4, 2 / 3)) (c := (1 / 2, 1 / 2, 1 / 2))
    (s := 1 - ε) (s' := 1 - ε) ⟨by linarith [hε.2], by linarith [hε.1]⟩
    ⟨by linarith [hε.2], by linarith [hε.1]⟩ (by norm_num) (by norm_num)
  obtain ⟨σ, hσ, hσd, hσf⟩ := exists_doubleSqueeze (r := 1 / 64) (by norm_num)
    (a := (1 / 4, 9 / 16, 9 / 32)) (b := (3 / 4, 11 / 16, 11 / 32))
    (c := (1 / 2, 5 / 8, 5 / 16)) (s := 1 - 8 * ε) (s' := 1 - 4 * ε)
    ⟨by linarith [hε.2], by linarith [hε.1]⟩ ⟨by linarith [hε.2], by linarith [hε.1]⟩
    (by norm_num) (by norm_num)
  change ⇑φ = shrink ε at hφ
  change ⇑σ = shrinkTurned ε at hσ
  have dφ : Differentiable ℝ φ := φ.contMDiff.contDiff.differentiable (by simp)
  have dΘ : Differentiable ℝ Θ := Θ.contMDiff.contDiff.differentiable (by simp)
  have dσ : Differentiable ℝ σ := σ.contMDiff.contDiff.differentiable (by simp)
  have dσ' : Differentiable ℝ σ.symm := σ.symm.contMDiff.contDiff.differentiable (by simp)
  refine ⟨(φ.trans Θ).trans σ.symm, Icc (1 / 4 - 1 / 8) (3 / 4 + 1 / 8) ×ˢ
      Icc (1 / 4 - 1 / 8) (3 / 4 + 1 / 8) ×ˢ Icc (1 / 3 - 1 / 8) (2 / 3 + 1 / 8) ∪ K ∪
      Icc (1 / 4 - 1 / 64) (3 / 4 + 1 / 64) ×ˢ Icc (9 / 16 - 1 / 64) (11 / 16 + 1 / 64) ×ˢ
        Icc (9 / 32 - 1 / 64) (11 / 32 + 1 / 64),
    ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).union hK).union
      (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)), ?_, fun x hx => ?_, fun x => ?_, ?_⟩
  · refine union_subset (union_subset ?_ hKo) ?_ <;>
    · rintro z ⟨hz1, hz2, hz3⟩
      simp only [mem_Icc] at hz1 hz2 hz3
      exact ⟨⟨⟨by linarith [hz1.1], by linarith [hz1.2]⟩, by linarith [hz2.1], by linarith [hz2.2]⟩,
        by linarith [hz3.1], by linarith [hz3.2]⟩
  · simp only [mem_union, not_or] at hx
    show σ.symm (Θ (φ x)) = x
    rw [hφf x hx.1.1, hfix x hx.1.2]
    conv_lhs => rw [← hσf x hx.2, σ.symm_apply_apply]
  · exact Pushdown.det3_fderiv_comp_pos dσ' (dΘ.comp dφ) x
      (Pushdown.det3_fderiv_comp_pos dΘ dφ x (hφd x) (hdet _)) (det3_symm_pos σ hσd _)
  rw [show ⇑((φ.trans Θ).trans σ.symm) = σ.symm ∘ (Θ ∘ φ) from rfl,
    ← Figure.map_map (dΘ.comp dφ) dσ', map_turning g hε dΘ dφ hφ hev,
    ← map_shrinkTurned g hε dσ hσ, Figure.map_map dσ dσ',
    show σ.symm ∘ σ = _root_.id from funext σ.symm_apply_apply, Figure.map_id]

end BordismPresentation.ModularFunctor

end
