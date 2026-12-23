/-
The knotted part of an arc for twist spinning as a long knot.
-/
import Canon.Bridge.Proofs.Knot.Link
import Canon.Bridge.Proofs.Knot.LongKnot.ArcExtension
import Canon.Bridge.Proofs.Knot.LongKnot.Closure
import Canon.Bridge.Proofs.Knot.LongKnot.PlanarUnknot
import Canon.Bridge.Proofs.Knot.LongKnot.WindowReparam
import Canon.Other.Proofs.Lemmas.Knot.DiffeoIsotopy
import Canon.SurfaceKnot.TwistSpin
import Canon.Lemmas.SurfaceKnot.TwistSpun.ProfileExists

/-!
# The knotted part of an arc as a long knot

Read about the centre of the ball, the knotted part of an arc for twist spinning continues along
the axis to a long knot of radius below one, and the knot of the arc is this long knot tied into an
unknot. Long knots that are isotopic as long knots have knotted parts that differ by diffeomorphisms
supported in the ball.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function Metric Real
open Canon (AmbientIsotopy CircleReparam)
open Canon.Tie

namespace SurfaceKnot

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A knot that is a long knot about the centre between the poles and is planar and outside the
ball elsewhere is that long knot tied into an unknot. -/
theorem exists_isTie_of_axial {ℓ : ℝ → E} {R : ℝ} (hℓ : IsLongKnot R ℓ) (hR : R < 1)
    {M : Canon.Knot} (hin : ∀ s, |s| ≤ 1 / 12 → M.curve (1 / 4 + s) = twistCentre + ℓ (12 * s))
    (hout : ∀ t, 1 / 12 ≤ |Canon.Knot.offset (1 / 4) t| →
      M.curve t ∉ ball twistCentre 1 ∧ M.curve t 1 = 0) :
    ∃ (P : Canon.Knot) (χ : AmbientIsotopy), P.1.IsUnknot ∧ IsTie P χ (1 / 4) ℓ M := by
  -- the knot with the straight segment in place of the knotted part
  have hseg : ∀ s : ℝ, |s| < 1 / 12 → twistCentre + axis (12 * s) ∈ ball twistCentre 1 :=
    fun s hs => by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_axis, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 12)]
      linarith
  obtain ⟨w', hw', hw⟩ : ∃ w' < 1 / 12, ∀ s, w' ≤ |s| → |s| ≤ 1 / 12 →
      twistCentre + axis (12 * s) = M.curve (1 / 4 + s) := by
    refine ⟨R / 12, by linarith, fun s hs hs' => ?_⟩
    rw [hin s hs', hℓ.eq_axis]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
    linarith
  obtain ⟨P, hP⟩ := Canon.Knot.exists_replace (K := M) (t₀ := 1 / 4)
    (g := fun s => twistCentre + axis (12 * s))
    (contDiff_const.add (contDiff_axis.comp (contDiff_const.mul contDiff_id))) hw' (by norm_num)
    hw
    (fun s _ => by
      rw [deriv_const_add, deriv_comp_mul_left]
      exact smul_ne_zero (by norm_num) (deriv_axis_ne_zero _))
    (fun a b _ _ e => by
      have := axis_injective (add_left_cancel e)
      linarith)
    (fun s t hs e => by
      by_contra hne
      exact (hout t (not_lt.1 hne)).1 (e ▸ hseg s hs))
  have hPun : P.1.IsUnknot := Canon.Knot.isUnknot_of_vertical fun t => by
    rw [hP, Canon.Knot.replaceFun]
    split_ifs with h
    · simp [twistCentre, axis]
    · exact (hout t (not_lt.1 h)).2
  obtain ⟨l, hl⟩ := (AmbientIsotopy.isLinearlyReached_of_det_pos
    (A := (12 : ℝ) • (1 : E →L[ℝ] E))
    (by simp [ContinuousLinearMap.det])).exists_ambientIsotopy
  set χ := l.trans (.translation twistCentre) with hχ
  have hχ1 : ∀ x, χ.toFun 1 x = twistCentre + (12 : ℝ) • x := fun x => by
    show (AmbientIsotopy.translation _).toFun 1 (l.toFun 1 x) = _
    rw [AmbientIsotopy.translation_toFun_one, hl, add_comm]
    simp
  set W := (R + 1) / 24 with hW
  have hW1 : W < 1 / 12 := by rw [hW]; linarith
  have hclear : IsClear P χ (1 / 4) W :=
    { pos := by have := hℓ.radius_pos; rw [hW]; linarith
      le_half := by linarith
      eq_curve := fun s hs => by
        rw [hχ1, smul_axis, hP, Canon.Knot.replaceFun_of_mem (by norm_num) 0
          (by simpa using hs.trans_lt hW1)]
        simp
      eq_offset := fun x t hx e => by
        rw [hχ1, hP, Canon.Knot.replaceFun] at e
        have hball' : twistCentre + (12 : ℝ) • x ∈ ball twistCentre 1 := by
          rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos (by norm_num : (0 : ℝ) < 12)]
          linarith
        split_ifs at e with h
        · have := add_left_cancel e
          rw [← smul_axis] at this
          exact (smul_right_injective E (by norm_num : (12 : ℝ) ≠ 0) this).symm
        · exact absurd (e ▸ hball') (hout t (not_lt.1 h)).1 }
  refine ⟨P, χ, hPun,
    ⟨W, 1 / 12, R, hclear, hℓ, by norm_num, by rw [hW]; linarith, funext fun t => ?_⟩⟩
  rw [tieFun, Canon.Knot.replaceFun, hP, Canon.Knot.replaceFun]
  set o := Canon.Knot.offset (1 / 4) t
  have hMo : |o| ≤ 1 / 12 → M.curve t = twistCentre + ℓ (12 * o) := fun ho => by
    rw [← hin o ho, M.curve_add_offset]
  split_ifs with h h'
  · rw [hχ1, smul_smul, hMo (by linarith)]
    norm_num [show o / (1 / 12) = 12 * o by ring]
  · rw [hMo h'.le, hℓ.eq_axis]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
    linarith [not_lt.1 h]
  · rfl

namespace TwistSpinArc

variable (c : TwistSpinArc)

/-- Between the poles, in turns, the knot is in the ball. -/
theorem periodOne_mem_ball {t : ℝ} (ht : t ∈ Ioo (1 / 6 : ℝ) (1 / 3)) :
    c.knot.toPeriodOneKnot.curve t ∈ ball twistCentre 1 := by
  refine c.mem_ball _ ⟨?_, ?_⟩ <;> nlinarith [ht.1, ht.2, pi_pos]

/-- Away from the window between the poles the knot is outside the ball and in the plane
`y = 0`. -/
theorem periodOne_outside {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t ∉ Ioo (1 / 6 : ℝ) (1 / 3)) :
    c.knot.toPeriodOneKnot.curve t ∉ ball twistCentre 1 ∧
      c.knot.toPeriodOneKnot.curve t 1 = 0 := by
  have h2 : 2 * π * t ∈ Icc (0 : ℝ) (2 * π) \ Ioo (π / 3) (2 * π / 3) :=
    ⟨⟨by nlinarith [ht.1, pi_pos], by nlinarith [ht.2, pi_pos]⟩,
      fun h => ht' ⟨by nlinarith [h.1, pi_pos], by nlinarith [h.2, pi_pos]⟩⟩
  refine ⟨fun hb => ?_, c.planar _ h2⟩
  rcases le_or_gt (2 * π * t) π with h | h
  · exact c.not_mem_ball _ ⟨⟨h2.1.1, h⟩, h2.2⟩ hb
  · have hneg : c.knot 0 (2 * π * t) 2 ≤ 0 := by
      rcases eq_or_lt_of_le h2.1.2 with e | e
      · have h0 : ∀ᶠ s in 𝓝[<] (2 * π), c.knot 0 s 2 ≤ 0 := by
          filter_upwards [Ioo_mem_nhdsLT (show π < 2 * π by linarith [pi_pos])] with s hs
          exact (c.closing_neg s hs).le
        rw [e]
        exact le_of_tendsto ((((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
          (c.knot.contDiff 0).continuous).tendsto _).mono_left nhdsWithin_le_nhds) h0
      · exact (c.closing_neg _ ⟨h, e⟩).le
    have h1 := (PiLp.norm_apply_le (c.knot 0 (2 * π * t) - twistCentre) 2).trans_lt
      (mem_ball_iff_norm.1 hb)
    simp [twistCentre] at h1
    linarith [(abs_lt.1 h1).1]

/-- Near a pole the knot runs along the axis forwards. -/
theorem periodOne_axial {e : ℝ} (he : e = 1 / 6 ∨ e = 1 / 3) :
    c.knot.toPeriodOneKnot.curve e 0 = 12 * (e - 1 / 4) ∧
      (∀ᶠ t in 𝓝 e, c.knot.toPeriodOneKnot.curve t 1 = 0 ∧
        c.knot.toPeriodOneKnot.curve t 2 = 2) ∧
      0 < deriv (fun t => c.knot.toPeriodOneKnot.curve t 0) e := by
  set K := c.knot.toPeriodOneKnot
  have hKs := K.contDiff_curve
  have hx : K.curve e 0 = 12 * (e - 1 / 4) := by
    rcases he with rfl | rfl <;> simp only [K, Knot.Link.toPeriodOneKnot_curve]
    · rw [show 2 * π * (1 / 6) = π / 3 by ring, c.pole_neg]; norm_num
    · rw [show 2 * π * (1 / 3) = 2 * π / 3 by ring, c.pole_pos]; norm_num
  have hax : ∀ᶠ t in 𝓝 e, K.curve t 1 = 0 ∧ K.curve t 2 = 2 := by
    have := c.axial (2 * π * e) (by
      rcases he with rfl | rfl
      · exact Or.inl (by ring)
      · exact Or.inr (show 2 * π * (1 / 3) = 2 * π / 3 by ring))
    exact ((continuous_const.mul continuous_id).tendsto e).eventually this
  refine ⟨hx, hax, ?_⟩
  have hd := (hKs.differentiable (by simp) e).hasDerivAt
  have hd' : ∀ i : Fin 3, HasDerivAt (fun s => K.curve s i) (deriv K.curve e i) e := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt e hd
  rw [(hd' 0).deriv]
  have h0 : deriv K.curve e 0 ≠ 0 := fun h => K.deriv_curve_ne_zero e <| by
    ext i
    fin_cases i
    · exact h
    · simpa using (hd' 1).unique ((hasDerivAt_const e (0 : ℝ)).congr_of_eventuallyEq
        (hax.mono fun t ht => ht.1))
    · simpa using (hd' 2).unique ((hasDerivAt_const e (2 : ℝ)).congr_of_eventuallyEq
        (hax.mono fun t ht => ht.2))
  have hb : ∀ t, K.curve t ∈ ball twistCentre 1 → |K.curve t 0| ≤ 1 := fun t ht => by
    simpa [twistCentre] using (PiLp.norm_apply_le (K.curve t - twistCentre) 0).trans
      (mem_ball_iff_norm.1 ht).le
  refine lt_of_le_of_ne ?_ h0.symm
  rcases he with rfl | rfl
  · refine deriv_nonneg_of_eventually_right (hd' 0) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 6 by norm_num)] with t ht
    have h := c.periodOne_mem_ball (t := 1 / 6 + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [hx]
    linarith [(abs_le.1 (hb _ h)).1]
  · refine deriv_nonneg_of_eventually_left (hd' 0) ?_
    filter_upwards [Ioo_mem_nhdsLT (show (-(1 / 6) : ℝ) < 0 by norm_num)] with t ht
    have h := c.periodOne_mem_ball (t := 1 / 3 + t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [hx]
    linarith [(abs_le.1 (hb _ h)).2]

/-- The knot of the arc in a parameter that runs along the axis at unit speed, twelve times
slowed, near the poles; the window between the poles is kept. -/
theorem exists_straightened : ∃ M : Canon.Knot,
    M.1.IsIsotopic c.knot.toPeriodOneKnot.1 ∧
    M.curve '' Icc (1 / 6) (1 / 3) = c.knot 0 '' Icc (π / 3) (2 * π / 3) ∧
    (∀ s, |s| = 1 / 12 →
      ∀ᶠ y in 𝓝 s, M.curve (1 / 4 + y) = twistCentre + axis (12 * y)) ∧
    (∀ s, |s| < 1 / 12 → M.curve (1 / 4 + s) ∈ ball twistCentre 1) ∧
    ∀ t, 1 / 12 ≤ |Canon.Knot.offset (1 / 4) t| →
      M.curve t ∉ ball twistCentre 1 ∧ M.curve t 1 = 0 := by
  set K := c.knot.toPeriodOneKnot with hK
  set X : ℝ → ℝ := fun t => 1 / 4 + K.curve t 0 / 12 with hX
  have hXs : ContDiff ℝ ∞ X :=
    contDiff_const.add ((contDiff_euclidean.1 K.contDiff_curve 0).div_const _)
  have hX0 : ∀ e : ℝ, e = 1 / 6 ∨ e = 1 / 3 → X e = e ∧ 0 < deriv X e := fun e he => by
    obtain ⟨h1, -, h3⟩ := c.periodOne_axial he
    refine ⟨by simp only [hX, h1, hK]; ring, ?_⟩
    rw [hX, deriv_const_add, deriv_div_const]
    exact div_pos h3 (by norm_num)
  obtain ⟨φ, hφs, hφd, hφ₀, hφ₁⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_between
    (show (1 / 6 : ℝ) < 1 / 3 by norm_num) (ψ₀ := X) (ψ₁ := X)
    (Eventually.of_forall fun t => hXs.contDiffAt) (Eventually.of_forall fun t => hXs.contDiffAt)
    (by rw [(hX0 _ (.inl rfl)).1, (hX0 _ (.inr rfl)).1]; norm_num)
    (hX0 _ (.inl rfl)).2 (hX0 _ (.inr rfl)).2
  have e₀ : φ (1 / 6) = 1 / 6 := hφ₀.eq_of_nhds.trans (hX0 _ (.inl rfl)).1
  have e₁ : φ (1 / 3) = 1 / 3 := hφ₁.eq_of_nhds.trans (hX0 _ (.inr rfl)).1
  obtain ⟨η, hη, hηφ⟩ : ∃ η ∈ Ioo (0 : ℝ) (1 / 12), φ (1 / 3 + η) < φ (1 / 6 - η) + 1 := by
    have hc : Continuous fun η => φ (1 / 3 + η) - φ (1 / 6 - η) :=
      (hφs.continuous.comp (continuous_const_add _)).sub
        (hφs.continuous.comp (continuous_const.sub continuous_id))
    have hlt : ∀ᶠ η in 𝓝[>] (0 : ℝ), φ (1 / 3 + η) - φ (1 / 6 - η) < 1 :=
      nhdsWithin_le_nhds ((hc.tendsto 0).eventually (eventually_lt_nhds (by simp only [add_zero, sub_zero, e₀, e₁]; norm_num)))
    obtain ⟨η, h1, h2⟩ :=
      (hlt.and (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 12 by norm_num))).exists
    exact ⟨η, h2, by linarith⟩
  obtain ⟨h, hh⟩ := CircleReparam.exists_eq_on hφs hφd (a := 1 / 6 - η) (b := 1 / 3 + η)
    (by linarith [hη.1]) (by linarith [hη.2]) hηφ
  set g := h.symm
  have hgh : ∀ y, h.toFun (g.toFun y) = y := h.toFun_symm
  have hm := h.strictMono
  have h6 : g.toFun (1 / 6) = 1 / 6 := hm.injective <| by
    rw [hgh, hh _ ⟨by linarith [hη.1], by linarith [hη.1]⟩, e₀]
  have h3 : g.toFun (1 / 3) = 1 / 3 := hm.injective <| by
    rw [hgh, hh _ ⟨by linarith [hη.1], by linarith [hη.1]⟩, e₁]
  have hgm := g.strictMono
  refine ⟨K.reparam g, (K.isIsotopic_reparam g).symm, ?_, ?_, ?_, fun t ht => ?_⟩
  · have hg : g.toFun '' Icc (1 / 6) (1 / 3) = Icc (1 / 6) (1 / 3) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨t, ht, rfl⟩
        exact ⟨h6 ▸ hgm.monotone ht.1, h3 ▸ hgm.monotone ht.2⟩
      · have := intermediate_value_Icc (show (1 / 6 : ℝ) ≤ 1 / 3 by norm_num)
          g.smooth.continuous.continuousOn
        rwa [h6, h3] at this
    have h2 : (fun t => 2 * π * t) '' Icc (1 / 6) (1 / 3) = Icc (π / 3) (2 * π / 3) := by
      rw [image_mul_left_Icc (by positivity) (by norm_num)]
      congr 1 <;> ring
    rw [show (K.reparam g).curve = K.curve ∘ g.toFun from funext fun t => by simp [Canon.Knot.reparam_curve],
      image_comp, hg, ← h2, image_image]
    rfl
  · intro s hs
    set e := 1 / 4 + s with he'
    have he : e = 1 / 6 ∨ e = 1 / 3 := by
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 12) |>.1 hs with rfl | rfl
      · right; rw [he']; norm_num
      · left; rw [he']; norm_num
    obtain ⟨-, hax, -⟩ := c.periodOne_axial he
    have hge : g.toFun e = e := by rcases he with h' | h' <;> rw [h'] <;> assumption
    have hφe : φ =ᶠ[𝓝 e] X := by rcases he with h' | h' <;> rw [h'] <;> assumption
    have hI : Icc (1 / 6 - η) (1 / 3 + η) ∈ 𝓝 e := by
      refine Icc_mem_nhds ?_ ?_ <;> rcases he with h' | h' <;> linarith [hη.1]
    have ht : Tendsto (fun y => g.toFun (1 / 4 + y)) (𝓝 s) (𝓝 e) := by
      have := (g.smooth.continuous.comp (continuous_const_add (1 / 4))).tendsto s
      simp only [Function.comp_def, ← he', hge] at this
      exact this
    filter_upwards [ht.eventually (hφe.and (hax.and (eventually_mem_set.2 hI)))] with y hy
    obtain ⟨hy1, ⟨hy2, hy3⟩, hy4⟩ := hy
    rw [Canon.Knot.reparam_curve]
    have hyh := (hh _ hy4).symm.trans (hgh _)
    rw [hy1] at hyh
    simp only [hX] at hyh
    rw [← hK] at hy2 hy3
    generalize K.curve (g.toFun (1 / 4 + y)) = z at hy2 hy3 hyh ⊢
    ext i
    fin_cases i <;> simp [twistCentre, axis, hy2, hy3]
    linarith
  · intro s hs
    rw [Canon.Knot.reparam_curve]
    exact c.periodOne_mem_ball
      ⟨h6 ▸ hgm (by linarith [(abs_lt.1 hs).1]), h3 ▸ hgm (by linarith [(abs_lt.1 hs).2])⟩
  · set o := Canon.Knot.offset (1 / 4) t
    rw [← (K.reparam g).curve_add_offset (1 / 4) t, Canon.Knot.reparam_curve]
    have ho := abs_le.1 (Canon.Knot.abs_offset_le (1 / 4) t)
    have hper : ∀ x, K.curve (x + 1) = K.curve x := K.periodic_curve
    have hlow : g.toFun (1 / 3) - 1 ≤ g.toFun (1 / 4 + o) := by
      have := g.map_add_one (1 / 4 + o)
      linarith [hgm.monotone (show (1 / 3 : ℝ) ≤ 1 / 4 + o + 1 by linarith)]
    have hhigh : g.toFun (1 / 4 + o) ≤ g.toFun (1 / 6) + 1 := by
      rw [← g.map_add_one]; exact hgm.monotone (by linarith)
    rcases le_abs'.1 ht with h' | h'
    · have hle : g.toFun (1 / 4 + o) ≤ 1 / 6 := h6 ▸ hgm.monotone (by linarith)
      rcases le_or_gt 0 (g.toFun (1 / 4 + o)) with h0 | h0
      · exact c.periodOne_outside ⟨h0, by linarith⟩ fun hI => by linarith [hI.1]
      · rw [← hper]
        exact c.periodOne_outside ⟨by linarith, by linarith⟩ fun hI => by linarith [hI.2]
    · have hge : 1 / 3 ≤ g.toFun (1 / 4 + o) := h3 ▸ hgm.monotone (by linarith)
      rcases le_or_gt (g.toFun (1 / 4 + o)) 1 with h0 | h0
      · exact c.periodOne_outside ⟨by linarith, h0⟩ fun hI => by linarith [hI.2]
      · rw [← sub_add_cancel (g.toFun (1 / 4 + o)) 1, hper]
        exact c.periodOne_outside ⟨by linarith, by linarith⟩ fun hI => by linarith [hI.1]

/-- **The knotted part of an arc.** About the centre of the ball it continues along the axis to a
long knot of radius below one, and the knot of the arc is this long knot tied into an unknot. -/
theorem exists_longKnot : ∃ (ℓ : ℝ → E) (R : ℝ) (U : Canon.Knot) (χ : AmbientIsotopy) (t : ℝ)
    (M : Canon.Knot), IsLongKnot R ℓ ∧ R < 1 ∧ U.1.IsUnknot ∧ IsTie U χ t ℓ M ∧
      M.1.IsIsotopic c.knot.toPeriodOneKnot.1 ∧
      (fun v => twistCentre + ℓ v) '' Icc (-1) 1 = c.knot 0 '' Icc (π / 3) (2 * π / 3) := by
  obtain ⟨M, hM, himg, haxis, hball, hout⟩ := c.exists_straightened
  set α : ℝ → E := fun v => M.curve (1 / 4 + v / 12) - twistCentre with hα
  have hαs : ContDiff ℝ ∞ α := (M.contDiff_curve.comp
    (contDiff_const.add (contDiff_id.div_const _))).sub contDiff_const
  have hα1 : ∀ v, |v| = 1 → ∀ᶠ y in 𝓝 v, α y = axis y := fun v hv => by
    have := ((continuous_id.div_const (12 : ℝ)).tendsto v).eventually
      (haxis (v / 12) (by rw [abs_div, hv]; norm_num))
    refine this.mono fun y hy => ?_
    simp only [id] at hy
    rw [hα]
    simp only [hy, mul_div_cancel₀ y (by norm_num : (12 : ℝ) ≠ 0), add_sub_cancel_left]
  set ℓ : ℝ → E := fun v => if |v| ≤ 1 then α v else axis v with hℓ
  have hin : ∀ v, |v| < 1 → ‖ℓ v‖ < 1 := fun v hv => by
    have := hball (v / 12) (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12)]; linarith)
    rw [mem_ball_iff_norm] at this
    simpa [hℓ, hv.le, hα] using this
  have hloc : ∀ v, ℓ =ᶠ[𝓝 v] α ∨ ℓ =ᶠ[𝓝 v] axis := fun v => by
    rcases lt_trichotomy |v| 1 with h | h | h
    · refine Or.inl (((continuous_abs.tendsto v).eventually (eventually_lt_nhds h)).mono
        fun y hy => if_pos hy.le)
    · refine Or.inr ((hα1 v h).mono fun y hy => ?_)
      simp only [hℓ]
      split_ifs <;> [exact hy; rfl]
    · exact Or.inr (((continuous_abs.tendsto v).eventually (eventually_gt_nhds h)).mono
        fun y hy => if_neg hy.not_ge)
  have hαd : ∀ v, deriv α v ≠ 0 := fun v => by
    have h0 : HasDerivAt (fun y => M.curve (1 / 4 + y / 12))
        ((1 / 12 : ℝ) • deriv M.curve (1 / 4 + v / 12)) v :=
      (M.contDiff_curve.differentiable (by simp) (1 / 4 + v / 12)).hasDerivAt.scomp v
        (((hasDerivAt_id' v).div_const 12).const_add (1 / 4))
    have h1 : HasDerivAt α ((1 / 12 : ℝ) • deriv M.curve (1 / 4 + v / 12)) v :=
      h0.sub_const twistCentre
    rw [h1.deriv]
    exact smul_ne_zero (by norm_num) (M.deriv_curve_ne_zero _)
  obtain ⟨δ, hδ, hδax⟩ : ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ v, 1 - δ ≤ |v| → ℓ v = axis v := by
    obtain ⟨d₁, hd₁, h₁⟩ := Metric.eventually_nhds_iff.1 (hα1 1 abs_one)
    obtain ⟨d₂, hd₂, h₂⟩ := Metric.eventually_nhds_iff.1 (hα1 (-1) (by simp))
    refine ⟨min (min d₁ d₂) 1 / 2, ⟨by positivity, by linarith [min_le_right (min d₁ d₂) 1]⟩,
      fun v hv => ?_⟩
    simp only [hℓ]
    split_ifs with h
    · have := min_le_left (min d₁ d₂) 1
      have := min_le_left d₁ d₂
      have := min_le_right d₁ d₂
      rcases le_total 0 v with h0 | h0
      · rw [abs_of_nonneg h0] at hv h
        exact h₁ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      · rw [abs_of_nonpos h0] at hv h
        exact h₂ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    · rfl
  obtain ⟨R, hR, hRlong⟩ : ∃ R < 1, IsLongKnot R ℓ := by
    have hc : ContDiff ℝ ∞ ℓ := contDiff_iff_contDiffAt.2 fun v => (hloc v).elim
      hαs.contDiffAt.congr_of_eventuallyEq contDiff_axis.contDiffAt.congr_of_eventuallyEq
    obtain ⟨v₀, hv₀, hmax⟩ := (isCompact_Icc (a := δ - 1) (b := 1 - δ)).exists_isMaxOn
      (nonempty_Icc.2 (by linarith [hδ.2])) hc.continuous.norm.continuousOn
    have hC : ‖ℓ v₀‖ < 1 := hin v₀ (abs_lt.2 ⟨by linarith [hv₀.1, hδ.1], by linarith [hv₀.2, hδ.1]⟩)
    set C := max ‖ℓ v₀‖ (1 - δ)
    have hC1 : C < 1 := max_lt hC (by linarith [hδ.1])
    have hC0 : 0 ≤ C := le_max_of_le_left (norm_nonneg _)
    refine ⟨(C + 1) / 2, by linarith, hc,
      fun v => (hloc v).elim (fun e => e.deriv_eq ▸ hαd v)
        (fun e => e.deriv_eq ▸ deriv_axis_ne_zero v), fun a b hab => ?_, by linarith,
      fun v hv => hδax v (by linarith [le_max_right ‖ℓ v₀‖ (1 - δ)]), fun v hv => ?_⟩
    · rcases lt_or_ge |a| 1 with ha | ha <;> rcases lt_or_ge |b| 1 with hb | hb
      · simp only [hℓ, if_pos ha.le, if_pos hb.le, hα, sub_left_inj] at hab
        obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))
          (x := (1 / 4 + a / 12) - (1 / 4 + b / 12))).1
          (by rw [AddCircle.coe_sub, M.coe_eq_of_curve_eq hab, sub_self])
        simp only [zsmul_eq_mul, mul_one] at hn
        have h1 := abs_lt.1 ha
        have h2 := abs_lt.1 hb
        have a' : (-1 : ℤ) < n := by exact_mod_cast (show (-1 : ℝ) < n by linarith)
        have b' : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
        obtain rfl : n = 0 := by omega
        simp at hn
        linarith
      · have := hin a ha
        rw [hab, hδax b (by linarith [hδ.1]), norm_axis] at this
        linarith
      · have := hin b hb
        rw [← hab, hδax a (by linarith [hδ.1]), norm_axis] at this
        linarith
      · rw [hδax a (by linarith [hδ.1]), hδax b (by linarith [hδ.1])] at hab
        exact axis_injective hab
    · rcases le_or_gt |v| (1 - δ) with h | h
      · have := hmax (⟨by linarith [(abs_le.1 h).1], (abs_le.1 h).2⟩ : v ∈ Icc (δ - 1) (1 - δ))
        exact lt_of_le_of_lt (le_trans this (le_max_left _ (1 - δ))) (by linarith)
      · rw [hδax v h.le, norm_axis]
        exact hv
  obtain ⟨P, χ, hPun, htie⟩ := exists_isTie_of_axial hRlong hR (M := M) (fun s hs => by
    rw [hℓ]
    simp only [if_pos (show |12 * s| ≤ 1 by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12)]; linarith), hα,
      mul_div_cancel_left₀ s (by norm_num : (12 : ℝ) ≠ 0), add_sub_cancel]) hout
  refine ⟨ℓ, R, P, χ, 1 / 4, M, hRlong, hR, hPun, htie, hM, ?_⟩
  rw [← himg]
  have h12 : (fun v : ℝ => 1 / 4 + v / 12) '' Icc (-1) 1 = Icc (1 / 6) (1 / 3) := by
    rw [show (fun v : ℝ => 1 / 4 + v / 12) = fun v => (1 / 12) * v + 1 / 4 by funext v; ring,
      image_affine_Icc' (by norm_num)]
    norm_num
  rw [← h12, image_image]
  refine image_congr fun v hv => ?_
  simp [hℓ, abs_le.2 ⟨hv.1, hv.2⟩, hα]

end TwistSpinArc

/-- Isotopic long knots of radius below one differ in the ball by a family of diffeomorphisms
supported in it. -/
theorem exists_supportedFamily_of_isLongIsotopic {ℓ ℓ' : ℝ → E} {R R' : ℝ}
    (hR : IsLongKnot R ℓ) (hR' : IsLongKnot R' ℓ') (h1 : R < 1) (h1' : R' < 1)
    (h : IsLongIsotopic ℓ ℓ') :
    ∃ Θ : ℝ → E → E, Manifold.IsSupportedFamily (ball twistCentre 1) Θ ∧
      Θ 1 '' ((fun v => twistCentre + ℓ v) '' Icc (-1) 1) =
        (fun v => twistCentre + ℓ' v) '' Icc (-1) 1 := by
  obtain ⟨L, hL, hlong, rfl, rfl⟩ := h.within (hR.mono (le_max_left R R'))
    (hR'.mono (le_max_right R R'))
  obtain ⟨Θ, ⟨hs, h0, ⟨Θ', hs', hinv⟩, C, hC, hCO, hid⟩, hΘ⟩ :=
    Canon.exists_supportedFamily_of_arcs hL (a := -1) (b := 1)
      (fun s t _ => (hlong s).deriv_ne_zero t) (fun s => (hlong s).injective.injOn)
      (hlong 0).radius_pos (max_lt h1 h1') (fun s s' t _ hn => by
        have ht : max R R' ≤ |t| := le_of_not_gt fun hlt => ((hlong s).norm_lt t hlt).not_ge hn
        rw [(hlong s).eq_axis t ht, (hlong s').eq_axis t ht]) 1
  refine ⟨fun t x => twistCentre + Θ t (x - twistCentre),
    ⟨contDiff_const.add (hs.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))),
      fun x => by simp [h0], ⟨fun t x => twistCentre + Θ' t (x - twistCentre),
        contDiff_const.add (hs'.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))),
        fun t x => by simp [(hinv t _).1, (hinv t _).2]⟩,
      (twistCentre + ·) '' C, hC.image (continuous_const_add _), ?_, fun t x hx => ?_⟩, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    simpa [mem_ball_iff_norm] using hCO hy
  · simp only
    rw [hid t _ fun h => hx ⟨_, h, add_sub_cancel _ _⟩, add_sub_cancel]
  · rw [image_image]
    exact image_congr fun v hv => by simp [hΘ v hv]

end SurfaceKnot
