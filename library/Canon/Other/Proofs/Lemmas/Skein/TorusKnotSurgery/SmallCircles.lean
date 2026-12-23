import Canon.Other.Proofs.Lemmas.Skein.TorusKnotSurgery.PantsIdentity
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# The angle of a smooth map along small circles

Let `D` be a map of the plane that fixes the origin and is smooth near it, with a derivative of
positive determinant there. Along a small circle the angle of `D` makes one turn at a speed bounded
below, while the speed of any function smooth near the origin tends to zero with the circle. So a
combination of the two still increases.

## Main results

* `Canon.Skein.exists_smallCircle_angle`
-/

noncomputable section

open Real Set Function Filter ComplexConjugate
open Canon.LensGluing (phase)
open scoped Topology ContDiff Manifold

namespace Canon.Skein

/-- A real linear map of the plane in terms of multiplication and conjugation. -/
lemma exists_eq_mul_add_mul_conj (L : ℂ →L[ℝ] ℂ) :
    ∃ a b : ℂ, (∀ v, L v = a * v + b * conj v) ∧
      LinearMap.det L.toLinearMap = ‖a‖ ^ 2 - ‖b‖ ^ 2 := by
  refine ⟨(L 1 - Complex.I * L Complex.I) / 2, (L 1 + Complex.I * L Complex.I) / 2,
    fun v => ?_, ?_⟩
  · conv_lhs => rw [← Complex.re_add_im v, show ((v.re : ℂ)) = v.re • (1 : ℂ) by simp,
      show (v.im : ℂ) * Complex.I = v.im • Complex.I by simp, map_add, map_smul, map_smul]
    apply Complex.ext <;> simp <;> ring
  · rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two, Complex.sq_norm,
      Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr]
    ring

/-- For a linear map of the plane the area swept from the image of a vector to that of the vector
turned by a right angle is the determinant times the square of its length. -/
lemma im_conj_mul_apply_I_mul (L : ℂ →L[ℝ] ℂ) (w : ℂ) :
    (conj (L w) * L (Complex.I * w)).im = LinearMap.det L.toLinearMap * ‖w‖ ^ 2 := by
  obtain ⟨a, b, hL, hdet⟩ := exists_eq_mul_add_mul_conj L
  rw [hL, hL, hdet, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
    Complex.normSq_apply, Complex.normSq_apply]
  simp
  ring

/-- The point of the circle of radius `ε` at time `t`. -/
def circleAt (ε t : ℝ) : ℂ := (ε : ℂ) * SolidTorus.turn 1 t

/-- The circle is smooth. -/
lemma contDiff_circleAt (ε : ℝ) : ContDiff ℝ ∞ (circleAt ε) :=
  contDiff_const.mul (SolidTorus.contDiff_turn 1)

/-- The velocity of the circle. -/
lemma hasDerivAt_circleAt (ε t : ℝ) :
    HasDerivAt (circleAt ε) ((2 * π) • (Complex.I * circleAt ε t)) t := by
  refine ((SolidTorus.hasDerivAt_turn 1 t).const_mul (ε : ℂ)).congr_deriv ?_
  simp [circleAt, Complex.real_smul]
  ring

/-- The distance of the circle from the origin. -/
lemma norm_circleAt {ε : ℝ} (hε : 0 < ε) (t : ℝ) : ‖circleAt ε t‖ = ε := by
  simp [circleAt, SolidTorus.turn, Complex.norm_exp, abs_of_pos hε]

/-- Along small circles the angle of a map with positive derivative increases, also with a small
multiple of any functions smooth near the origin added. -/
theorem exists_smallCircle_angle {D : ℂ → ℂ} {f g : ℂ → ℝ}
    (hD : ∀ᶠ w in 𝓝 0, ContDiffAt ℝ ∞ D w) (hD0 : D 0 = 0)
    (hdet : 0 < LinearMap.det (fderiv ℝ D 0).toLinearMap)
    (hf : ∀ᶠ w in 𝓝 0, ContDiffAt ℝ ∞ f w) (hg : ∀ᶠ w in 𝓝 0, ContDiffAt ℝ ∞ g w) (α γ : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ A : ℝ → ℝ, ContDiff ℝ ∞ A ∧ (∀ t, A (t + 1) = A t + 2 * π) ∧
      ContDiff ℝ ∞ (f ∘ circleAt ε) ∧ ContDiff ℝ ∞ (g ∘ circleAt ε) ∧
      (∀ t, Circle.exp (A t) = phase (D (circleAt ε t))) ∧
      ∀ t, 0 < deriv A t + (α * deriv (g ∘ circleAt ε) t - γ * deriv (f ∘ circleAt ε) t) := by
  set L := fderiv ℝ D 0
  obtain ⟨a, b, hL, hdetab⟩ := exists_eq_mul_add_mul_conj L
  set δ := LinearMap.det L.toLinearMap
  have hba : ‖b‖ < ‖a‖ :=
    abs_norm b ▸ abs_norm a ▸ sq_lt_sq.1 (by linarith [hdet, hdetab])
  have ha : a ≠ 0 := norm_pos_iff.1 ((norm_nonneg b).trans_lt hba)
  set K := ‖L‖ + 1
  have hK : 0 < K := by positivity
  obtain ⟨η, hη, hη1, hηab, hηδ⟩ :
      ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ η < ‖a‖ - ‖b‖ ∧ 4 * K * η ≤ δ := by
    refine ⟨min 1 (min ((‖a‖ - ‖b‖) / 2) (δ / (4 * K))), ?_, min_le_left _ _, ?_, ?_⟩
    · exact lt_min one_pos (lt_min (by linarith) (by positivity))
    · exact (((min_le_right _ _).trans (min_le_left _ _))).trans_lt (by linarith)
    · have := (le_div_iff₀ (by positivity : 0 < 4 * K)).1
        ((min_le_right 1 (min ((‖a‖ - ‖b‖) / 2) (δ / (4 * K)))).trans (min_le_right _ _))
      linarith
  have hd0 : HasFDerivAt D L 0 := (hD.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  have h1 : ∀ᶠ w in 𝓝 0, ‖D w - L w‖ ≤ η * ‖w‖ := by
    simpa [hD0] using (hd0.isLittleO.def hη)
  have h2 : ∀ᶠ w in 𝓝 0, ‖fderiv ℝ D w - L‖ ≤ η := by
    have hc : ContinuousAt (fderiv ℝ D) 0 :=
      (hD.self_of_nhds.fderiv_right (m := ∞) (by simp)).continuousAt
    filter_upwards [Metric.tendsto_nhds.1 hc η hη] with w hw
    exact (dist_eq_norm (fderiv ℝ D w) L ▸ hw).le
  have hbd : ∀ {h : ℂ → ℝ}, (∀ᶠ w in 𝓝 0, ContDiffAt ℝ ∞ h w) →
      ∀ᶠ w in 𝓝 0, ‖fderiv ℝ h w‖ ≤ ‖fderiv ℝ h 0‖ + 1 := fun hh =>
    ((hh.self_of_nhds.fderiv_right (m := ∞) (by simp)).continuousAt.norm.eventually
      (eventually_lt_nhds (lt_add_one _))).mono fun _ => le_of_lt
  set Kf := ‖fderiv ℝ f 0‖ + 1
  set Kg := ‖fderiv ℝ g 0‖ + 1
  obtain ⟨r, hr, hall⟩ := Metric.eventually_nhds_iff.1
    ((hD.and (hf.and hg)).and ((h1.and h2).and ((hbd hf).and (hbd hg))))
  set c := 2 * π * (δ / 2) / K ^ 2
  have hc : 0 < c := by positivity
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < ε ∧ ε < r ∧ (|α| * Kg + |γ| * Kf) * (2 * π * ε) < c := by
    have : Tendsto (fun ε : ℝ => (|α| * Kg + |γ| * Kf) * (2 * π * ε)) (𝓝 0) (𝓝 0) :=
      (by fun_prop : Continuous _).tendsto' 0 0 (by simp)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds hr),
      nhdsWithin_le_nhds (this.eventually (eventually_lt_nhds hc))] with ε h h' h''
    exact ⟨h, h', h''⟩
  filter_upwards [hsmall] with ε ⟨hε, hεr, hεc⟩
  set w := circleAt ε
  have hw : ∀ t, ‖w t‖ = ε := norm_circleAt hε
  have hw0 : ∀ t, w t ≠ 0 := fun t => norm_pos_iff.1 (hw t ▸ hε)
  have H : ∀ t, _ := fun t => hall (y := w t) (by simpa [hw t] using hεr)
  -- the quotient stays in the right half plane
  set q : ℝ → ℂ := fun t => D (w t) / (a * w t)
  have hq : ∀ t, q t ∈ Complex.slitPlane := fun t => by
    obtain ⟨-, ⟨hd, -⟩, -⟩ := H t
    refine Complex.mem_slitPlane_iff.2 (.inl ?_)
    have hb : ‖q t - 1‖ < 1 := by
      rw [show q t - 1 = (D (w t) - L (w t) + b * conj (w t)) / (a * w t) by
        simp only [q]; rw [hL, div_sub_one (mul_ne_zero ha (hw0 t))]; ring, norm_div, norm_mul,
        div_lt_one (mul_pos (norm_pos_iff.2 ha) (hε.trans_eq (hw t).symm))]
      calc ‖D (w t) - L (w t) + b * conj (w t)‖
          ≤ η * ‖w t‖ + ‖b‖ * ‖w t‖ :=
            (norm_add_le _ _).trans (add_le_add hd (by rw [norm_mul, Complex.norm_conj]))
        _ < _ := by rw [← add_mul]; exact mul_lt_mul_of_pos_right (by linarith) (hw t ▸ hε)
    have := (abs_le.1 (Complex.abs_re_le_norm (q t - 1))).1
    simp at this
    linarith
  have hqs : ContDiff ℝ ∞ q := contDiff_iff_contDiffAt.2 fun t =>
    (((H t).1.1.comp t (contDiff_circleAt ε).contDiffAt).mul
      ((contDiffAt_const.mul (contDiff_circleAt ε).contDiffAt).inv
        (mul_ne_zero ha (hw0 t)))).congr_of_eventuallyEq
      (.of_forall fun x => div_eq_mul_inv _ _)
  set A : ℝ → ℝ := fun t => 2 * π * t + Complex.arg a + (Complex.log (q t)).im
  have hAs : ContDiff ℝ ∞ A :=
    ((contDiff_const.mul contDiff_id).add contDiff_const).add (contDiff_iff_contDiffAt.2 fun t =>
      Complex.imCLM.contDiff.contDiffAt.comp t
        (((Complex.contDiffAt_log (hq t)).restrict_scalars ℝ (n := ∞)).comp t hqs.contDiffAt))
  have hfc : ContDiff ℝ ∞ (f ∘ w) := contDiff_iff_contDiffAt.2 fun t =>
    (H t).1.2.1.comp t (contDiff_circleAt ε).contDiffAt
  have hgc : ContDiff ℝ ∞ (g ∘ w) := contDiff_iff_contDiffAt.2 fun t =>
    (H t).1.2.2.comp t (contDiff_circleAt ε).contDiffAt
  refine ⟨A, hAs, fun t => ?_, hfc, hgc, fun t => ?_, fun t => ?_⟩
  · simp only [A, q, w, circleAt, SolidTorus.turn_add_one]
    ring
  · have hq0 : q t ≠ 0 := fun h => Complex.slitPlane_ne_zero (hq t) h
    have e : D (w t) = ((‖a‖ * ε : ℝ) : ℂ) *
        ((Circle.exp (2 * π * t + Complex.arg a) : ℂ) * q t) := by
      rw [show ((‖a‖ * ε : ℝ) : ℂ) * ((Circle.exp (2 * π * t + Complex.arg a) : ℂ) * q t) =
        a * w t * q t by
          rw [Circle.exp_add, Circle.coe_mul, Circle.coe_exp, Circle.coe_exp]
          conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I a]
          simp only [w, circleAt, SolidTorus.turn]
          push_cast
          ring_nf, mul_div_cancel₀ _ (mul_ne_zero ha (hw0 t))]
    have hr : phase ((‖a‖ * ε : ℝ) : ℂ) = 1 := by
      simpa using LensGluing.phase_ofReal_mul (mul_pos (norm_pos_iff.2 ha) hε) 1
    rw [e, PantsCircle.phase_mul_of_ne_zero (Complex.ofReal_ne_zero.2
        (mul_pos (norm_pos_iff.2 ha) hε).ne') (mul_ne_zero (Circle.coe_ne_zero _) hq0), hr, one_mul,
      LensGluing.phase_mul _ hq0]
    simp only [A, Complex.log_im]
    rw [Circle.exp_add (2 * π * t + Complex.arg a)]
    rfl
  · obtain ⟨⟨hDw, hfw, hgw⟩, ⟨hd, hd'⟩, hf', hg'⟩ := H t
    set D' := fderiv ℝ D (w t)
    have hwd : HasDerivAt w ((2 * π) • (Complex.I * w t)) t := hasDerivAt_circleAt ε t
    have hqd : HasDerivAt q ((((2 * π) • D' (Complex.I * w t)) * (a * w t) -
        D (w t) * (a * ((2 * π) • (Complex.I * w t)))) / (a * w t) ^ 2) t := by
      refine HasDerivAt.div ?_ (hwd.const_mul a) (mul_ne_zero ha (hw0 t))
      exact ((hDw.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hwd).congr_deriv
        (map_smul D' _ _)
    have hDne : D (w t) ≠ 0 := fun h => Complex.slitPlane_ne_zero (hq t) (by simp [q, h])
    have hAd : HasDerivAt A (2 * π * ((D' (Complex.I * w t) / D (w t)).im)) t := by
      have h := (((hasDerivAt_id t).const_mul (2 * π)).add_const (Complex.arg a)).add
        (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hqd.clog_real (hq t)))
      refine h.congr_deriv ?_
      rw [mul_one, Complex.imCLM_apply]
      have e : ∀ x : ℂ, (((2 * π) • x) * (a * w t) -
          D (w t) * (a * ((2 * π) • (Complex.I * w t)))) / (a * w t) ^ 2 / q t =
          (2 * π) • (x / D (w t)) - (2 * π) • Complex.I := fun x => by
        simp only [q, Complex.real_smul]
        have := hw0 t
        field_simp
      rw [e]
      simp
    have hN : δ / 2 * ε ^ 2 ≤ (conj (D (w t)) * D' (Complex.I * w t)).im := by
      have h0 := im_conj_mul_apply_I_mul L (w t)
      have e : conj (D (w t)) * D' (Complex.I * w t) - conj (L (w t)) * L (Complex.I * w t) =
          conj (D (w t) - L (w t)) * D' (Complex.I * w t) +
            conj (L (w t)) * ((D' - L) (Complex.I * w t)) := by
        simp only [map_sub, sub_apply]
        ring
      have hI : ‖Complex.I * w t‖ = ε := by simp [hw t]
      have hb : ‖conj (D (w t)) * D' (Complex.I * w t) - conj (L (w t)) * L (Complex.I * w t)‖ ≤
          η * ε * (K * ε) + K * ε * (η * ε) := by
        rw [e]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
          rw [norm_mul, Complex.norm_conj]
        · refine mul_le_mul (hw t ▸ hd) ((D'.le_opNorm _).trans ?_) (norm_nonneg _) (by positivity)
          rw [hI]
          refine mul_le_mul_of_nonneg_right ?_ hε.le
          linarith [norm_le_norm_add_norm_sub' D' L]
        · refine mul_le_mul ((L.le_opNorm _).trans ?_) (((D' - L).le_opNorm _).trans ?_)
            (norm_nonneg _) (by positivity)
          · rw [hw t]; exact mul_le_mul_of_nonneg_right (by linarith) hε.le
          · rw [hI]; exact mul_le_mul_of_nonneg_right hd' hε.le
      have := (abs_le.1 ((Complex.abs_im_le_norm _).trans hb)).1
      rw [Complex.sub_im, h0, hw t] at this
      nlinarith [mul_le_mul_of_nonneg_right hηδ (sq_nonneg ε)]
    have hA : c ≤ deriv A t := by
      rw [hAd.deriv]
      have hle : ‖D (w t)‖ ≤ K * ε := by
        have := (norm_le_norm_add_norm_sub' (D (w t)) (L (w t))).trans
          (add_le_add (L.le_opNorm _) hd)
        rw [hw t] at this
        nlinarith
      rw [show D' (Complex.I * w t) / D (w t) =
        conj (D (w t)) * D' (Complex.I * w t) / ((‖D (w t)‖ ^ 2 : ℝ) : ℂ) by
          rw [Complex.ofReal_pow, ← Complex.conj_mul', mul_div_mul_left _ _
            ((map_ne_zero _).2 hDne)], Complex.div_ofReal_im]
      have hp := norm_pos_iff.2 hDne
      have hq' : δ / 2 / K ^ 2 ≤
          (conj (D (w t)) * D' (Complex.I * w t)).im / ‖D (w t)‖ ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc δ / 2 * ‖D (w t)‖ ^ 2 ≤ δ / 2 * (K * ε) ^ 2 := by
              gcongr
          _ = δ / 2 * ε ^ 2 * K ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hN (by positivity)
      calc c = 2 * π * (δ / 2 / K ^ 2) := by simp only [c]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hq' (by positivity)
    have hder : ∀ {h : ℂ → ℝ}, ContDiffAt ℝ ∞ h (w t) → ∀ {C : ℝ}, ‖fderiv ℝ h (w t)‖ ≤ C →
        |deriv (h ∘ w) t| ≤ C * (2 * π * ε) := fun {h} hh {C} hC => by
      have hd := (hh.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hwd
      rw [hd.deriv, ← Real.norm_eq_abs]
      refine (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hC (le_of_eq ?_) (norm_nonneg _) ((norm_nonneg _).trans hC))
      rw [norm_smul, Real.norm_of_nonneg two_pi_pos.le, norm_mul Complex.I, Complex.norm_I, one_mul,
        hw t]
    have e1 := hder hfw hf'
    have e2 := hder hgw hg'
    have := abs_le.1 ((abs_sub _ _).trans (add_le_add
      ((abs_mul α _).trans_le (mul_le_mul_of_nonneg_left e2 (abs_nonneg α)))
      ((abs_mul γ _).trans_le (mul_le_mul_of_nonneg_left e1 (abs_nonneg γ)))))
    linarith [this.1]

end Canon.Skein

end
