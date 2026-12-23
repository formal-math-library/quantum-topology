import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Estimate
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Expansion.Defs
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Extended

/-!
# The summands over the boxes obey the bound of the rate

The phase over a box times the two continued factors is, in the coordinates of the lattice and
with any real displacement of order `1/r`, holomorphic over the collar of the box and bounded
there by the exponential of the shifted rate, which is what the estimate of the sums needs.

## Main definitions

* `WRT.FigureEightAsymptotics.boxSummand`: the summand over a box.

## Main results

* `WRT.FigureEightAsymptotics.continuousOn_envelope_box`: continuity of the bound over a box.
* `WRT.FigureEightAsymptotics.isRateBounded_boxSummand`: the hypothesis of the estimate.
-/

noncomputable section

open Filter Topology Set Complex
open VolumeConjecture.Expansion
open scoped Real

namespace WRT.FigureEightAsymptotics

/-- The angles at `u`, displaced by `h / r`. -/
def boxAngle (r : ℕ) (h : ℝ) (u : ℂ) : ℂ := 2 * π * u + h / r

/-- The summand over a box: the phase times the two continued factors. -/
def boxSummand (p : ℤ) (r : ℕ) (c : ℝ) (κ h : ℝ × ℝ) (u : Fin 2 → ℂ) : ℂ :=
  boxPhase p r c κ (boxAngle r h.1 (u 0)) (boxAngle r h.2 (u 1)) *
    (factorExt r (boxAngle r h.1 (u 0)) * factorExt r (boxAngle r h.2 (u 1)))

/-- The points whose angles lie over the collar of the box, with half of the room left. -/
def boxTube (ρ : ℝ) : Set (Fin 2 → ℂ) :=
  {u | ∀ i, 2 * π * (u i).re ∈ Ioo (-((ρ + π / 8) / 2)) (π / 2 + (ρ + π / 8) / 2)}

/-- The real part of an angle of a box. -/
theorem boxAngle_re (r : ℕ) (h : ℝ) (u : ℂ) :
    (boxAngle r h u).re = 2 * π * u.re + h / r := by
  rw [boxAngle, show ((h : ℂ) / r) = ((h / r : ℝ) : ℂ) by push_cast; rfl]
  simp

/-- The bound of a factor is continuous over the collar of a box. -/
theorem continuousOn_envelope_box {ρ : ℝ} (hρ : ρ ≤ π / 8) :
    ContinuousOn (fun q : ℝ × ℝ => envelope q.1 q.2) (Icc (-ρ) (π / 2 + ρ) ×ˢ univ) :=
  continuousOn_envelope.mono <| prod_mono
    (fun x hx => ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩) subset_rfl

/-- Small displacements keep the angles over the collar. -/
theorem eventually_abs_div_lt (h : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ r : ℕ in atTop, |h / r| < δ := by
  have := ((tendsto_const_nhds (x := h)).div_atTop tendsto_natCast_atTop_atTop).abs
  rw [abs_zero] at this
  exact this.eventually_lt_const hδ

/-- **The summand over a box obeys the bound of the rate.** -/
theorem isRateBounded_boxSummand (p : ℤ) {ρ : ℝ} (hρ : ρ ∈ Ioo 0 (π / 8)) (c : ℝ) (κ h : ℝ × ℝ)
    {l : Filter ℕ} (hl : l ≤ atTop) :
    IsRateBounded p ρ κ l (boxTube ρ) (fun r => boxSummand p r c κ h) := by
  set ρ' := (ρ + π / 8) / 2 with hρ'
  have hgap : 0 < π / 8 - ρ' ∧ 0 < ρ' - ρ ∧ ρ' < π / 8 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [hρ'] <;> linarith [hρ.2]
  refine ⟨?_, fun x hx y i => ?_, ?_, fun ε hε B => ?_⟩
  · simp only [boxTube, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage
      (continuous_const.mul (Complex.continuous_re.comp (continuous_apply i)))
  · have e : (complexPoint x y i).re = x i := by simp [complexPoint]
    rw [e]
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hx
    fin_cases i <;> simp only [scale, Fin.zero_eta, Fin.mk_one, Set.mem_Ioo] at * <;>
      constructor <;> linarith
  · refine hl ?_
    filter_upwards [eventually_abs_div_lt h.1 hgap.1, eventually_abs_div_lt h.2 hgap.1,
      eventually_ge_atTop 32] with r hr₁ hr₂ hr
    have hA : ∀ (i : Fin 2) (t : ℝ), |t / r| < π / 8 - ρ' →
        DifferentiableOn ℂ (fun u : Fin 2 → ℂ => factorExt r (boxAngle r t (u i))) (boxTube ρ) :=
      fun i t ht => (differentiableOn_factorExt hr).comp
        (Differentiable.differentiableOn (by unfold boxAngle; fun_prop)) fun u hu => by
          simp only [collar, mem_ofPred_eq, boxAngle_re]
          constructor <;> linarith [(hu i).1, (hu i).2, abs_lt.1 ht]
    refine DifferentiableOn.mul (Differentiable.differentiableOn ?_) ((hA 0 _ hr₁).mul (hA 1 _ hr₂))
    unfold boxPhase boxAngle
    fun_prop
  · refine hl ?_
    set B' := 2 * π * |B|
    obtain ⟨δ, hδ, hδS⟩ := Metric.uniformContinuousOn_iff.1
      (((isCompact_Icc.prod isCompact_Icc).prod
        ((isCompact_Icc (a := -B') (b := B')).prod (isCompact_Icc (a := -B') (b := B'))))
          |>.uniformContinuousOn_of_continuous
          ((continuousOn_shiftedBound (p := p) (κ := κ) (ρ := ρ')
            (continuousOn_envelope_box hgap.2.2.le)).mono (prod_mono subset_rfl (subset_univ _))))
      (ε / 4) (by positivity)
    have hbig : ∀ᶠ r : ℕ in atTop, B' ≤ (r : ℝ) / (4 * π) * (ε / 4) :=
      ((tendsto_natCast_atTop_atTop.atTop_div_const (by positivity)).atTop_mul_const
        (by positivity)).eventually (eventually_ge_atTop _)
    filter_upwards [eventually_norm_factorExt_le hgap.2.2 B' (ε := ε / 4) (by positivity),
      eventually_abs_div_lt h.1 (lt_min hgap.2.1 hδ),
      eventually_abs_div_lt h.2 (lt_min hgap.2.1 hδ), hbig] with r hfac hr₁ hr₂ hbig x hx y hy
    obtain ⟨⟨hx1, hx2⟩, hx3, hx4⟩ := hx
    simp only [scale] at hx1 hx2 hx3 hx4
    have hyB : ∀ i, |2 * π * y i| ≤ B' := fun i => by
      rw [abs_mul, abs_of_pos Real.two_pi_pos]
      exact mul_le_mul_of_nonneg_left
        ((norm_le_pi_norm y i).trans (hy.trans (le_abs_self B))) Real.two_pi_pos.le
    have hangle : ∀ (i : Fin 2) (t : ℝ), boxAngle r t (complexPoint x y i) =
        ((2 * π * x i + t / r : ℝ) : ℂ) + ((2 * π * y i : ℝ) : ℂ) * I := fun i t => by
      simp only [boxAngle, complexPoint]
      push_cast
      ring
    have hr₁' := abs_lt.1 (hr₁.trans_le (min_le_left _ _))
    have hr₂' := abs_lt.1 (hr₂.trans_le (min_le_left _ _))
    set a := 2 * π * x 0 + h.1 / r with ha
    set b := 2 * π * x 1 + h.2 / r with hb
    set s := 2 * π * y 0 with hs
    set t := 2 * π * y 1 with ht
    have hab : (a, b) ∈ box ρ' := by
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [ha, hb] <;> linarith
    have hst : (s, t) ∈ Icc (-B') B' ×ˢ Icc (-B') B' :=
      ⟨abs_le.1 (hyB 0), abs_le.1 (hyB 1)⟩
    have hxy : scale x ∈ box ρ' := by
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [scale] <;> linarith [hgap.2.1]
    have hclose := hδS ((a, b), (s, t)) ⟨hab, hst⟩ (scale x, (s, t)) ⟨hxy, hst⟩ (by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Prod.dist_eq]
      refine max_lt ?_ ?_ <;> rw [Real.dist_eq] <;> simp only [ha, hb, scale, add_sub_cancel_left]
      · exact hr₁.trans_le (min_le_right _ _)
      · exact hr₂.trans_le (min_le_right _ _))
    rw [Real.dist_eq] at hclose
    rw [boxSummand, hangle 0, hangle 1, norm_mul, norm_mul]
    refine (mul_le_mul (norm_boxPhase_le p r c κ _ _) (mul_le_mul (hfac a hab.1 s hst.1)
      (hfac b hab.2 t hst.2) (norm_nonneg _) (Real.exp_pos _).le) (by positivity)
      (by positivity)).trans ?_
    simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero,
      mul_one, sub_self, add_zero, zero_add]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hst' : |t - s| / 2 ≤ B' := by
      linarith [abs_sub t s, abs_le.2 hst.1, abs_le.2 hst.2]
    have hr0 : 0 ≤ (r : ℝ) / (4 * π) := by positivity
    have hc := (abs_lt.1 hclose).2
    simp only [shiftedBound, potentialBound, scale] at hc ⊢
    nlinarith [mul_le_mul_of_nonneg_left hc.le hr0]

end WRT.FigureEightAsymptotics

end
