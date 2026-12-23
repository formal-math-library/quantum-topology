/-
The mass of a sheet of a map to the three-sphere over a cap.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.SphereDensity
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The mass of a sheet over a cap

There are odd functions `h` for which `φ = 1 - (3 s h - (1 - s²) h')` vanishes outside two
opposite caps of the three-sphere.  If a map to the sphere is injective on a compact set and
covers one of the caps there, the integral of `φ ⟪v, u⟫ |det (u, u_x, u_y, u_t)|` over the set is
`π²`, half the volume of the sphere: weighted by a radial function of `ℝ⁴` the integral becomes,
by the change of variables `(s, x) ↦ s u(x)`, the integral over half of the space of a function
that differs from the radial one by a divergence.

## Main results

* `VolumeConjecture.Expansion.exists_sphereBracket_eq_one`
* `VolumeConjecture.Expansion.setIntegral_cap_mul_abs_sphereDensity`
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace Real ENNReal

namespace VolumeConjecture.Expansion

/-- An odd function whose bracket is one away from two opposite caps. -/
theorem exists_sphereBracket_eq_one {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    ∃ h : ℝ → ℝ, ContDiff ℝ 1 h ∧ (∀ s, h (-s) = -h s) ∧
      ∀ s, |s| ≤ a → sphereBracket h s = 1 := by
  let χ : ContDiffBump (0 : ℝ) := ⟨(a + 1) / 2, (a + 3) / 4, by linarith, by linarith⟩
  set h₀ : ℝ → ℝ := fun s =>
    -(Real.arcsin s + s * √(1 - s ^ 2)) / (2 * √(1 - s ^ 2) ^ 3) with hh₀
  have hpos : ∀ s : ℝ, |s| < 1 → 0 < 1 - s ^ 2 := fun s hs => by
    nlinarith [sq_abs s, abs_nonneg s]
  have hd : ∀ s : ℝ, |s| < 1 → s ≠ -1 ∧ s ≠ 1 := fun s hs =>
    ⟨fun e => by norm_num [e] at hs, fun e => by norm_num [e] at hs⟩
  have h₀cd : ∀ s : ℝ, |s| < 1 → ContDiffAt ℝ 1 h₀ s := fun s hs => by
    have hsq : ContDiffAt ℝ 1 (fun r : ℝ => √(1 - r ^ 2)) s :=
      ((contDiff_const.sub (contDiff_id.pow 2)).contDiffAt).sqrt (hpos s hs).ne'
    refine ((Real.contDiffAt_arcsin (hd s hs).1 (hd s hs).2).add
      (contDiffAt_id.mul hsq)).neg.div (contDiffAt_const.mul (hsq.pow 3)) ?_
    have := Real.sqrt_pos.2 (hpos s hs)
    positivity
  refine ⟨fun s => χ s * h₀ s, contDiff_iff_contDiffAt.2 fun s => ?_, fun s => ?_, fun s hs => ?_⟩
  · rcases lt_or_ge |s| 1 with hs | hs
    · exact χ.contDiff.contDiffAt.mul (h₀cd s hs)
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_abs.continuousAt.eventually
        (lt_mem_nhds (show χ.rOut < |s| by simp only [χ]; linarith))] with r hr
      rw [χ.zero_of_le_dist (by simpa [Real.dist_eq] using hr.le), zero_mul]
  · show χ (-s) * h₀ (-s) = -(χ s * h₀ s)
    rw [χ.neg s]
    simp [hh₀, Real.arcsin_neg]
    ring
  · have hlt : |s| < χ.rIn := by simp only [χ]; linarith
    have hev : (fun r => χ r * h₀ r) =ᶠ[𝓝 s] h₀ := by
      filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hlt)] with r hr
      rw [χ.one_of_mem_closedBall (by simpa [Real.dist_eq] using hr.le), one_mul]
    have hs1 : |s| < 1 := lt_of_le_of_lt hs ha1
    have hw := hpos s hs1
    set w := √(1 - s ^ 2) with hwdef
    have hw0 : 0 < w := Real.sqrt_pos.2 hw
    have hw2 : w ^ 2 = 1 - s ^ 2 := Real.sq_sqrt hw.le
    have hsq : HasDerivAt (fun r : ℝ => √(1 - r ^ 2)) (-s / w) s := by
      refine ((((hasDerivAt_id s).pow 2).const_sub 1).sqrt hw.ne').congr_deriv ?_
      simp [← hwdef]
      field_simp
    have hD : HasDerivAt h₀ (-((1 / w + (1 * w + s * (-s / w))) * (2 * w ^ 3) -
        (Real.arcsin s + s * w) * (2 * (3 * w ^ 2 * (-s / w)))) / (2 * w ^ 3) ^ 2) s := by
      refine ((((Real.hasDerivAt_arcsin (hd s hs1).1 (hd s hs1).2).add
        ((hasDerivAt_id s).mul hsq)).neg).div ((hsq.pow 3).const_mul 2)
          (mul_ne_zero two_ne_zero (pow_ne_zero 3 hw0.ne'))).congr_deriv ?_
      simp [← hwdef]
      ring
    simp only [sphereBracket]
    rw [hev.deriv_eq, hD.deriv, hev.eq_of_nhds]
    simp only [hh₀, ← hwdef]
    field_simp
    linear_combination (-3 * s * Real.arcsin s + w * (-1 - 2 * s ^ 2 - 2 * w ^ 2)) * hw2

/-- The integral against a radial function of the bracket of the angle is zero: it is the
integral of a divergence. -/
theorem integral_radial_mul_sphereBracket {ρ h : ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ) {R : ℝ}
    (h0 : ∀ r, r ∉ Icc 1 R → ρ r = 0) (hh : ContDiff ℝ 1 h) {v : EuclideanSpace ℝ (Fin 4)}
    (hv : ‖v‖ = 1) :
    ∫ q, ρ ‖q‖ * sphereBracket h (⟪v, q⟫ / ‖q‖) = 0 := by
  set H : EuclideanSpace ℝ (Fin 4) → ℝ := fun q => ρ ‖q‖ * h (⟪v, q⟫ / ‖q‖) / ‖q‖ with hH
  set P : Fin 4 → EuclideanSpace ℝ (Fin 4) → ℝ := fun i q =>
    ‖q‖ ^ 2 * v i - ⟪v, q⟫ * q i with hP
  have hH0 : H =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 4)) one_pos] with q hq
    simp [hH, h0 ‖q‖ fun hm => absurd hm.1 (not_le.2 (mem_ball_zero_iff.1 hq))]
  have hHd : ContDiff ℝ 1 H := contDiff_iff_contDiffAt.2 fun q => by
    rcases eq_or_ne q 0 with rfl | hq
    · exact contDiffAt_const.congr_of_eventuallyEq hH0
    · exact ((hρ.contDiffAt.comp q (contDiffAt_norm ℝ hq)).mul (hh.contDiffAt.comp q
        ((contDiffAt_const.inner ℝ contDiffAt_id).div (contDiffAt_norm ℝ hq)
          (norm_ne_zero_iff.2 hq)))).div (contDiffAt_norm ℝ hq) (norm_ne_zero_iff.2 hq)
  have hp : ∀ (i : Fin 4) q, HasFDerivAt (P i)
      (v i • ((2 : ℝ) • innerSL ℝ q) -
        (⟪v, q⟫ • EuclideanSpace.proj (𝕜 := ℝ) i + q i • innerSL ℝ v)) q := fun i q => by
    refine ((hasFDerivAt_id q).norm_sq.mul_const (v i)).sub
      (((innerSL ℝ v).hasFDerivAt).mul (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt)
        |>.congr_fderiv ?_
    ext w
    simp
  have hPd : ∀ i, ContDiff ℝ 1 (P i) := fun i =>
    ((contDiff_norm_sq ℝ).mul contDiff_const).sub
      ((contDiff_const.inner ℝ contDiff_id).mul (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff)
  set e : Fin 4 → EuclideanSpace ℝ (Fin 4) := fun i => EuclideanSpace.single i 1 with he
  have hzero : ∀ i, ∫ q, fderiv ℝ (fun q => H q * P i q) q (e i) = 0 := fun i => by
    have hX : ContDiff ℝ 1 fun q => H q * P i q := hHd.mul (hPd i)
    have hXc : HasCompactSupport fun q => H q * P i q :=
      HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 4)) R) fun q hq => by
        simp [hH, h0 ‖q‖ fun hm => hq (mem_closedBall_zero_iff.2 hm.2)]
    have hcd : Continuous fun q => fderiv ℝ (fun q => H q * P i q) q (e i) :=
      (hX.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hi := hX.continuous.integrable_of_hasCompactSupport
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin 4)))) hXc
    have hi' := hcd.integrable_of_hasCompactSupport
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin 4)))) (hXc.fderiv_apply ℝ (e i))
    simpa using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin 4)))) (f := fun _ => (1 : ℝ))
      (g := fun q => H q * P i q) (v := e i) (by simp) (by simpa using hi') (by simpa using hi)
      (fun _ _ => differentiableAt_const _) (fun _ _ => (hX.differentiable one_ne_zero) _)
  have hpt : ∀ q, ρ ‖q‖ * sphereBracket h (⟪v, q⟫ / ‖q‖) =
      -∑ i, fderiv ℝ (fun q => H q * P i q) q (e i) := fun q => by
    rcases eq_or_ne q 0 with rfl | hq
    · have hX : ∀ i, (fun q => H q * P i q) =ᶠ[𝓝 0] fun _ => 0 := fun i =>
        hH0.mono fun q hq => by simp [hq]
      rw [Finset.sum_eq_zero fun i _ => by rw [(hX i).fderiv_eq]; simp]
      simp [h0 0 fun hm => absurd hm.1 (by norm_num)]
    set N := ‖q‖ with hN
    have hN0 : 0 < N := norm_pos_iff.2 hq
    set w := N ^ 2 • v - ⟪v, q⟫ • q with hw
    have hwi : w = ∑ i, P i q • e i := by
      ext j
      simp [hw, hP, he, ← hN, Finset.sum_apply, Pi.single_apply]
    have hqw : ⟪q, w⟫ = 0 := by
      rw [hw, inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
        real_inner_comm v q, ← hN]
      ring
    have hvw : ⟪v, w⟫ = N ^ 2 - ⟪v, q⟫ ^ 2 := by
      rw [hw, inner_sub_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, hv]
      ring
    have hl : HasDerivAt (fun s : ℝ => q + s • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add q
    have hn : HasDerivAt (fun s : ℝ => ‖q + s • w‖) 0 0 := by
      have h2 := (HasDerivAt.inner ℝ hl hl).sqrt (by simpa using hq)
      simp only [← norm_eq_sqrt_real_inner] at h2
      refine h2.congr_deriv ?_
      simp [real_inner_comm q w, hqw]
    have ht : HasDerivAt (fun s : ℝ => ⟪v, q + s • w⟫ / ‖q + s • w‖) (⟪v, w⟫ / N) 0 := by
      refine ((HasDerivAt.inner ℝ (hasDerivAt_const (0 : ℝ) v) hl).div hn
        (by simpa using hq)).congr_deriv ?_
      simp [← hN]
      field_simp
    have hHw : fderiv ℝ H q w =
        ρ N * (deriv h (⟪v, q⟫ / N) * (⟪v, w⟫ / N)) / N := by
      have hH' : HasFDerivAt H (fderiv ℝ H q) (q + (0 : ℝ) • w) := by
        simpa using (hHd.differentiable one_ne_zero q).hasFDerivAt
      refine (hH'.comp_hasDerivAt (0 : ℝ) hl).unique ?_
      refine ((((hρ.differentiable one_ne_zero _).hasDerivAt.comp (0 : ℝ) hn).mul
        ((hh.differentiable one_ne_zero _).hasDerivAt.comp (0 : ℝ) ht)).div hn
          (by simpa using hq)).congr_deriv ?_
      simp [← hN]
      field_simp
    have hf : ∀ i, fderiv ℝ (fun q => H q * P i q) q (e i) =
        H q * (q i * v i - ⟪v, q⟫) + P i q * fderiv ℝ H q (e i) := fun i => by
      rw [fderiv_fun_mul (hHd.differentiable one_ne_zero q) (hp i q).differentiableAt,
        (hp i q).fderiv]
      simp [he, EuclideanSpace.inner_single_right]
      left
      ring
    have hsum : ∑ i, P i q * fderiv ℝ H q (e i) = fderiv ℝ H q w := by simp [hwi]
    have hvq : ∑ i, q i * v i = ⟪v, q⟫ := by simp [PiLp.inner_apply]
    rw [Finset.sum_congr rfl fun i _ => hf i, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_sub_distrib, hsum, hvq, hHw, hvw]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, sphereBracket, hH, ← hN]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    field_simp
    ring
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
      Integrable (fun q => fderiv ℝ (fun q => H q * P i q) q (e i)) := fun i _ =>
    (((hHd.mul (hPd i)).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport
      (((HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 4)) R)
        fun q hq => by simp [hH, h0 ‖q‖ fun hm => hq (mem_closedBall_zero_iff.2 hm.2)] :
          HasCompactSupport fun q => H q * P i q)).fderiv_apply ℝ _)
  simp only [hpt, integral_neg, integral_finsetSum _ hint, hzero, Finset.sum_const_zero, neg_zero]

/-- The integral of a radial function over `ℝ⁴`. -/
theorem integral_radial (ρ : ℝ → ℝ) :
    ∫ q : EuclideanSpace ℝ (Fin 4), ρ ‖q‖ = 2 * π ^ 2 * ∫ r in Ioi (0 : ℝ), r ^ 3 * ρ r := by
  rw [integral_fun_norm_addHaar, finrank_euclideanSpace_fin, Measure.real,
    EuclideanSpace.volume_ball]
  have hG : Real.Gamma (((4 : ℕ) : ℝ) / 2 + 1) = 2 := by
    rw [show ((4 : ℕ) : ℝ) / 2 + 1 = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hs : √π ^ 4 = π ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt Real.pi_pos.le]
  simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul, hG, hs, smul_eq_mul,
    nsmul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  push_cast
  ring

/-- The weighted integral over the half of `ℝ⁴` of one of the caps. -/
theorem setIntegral_half_cap {ρ h : ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ) {R : ℝ}
    (h0 : ∀ r, r ∉ Icc 1 R → ρ r = 0) (hh : ContDiff ℝ 1 h) (hodd : ∀ s, h (-s) = -h s)
    (hB : sphereBracket h 0 = 1) {v : EuclideanSpace ℝ (Fin 4)} (hv : ‖v‖ = 1) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) :
    ∫ q in {q | 0 < σ * ⟪v, q⟫}, ρ ‖q‖ * (1 - sphereBracket h (⟪v, q⟫ / ‖q‖)) =
      π ^ 2 * ∫ r in Ioi (0 : ℝ), r ^ 3 * ρ r := by
  set f := fun q : EuclideanSpace ℝ (Fin 4) =>
    ρ ‖q‖ * (1 - sphereBracket h (⟪v, q⟫ / ‖q‖)) with hf
  have hsym := sphereBracket_neg hodd
  have hcont := continuous_sphereBracket hh
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun q => by
    rcases eq_or_ne q 0 with rfl | hq
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 4)) one_pos] with q hq
      simp [hf, h0 ‖q‖ fun hm => absurd hm.1 (not_le.2 (mem_ball_zero_iff.1 hq))]
    · exact (hρ.continuous.continuousAt.comp continuous_norm.continuousAt).mul
        (continuousAt_const.sub (hcont.continuousAt.comp
          (((continuous_const.inner continuous_id).continuousAt).div continuous_norm.continuousAt
            (norm_ne_zero_iff.2 hq))))
  have hi : Integrable f := hfc.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall 0 R) fun q hq => by
      simp [hf, h0 ‖q‖ fun hm => hq (mem_closedBall_zero_iff.2 hm.2)])
  have hm : ∀ τ : ℝ, MeasurableSet {q : EuclideanSpace ℝ (Fin 4) | 0 < τ * ⟪v, q⟫} := fun τ =>
    (isOpen_lt continuous_const
      (continuous_const.mul (continuous_const.inner continuous_id))).measurableSet
  have hneg : ∫ q in {q | 0 < -σ * ⟪v, q⟫}, f q = ∫ q in {q | 0 < σ * ⟪v, q⟫}, f q := by
    rw [← integral_indicator (hm _), ← integral_indicator (hm _), ← integral_neg_eq_self]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp [Set.indicator, hf, neg_div, hsym]
  have htot : ∫ q, f q = 2 * π ^ 2 * ∫ r in Ioi (0 : ℝ), r ^ 3 * ρ r := by
    have hiρ : Integrable fun q : EuclideanSpace ℝ (Fin 4) => ρ ‖q‖ :=
      (hρ.continuous.comp continuous_norm).integrable_of_hasCompactSupport
        (HasCompactSupport.intro (isCompact_closedBall 0 R) fun q hq =>
          h0 ‖q‖ fun hm => hq (mem_closedBall_zero_iff.2 hm.2))
    have hib : Integrable fun q : EuclideanSpace ℝ (Fin 4) =>
        ρ ‖q‖ * sphereBracket h (⟪v, q⟫ / ‖q‖) :=
      (hiρ.sub hi).congr (Eventually.of_forall fun q => by simp [hf]; ring)
    rw [← integral_radial, ← sub_zero (∫ q : EuclideanSpace ℝ (Fin 4), ρ ‖q‖),
      ← integral_radial_mul_sphereBracket hρ h0 hh hv, ← integral_sub hiρ hib]
    simp only [hf, mul_sub, mul_one]
  have hsplit : ∫ q, f q =
      (∫ q in {q | 0 < σ * ⟪v, q⟫}, f q) + ∫ q in {q | 0 < -σ * ⟪v, q⟫}, f q := by
    rw [← integral_indicator (hm σ), ← integral_indicator (hm (-σ)),
      ← integral_add (hi.indicator (hm σ)) (hi.indicator (hm (-σ)))]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    rcases lt_trichotomy (σ * ⟪v, q⟫) 0 with h' | h' | h'
    · simp [Set.indicator, h', not_lt.2 h'.le]
    · have : ⟪v, q⟫ = 0 := (mul_eq_zero.1 h').resolve_left (by rcases hσ with e | e <;> simp [e])
      simp [Set.indicator, this, hf, hB]
    · simp [Set.indicator, h', not_lt.2 h'.le]
  linarith

/-- The coordinates `(x, y, t)` of the last three coordinates of a vector of `ℝ⁴`. -/
def tailPoint : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ × ℝ :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).smulRight (1 : ℂ) +
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).smulRight Complex.I).prod
    (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4))

/-- The cone over a map to the sphere. -/
def coneMap (u : ℂ × ℝ → EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) :=
  q 0 • u (tailPoint q)

/-- The differential of the cone. -/
def coneDeriv (u : ℂ × ℝ → EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 4)) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  q 0 • (fderiv ℝ u (tailPoint q)).comp tailPoint +
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight (u (tailPoint q))

/-- The cone has the differential `coneDeriv`. -/
theorem hasFDerivAt_coneMap {u : ℂ × ℝ → EuclideanSpace ℝ (Fin 4)}
    {q : EuclideanSpace ℝ (Fin 4)} (hu : DifferentiableAt ℝ u (tailPoint q)) :
    HasFDerivAt (coneMap u) (coneDeriv u q) q :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.smul
    (hu.hasFDerivAt.comp q tailPoint.hasFDerivAt)

/-- The determinant of the matrix with four given columns. -/
theorem det_columns (c : Fin 4 → EuclideanSpace ℝ (Fin 4)) :
    (Matrix.of fun i j => c j i).det = wedgeFour (c 0) (c 1) (c 2) (c 3) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, Fin.succAbove, wedgeFour, wedgePlucker]
  ring

/-- The Jacobian of the cone is `s³` times the density of the pullback. -/
theorem det_coneDeriv (u : ℂ × ℝ → EuclideanSpace ℝ (Fin 4)) (q : EuclideanSpace ℝ (Fin 4)) :
    (coneDeriv u q).det = q 0 ^ 3 * sphereDensity u (tailPoint q) := by
  have hM : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (coneDeriv u q : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
      Matrix.of fun i j => ![u (tailPoint q), q 0 • fderiv ℝ u (tailPoint q) (1, 0),
        q 0 • fderiv ℝ u (tailPoint q) (Complex.I, 0),
        q 0 • fderiv ℝ u (tailPoint q) (0, 1)] j i := by
    ext i j
    fin_cases j <;>
      simp [LinearMap.toMatrix_apply, coneDeriv, tailPoint, Prod.mk_zero_zero]
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
    hM, det_columns]
  simp [sphereDensity, wedgeFour, wedgePlucker]
  ring

/-- The splitting of `ℝ⁴` into the first coordinate and the point of the other three preserves
the volume. -/
theorem measurePreserving_split :
    MeasurePreserving (fun q : EuclideanSpace ℝ (Fin 4) => (q 0, tailPoint q)) := by
  have h1 := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 4))
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
  have h3 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have h4 : MeasurePreserving (fun f : Fin 2 → ℝ => (⟨f 0, f 1⟩ : ℂ)) :=
    by
    convert Complex.volume_preserving_equiv_pi.symm Complex.measurableEquivPi using 1
    funext f
    apply Complex.ext <;> simp [Complex.measurableEquivPi]
  have h5 : MeasurePreserving (fun w : Fin 3 → ℝ => ((⟨w 0, w 1⟩ : ℂ), w 2)) :=
    Measure.measurePreserving_swap.comp (((MeasurePreserving.id _).prod h4).comp h3)
  have h6 := ((MeasurePreserving.id _).prod h5).comp (h2.comp h1)
  rw [← Measure.volume_eq_prod] at h6
  convert h6 using 1
  funext q
  refine Prod.ext rfl (Prod.ext (Complex.ext ?_ ?_) ?_) <;>
    simp [tailPoint, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.tail]

/-- The splitting of `ℝ⁴` is injective. -/
theorem injective_split :
    Function.Injective fun q : EuclideanSpace ℝ (Fin 4) => (q 0, tailPoint q) := fun q q' e => by
  obtain ⟨e0, et⟩ := Prod.ext_iff.1 e
  have e1 := congrArg (fun z : ℂ × ℝ => z.1.re) et
  have e2 := congrArg (fun z : ℂ × ℝ => z.1.im) et
  have e3 := congrArg Prod.snd et
  simp [tailPoint] at e1 e2 e3
  ext i
  fin_cases i
  exacts [e0, e1, e2, e3]

/-- **The mass of a sheet**: over a set where the map is injective and covers a cap, the integral
of the cut-off times the absolute density is half the volume of the sphere. -/
theorem setIntegral_cap_mul_abs_sphereDensity {u : ℂ × ℝ → EuclideanSpace ℝ (Fin 4)}
    {Y : Set (ℂ × ℝ)} (hY : IsCompact Y) (hd : ∀ y ∈ Y, DifferentiableAt ℝ u y)
    (h1 : ∀ y ∈ Y, ‖u y‖ = 1) (hinj : InjOn u Y) {a : ℝ} (ha : 0 ≤ a) {h : ℝ → ℝ}
    (hh : ContDiff ℝ 1 h) (hodd : ∀ s, h (-s) = -h s)
    (hB : ∀ s, |s| ≤ a → sphereBracket h s = 1) {v : EuclideanSpace ℝ (Fin 4)} (hv : ‖v‖ = 1)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hside : ∀ y ∈ Y, 0 < σ * ⟪v, u y⟫)
    (hcap : ∀ w, ‖w‖ = 1 → a < σ * ⟪v, w⟫ → w ∈ u '' Y) :
    ∫ y in Y, (1 - sphereBracket h ⟪v, u y⟫) * |sphereDensity u y| = π ^ 2 := by
  let χ : ContDiffBump (2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  set ρ : ℝ → ℝ := fun r => χ r with hρdef
  have hρ : ContDiff ℝ 1 ρ := χ.contDiff
  have h0 : ∀ r, r ∉ Icc (1 : ℝ) 3 → ρ r = 0 := fun r hr => χ.zero_of_le_dist (by
    simp only [χ, Real.dist_eq]
    by_contra hlt
    obtain ⟨hl, hr'⟩ := abs_lt.1 (not_le.1 hlt)
    exact hr ⟨by linarith, by linarith⟩)
  set M := ∫ r in Ioi (0 : ℝ), r ^ 3 * ρ r with hM
  have hMpos : 0 < M := by
    have hz : ∀ r ∉ Ioi (0 : ℝ), r ^ 3 * ρ r = 0 := fun r hr => by
      rw [h0 r fun hm => hr (lt_of_lt_of_le one_pos hm.1), mul_zero]
    rw [hM, setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      ((continuous_pow 3).mul hρ.continuous) (χ.hasCompactSupport.mul_left) (fun r => ?_)
      (x := 2) (by simp [hρdef, χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le)])
    by_cases hr : r ∈ Icc (1 : ℝ) 3
    · exact mul_nonneg (pow_nonneg (le_trans zero_le_one hr.1) 3) χ.nonneg
    · simp [h0 r hr]
  set S := (fun q : EuclideanSpace ℝ (Fin 4) => (q 0, tailPoint q)) ⁻¹' (Ioi (0 : ℝ) ×ˢ Y) with hS
  have hSm : MeasurableSet S :=
    measurePreserving_split.measurable (measurableSet_Ioi.prod hY.measurableSet)
  have hmem : ∀ q ∈ S, 0 < q 0 ∧ tailPoint q ∈ Y := fun q hq => hq
  have hnorm : ∀ q ∈ S, ‖coneMap u q‖ = q 0 := fun q hq => by
    rw [coneMap, norm_smul, h1 _ (hmem q hq).2, mul_one, Real.norm_eq_abs,
      abs_of_pos (hmem q hq).1]
  have hinj' : InjOn (coneMap u) S := fun q hq q' hq' he => by
    have e0 : q 0 = q' 0 := by rw [← hnorm q hq, ← hnorm q' hq', he]
    have et := hinj (hmem q hq).2 (hmem q' hq').2
      (smul_right_injective _ (hmem q' hq').1.ne' (by simpa only [coneMap, e0] using he))
    exact injective_split (Prod.ext e0 et)
  have hsub : coneMap u '' S ⊆ {q | 0 < σ * ⟪v, q⟫} := by
    rintro - ⟨q, hq, rfl⟩
    show 0 < σ * ⟪v, coneMap u q⟫
    rw [coneMap, inner_smul_right, mul_left_comm]
    exact mul_pos (hmem q hq).1 (hside _ (hmem q hq).2)
  have hrest : ∀ q ∈ {q | 0 < σ * ⟪v, q⟫} \ coneMap u '' S,
      ρ ‖q‖ * (1 - sphereBracket h (⟪v, q⟫ / ‖q‖)) = 0 := by
    rintro q ⟨hq, hni⟩
    by_contra hne
    obtain ⟨hρ0, hB0⟩ := mul_ne_zero_iff.1 hne
    have hN : 0 < ‖q‖ := norm_pos_iff.2 fun h' => by simp [h'] at hq
    have hpos : 0 < σ * (⟪v, q⟫ / ‖q‖) := by rw [← mul_div_assoc]; exact div_pos hq hN
    have hlt : a < σ * (⟪v, q⟫ / ‖q‖) := by
      by_contra hle
      refine hB0 ?_
      rw [hB _ ?_, sub_self]
      rcases hσ with e | e <;> rw [e] at hle hpos <;>
        exact abs_le.2 ⟨by linarith [not_lt.1 hle], by linarith [not_lt.1 hle]⟩
    obtain ⟨y, hy, hyu⟩ := hcap (‖q‖⁻¹ • q)
      (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hN.ne'])
      (by rwa [inner_smul_right, inv_mul_eq_div])
    refine hni ⟨!₂[‖q‖, y.1.re, y.1.im, y.2], ⟨by simpa using hN, ?_⟩, ?_⟩
    · simpa [tailPoint, Complex.re_add_im] using hy
    · simp [coneMap, tailPoint, Complex.re_add_im, hyu, smul_smul, hN.ne']
  have key := integral_image_eq_integral_abs_det_fderiv_smul volume hSm
    (fun q hq => (hasFDerivAt_coneMap (hd _ (hmem q hq).2)).hasFDerivWithinAt) hinj'
    (fun q => ρ ‖q‖ * (1 - sphereBracket h (⟪v, q⟫ / ‖q‖)))
  have hmh : MeasurableSet {q : EuclideanSpace ℝ (Fin 4) | 0 < σ * ⟪v, q⟫} :=
    (isOpen_lt continuous_const
      (continuous_const.mul (continuous_const.inner continuous_id))).measurableSet
  rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hmh hsub hrest,
    setIntegral_half_cap hρ h0 hh hodd (hB 0 (by simpa using ha)) hv hσ, ← hM] at key
  have hprod : ∫ q in S, |(coneDeriv u q).det| •
      (ρ ‖coneMap u q‖ * (1 - sphereBracket h (⟪v, coneMap u q⟫ / ‖coneMap u q‖))) =
      M * ∫ y in Y, (1 - sphereBracket h ⟪v, u y⟫) * |sphereDensity u y| := by
    rw [hM, ← setIntegral_prod_mul, ← Measure.volume_eq_prod]
    rw [← measurePreserving_split.setIntegral_preimage_emb ?_ _ (Ioi (0 : ℝ) ×ˢ Y)]
    · refine setIntegral_congr_fun hSm fun q hq => ?_
      obtain ⟨hq0, hqY⟩ := hmem q hq
      simp only [det_coneDeriv, hnorm q hq, smul_eq_mul, abs_mul, abs_pow, abs_of_pos hq0]
      rw [coneMap, inner_smul_right, mul_div_cancel_left₀ _ hq0.ne']
      ring
    · exact Continuous.measurableEmbedding
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous).prodMk tailPoint.continuous)
        injective_split
  rw [hprod] at key
  exact mul_left_cancel₀ hMpos.ne' (by linarith)

end VolumeConjecture.Expansion

end
