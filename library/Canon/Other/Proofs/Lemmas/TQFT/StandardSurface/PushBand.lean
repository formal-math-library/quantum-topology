import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.BandSign
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Circles
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.PolarModel

/-!
# The band through the base point across the first hole

The rays from the centre of the first hole at angles near the half circle round the point furthest
to the left sweep an annulus through that point. Its core represents the inverse of the loop across
the hole, and its curves at the levels `1` and `-1` are the two curves across the hole.

## Main definitions

* `Canon.StandardSurface.pushBand`: the band.

## Main results

* `Canon.StandardSurface.isAnnularBand_pushBand`, `Canon.StandardSurface.pushBand_zero`;
* `Canon.StandardSurface.range_pushBand_one`, `Canon.StandardSurface.range_pushBand_neg_one`;
* `Canon.StandardSurface.isOrientationPreserving_pushBand`;
* `Canon.StandardSurface.fromPath_pushBand`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold Topology ContDiff unitInterval
open Path.Homotopic.Quotient (mk)

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction
open Skein.Torus (planeOrientation planeManifoldOrientation)

variable {g : ℕ}

/-- How far beyond a quarter turn the rays of the band go. -/
def pushTilt (g : ℕ) : ℝ := 1 + 1 / (2 * (3 * g + 5))

/-- The angle of the ray at a level of the band. -/
def pushAngle (g : ℕ) (t : ℝ) : ℝ :=
  pushTilt g * Real.arctan (Real.tan (Real.pi / (2 * pushTilt g)) * t)

/-- The angles on the torus of a point of the band. -/
def pushAngles (g : ℕ) (q : ℝ × ℝ) : Canon.Torus :=
  (Circle.exp (pushAngle g q.2), Circle.exp (Real.pi + 2 * Real.pi * q.1))

/-- The band through the base point across the first hole. -/
def pushBand (g : ℕ) (q : ℝ × ℝ) : Surface g := ofPoint (base g) (polarPoint g (pushAngles g q))

/-- The slope of the angle is positive, and at the levels `1` and `-1` it is a quarter turn. -/
theorem pushAngle_spec (g : ℕ) :
    0 < Real.tan (Real.pi / (2 * pushTilt g)) ∧ 1 < pushTilt g ∧
      pushAngle g 1 = Real.pi / 2 ∧ pushAngle g (-1) = -(Real.pi / 2) ∧ pushAngle g 0 = 0 := by
  have h1 : 1 < pushTilt g := by
    have : (0 : ℝ) < 1 / (2 * (3 * g + 5)) := by positivity
    unfold pushTilt; linarith
  have h2 : Real.pi / (2 * pushTilt g) < Real.pi / 2 :=
    div_lt_div_of_pos_left Real.pi_pos two_pos (by linarith)
  have h3 : 0 < Real.pi / (2 * pushTilt g) := by positivity
  have e : Real.arctan (Real.tan (Real.pi / (2 * pushTilt g))) = Real.pi / (2 * pushTilt g) :=
    Real.arctan_tan (by linarith [Real.pi_pos]) h2
  have h0 : pushTilt g ≠ 0 := by linarith
  refine ⟨Real.tan_pos_of_pos_of_lt_pi_div_two h3 h2, h1, ?_, ?_, by simp [pushAngle]⟩
  · rw [pushAngle, mul_one, e]; field_simp
  · rw [pushAngle, mul_neg, mul_one, Real.arctan_neg, e]; field_simp

/-- The angle stays within `π / 2 + 1 / (3 g + 5)`, so its cosine is above `-1 / (3 g + 5)`. -/
theorem neg_le_cos_pushAngle (g : ℕ) (t : ℝ) :
    -(1 / (3 * (g : ℝ) + 5)) ≤ Real.cos (pushAngle g t) ∧ |pushAngle g t| < Real.pi := by
  obtain ⟨-, h1, -⟩ := pushAngle_spec g
  set a := Real.arctan (Real.tan (Real.pi / (2 * pushTilt g)) * t)
  have ha : |a| ≤ Real.pi / 2 := abs_le.2
    ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  set δ := 1 / (3 * (g : ℝ) + 5) with hδ
  have hδ0 : 0 < δ ∧ δ ≤ 1 := ⟨by positivity, by
    rw [hδ, div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) g]⟩
  have hψ : |pushAngle g t| ≤ Real.pi / 2 + δ := by
    rw [pushAngle, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < pushTilt g)]
    have e : pushTilt g = 1 + δ / 2 := by rw [pushTilt, hδ]; field_simp
    refine (mul_le_mul_of_nonneg_left ha (by linarith)).trans ?_
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left Real.pi_le_four hδ0.1.le]
  refine ⟨?_, lt_of_le_of_lt hψ (by linarith [Real.two_le_pi, hδ0.2, Real.pi_gt_three])⟩
  rw [← Real.cos_abs]
  refine le_trans ?_ (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    (by linarith [Real.pi_gt_three, hδ0.2]) hψ)
  rw [add_comm, Real.cos_add_pi_div_two, neg_le_neg_iff]
  exact Real.sin_le hδ0.1.le

/-- The coordinates of the point of given angles of the band. -/
theorem polarPoint_pushAngles (g : ℕ) (q : ℝ × ℝ) :
    polarPoint g (pushAngles g q) =
      !₂[3 + -Real.cos (pushAngle g q.2) *
          ((1 + rayRim g (-Real.cos (pushAngle g q.2))) / 2 +
            (rayRim g (-Real.cos (pushAngle g q.2)) - 1) / 2 * Real.cos (2 * Real.pi * q.1)),
        -Real.sin (pushAngle g q.2) *
          ((1 + rayRim g (-Real.cos (pushAngle g q.2))) / 2 +
            (rayRim g (-Real.cos (pushAngle g q.2)) - 1) / 2 * Real.cos (2 * Real.pi * q.1)),
        -Real.sin (2 * Real.pi * q.1) * ((rayRim g (-Real.cos (pushAngle g q.2)) - 1) / 2) *
          rayStretch g (-Real.cos (pushAngle g q.2))
            ((1 + rayRim g (-Real.cos (pushAngle g q.2))) / 2 +
              (rayRim g (-Real.cos (pushAngle g q.2)) - 1) / 2 * Real.cos
              (2 * Real.pi * q.1))] := by
  simp only [polarPoint, polarSpace, pushAngles, rayDist, Circle.coe_exp,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  simp [Real.cos_add, Real.sin_add]

/-- The band is left of the abscissa `4`. -/
theorem polarPoint_pushAngles_le (hg : 0 < g) (q : ℝ × ℝ) :
    polarPoint g (pushAngles g q) 0 ≤ 4 := by
  obtain ⟨hc, -⟩ := neg_le_cos_pushAngle g q.2
  obtain ⟨h1, h2⟩ := rayDist_mem hg (pushAngles g q)
  simp only [polarPoint, polarSpace, Matrix.cons_val, PiLp.toLp_apply] at h1 h2 ⊢
  rw [show ((pushAngles g q).1 : ℂ).re = Real.cos (pushAngle g q.2) by
    simp [pushAngles, Complex.exp_ofReal_mul_I_re]] at h1 h2 ⊢
  set c := Real.cos (pushAngle g q.2)
  set ρ := rayDist g (-c) ((pushAngles g q).2 : ℂ)
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hT : rayRim g (-c) ≤ 3 * g + 5 := by
    have h : √((3 * (g : ℝ) + 2) ^ 2 - 9 + 9 * (-c) ^ 2) ≤ 3 * g + 2 :=
      Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith [Real.cos_sq_le_one (pushAngle g q.2)]⟩
    simp only [rayRim]
    linarith [Real.cos_le_one (pushAngle g q.2)]
  have e : (3 * (g : ℝ) + 5) * (1 / (3 * g + 5)) = 1 := by field_simp
  have := mul_le_mul_of_nonneg_right (neg_le.1 hc) (show 0 ≤ ρ by linarith)
  have := mul_le_mul_of_nonneg_right (h2.trans hT)
    (show (0 : ℝ) ≤ 1 / (3 * g + 5) by positivity)
  linarith

/-- The coordinates of a point of the band. -/
theorem incl_pushBand (hg : 0 < g) (q : ℝ × ℝ) :
    incl (pushBand g q) = polarPoint g (pushAngles g q) :=
  incl_ofPoint _ (rounded_polarPoint hg (by linarith [polarPoint_pushAngles_le hg q]))

/-- The band is smooth. -/
theorem contMDiff_pushBand (hg : 0 < g) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (pushBand g) := contMDiff_of_incl (by
  rw [show incl ∘ pushBand g = polarPoint g ∘ pushAngles g from funext (incl_pushBand hg)]
  refine (contMDiff_polarPoint hg).comp ?_
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ => pushAngle g q.2 :=
    contDiff_const.mul (Real.contDiff_arctan.comp (contDiff_const.mul contDiff_snd))
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ => Real.pi + 2 * Real.pi * q.1 := by fun_prop
  exact (contMDiff_circleExp.comp h1.contMDiff).prodMk (contMDiff_circleExp.comp h2.contMDiff))

/-- The band is an annular band. -/
theorem isAnnularBand_pushBand (hg : 0 < g) : IsAnnularBand (𝓡 2) (pushBand g) where
  contMDiff := contMDiff_pushBand hg
  periodic x s := by
    show ofPoint _ (polarPoint g _) = ofPoint _ (polarPoint g _)
    congr 2
    refine Prod.ext rfl ?_
    show Circle.exp _ = Circle.exp _
    rw [show Real.pi + 2 * Real.pi * (x + 1) = Real.pi + 2 * Real.pi * x + 2 * Real.pi by ring,
      Circle.exp_add, Circle.exp_two_pi, mul_one]
  injective_mod p q h := by
    have h' := congrArg (polarAngles g ∘ incl) h
    simp only [comp_apply, incl_pushBand hg, polarAngles_polarPoint hg, Prod.mk.injEq] at h'
    obtain ⟨h1, h2⟩ := h'
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Subtype.ext h2)
    refine ⟨?_, -m, ?_⟩
    · obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Subtype.ext h1)
      have hp := abs_lt.1 (neg_le_cos_pushAngle g p.2).2
      have hq := abs_lt.1 (neg_le_cos_pushAngle g q.2).2
      have hn' : n = 0 := by
        have : |(n : ℝ)| < 1 := by
          rw [abs_lt]
          constructor <;> nlinarith [Real.pi_pos]
        exact Int.abs_lt_one_iff.1 (by exact_mod_cast this)
      obtain ⟨hb, h1, -⟩ := pushAngle_spec g
      rw [hn', Int.cast_zero, zero_mul, add_zero, pushAngle, pushAngle] at hn
      exact mul_left_cancel₀ hb.ne' (Real.arctan_injective (mul_left_cancel₀ (by linarith) hn))
    · have hpi := Real.pi_pos
      have : 2 * Real.pi * p.1 = 2 * Real.pi * (q.1 + m) := by linarith
      have := mul_left_cancel₀ (by positivity) this
      push_cast
      linarith
  bijective_mfderiv q := by
    suffices h : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (pushBand g) q) from
      ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (pushBand g) q).toLinearMap)
        (show Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) by simp)).1 h⟩
    obtain ⟨d, hd, hψ⟩ : ∃ d > 0, HasDerivAt (pushAngle g) d q.2 := by
      obtain ⟨hb, ht, -⟩ := pushAngle_spec g
      refine ⟨_, ?_, ((hasDerivAt_id' q.2).const_mul _).arctan.const_mul _⟩
      positivity
    set f : ℝ × ℝ → ℂ × ℂ := fun v => (Complex.exp ((pushAngle g v.2 : ℝ) * Complex.I),
      Complex.exp ((Real.pi + 2 * Real.pi * v.1 : ℝ) * Complex.I))
    have hf : HasFDerivAt f _ q :=
      ((Complex.ofRealCLM.hasFDerivAt.comp q
        (hψ.comp_hasFDerivAt q (hasFDerivAt_snd (𝕜 := ℝ) (p := q)))).mul_const
          Complex.I).cexp.prodMk
        ((Complex.ofRealCLM.hasFDerivAt.comp q
          (((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).const_mul (2 * Real.pi)).const_add
            Real.pi)).mul_const Complex.I).cexp
    have hinj : Injective (fderiv ℝ f q) := (injective_iff_map_eq_zero _).2 fun v hv => by
      rw [hf.fderiv] at hv
      simp [Prod.ext_iff, Real.pi_ne_zero, hd.ne', Complex.exp_ne_zero] at hv
      exact Prod.ext hv.2 hv.1
    have hq : 0 < (incl (pushBand g q) 0 - 3) ^ 2 + incl (pushBand g q) 1 ^ 2 := by
      have ht := (rayDist_mem hg (pushAngles g q)).1
      rw [incl_pushBand hg]
      simp only [polarPoint, polarSpace, Matrix.cons_val]
      have hn := Circle.normSq_coe (pushAngles g q).1
      rw [Complex.normSq_apply] at hn
      set t := rayDist g (-((pushAngles g q).1 : ℂ).re) ((pushAngles g q).2 : ℂ)
      calc 0 < t ^ 2 := by positivity
        _ = _ := by linear_combination (-t ^ 2) * hn
    have hG : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ × ℂ) (polarAngles g ∘ incl) (pushBand g q) :=
      ((contDiffAt_polarAngles hg hq).contMDiffAt.comp _
        contMDiff_incl.contMDiffAt).mdifferentiableAt (by simp)
    have hcomp := mfderiv_comp q hG ((contMDiff_pushBand hg).mdifferentiableAt (by simp))
    rw [show (polarAngles g ∘ incl) ∘ pushBand g = f from funext fun v => by
      simp only [comp_apply, incl_pushBand hg, polarAngles_polarPoint hg, pushAngles, f,
        Circle.coe_exp],
      mfderiv_eq_fderiv] at hcomp
    intro u v huv
    have := congrArg (mfderiv (𝓡 2) 𝓘(ℝ, ℂ × ℂ) (polarAngles g ∘ incl) (pushBand g q)) huv
    exact hinj (((DFunLike.congr_fun hcomp u).trans this).trans (DFunLike.congr_fun hcomp v).symm)

/-- The band goes through the base point. -/
theorem pushBand_zero (hg : 0 < g) : pushBand g (0, 0) = base g := by
  refine isEmbedding_incl.injective ?_
  rw [incl_pushBand hg, polarPoint_pushAngles]
  have hR : √((3 * (g : ℝ) + 2) ^ 2) = 3 * g + 2 := Real.sqrt_sq (by positivity)
  show _ = !₂[-(3 * (g : ℝ) + 2), 0, 0]
  simp [(pushAngle_spec g).2.2.2.2, rayRim, hR]
  ring

/-- A curve at the level of a quarter turn is the curve across the hole on the other side. -/
private theorem range_pushBand_quarter (hg : 0 < g) {t : ℝ} (s : Bool)
    (hs : pushAngle g t = -sign s * (Real.pi / 2)) :
    range (fun u => pushBand g (u, t)) = (arcCurve g s hg).range := by
  have hsin : Real.sin (pushAngle g t) = -sign s := by
    rw [hs]; cases s <;> simp [sign]
  have hcos : Real.cos (pushAngle g t) = 0 := by
    rw [hs]; cases s <;> simp [sign]
  have key : ∀ u, pushBand g (-u, t) = arcCurve g s hg u := fun u => by
    refine isEmbedding_incl.injective (PiLp.ext fun i => ?_)
    show incl (pushBand g (-u, t)) i = incl (arcBand g 0 s (u, 0)) i
    have hT : rim g 3 = √((3 * (g : ℝ) + 2) ^ 2 - 9) := by rw [rim]; norm_num
    have hab : incl (pushBand g (-u, t)) 0 = incl (arcBand g 0 s (u, 0)) 0 ∧
        incl (pushBand g (-u, t)) 1 = incl (arcBand g 0 s (u, 0)) 1 := by
      rw [incl_pushBand hg, polarPoint_pushAngles, incl_arcBand hg]
      simp [hcos, hsin, rayRim, arcPoint, arcPlane, arcAbscissa, holeAbscissa, arcMiddle,
        arcRadius, holeEdge, hT]
    fin_cases i
    · exact hab.1
    · exact hab.2
    · have hsq := (sq_height (pushBand g (-u, t))).trans
        ((profile_congr hab.1 hab.2).trans (sq_height (arcBand g 0 s (u, 0))).symm)
      obtain ⟨-, hρ⟩ := rayDist_mem hg (pushAngles g (-u, t))
      obtain ⟨-, -, hr, hS⟩ := arcPlane_mem hg ((u, 0) : ℝ × ℝ)
      obtain ⟨hT0, -⟩ := rayRim_spec hg (show (0 : ℝ) ^ 2 ≤ 1 by norm_num)
      rw [incl_pushBand hg, polarPoint_pushAngles, incl_arcBand hg] at hsq ⊢
      simp only [hcos, neg_zero, arcPoint, Matrix.cons_val, PiLp.toLp_apply, mul_neg, Real.sin_neg,
        Real.cos_neg, neg_neg, arcAbscissa, Real.arctan_zero, zero_div, add_zero] at hsq ⊢
      have e : arcRadius g 0 (holeAbscissa 0) = (rayRim g 0 - 1) / 2 := by
        simp [arcRadius, holeAbscissa, holeEdge, rayRim, hT]
      rw [e] at hsq ⊢
      set S := rayStretch g 0 ((1 + rayRim g 0) / 2 +
        (rayRim g 0 - 1) / 2 * Real.cos (2 * Real.pi * u))
      have hS0 : 0 < S := (rayStretch_pos hg (by norm_num) (by
        nlinarith [Real.neg_one_le_cos (2 * Real.pi * u)])).2
      simp only [Fin.reduceFinMk, Matrix.cons_val]
      rcases eq_or_ne (Real.sin (2 * Real.pi * u)) 0 with h0 | h0
      · simp [h0]
      · have hS' := Real.sqrt_pos.2 hS
        set Q := √(arcStretch g 0 (arcPlane g 0 (u, 0)))
        have hne : ((rayRim g 0 - 1) / 2) * Real.sin (2 * Real.pi * u) ≠ 0 :=
          mul_ne_zero (by linarith) h0
        have : S ^ 2 = Q ^ 2 := mul_left_cancel₀ (pow_ne_zero 2 hne) (by linear_combination hsq)
        rw [(pow_left_inj₀ hS0.le hS'.le two_ne_zero).1 this]
        ring
  refine Subset.antisymm (range_subset_iff.2 fun u => ⟨-u, ?_⟩)
    (range_subset_iff.2 fun u => ⟨-u, key u⟩)
  rw [← key, neg_neg]

/-- The curve at the level `1` is the curve across the hole on the negative side. -/
theorem range_pushBand_one (hg : 0 < g) :
    range (fun u => pushBand g (u, 1)) = (arcCurve g false hg).range :=
  range_pushBand_quarter hg false (by simp [(pushAngle_spec g).2.2.1, sign])

/-- The curve at the level `-1` is the curve across the hole on the positive side. -/
theorem range_pushBand_neg_one (hg : 0 < g) :
    range (fun u => pushBand g (u, -1)) = (arcCurve g true hg).range :=
  range_pushBand_quarter hg true (by simp [(pushAngle_spec g).2.2.2.1, sign])

/-- The band is positively oriented. -/
theorem isOrientationPreserving_pushBand (hg : 0 < g) :
    IsOrientationPreserving planeManifoldOrientation (StandardCollar.orientation g)
      (pushBand g) := by
  have hb := isAnnularBand_pushBand hg
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  obtain ⟨htan, htilt, -, -, hψ0⟩ := pushAngle_spec g
  set u₀ : ℝ × ℝ := (-(1 / 4), 0)
  have hc : Real.cos (2 * Real.pi * -(1 / 4)) = 0 := by
    rw [show 2 * Real.pi * -(1 / 4) = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
  have hs : Real.sin (2 * Real.pi * -(1 / 4)) = -1 := by
    rw [show 2 * Real.pi * -(1 / 4) = -(Real.pi / 2) by ring, Real.sin_neg, Real.sin_pi_div_two]
  have hR : √((3 * (g : ℝ) + 2) ^ 2) = 3 * g + 2 := Real.sqrt_sq (by positivity)
  have hT : rayRim g (-1) = 3 * g + 5 := by
    simp [rayRim, hR]; ring
  have hS := (rayStretch_pos (c := (-1 : ℝ)) hg (by norm_num)
    (show 0 < (1 + (3 * (g : ℝ) + 5)) / 2 by positivity)).2
  have hp : incl (pushBand g u₀) = !₂[-(3 * (g : ℝ)) / 2, 0,
      (3 * g + 4) / 2 * rayStretch g (-1) ((1 + (3 * g + 5)) / 2)] := by
    rw [incl_pushBand hg, polarPoint_pushAngles]
    simp only [u₀, hψ0, Real.cos_zero, Real.sin_zero, hc, hs, hT, mul_zero, add_zero, neg_zero,
      zero_mul, neg_neg, one_mul]
    congr 1
    ext i
    fin_cases i <;> simp <;> (try left) <;> ring
  have hz : 0 < incl (pushBand g u₀) 2 := by
    rw [hp]; simp; exact mul_pos (by positivity) hS
  have hflat : profile g =ᶠ[𝓝 (incl (pushBand g u₀))] fun _ => edge := by
    have hF : ∀ j, 1 / 2 < factor g j (incl (pushBand g u₀)) := fun j => by
      rw [hp]
      rcases j with _ | i
      · simp [factor]; nlinarith
      · simp [factor]; nlinarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)]
    filter_upwards [eventually_all.2 fun j => ((contDiff_factor g j).continuous.continuousAt
      ).eventually (eventually_gt_nhds (hF j))] with a ha
    exact profile_eq_edge fun j => (ha j).le
  have h : PreservesOrientationAt planeManifoldOrientation (StandardCollar.orientation g)
      (pushBand g) u₀ := by
    refine (preservesOrientationAt_plane hz hflat).of_comp_left ?_
      (contMDiff_plane.mdifferentiableAt (by simp)) (hb.contMDiff.mdifferentiableAt (by simp))
    show PreservesOrientation (differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) _ _).toLinearMap
      planeOrientation planeOrientation
    rw [differential, mfderiv_eq_fderiv]
    refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    set F := plane ∘ pushBand g
    have hFd : DifferentiableAt ℝ F u₀ :=
      ((contMDiff_plane.comp hb.contMDiff).contDiff.differentiable (by simp)) _
    set L := fderiv ℝ F u₀
    have hFe : ∀ v : ℝ × ℝ, F v = (3 + -Real.cos (pushAngle g v.2) *
          ((1 + rayRim g (-Real.cos (pushAngle g v.2))) / 2 +
            (rayRim g (-Real.cos (pushAngle g v.2)) - 1) / 2 * Real.cos (2 * Real.pi * v.1)),
        -Real.sin (pushAngle g v.2) *
          ((1 + rayRim g (-Real.cos (pushAngle g v.2))) / 2 +
            (rayRim g (-Real.cos (pushAngle g v.2)) - 1) / 2 * Real.cos (2 * Real.pi * v.1))) :=
      fun v => by simp [F, plane, incl_pushBand hg, polarPoint_pushAngles]
    have hx : L (1, 0) = (-((3 * (g : ℝ) + 4) / 2 * (2 * Real.pi)), 0) := by
      refine (hFd.hasFDerivAt.comp_hasDerivAt (-(1 / 4) : ℝ)
        ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ (0 : ℝ)))).unique ?_
      have : (fun x : ℝ => F (x, 0)) = fun x => (3 + -1 * ((1 + (3 * (g : ℝ) + 5)) / 2 +
          (3 * g + 5 - 1) / 2 * Real.cos (2 * Real.pi * x)), 0) := funext fun x => by
        simp [hFe, hψ0, hT]
      rw [show (F ∘ fun x : ℝ => (x, (0 : ℝ))) = _ from this]
      refine HasDerivAt.prodMk ?_ (hasDerivAt_const _ _)
      refine ((((((hasDerivAt_id' (-(1 / 4) : ℝ)).const_mul (2 * Real.pi)).cos.const_mul
        ((3 * (g : ℝ) + 5 - 1) / 2)).const_add ((1 + (3 * (g : ℝ) + 5)) / 2)).const_mul
        (-1 : ℝ)).const_add 3).congr_deriv ?_
      rw [hs]; ring
    have hy : (L (0, 1)).2 = -(pushTilt g * Real.tan (Real.pi / (2 * pushTilt g))) *
        ((1 + (3 * g + 5)) / 2) := by
      refine ((hasFDerivAt_snd (p := F u₀)).comp_hasDerivAt (0 : ℝ)
        (hFd.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          ((hasDerivAt_const (0 : ℝ) (-(1 / 4) : ℝ)).prodMk (hasDerivAt_id' (0 : ℝ))))).unique ?_
      have : (fun t : ℝ => (F (-(1 / 4), t)).2) = fun t => -Real.sin (pushAngle g t) *
          ((1 + rayRim g (-Real.cos (pushAngle g t))) / 2) := funext fun t => by
        rw [hFe]
        simp only [hc, mul_zero, add_zero]
      rw [show (Prod.snd ∘ F ∘ fun t : ℝ => (-(1 / 4 : ℝ), t)) = _ from this]
      have hψ : HasDerivAt (pushAngle g)
          (pushTilt g * Real.tan (Real.pi / (2 * pushTilt g))) 0 := by
        refine (((hasDerivAt_id' (0 : ℝ)).const_mul _).arctan.const_mul _).congr_deriv ?_
        simp
      have hρ : HasDerivAt (fun t => (1 + rayRim g (-Real.cos (pushAngle g t))) / 2) _ 0 :=
        (((((contDiff_rayRim hg).differentiable (by simp) _).hasDerivAt.comp (0 : ℝ)
          hψ.cos.neg)).const_add 1).div_const 2
      refine (hψ.sin.neg.mul hρ).congr_deriv ?_
      simp [hψ0, hT]
    rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, hx, hy]
    have := Real.pi_pos
    positivity
  exact fun q => PreservesOrientationAt.of_isPreconnected isPreconnected_univ
    (fun y _ => (hb.contMDiff.of_le (by simp)) y) (fun y _ => hb.bijective_mfderiv y)
    (mem_univ u₀) h (mem_univ q)

/-- The core read from the base point is the inverse of the loop across the first hole. -/
theorem fromPath_pushBand (hg : 0 < g) (ℓ : Path (base g) (base g))
    (hℓ : ∀ t : I, ℓ t = pushBand g (t, 0)) :
    FundamentalGroup.fromPath (mk ℓ) = ((loops g).s 0)⁻¹ := by
  set γ : ℝ → Surface g := fun u => pushBand g (u, 0)
  have hR : √((3 * (g : ℝ) + 2) ^ 2) = 3 * g + 2 := Real.sqrt_sq (by positivity)
  have hγi : ∀ u, incl (γ u) 1 = 0 ∧ ∃ K > 0, incl (γ u) 2 = -Real.sin (2 * Real.pi * u) * K := by
    intro u
    simp only [γ, incl_pushBand hg, polarPoint_pushAngles, (pushAngle_spec g).2.2.2.2,
        Real.cos_zero,
      Real.sin_zero, Matrix.cons_val, PiLp.toLp_apply, neg_zero, zero_mul, true_and]
    obtain ⟨h1, -⟩ := rayRim_spec (c := (-1 : ℝ)) hg (by norm_num)
    refine ⟨_, mul_pos (show 0 < (rayRim g (-1) - 1) / 2 by linarith)
      (rayStretch_pos (c := (-1 : ℝ)) hg (by norm_num)
        (show 0 < (1 + rayRim g (-1)) / 2 + (rayRim g (-1) - 1) / 2 *
          Real.cos (2 * Real.pi * u) by nlinarith [Real.neg_one_le_cos (2 * Real.pi * u)])).2,
      by ring⟩
  have hq : ∀ (b : Bool) u, sign b * Real.sin (2 * Real.pi * u) ≤ 0 →
      γ u ∈ quarter g (true, b) := fun b u hu => by
    obtain ⟨h1, K, hK, h2⟩ := hγi u
    refine ⟨by simp [h1], ?_⟩
    show 0 ≤ sign b * incl (γ u) 2
    rw [h2]; nlinarith
  have hb : γ (1 / 2) = rightEnd g 0 := by
    refine (lift_plane (b := true) (p := γ (1 / 2)) ?_).symm.trans (congrArg (lift g true) ?_)
    · obtain ⟨-, K, -, h2⟩ := hγi (1 / 2)
      rw [h2, sin_turn_half]
      simp
    · simp [γ, plane, incl_pushBand hg, polarPoint_pushAngles, (pushAngle_spec g).2.2.2.2, rayRim,
        hR, show 2 * Real.pi * 2⁻¹ = Real.pi by ring]
      ring
  have h0 : γ 0 = base g := pushBand_zero hg
  rw [show FundamentalGroup.fromPath (mk ℓ) = FundamentalGroup.fromPath
      (mk (((Path.refl (base g)).trans ℓ).trans (Path.refl (base g)).symm)) from ?_,
    fromPath_two_quarters (γ := γ) (q := (true, false)) (q' := (true, true))
      ((contMDiff_pushBand hg).continuous.comp (by fun_prop))
      (fun u => (isAnnularBand_pushBand hg).periodic u 0)
      (fun u hu => hq false u (by simpa [sign] using sin_turn_nonneg hu))
      (fun u hu => hq true u (by simpa [sign] using sin_turn_nonpos hu))
      (h0 ▸ base_mem _) (h0 ▸ base_mem _) (hb ▸ rightEnd_mem 0 _) (hb ▸ rightEnd_mem 0 _)
      (t₀ := 0) ⟨le_rfl, by norm_num⟩ (Path.refl _) (by simp [base_mem]) ℓ
      (fun t => (hℓ t).trans (congrArg γ (zero_add _).symm))]
  · show _ = (arcLoop g 0)⁻¹
    rw [arcLoop, inv_inv, crossing]
    have key : ∀ {a b : Surface g}, a = base g → b = rightEnd g 0 →
        ∀ (ha : a ∈ quarter g (true, false)) (ha' : a ∈ quarter g (true, true))
          (hb : b ∈ quarter g (true, false)) (hb' : b ∈ quarter g (true, true)),
        switch ha ha' * switch hb' hb = switch (rightEnd_mem (g := g) 0 (true, true))
          (rightEnd_mem 0 (true, false)) := by
      rintro a b rfl rfl _ _ _ _
      rw [switch_base, one_mul]
    exact key h0 hb _ _ _ _
  · simp

end Canon.StandardSurface

end
