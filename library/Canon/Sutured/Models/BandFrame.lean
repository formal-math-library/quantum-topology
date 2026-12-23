import Canon.Sutured.Basic
import Canon.Sutured.Models.BallExample

/-!
# The frame of the equatorial band

An outward vector, the velocity along the circle and the velocity upwards form a positive frame
of the ball at every point of the band about the equator.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Module Set Manifold Topology

noncomputable section

namespace Sutured.Test

attribute [local instance] finrank_real_complex_fact'

/-- The standard band has positive frames. -/
theorem positive_band (z : Circle) (t : ℝ) (ν : TangentSpace (𝓡∂ 3) (band (z, t)))
    (hν : IsOutwardPointing (𝓡∂ 3) (band (z, t)) ν) :
    IsPositiveFrame (ClosedBall.orientation 3) (band (z, t))
      ![ν, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => band (z * Circle.exp s, t)) 0 (1 : ℝ),
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => band (z, s)) t (1 : ℝ)] := by
  let p : ClosedBall 3 := band (z, t)
  have hp : band (z, t) = p := rfl
  set D : TangentSpace (𝓡∂ 3) p → EuclideanSpace ℝ (Fin 3) :=
    fun v => mvfderiv (𝓡∂ 3) (ClosedBall.val : ClosedBall 3 → _) p v
  have hd : ∀ (c : ℝ → ClosedBall 3) (s₀ : ℝ) (hc0 : c s₀ = p),
      MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c s₀ → ∀ w, HasDerivAt (fun s => (c s).val) w s₀ →
      D (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c s₀ (1 : ℝ)) = w := by
    intro c s₀ hc0 hc w hw
    have hval : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (ClosedBall.val : ClosedBall 3 → _) (c s₀) :=
      (ClosedBall.contMDiff_val (c s₀)).mdifferentiableAt (by simp)
    have h1 := mvfderiv_comp_mfderiv hval hc
    have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (ClosedBall.val ∘ c) s₀ = fderiv ℝ (ClosedBall.val ∘ c) s₀ := mfderiv_eq_fderiv
    have h3 := congrArg (fun L => L (1 : ℝ)) h1
    simp only [mvfderiv] at h3
    rw [hc0] at h3
    refine h3.symm.trans ?_
    rw [h2]
    exact congrArg (fun L : ℝ →L[ℝ] _ => L 1) hw.hasFDerivAt.fderiv |>.trans (by simp)
  set x := (z : ℂ).re
  set y := (z : ℂ).im
  set r := (Real.sqrt (1 + t ^ 2))⁻¹ with hr
  have hxy : x ^ 2 + y ^ 2 = 1 := by
    simp only [x, y]; rw [← Complex.sq_norm_sub_sq_re, Circle.norm_coe]; ring
  have hrpos : 0 < r := by positivity
  have hr2 : r ^ 2 * (1 + t ^ 2) = 1 := by
    rw [hr, inv_pow, Real.sq_sqrt (by positivity)]; field_simp
  have hA : D (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => band (z * Circle.exp s, t)) 0 (1 : ℝ)) =
      !₂[-(r * y), r * x, 0] := by
    refine hd _ _ (by simp [p]) ?_ _ ?_
    · exact ((contMDiff_band.comp ((contMDiff_const.mul contMDiff_circleExp).prodMk
        contMDiff_const)) 0).mdifferentiableAt (by simp)
    · refine hasDerivAt_euclidean ?_
      intro i
      have hc : HasDerivAt (fun s : ℝ => Real.cos s) 0 0 := by
        simpa using Real.hasDerivAt_cos 0
      have hs : HasDerivAt (fun s : ℝ => Real.sin s) 1 0 := by
        simpa using Real.hasDerivAt_sin 0
      fin_cases i
      · have := ((hc.const_mul x).sub (hs.const_mul y)).const_mul r
        refine (this.congr_deriv (by simp)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s => ?_)
        simp [band, bandPoint, x, y, r, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im, Complex.mul_re]
      · have := ((hs.const_mul x).add (hc.const_mul y)).const_mul r
        refine (this.congr_deriv (by simp)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s => ?_)
        simp [band, bandPoint, x, y, r, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im, Complex.mul_im]
      · simpa [band, bandPoint] using hasDerivAt_const (0 : ℝ) (r * t)
  have hB : D (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => band (z, s)) t (1 : ℝ)) =
      !₂[-(t * r ^ 3) * x, -(t * r ^ 3) * y, r ^ 3] := by
    refine hd _ _ rfl ?_ _ ?_
    · exact ((contMDiff_band.comp (contMDiff_const.prodMk contMDiff_id)) t).mdifferentiableAt
        (by simp)
    · refine hasDerivAt_euclidean ?_
      intro i
      have h := hasDerivAt_sqrt_inv t
      fin_cases i
      · simpa [band, bandPoint, x, r] using h.mul_const x
      · simpa [band, bandPoint, y, r] using h.mul_const y
      · have := h.mul (hasDerivAt_id t)
        refine (this.congr_deriv ?_).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s => ?_)
        · simp [← hr]
          linear_combination (-r) * hr2
        · simp [band, bandPoint]
  have hn : ‖p.val‖ = 1 := norm_bandPoint (z, t)
  have hN := (ClosedBall.isOutwardPointing_iff_inner_pos hn ν).1 hν
  have hpv : p.val = r • !₂[x, y, t] := rfl
  set u := D ν
  have hu : 0 < u 0 * (r * x) + u 1 * (r * y) + u 2 * (r * t) := by
    simpa [u, D, hpv, PiLp.inner_apply, Fin.sum_univ_three, mul_comm, mul_left_comm] using hN
  have hdet : 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      ![u, !₂[-(r * y), r * x, 0], !₂[-(t * r ^ 3) * x, -(t * r ^ 3) * y, r ^ 3]] := by
    rw [Basis.det_apply, Matrix.det_fin_three]
    simp [Basis.toMatrix_apply]
    have h3 := mul_pos (pow_pos hrpos 3) hu
    have e : r * y * (t * r ^ 3 * y) * u 2 + t * r ^ 3 * x * (r * x) * u 2 =
        r ^ 3 * (u 2 * (r * t)) := by linear_combination (r ^ 4 * t * u 2) * hxy
    linarith
  set v : Fin 3 → TangentSpace (𝓡∂ 3) p :=
    ![ν, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => band (z * Circle.exp s, t)) 0 (1 : ℝ),
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => band (z, s)) t (1 : ℝ)]
  have hvw : (fun i => D (v i)) =
      ![u, !₂[-(r * y), r * x, 0], !₂[-(t * r ^ 3) * x, -(t * r ^ 3) * y, r ^ 3]] := by
    funext i; fin_cases i <;> simp [v, u, hA, hB]
  obtain ⟨hli, -⟩ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.is_basis_iff_det.2
    (isUnit_iff_ne_zero.2 hdet.ne')
  have hvli : LinearIndependent ℝ v := by
    rw [← hvw] at hli
    exact LinearIndependent.of_comp
      (mvfderiv (𝓡∂ 3) (ClosedBall.val : ClosedBall 3 → _) p).toLinearMap hli
  have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) :=
    ⟨Fin.cast finrank_euclideanSpace_fin.symm 0⟩
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡∂ 3) p) :=
    basisOfLinearIndependentOfCardEqFinrank
      (hvli.comp (Fin.cast finrank_euclideanSpace_fin) (Fin.cast_injective _))
      (Fintype.card_fin _)
  have hb : ∀ i, b i = v (Fin.cast finrank_euclideanSpace_fin i) := fun i =>
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) i
  refine ⟨b, hb, (ClosedBall.orientation_eq_iff_det_pos p b).2 ?_⟩
  convert hdet using 2
  rw [← hvw]
  funext i
  simp only [D, hb]
  rfl

end Sutured.Test
