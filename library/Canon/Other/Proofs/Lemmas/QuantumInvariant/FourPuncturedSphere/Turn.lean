import Canon.Other.Proofs.Lemmas.Manifold.FourPuncturedSphere.HalfTurn
import Canon.Other.Proofs.Lemmas.Manifold.FourPuncturedSphere.PictureSpace
import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.Crossing

/-!
# Turning two strands of a picture about each other

The motion of a half turn, run at each height for a time that depends on the height, moves space.
It carries framed vertical strands over the two turned points along as strands with the same
framing; if the time is zero above and one half below a window, they become the crossed strands
of that window.

## Main definitions

* `Canon.FourPuncturedSphere.heightTurn`: the motion of space;
* `Canon.FourPuncturedSphere.crossTime`: the time that makes the crossed strands.

## Main results

* `Canon.FourPuncturedSphere.push_crossTurn_straight`: the straight strands become crossed.
-/

noncomputable section

open Set Filter Bundle
open scoped Manifold ContDiff Topology

namespace Canon.FourPuncturedSphere

open Skein Skein.PlanePicture Skein.FrameParity

/-- Space moved at each height by the half turn motion for the time given by the height. -/
def heightTurn (c : ℝ) (τ : ℝ → ℝ) (hτ : ContDiff ℝ ∞ τ) : AmbientIsotopy where
  toFun s p := pictureEquiv (turnPath c (s * τ (p 2)) (planeCoord p), p 2)
  invFun s p := pictureEquiv ((turnPath c (s * τ (p 2))).symm (planeCoord p), p 2)
  smooth := by
    have hz : ContDiff ℝ ∞ fun q : ℝ × E3 => q.2 2 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_snd
    exact pictureEquiv.contDiff.comp (((contDiff_turnPath c).comp
      ((contDiff_fst.mul (hτ.comp hz)).prodMk (planeCoord.contDiff.comp contDiff_snd))).prodMk hz)
  smooth_inv := by
    have hz : ContDiff ℝ ∞ fun q : ℝ × E3 => q.2 2 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp contDiff_snd
    exact pictureEquiv.contDiff.comp (((contDiff_turnPath_symm c).comp
      ((contDiff_fst.mul (hτ.comp hz)).prodMk (planeCoord.contDiff.comp contDiff_snd))).prodMk hz)
  left_inv s p := by
    have h : ∀ v : ℂ × ℝ, planeCoord (pictureEquiv v) = v.1 ∧ pictureEquiv v 2 = v.2 := fun v =>
      Prod.ext_iff.1 ((pictureEquiv_symm_apply _).symm.trans (pictureEquiv.symm_apply_apply v))
    refine pictureEquiv.symm.injective ?_
    simp only [ContinuousLinearEquiv.symm_apply_apply, pictureEquiv_symm_apply, (h _).1, (h _).2,
      Homeomorph.symm_apply_apply]
  right_inv s p := by
    have h : ∀ v : ℂ × ℝ, planeCoord (pictureEquiv v) = v.1 ∧ pictureEquiv v 2 = v.2 := fun v =>
      Prod.ext_iff.1 ((pictureEquiv_symm_apply _).symm.trans (pictureEquiv.symm_apply_apply v))
    refine pictureEquiv.symm.injective ?_
    simp only [ContinuousLinearEquiv.symm_apply_apply, pictureEquiv_symm_apply, (h _).1, (h _).2,
      Homeomorph.apply_symm_apply]
  map_zero p := by
    refine pictureEquiv.symm.injective ?_
    simp only [ContinuousLinearEquiv.symm_apply_apply, pictureEquiv_symm_apply, zero_mul,
      turnPath_zero]

variable {c : ℝ} {τ : ℝ → ℝ} (hτ : ContDiff ℝ ∞ τ)

/-- The end of the motion. -/
theorem heightTurn_one_apply (p : E3) :
    (heightTurn c τ hτ).toFun 1 p =
      pictureEquiv (turnPath c (τ (p 2)) (planeCoord p), p 2) := by
  show pictureEquiv _ = _
  rw [one_mul]

/-- A map of space that is the identity near a point keeps every framed point over it. -/
theorem push_eq_self_of_eventually {ψ : AmbientIsotopy} {p : TangentBundle (𝓡 3) E3}
    (h : ∀ᶠ x in 𝓝 p.proj, ψ.toFun 1 x = x) : SpaceBracket.push ψ p = p := by
  refine TotalSpace.ext h.self_of_nhds (heq_of_eq ?_)
  show (mfderiv (𝓡 3) (𝓡 3) (ψ.toFun 1) p.proj p.2 : E3) = p.2
  rw [Filter.EventuallyEq.mfderiv_eq (show ψ.toFun 1 =ᶠ[𝓝 p.proj] id from h), mfderiv_id]
  rfl

/-- Far from the centre the motion moves nothing. -/
theorem push_heightTurn_of_far {p : TangentBundle (𝓡 3) E3}
    (h : 1 < ‖planeCoord p.proj - c‖) : SpaceBracket.push (heightTurn c τ hτ) p = p := by
  refine push_eq_self_of_eventually ?_
  filter_upwards [(isOpen_lt continuous_const
    (planeCoord.continuous.sub continuous_const).norm).mem_nhds h] with x hx
  rw [heightTurn_one_apply, turnPath_of_one_le (le_of_lt hx), ← pictureEquiv_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Where the time vanishes the motion moves nothing. -/
theorem push_heightTurn_of_zero {p : TangentBundle (𝓡 3) E3}
    (h : ∀ᶠ z in 𝓝 (p.proj 2), τ z = 0) : SpaceBracket.push (heightTurn c τ hτ) p = p := by
  refine push_eq_self_of_eventually ?_
  filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt.eventually h]
    with x hx
  rw [heightTurn_one_apply, show τ (x 2) = 0 from hx, turnPath_zero, ← pictureEquiv_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Two motions whose times agree near a height agree on the framed points over it. -/
theorem push_heightTurn_congr {τ' : ℝ → ℝ} (hτ' : ContDiff ℝ ∞ τ') {p : TangentBundle (𝓡 3) E3}
    (h : τ =ᶠ[𝓝 (p.proj 2)] τ') :
    SpaceBracket.push (heightTurn c τ hτ) p = SpaceBracket.push (heightTurn c τ' hτ') p := by
  have he : (heightTurn c τ hτ).toFun 1 =ᶠ[𝓝 p.proj] (heightTurn c τ' hτ').toFun 1 := by
    filter_upwards
      [(EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousAt.eventually h] with x hx
    rw [heightTurn_one_apply, heightTurn_one_apply, show τ (x 2) = τ' (x 2) from hx]
  refine TotalSpace.ext he.self_of_nhds (heq_of_eq ?_)
  show (mfderiv (𝓡 3) (𝓡 3) ((heightTurn c τ hτ).toFun 1) p.proj p.2 : E3) =
    (mfderiv (𝓡 3) (𝓡 3) ((heightTurn c τ' hτ').toFun 1) p.proj p.2 : E3)
  rw [he.mfderiv_eq]
  rfl

/-- A strand over one of the turned points is carried along with its framing by the normal. -/
theorem push_heightTurn_normal (side : Bool) (z : ℝ) :
    SpaceBracket.push (heightTurn c τ hτ) ⟨pictureEquiv (pairPoint c side, z), normal⟩ =
      ⟨pictureEquiv (c + (pairPoint c side - c) * circlePoint (τ z), z), normal⟩ := by
  set x := pictureEquiv (pairPoint c side, z) with hx
  have hline : ∀ t : ℝ, pictureEquiv.symm (x + t • normal) =
      (pairPoint c side + t * Complex.I, z) := fun t => by
    rw [map_add, map_smul, hx, ContinuousLinearEquiv.symm_apply_apply, pictureEquiv_symm_apply]
    refine Prod.ext ?_ (by simp [normal])
    apply Complex.ext <;> simp [normal, planeCoord_apply]
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (heightTurn c τ hτ).toFun 1 (x + t • normal) =
      pictureEquiv (c + (pairPoint c side - c) * circlePoint (τ z), z) + t • normal := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 / 5 by norm_num)] with t ht
    have h := hline t
    rw [pictureEquiv_symm_apply, Prod.mk.injEq] at h
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at ht
    rw [heightTurn_one_apply, h.1, h.2, turnPath_near side (by
      rw [add_sub_cancel_left, norm_mul, Complex.norm_I, Complex.norm_real, mul_one]
      exact ht), add_sub_cancel_left, show (c : ℂ) + (pairPoint c side - c) * circlePoint (τ z) +
        t * Complex.I = (c + (pairPoint c side - c) * circlePoint (τ z)) + t • Complex.I by
          rw [Complex.real_smul]]
    rw [show ((c : ℂ) + (pairPoint c side - c) * circlePoint (τ z) + t • Complex.I, z) =
      ((c : ℂ) + (pairPoint c side - c) * circlePoint (τ z), z) + t • (Complex.I, (0 : ℝ)) by simp,
      map_add, map_smul]
    congr 2
    ext k
    fin_cases k <;> simp [normal]
  refine TotalSpace.ext ?_ (heq_of_eq ?_)
  · simpa [hx] using hev.self_of_nhds
  show (mfderiv (𝓡 3) (𝓡 3) ((heightTurn c τ hτ).toFun 1) x normal : E3) = normal
  rw [mfderiv_eq_fderiv]
  have h1 : HasDerivAt (fun t : ℝ => x + t • normal) normal 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const normal).const_add x
  have h2 := (((heightTurn c τ hτ).contDiff_toFun 1).differentiable (by simp)
    (x + (0 : ℝ) • normal)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have h4 : HasDerivAt (fun t : ℝ =>
      pictureEquiv (c + (pairPoint c side - c) * circlePoint (τ z), z) + t • normal) normal 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const normal).const_add
      (pictureEquiv (c + (pairPoint c side - c) * circlePoint (τ z), z))
  rw [zero_smul, add_zero] at h2
  exact h2.unique (h4.congr_of_eventuallyEq hev)

/-- The time that makes a crossing: none above, a half turn below, in between the angle of the
crossed strands. -/
def crossTime (z : ℝ) : ℝ :=
  (Complex.arg (-Complex.I * ⟨squash z, bridge z⟩) + Real.pi / 2) / (2 * Real.pi)

/-- The argument of the time avoids the cut. -/
theorem crossTime_mem_slitPlane (z : ℝ) :
    -Complex.I * ⟨squash z, bridge z⟩ ∈ Complex.slitPlane := by
  rcases (bridge_nonneg z).eq_or_lt with h | h
  · refine .inr ?_
    have := size_sq z
    rw [← h, zero_pow two_ne_zero, add_zero] at this
    simp only [Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      neg_zero, zero_mul, zero_add, neg_one_mul, ne_eq, neg_eq_zero]
    exact fun e => (pow_pos (size_pos z) 2).ne' (by rw [this, e]; simp)
  · exact .inl (by simpa using h)

/-- The time is smooth. -/
theorem contDiff_crossTime : ContDiff ℝ ∞ crossTime := by
  have hw : ContDiff ℝ ∞ fun z => -Complex.I * (⟨squash z, bridge z⟩ : ℂ) :=
    contDiff_const.mul (contDiff_mk contDiff_squash contDiff_bridge)
  refine (ContDiff.add ?_ contDiff_const).div_const _
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  simp only [← Complex.log_im]
  exact Complex.imCLM.contDiff.contDiffAt.comp z
    (((Complex.contDiffAt_log (crossTime_mem_slitPlane z)).restrict_scalars ℝ).comp z
      hw.contDiffAt)

/-- Above the window the time is zero. -/
theorem crossTime_of_ge {z : ℝ} (h : 1 / 2 ≤ z) : crossTime z = 0 := by
  have hb := bridge_eq_zero (h.trans (le_abs_self z))
  have hs : 0 < squash z := squash_zero ▸ strictMono_squash (by linarith)
  have e : Complex.arg (-Complex.I * ⟨squash z, bridge z⟩) = -(Real.pi / 2) :=
    Complex.arg_eq_neg_pi_div_two_iff.2 ⟨by simp [hb], by simpa using hs⟩
  rw [crossTime, e]
  simp

/-- Below the window the time is one half. -/
theorem crossTime_of_le {z : ℝ} (h : z ≤ -(1 / 2)) : crossTime z = 1 / 2 := by
  have hb := bridge_eq_zero (z := z) (le_abs'.2 (.inl h))
  have hs : squash z < 0 := squash_zero ▸ strictMono_squash (by linarith)
  have e : Complex.arg (-Complex.I * ⟨squash z, bridge z⟩) = Real.pi / 2 :=
    Complex.arg_eq_pi_div_two_iff.2 ⟨by simp [hb], by simpa using hs⟩
  rw [crossTime, e]
  field_simp
  ring

/-- The direction at the time. -/
theorem circlePoint_crossTime (z : ℝ) :
    circlePoint (crossTime z) = ⟨squash z / size z, bridge z / size z⟩ := by
  set w : ℂ := ⟨squash z, bridge z⟩
  have hn : ‖-Complex.I * w‖ = size z := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_def, Complex.normSq_apply, size]
    congr 1
    simp [w]
    ring
  have h := Complex.norm_mul_exp_arg_mul_I (-Complex.I * w)
  rw [hn] at h
  have e : circlePoint (crossTime z) =
      Complex.exp (Complex.arg (-Complex.I * w) * Complex.I) * Complex.I := by
    have hπ : ((2 * Real.pi * crossTime z : ℝ) : ℂ) * Complex.I =
        Complex.arg (-Complex.I * w) * Complex.I + (Real.pi / 2 : ℂ) * Complex.I := by
      rw [crossTime, show 2 * Real.pi * ((Complex.arg (-Complex.I * w) + Real.pi / 2) /
        (2 * Real.pi)) = Complex.arg (-Complex.I * w) + Real.pi / 2 by
          field_simp [Real.pi_ne_zero]]
      push_cast
      ring
    rw [circlePoint, hπ, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
  have h' : (size z : ℂ) * circlePoint (crossTime z) = w := by
    rw [e, ← mul_assoc, h]
    linear_combination -w * Complex.I_mul_I
  have hp := size_pos z
  apply Complex.ext
  · rw [eq_div_iff hp.ne', mul_comm]
    simpa [w] using congrArg Complex.re h'
  · rw [eq_div_iff hp.ne', mul_comm]
    simpa [w] using congrArg Complex.im h'

/-- **The straight strands become crossed**, the right one passing in front. -/
theorem push_crossTurn_straight (c : ℝ) (side : Bool) (z : ℝ) :
    SpaceBracket.push (heightTurn c crossTime contDiff_crossTime)
        (framedPoint ⟨c + cond side (1 / 2) (-(1 / 2)), z⟩) =
      ⟨crossPoint c side z, normal⟩ := by
  have e : framedPoint ⟨c + cond side (1 / 2) (-(1 / 2)), z⟩ =
      ⟨pictureEquiv (pairPoint c side, z), normal⟩ := by
    refine TotalSpace.ext ?_ HEq.rfl
    ext k
    fin_cases k <;> simp [spacePoint, pairPoint]
  rw [e, push_heightTurn_normal, circlePoint_crossTime]
  refine congrArg (fun x : E3 => (⟨x, normal⟩ : TangentBundle (𝓡 3) E3)) ?_
  have := size_pos z
  ext k
  cases side <;> fin_cases k <;> simp [crossPoint, pairPoint] <;> ring

end Canon.FourPuncturedSphere

end
