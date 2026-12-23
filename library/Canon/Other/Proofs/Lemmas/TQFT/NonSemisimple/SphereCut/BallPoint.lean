import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Space as a capped ball in the open unit ball

A positive radial embedding of space into the open unit ball carries a point at the distance `q`
from the centre, where `q² ≥ 1/2`, to the distance `exp (-1 / (q² + 4))`. A height on the positive
reals grows from zero to one over the unit ball without the centre and is `1 + 4 log ρ` for
`ρ` near one, which is the height of the collar of a cylinder read in the radial collar of the
ball. On these points the two together give the height `q² / (q² + 4)`, which the inversion in the
sphere of radius two turns upside down.

## Main definitions

* `Canon.ballPoint`, `Canon.ballHeight`.

## Main results

* `Canon.isPositiveEmbedding_ballPoint`, `Canon.norm_ballPoint_lt`
* `Canon.ballHeight_norm_ballPoint`
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff InnerProductSpace

namespace Canon

open Real (exp log smoothTransition)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The factor of the embedding at the squared distance `u`. -/
def ballFactor (u : ℝ) : ℝ := exp (-1 / (u + 4)) / √(u + smoothTransition (1 - 2 * u))

/-- The radial embedding of space in the open unit ball. -/
def ballPoint (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := ballFactor (‖v‖ ^ 2) • v

private lemma radicand_pos {u : ℝ} (hu : -(1 / 8) < u) :
    0 < u + smoothTransition (1 - 2 * u) := by
  rcases le_or_gt u 0 with h | h
  · rw [smoothTransition.one_of_one_le (by linarith)]
    linarith
  · linarith [smoothTransition.nonneg (1 - 2 * u)]

private lemma contDiffOn_ballFactor : ContDiffOn ℝ ∞ ballFactor (Ioi (-(1 / 8))) := fun u hu => by
  have h1 : ContDiffAt ℝ ∞ (fun u : ℝ => exp (-1 / (u + 4))) u :=
    (contDiffAt_const.div (contDiffAt_id.add contDiffAt_const) (by
      show u + 4 ≠ 0
      linarith [show -(1 / 8) < u from hu])).exp
  have h2 : ContDiffAt ℝ ∞ (fun u : ℝ => u + smoothTransition (1 - 2 * u)) u :=
    contDiffAt_id.add (smoothTransition.contDiffAt.comp u
      (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)))
  exact (h1.div (h2.sqrt (radicand_pos hu).ne')
    (Real.sqrt_pos.2 (radicand_pos hu)).ne').contDiffWithinAt

/-- The embedding is smooth. -/
lemma contDiff_ballPoint : ContDiff ℝ ∞ ballPoint := by
  suffices h : ContDiff ℝ ∞ (fun v : E3 => ballFactor (‖v‖ ^ 2)) from h.smul contDiff_id
  refine contDiffOn_univ.1 ?_
  exact contDiffOn_ballFactor.comp ((contDiff_norm_sq ℝ (E := E3)).contDiffOn) fun v _ => by
    show -(1 / 8) < ‖v‖ ^ 2
    nlinarith [sq_nonneg ‖v‖]

lemma ballFactor_pos {u : ℝ} (hu : 0 ≤ u) : 0 < ballFactor u :=
  div_pos (Real.exp_pos _) (Real.sqrt_pos.2 (radicand_pos (by linarith)))

/-- The factor of a derivative along the radius: it is positive. -/
private lemma add_deriv_ballFactor_pos {u : ℝ} (hu : 0 ≤ u) :
    0 < ballFactor u + 2 * u * deriv ballFactor u := by
  set w := fun u : ℝ => u + smoothTransition (1 - 2 * u) with hwdef
  have hw : 0 < w u := radicand_pos (by linarith)
  have hσd : DifferentiableAt ℝ smoothTransition (1 - 2 * u) :=
    smoothTransition.contDiffAt.differentiableAt (n := ∞) (by simp)
  have hd1 : HasDerivAt (fun u : ℝ => exp (-1 / (u + 4)))
      (exp (-1 / (u + 4)) * (1 / (u + 4) ^ 2)) u := by
    refine (((hasDerivAt_const u (-1 : ℝ)).fun_div ((hasDerivAt_id' u).add_const 4)
      (by linarith)).exp).congr_deriv ?_
    ring
  have hd2 : HasDerivAt w (1 - 2 * deriv smoothTransition (1 - 2 * u)) u := by
    refine ((hasDerivAt_id' u).add (hσd.hasDerivAt.comp u
      (((hasDerivAt_id' u).const_mul 2).const_sub 1))).congr_deriv ?_
    ring
  have hd : HasDerivAt ballFactor _ u := hd1.div (hd2.sqrt hw.ne') (Real.sqrt_pos.2 hw).ne'
  rw [hd.deriv]
  set s := √(w u) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hw
  have hs2 : s ^ 2 = w u := Real.sq_sqrt hw.le
  set E := exp (-1 / (u + 4))
  set D := deriv smoothTransition (1 - 2 * u)
  have hD : 0 ≤ D := smoothTransition.monotone.deriv_nonneg
  have hE : 0 < E := Real.exp_pos _
  show 0 < E / s + 2 * u * ((E * (1 / (u + 4) ^ 2) * s - E * ((1 - 2 * D) / (2 * s))) / s ^ 2)
  have key : E / s + 2 * u * ((E * (1 / (u + 4) ^ 2) * s - E * ((1 - 2 * D) / (2 * s))) / s ^ 2) =
      E / s ^ 3 * (2 * u * w u / (u + 4) ^ 2 + (w u - u + 2 * u * D)) := by
    rw [← hs2]
    field_simp
    ring
  rw [key]
  refine mul_pos (div_pos hE (pow_pos hs0 3)) ?_
  have h0 : 0 ≤ w u - u := by simpa [hwdef] using smoothTransition.nonneg (1 - 2 * u)
  rcases hu.eq_or_lt with rfl | hu'
  · simp only [hwdef]
    norm_num [smoothTransition.one_of_one_le]
  · have := div_pos (mul_pos (mul_pos two_pos hu') hw) (pow_pos (show 0 < u + 4 by linarith) 2)
    nlinarith [mul_nonneg hu hD]

/-- The differential of the embedding. -/
lemma fderiv_ballPoint (v h : EuclideanSpace ℝ (Fin 3)) : fderiv ℝ ballPoint v h =
    ballFactor (‖v‖ ^ 2) • h + (2 * ⟪v, h⟫_ℝ * deriv ballFactor (‖v‖ ^ 2)) • v := by
  have hn : HasFDerivAt (fun x : E3 => ‖x‖ ^ 2) (2 • innerSL ℝ v) v :=
    (hasStrictFDerivAt_norm_sq v).hasFDerivAt
  have hG : HasDerivAt ballFactor (deriv ballFactor (‖v‖ ^ 2)) (‖v‖ ^ 2) :=
    ((contDiffOn_ballFactor.contDiffAt (Ioi_mem_nhds (by nlinarith [sq_nonneg ‖v‖]))
      ).differentiableAt (by simp)).hasDerivAt
  refine (DFunLike.congr_fun (((hG.comp_hasFDerivAt v hn).smul (hasFDerivAt_id v)).fderiv) h).trans
    ?_
  simp
  ring_nf

/-- The differential of the embedding is injective. -/
lemma injective_fderiv_ballPoint (v : EuclideanSpace ℝ (Fin 3)) :
    Injective (fderiv ℝ ballPoint v) := by
  refine (injective_iff_map_eq_zero _).2 fun h hh => ?_
  rw [fderiv_ballPoint] at hh
  have hG := ballFactor_pos (sq_nonneg ‖v‖)
  have hi := congrArg (fun x => ⟪v, x⟫_ℝ) hh
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    inner_zero_right] at hi
  have h0 : ⟪v, h⟫_ℝ = 0 := by
    have : ⟪v, h⟫_ℝ *
        (ballFactor (‖v‖ ^ 2) + 2 * ‖v‖ ^ 2 * deriv ballFactor (‖v‖ ^ 2)) = 0 := by
      linear_combination hi
    exact (mul_eq_zero.1 this).resolve_right (add_deriv_ballFactor_pos (sq_nonneg ‖v‖)).ne'
  rw [h0, mul_zero, zero_mul, zero_smul, add_zero] at hh
  exact (smul_eq_zero.1 hh).resolve_left hG.ne'

lemma norm_ballPoint (v : EuclideanSpace ℝ (Fin 3)) :
    ‖ballPoint v‖ = ballFactor (‖v‖ ^ 2) * ‖v‖ := by
  rw [ballPoint, norm_smul, Real.norm_of_nonneg (ballFactor_pos (sq_nonneg _)).le]

/-- The embedding lands in the open unit ball. -/
lemma norm_ballPoint_lt (v : EuclideanSpace ℝ (Fin 3)) : ‖ballPoint v‖ < 1 := by
  set u := ‖v‖ ^ 2 with hu
  have hw := radicand_pos (u := u) (by nlinarith [sq_nonneg ‖v‖])
  have hle : ‖v‖ / √(u + smoothTransition (1 - 2 * u)) ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.2 hw), ← Real.sqrt_sq (norm_nonneg v), ← hu]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (smoothTransition.nonneg _))
  have hE : exp (-1 / (u + 4)) < 1 :=
    Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  calc ‖ballPoint v‖ = exp (-1 / (u + 4)) * (‖v‖ / √(u + smoothTransition (1 - 2 * u))) := by
        rw [norm_ballPoint, ballFactor, ← hu]; ring
    _ ≤ exp (-1 / (u + 4)) := mul_le_of_le_one_right (Real.exp_pos _).le hle
    _ < 1 := hE

/-- From the squared distance one half on the factor is the expected one. -/
lemma ballFactor_eq {u : ℝ} (hu : 1 / 2 ≤ u) : ballFactor u = exp (-1 / (u + 4)) / √u := by
  rw [ballFactor, smoothTransition.zero_of_nonpos (by linarith), add_zero]

/-- From the squared distance one half on the distance is the expected one. -/
lemma norm_ballPoint_eq {v : EuclideanSpace ℝ (Fin 3)} (hv : 1 / 2 ≤ ‖v‖ ^ 2) :
    ‖ballPoint v‖ = exp (-1 / (‖v‖ ^ 2 + 4)) := by
  have h0 : ‖v‖ ≠ 0 := by
    intro h
    rw [h] at hv
    norm_num at hv
  rw [norm_ballPoint, ballFactor_eq hv, Real.sqrt_sq (norm_nonneg _), div_mul_cancel₀ _ h0]

/-- Along a ray the distances increase. -/
private lemma strictMonoOn_radius :
    StrictMonoOn (fun q : ℝ => ballFactor (q ^ 2) * q) (Ici 0) := by
  have hd : ∀ q : ℝ, HasDerivAt (fun q : ℝ => ballFactor (q ^ 2) * q)
      (ballFactor (q ^ 2) + 2 * q ^ 2 * deriv ballFactor (q ^ 2)) q := fun q => by
    refine ((((contDiffOn_ballFactor.contDiffAt (Ioi_mem_nhds (by nlinarith [sq_nonneg q]))
      ).differentiableAt (by simp)).hasDerivAt.comp q (hasDerivAt_pow 2 q)).mul
        (hasDerivAt_id' q)).congr_deriv ?_
    simp
    ring
  exact strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
    (fun q _ => (hd q).continuousAt.continuousWithinAt) (fun q _ => (hd q).hasDerivWithinAt)
    fun q _ => add_deriv_ballFactor_pos (sq_nonneg q)

lemma injective_ballPoint : Injective ballPoint := fun v w h => by
  have hn : ‖v‖ = ‖w‖ := by
    refine strictMonoOn_radius.injOn (norm_nonneg v) (norm_nonneg w) ?_
    simpa [norm_ballPoint] using congrArg norm h
  rw [ballPoint, ballPoint, hn] at h
  exact smul_right_injective _ (ballFactor_pos (sq_nonneg _)).ne' h

/-- The embedding keeps the order of the distances from the centre. -/
lemma norm_ballPoint_le {v w : EuclideanSpace ℝ (Fin 3)} (h : ‖v‖ ≤ ‖w‖) :
    ‖ballPoint v‖ ≤ ‖ballPoint w‖ := by
  rw [norm_ballPoint, norm_ballPoint]
  exact strictMonoOn_radius.monotoneOn (norm_nonneg v) (norm_nonneg w) h

/-- The embedding reaches every point of the open unit ball. -/
lemma exists_ballPoint_eq {w : EuclideanSpace ℝ (Fin 3)} (hw : ‖w‖ < 1) :
    ∃ v, ballPoint v = w := by
  rcases eq_or_ne w 0 with rfl | h0
  · exact ⟨0, by simp [ballPoint]⟩
  have hρ : 0 < ‖w‖ := norm_pos_iff.2 h0
  set L := -log ‖w‖ with hL
  have hL0 : 0 < L := by linarith [Real.log_neg hρ hw]
  set Q := max 1 (1 / L) with hQ
  have hQ1 : 1 ≤ Q := le_max_left _ _
  have hQL : 1 ≤ L * Q := (div_mul_cancel₀ 1 hL0.ne').ge.trans
    (by rw [mul_comm L]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hL0.le)
  have htop : ‖w‖ ≤ ballFactor (Q ^ 2) * Q := by
    rw [ballFactor_eq (by nlinarith), Real.sqrt_sq (by linarith),
      div_mul_cancel₀ _ (by linarith : Q ≠ 0), ← Real.log_le_iff_le_exp hρ, neg_div,
      le_neg, ← hL, div_le_iff₀ (by positivity)]
    nlinarith
  have hc : ContinuousOn (fun q : ℝ => ballFactor (q ^ 2) * q) (Icc 0 Q) :=
    (contDiffOn_ballFactor.continuousOn.comp (continuous_pow 2).continuousOn fun q _ => by
      show -(1 / 8) < q ^ 2
      nlinarith [sq_nonneg q]).mul continuousOn_id
  obtain ⟨q, hq, hqw⟩ := intermediate_value_Icc (by linarith) hc
    (show ‖w‖ ∈ Icc (ballFactor ((0 : ℝ) ^ 2) * 0) (ballFactor (Q ^ 2) * Q) by
      simp only [mul_zero]
      exact ⟨hρ.le, htop⟩)
  refine ⟨(q / ‖w‖) • w, ?_⟩
  have hn : ‖(q / ‖w‖) • w‖ = q := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hq.1 hρ.le), div_mul_cancel₀ _ hρ.ne']
  simp only at hqw
  rw [ballPoint, hn, smul_smul, mul_div_assoc', hqw, div_self hρ.ne', one_smul]

/-- The embedding is a positive one. -/
theorem isPositiveEmbedding_ballPoint :
    Skein.IsPositiveEmbedding (standardOrientation 3) ballPoint := by
  have hsm : ContMDiff (𝓡 3) (𝓡 3) ∞ ballPoint := contDiff_ballPoint.contMDiff
  refine Skein.isPositiveEmbedding_of_isOrientationPreserving hsm injective_ballPoint fun v => ?_
  have hd : ∀ x, differential (𝓡 3) (𝓡 3) ballPoint x = fderiv ℝ ballPoint x :=
    fun x => mfderiv_eq_fderiv
  have hb : ∀ x, Bijective (differential (𝓡 3) (𝓡 3) ballPoint x) := fun x => by
    rw [hd]
    exact ⟨injective_fderiv_ballPoint x,
      LinearMap.injective_iff_surjective.1 (injective_fderiv_ballPoint x)⟩
  refine PreservesOrientationAt.of_isPreconnected isPreconnected_univ
    (fun y _ => (hsm y).of_le (by simp)) (fun y _ => hb y) (mem_univ (0 : E3)) ?_ (mem_univ v)
  show PreservesOrientation (differential (𝓡 3) (𝓡 3) ballPoint 0).toLinearMap _ _
  have e : (differential (𝓡 3) (𝓡 3) ballPoint (0 : E3)).toLinearMap =
      ballFactor 0 • LinearMap.id :=
    LinearMap.ext fun h => (DFunLike.congr_fun (hd 0) h).trans (by simp [fderiv_ballPoint])
  erw [e, preservesOrientation_self_iff_det_pos]
  simpa using pow_pos (ballFactor_pos le_rfl) 3

/-- A bend of the line onto the positive reals that fixes the numbers from one tenth on. -/
def heightBend (z : ℝ) : ℝ :=
  smoothTransition (20 * z - 1) * z + (1 - smoothTransition (20 * z - 1)) * (exp z / 100)

lemma heightBend_eq {z : ℝ} (hz : 1 / 10 ≤ z) : heightBend z = z := by
  rw [heightBend, smoothTransition.one_of_one_le (by linarith)]
  ring

lemma contDiff_heightBend : ContDiff ℝ ∞ heightBend := by
  have h : ContDiff ℝ ∞ fun z : ℝ => smoothTransition (20 * z - 1) :=
    smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact (h.mul contDiff_id).add ((contDiff_const.sub h).mul (Real.contDiff_exp.div_const _))

lemma heightBend_pos (z : ℝ) : 0 < heightBend z := by
  rcases le_or_gt (1 / 20) z with hz | hz
  · have h1 := smoothTransition.le_one (20 * z - 1)
    have h2 := Real.exp_pos z
    have h3 : (0 : ℝ) ≤ 1 - smoothTransition (20 * z - 1) := by linarith
    rcases (smoothTransition.nonneg (20 * z - 1)).eq_or_lt with h | h
    · rw [heightBend, ← h]
      linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos h (by linarith))
        (mul_nonneg h3 (by positivity))
  · rw [heightBend, smoothTransition.zero_of_nonpos (by linarith)]
    linarith [Real.exp_pos z]

lemma heightBend_le_one {z : ℝ} (hz : z ≤ 1) : heightBend z ≤ 1 := by
  have h := smoothTransition.le_one (20 * z - 1)
  have h' := smoothTransition.nonneg (20 * z - 1)
  have he : exp z / 100 ≤ 1 := by
    linarith [Real.exp_le_exp.2 hz, Real.exp_one_lt_three, Real.exp_pos z]
  rw [heightBend]
  nlinarith

lemma deriv_heightBend_pos (z : ℝ) : 0 < deriv heightBend z := by
  set D := deriv smoothTransition (20 * z - 1) with hD
  have hσ : HasDerivAt (fun z : ℝ => smoothTransition (20 * z - 1)) (20 * D) z := by
    refine ((smoothTransition.contDiffAt.differentiableAt (n := ∞) (by simp)).hasDerivAt.comp z
      (((hasDerivAt_id' z).const_mul 20).sub_const 1)).congr_deriv ?_
    ring
  have hd : HasDerivAt heightBend (20 * D * z + smoothTransition (20 * z - 1) +
      (-(20 * D) * (exp z / 100) + (1 - smoothTransition (20 * z - 1)) * (exp z / 100))) z := by
    refine ((hσ.mul (hasDerivAt_id' z)).add ((hσ.const_sub 1).mul
      ((Real.hasDerivAt_exp z).div_const 100))).congr_deriv ?_
    ring
  rw [hd.deriv]
  have hE := Real.exp_pos z
  have h0 := smoothTransition.nonneg (20 * z - 1)
  have h1 := smoothTransition.le_one (20 * z - 1)
  have hDE : 0 ≤ D * (z - exp z / 100) := by
    rcases le_or_gt z (1 / 20) with h | h
    · have : D = 0 := by
        refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun y => ?_)
        rw [smoothTransition.zero_of_nonpos (by linarith)]
        exact smoothTransition.nonneg y
      rw [this, zero_mul]
    · rcases le_or_gt z 1 with h' | h'
      · refine mul_nonneg smoothTransition.monotone.deriv_nonneg ?_
        linarith [Real.exp_le_exp.2 h', Real.exp_one_lt_three]
      · have : D = 0 := by
          refine IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun y => ?_)
          rw [smoothTransition.one_of_one_le (x := 20 * z - 1) (by linarith)]
          exact smoothTransition.le_one y
        rw [this, zero_mul]
  rcases h0.eq_or_lt with h | h
  · rw [← h]
    nlinarith
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) hE.le]

/-- The height at a distance from the centre of the unit ball. -/
def ballHeight (ρ : ℝ) : ℝ := heightBend (1 + 4 * log ρ)

lemma ballHeight_pos (ρ : ℝ) : 0 < ballHeight ρ := heightBend_pos _

lemma ballHeight_le_one {ρ : ℝ} (h0 : 0 ≤ ρ) (hρ : ρ ≤ 1) : ballHeight ρ ≤ 1 :=
  heightBend_le_one (by linarith [Real.log_nonpos h0 hρ])

lemma ballHeight_eq {ρ : ℝ} (h : 1 / 10 ≤ 1 + 4 * log ρ) : ballHeight ρ = 1 + 4 * log ρ :=
  heightBend_eq h

/-- The height of the image of a point from the squared distance one half on. -/
theorem ballHeight_norm_ballPoint {v : EuclideanSpace ℝ (Fin 3)} (hv : 1 / 2 ≤ ‖v‖ ^ 2) :
    ballHeight ‖ballPoint v‖ = ‖v‖ ^ 2 / (‖v‖ ^ 2 + 4) := by
  have hpos : 0 < ‖v‖ ^ 2 + 4 := by positivity
  have e : 1 + 4 * (-1 / (‖v‖ ^ 2 + 4)) = ‖v‖ ^ 2 / (‖v‖ ^ 2 + 4) := by field_simp; ring
  rw [norm_ballPoint_eq hv, ballHeight, Real.log_exp, e, heightBend_eq]
  rw [le_div_iff₀ hpos]
  linarith

end Canon

end
