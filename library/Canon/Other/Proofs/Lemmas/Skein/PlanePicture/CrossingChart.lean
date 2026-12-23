import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.Basic
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Skein.SkeinModule
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The chart of a crossing between two strands of a picture

Two vertical strands of a picture that make half a turn around each other pass, in the chart
below, exactly through the model crossing. The horizontal coordinate is divided by the length of
the vector from the centre to a strand, so that outside the middle the strands are vertical lines
at distance one half from the centre.

## Main results

* `Canon.Skein.PlanePicture.isPositiveEmbedding_crossingChart`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Skein.PlanePicture

open FrameParity

/-- An increasing odd map of the line onto the interval `(-1,1)`, steep at zero. -/
def squash (u : ℝ) : ℝ := 3 * u / √(1 + 9 * u ^ 2)

lemma sqrt_one_add_pos (u : ℝ) : 0 < √(1 + 9 * u ^ 2) := Real.sqrt_pos.2 (by positivity)

lemma contDiff_squash : ContDiff ℝ ∞ squash :=
  (contDiff_const.mul contDiff_id).div ((contDiff_const.add
    (contDiff_const.mul (contDiff_id.pow 2))).sqrt fun _ => by positivity)
    fun u => (sqrt_one_add_pos u).ne'

@[simp] lemma squash_zero : squash 0 = 0 := by simp [squash]

lemma squash_neg (u : ℝ) : squash (-u) = -squash u := by simp [squash, neg_div]

lemma abs_squash_lt_one (u : ℝ) : |squash u| < 1 := by
  rw [squash, abs_div, abs_of_pos (sqrt_one_add_pos u), div_lt_one (sqrt_one_add_pos u)]
  exact (Real.lt_sqrt (abs_nonneg _)).2 (by rw [sq_abs]; nlinarith)

lemma hasDerivAt_squash (u : ℝ) :
    HasDerivAt squash (3 / ((1 + 9 * u ^ 2) * √(1 + 9 * u ^ 2))) u := by
  have hp : (0 : ℝ) < 1 + 9 * u ^ 2 := by positivity
  have h : HasDerivAt (fun u : ℝ => √(1 + 9 * u ^ 2)) _ u :=
    ((((hasDerivAt_id u).pow 2).const_mul 9).const_add 1).sqrt hp.ne'
  refine (((hasDerivAt_id u).const_mul 3).div h (sqrt_one_add_pos u).ne').congr_deriv ?_
  have hs := Real.sq_sqrt hp.le
  have := sqrt_one_add_pos u
  simp only [id, Nat.cast_ofNat, Pi.pow_apply]
  field_simp
  simp only [hs]
  ring

lemma strictMono_squash : StrictMono squash :=
  strictMono_of_hasDerivAt_pos hasDerivAt_squash fun u => by
    have := sqrt_one_add_pos u; positivity

lemma abs_squash (u : ℝ) : |squash u| = squash |u| := by
  rcases abs_cases u with ⟨h, hu⟩ | ⟨h, hu⟩ <;> rw [h]
  · exact abs_of_nonneg (squash_zero ▸ strictMono_squash.monotone hu)
  · rw [squash_neg]
    exact abs_of_nonpos (squash_zero ▸ strictMono_squash.monotone hu.le)

/-- The height of the bridge of the crossing. -/
def bridge (z : ℝ) : ℝ := 16 * bend (z ^ 2)

lemma contDiff_bridge : ContDiff ℝ ∞ bridge :=
  contDiff_const.mul (contDiff_bend.comp (contDiff_id.pow 2))

lemma bridge_nonneg (z : ℝ) : 0 ≤ bridge z := mul_nonneg (by norm_num) (bend_nonneg _)

lemma bridge_eq_zero {z : ℝ} (h : 1 / 2 ≤ |z|) : bridge z = 0 := by
  rw [bridge, bend_eq_zero (by rw [← sq_abs]; nlinarith), mul_zero]

/-- The length of the vector from the centre of the crossing to a strand. -/
def size (z : ℝ) : ℝ := √(squash z ^ 2 + bridge z ^ 2)

lemma half_le_size (z : ℝ) : 1 / 2 ≤ size z := by
  refine Real.le_sqrt_of_sq_le ?_
  rcases le_or_gt (1 / 4) |z| with h | h
  · have h1 : squash (1 / 4) ≤ |squash z| :=
      (abs_squash z).symm ▸ strictMono_squash.monotone h
    have h2 : 1 / 2 ≤ squash (1 / 4) := by
      rw [squash, le_div_iff₀ (sqrt_one_add_pos _)]
      nlinarith [Real.sqrt_nonneg (1 + 9 * (1 / 4 : ℝ) ^ 2),
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 + 9 * (1 / 4) ^ 2)]
    nlinarith [sq_abs (squash z), sq_nonneg (bridge z)]
  · have hz : 1 / 2 ≤ 1 - 4 * z ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg z]
    have h1 : 1 / 2 ≤ Real.smoothTransition (1 - 4 * z ^ 2) := by
      rcases le_or_gt 1 (1 - 4 * z ^ 2) with h' | h'
      · rw [Real.smoothTransition.one_of_one_le h']; norm_num
      · rw [← smoothTransition_half]
        exact smoothTransition_strictMonoOn.monotoneOn ⟨by norm_num, by norm_num⟩
          ⟨by linarith, h'.le⟩ hz
    have h2 : 1 / 2 ≤ bridge z := by rw [bridge, bend]; linarith
    nlinarith [sq_nonneg (squash z)]

lemma size_pos (z : ℝ) : 0 < size z := lt_of_lt_of_le (by norm_num) (half_le_size z)

lemma size_sq (z : ℝ) : size z ^ 2 = squash z ^ 2 + bridge z ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma contDiff_size : ContDiff ℝ ∞ size :=
  ((contDiff_squash.pow 2).add (contDiff_bridge.pow 2)).sqrt fun z h => by
    have := size_sq z
    rw [h] at this
    exact (pow_pos (size_pos z) 2).ne' this

lemma abs_squash_le_size (z : ℝ) : |squash z| ≤ size z :=
  Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

lemma size_eq_of_le {z : ℝ} (h : 1 / 2 ≤ |z|) : size z = squash |z| := by
  rw [size, bridge_eq_zero h, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, abs_squash]

/-- The chart of a crossing of two strands at the abscissae `c ± 1/2`. -/
def crossingChart (c : ℝ) (p : E3) : E3 :=
  !₂[c + squash (p 0 + p 1) / (2 * size (p 0 - p 1)),
    (32 * p 2 - bridge (p 0 - p 1)) / (2 * size (p 0 - p 1)), p 0 - p 1]

lemma contDiff_crossingChart (c : ℝ) : ContDiff ℝ ∞ (crossingChart c) := by
  have hp := fun k : Fin 3 => (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff (n := ∞)
  have hz : ContDiff ℝ ∞ fun p : E3 => 2 * size (p 0 - p 1) :=
    contDiff_const.mul (contDiff_size.comp ((hp 0).sub (hp 1)))
  have hne : ∀ p : E3, 2 * size (p 0 - p 1) ≠ 0 := fun p => by
    have := size_pos (p 0 - p 1); positivity
  refine contDiff_piLp' 2 fun k => ?_
  fin_cases k <;> simp [crossingChart]
  · exact contDiff_const.add ((contDiff_squash.comp ((hp 0).add (hp 1))).div hz hne)
  · exact ((contDiff_const.mul (hp 2)).sub (contDiff_bridge.comp ((hp 0).sub (hp 1)))).div hz hne
  · exact (hp 0).sub (hp 1)

lemma injective_crossingChart (c : ℝ) : Injective (crossingChart c) := fun p q h => by
  have h0 := congrArg (fun x : E3 => x 0) h
  have h1 := congrArg (fun x : E3 => x 1) h
  have h2 := congrArg (fun x : E3 => x 2) h
  simp [crossingChart] at h0 h1 h2
  have := size_pos (q 0 - q 1)
  rw [h2, div_left_inj' (by positivity)] at h0 h1
  have hs := strictMono_squash.injective h0
  ext k
  fin_cases k <;> simp <;> linarith

/-- The chart is a positive embedding of space. -/
theorem isPositiveEmbedding_crossingChart (c : ℝ) :
    IsPositiveEmbedding (standardOrientation 3) (crossingChart c) := by
  refine isPositiveEmbedding_of_isOrientationPreserving (contDiff_crossingChart c).contMDiff
    (injective_crossingChart c) fun q => ?_
  show PreservesOrientation (differential (𝓡 3) (𝓡 3) (crossingChart c) q).toLinearMap
    (euclideanOrientation 3) (euclideanOrientation 3)
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  let X := squash (q 0 + q 1)
  let N := 2 * size (q 0 - q 1)
  obtain ⟨N', hN⟩ : ∃ N' : ℝ, HasDerivAt (fun z => 2 * size z) N' (q 0 - q 1) :=
    ⟨_, ((contDiff_size.differentiable (by simp) _).hasDerivAt).const_mul 2⟩
  obtain ⟨B', hB⟩ : ∃ B' : ℝ, HasDerivAt bridge B' (q 0 - q 1) :=
    ⟨_, (contDiff_bridge.differentiable (by simp) _).hasDerivAt⟩
  obtain ⟨X', hX', hX⟩ : ∃ X' : ℝ, 0 < X' ∧ HasDerivAt squash X' (q 0 + q 1) :=
    ⟨_, by have := sqrt_one_add_pos (q 0 + q 1); positivity, hasDerivAt_squash _⟩
  have hN0 : 0 < 2 * size (q 0 - q 1) := by have := size_pos (q 0 - q 1); positivity
  have hcoord : ∀ k : Fin 3, HasFDerivAt (fun p : E3 => p k)
      (EuclideanSpace.proj (𝕜 := ℝ) k) q := fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
  have hs := (hcoord 0).add (hcoord 1)
  have hz := (hcoord 0).sub (hcoord 1)
  have hNf := hN.comp_hasFDerivAt q hz
  have hi := (hasDerivAt_inv hN0.ne').comp_hasFDerivAt q hNf
  have hx := ((hX.comp_hasFDerivAt q hs).mul hi).const_add c
  have hy := (((hcoord 2).const_mul 32).sub (hB.comp_hasFDerivAt q hz)).mul hi
  have key : ∀ v : E3, fderiv ℝ (crossingChart c) q v =
      !₂[((2 * size (q 0 - q 1))⁻¹ * X') * (v 0 + v 1) +
          squash (q 0 + q 1) * (-((2 * size (q 0 - q 1)) ^ 2)⁻¹ * (N' * (v 0 - v 1))),
        (2 * size (q 0 - q 1))⁻¹ * (32 * v 2 - B' * (v 0 - v 1)) +
          (32 * q 2 - bridge (q 0 - q 1)) * (-((2 * size (q 0 - q 1)) ^ 2)⁻¹ * (N' * (v 0 - v 1))),
        v 0 - v 1] := fun v => by
    have hd := ((contDiff_crossingChart c).differentiable (by simp) q).hasFDerivAt
    have hk : ∀ k : Fin 3, HasFDerivAt (fun p => crossingChart c p k)
        ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (fderiv ℝ (crossingChart c) q)) q := fun k =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp q hd
    have e0 := DFunLike.congr_fun ((hk 0).unique (hx.congr_of_eventuallyEq (.of_forall fun p => by
      simp [crossingChart, div_eq_mul_inv]))) v
    have e1 := DFunLike.congr_fun ((hk 1).unique (hy.congr_of_eventuallyEq (.of_forall fun p => by
      simp [crossingChart, div_eq_mul_inv]))) v
    have e2 := DFunLike.congr_fun ((hk 2).unique (hz.congr_of_eventuallyEq (.of_forall fun p => by
      simp [crossingChart]))) v
    simp at e0 e1 e2
    ext k
    fin_cases k <;> simp [e0, e1, e2] <;> ring
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, differential, mfderiv_eq_fderiv,
    ContinuousLinearMap.coe_coe, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
  erw [key, key, key]
  simp
  have := size_pos (q 0 - q 1)
  ring_nf
  positivity

end Canon.Skein.PlanePicture

end
