import Canon.Other.Proofs.Lemmas.Skein.LocalModel.GraphModel
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The cube of a vertex of a thickened graph

An inversion takes the half space above the plane `x₁ = 0` to the open unit ball, the plane to
the sphere and the horizontal plane `x₂ = 0` to itself. Followed by a rotation about the vertical
axis and a dilation, and preceded by a stretch, it is a positive embedding of space that takes the
cube into the ball of radius `R`, fills any compact subset of that ball when the stretch is large,
and takes the bottom face of the cube into the sphere. On the middle segment of that face the
angle increases from left to right, and the plane of a drawing goes to the horizontal plane.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon.Skein.StarCube


/-- The space of the coordinates. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- The inversion in the sphere of radius `√2` about `(0, -1, 0)`, followed by the reflection in
the plane `y₀ = 0`. -/
def inversionBall (y : Space) : Space :=
  (y 0 ^ 2 + (y 1 + 1) ^ 2 + y 2 ^ 2)⁻¹ •
    !₂[-(2 * y 0), 1 - (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2), 2 * y 2]

/-- The stretch by `L`, which carries space into `y₁ > -1 / 2` and the bottom of the cube to
`y₁ = 0`. -/
def stretch (L : ℝ) (z : Space) : Space :=
  !₂[L * z 0, (Real.exp (L * (z 1 + 1)) - 1) / 2, L * z 2]

/-- The rotation about the vertical axis that takes the second axis to the direction opposite to
`θ`. -/
def turn (θ : ℝ) : Space →L[ℝ] Space :=
  (EuclideanSpace.proj 0).smulRight (radialVector (θ + Real.pi / 2)) -
    (EuclideanSpace.proj 1).smulRight (radialVector θ) +
    (EuclideanSpace.proj 2).smulRight !₂[0, 0, 1]

/-- The coordinates of a star: space onto an open piece that contains the part of the ball of
radius `R` away from the direction `θ`. -/
def starCoord (θ R L : ℝ) (z : Space) : Space :=
  R • turn θ (inversionBall (stretch L z))

variable {θ R L : ℝ}

/-- The coordinates of a turned point. -/
lemma turn_apply (θ : ℝ) (p : Space) :
    turn θ p = !₂[-(Real.sin θ * p 0) - Real.cos θ * p 1,
      Real.cos θ * p 0 - Real.sin θ * p 1, p 2] := by
  ext i
  fin_cases i <;> simp [turn, radialVector, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
    mul_comm]

/-- The square of the norm in coordinates. -/
lemma norm_sq_eq (p : Space) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]

/-- A rotation keeps the norm. -/
lemma norm_turn (θ : ℝ) (p : Space) : ‖turn θ p‖ = ‖p‖ := by
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_sq_eq, norm_sq_eq, turn_apply]
  simp
  linear_combination (p 0 ^ 2 + p 1 ^ 2) * Real.sin_sq_add_cos_sq θ

/-- The inverse rotation. -/
def unturn (θ : ℝ) (p : Space) : Space :=
  !₂[-(Real.sin θ * p 0) + Real.cos θ * p 1, -(Real.cos θ * p 0) - Real.sin θ * p 1, p 2]

/-- The inverse rotation undoes the rotation. -/
lemma unturn_turn (θ : ℝ) (p : Space) : unturn θ (turn θ p) = p := by
  ext i
  rw [turn_apply]
  fin_cases i <;> simp [unturn]
  · linear_combination p 0 * Real.sin_sq_add_cos_sq θ
  · linear_combination p 1 * Real.sin_sq_add_cos_sq θ

/-- The rotation undoes the inverse rotation. -/
lemma turn_unturn (θ : ℝ) (p : Space) : turn θ (unturn θ p) = p := by
  ext i
  rw [turn_apply]
  fin_cases i <;> simp [unturn]
  · linear_combination p 0 * Real.sin_sq_add_cos_sq θ
  · linear_combination p 1 * Real.sin_sq_add_cos_sq θ

/-- A point that is not the centre of the inversion. -/
def denom (y : Space) : ℝ := y 0 ^ 2 + (y 1 + 1) ^ 2 + y 2 ^ 2

/-- The denominator is positive above the plane through the centre. -/
lemma denom_pos {y : Space} (h : -1 < y 1) : 0 < denom y := by
  have : 0 < (y 1 + 1) ^ 2 := by nlinarith
  rw [denom]
  positivity

/-- The coordinates of the inversion. -/
lemma inversionBall_apply (y : Space) :
    inversionBall y 0 = -(2 * y 0) / denom y ∧
      inversionBall y 1 = (1 - (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)) / denom y ∧
        inversionBall y 2 = 2 * y 2 / denom y := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [inversionBall, denom, div_eq_mul_inv, mul_comm]

/-- The image of a point under the inversion has the denominator `4 / denom y`. -/
lemma denom_inversionBall {y : Space} (h : denom y ≠ 0) :
    denom (inversionBall y) = 4 / denom y := by
  obtain ⟨h0, h1, h2⟩ := inversionBall_apply y
  rw [denom, h0, h1, h2, div_add_one h, div_pow, div_pow, div_pow, ← add_div, ← add_div,
    div_eq_div_iff (pow_ne_zero 2 h) h]
  simp only [denom]
  ring

/-- The inversion is an involution away from its centre. -/
lemma inversionBall_inversionBall {y : Space} (h : denom y ≠ 0) :
    inversionBall (inversionBall y) = y := by
  obtain ⟨h0, h1, h2⟩ := inversionBall_apply y
  obtain ⟨k0, k1, k2⟩ := inversionBall_apply (inversionBall y)
  rw [denom_inversionBall h] at k0 k1 k2
  rw [h0] at k0
  rw [h0, h1, h2] at k1
  rw [h2] at k2
  ext i
  fin_cases i
  · show inversionBall (inversionBall y) 0 = y 0
    rw [k0]; field_simp; ring
  · show inversionBall (inversionBall y) 1 = y 1
    rw [k1, div_div_eq_mul_div]
    field_simp
    simp only [denom]; ring
  · show inversionBall (inversionBall y) 2 = y 2
    rw [k2]; field_simp; ring

/-- The norm of the image of a point under the inversion. -/
lemma norm_sq_inversionBall {y : Space} (h : denom y ≠ 0) :
    ‖inversionBall y‖ ^ 2 = 1 - 4 * y 1 / denom y := by
  obtain ⟨h0, h1, h2⟩ := inversionBall_apply y
  rw [norm_sq_eq, h0, h1, h2, one_sub_div h, div_pow, div_pow, div_pow, ← add_div, ← add_div,
    div_eq_div_iff (pow_ne_zero 2 h) h]
  simp only [denom]
  ring

/-- Stretched points stay away from the centre of the inversion. -/
lemma denom_stretch_pos (L : ℝ) (z : Space) : 0 < denom (stretch L z) :=
  denom_pos (by simp [stretch]; linarith [Real.exp_pos (L * (z 1 + 1))])

/-- The stretch is injective. -/
lemma injective_stretch (hL : L ≠ 0) : Injective (stretch L) := fun z w h => by
  have e : ∀ i, stretch L z i = stretch L w i := fun i => by rw [h]
  ext i
  fin_cases i
  · exact mul_left_cancel₀ hL (by simpa [stretch] using e 0)
  · simpa [stretch, hL] using e 1
  · exact mul_left_cancel₀ hL (by simpa [stretch] using e 2)

/-- The coordinates of a star are injective. -/
lemma injective_starCoord (hR : R ≠ 0) (hL : L ≠ 0) : Injective (starCoord θ R L) := fun z w h => by
  refine injective_stretch hL ?_
  have := congrArg (fun p => inversionBall (unturn θ (R⁻¹ • p))) h
  simpa [starCoord, smul_smul, hR, unturn_turn,
    inversionBall_inversionBall (denom_stretch_pos L _).ne'] using this

/-- The inversion is smooth away from its centre. -/
lemma contDiffAt_inversionBall {y : Space} (h : denom y ≠ 0) : ContDiffAt ℝ ∞ inversionBall y := by
  have hd : ContDiff ℝ ∞ fun y : Space => y 0 ^ 2 + (y 1 + 1) ^ 2 + y 2 ^ 2 := by fun_prop
  have hn : ContDiff ℝ ∞ fun y : Space =>
      (!₂[-(2 * y 0), 1 - (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2), 2 * y 2] : Space) :=
    contDiff_piLp' 2 fun i => by fin_cases i <;> simp <;> fun_prop
  exact (hd.contDiffAt.inv h).smul hn.contDiffAt

/-- The coordinates of a star are smooth. -/
lemma contDiff_starCoord (θ R L : ℝ) : ContDiff ℝ ∞ (starCoord θ R L) := by
  have hs : ContDiff ℝ ∞ (stretch L) := by
    refine contDiff_piLp' 2 fun i => ?_
    fin_cases i <;> simp [stretch] <;> fun_prop
  refine (contDiff_const (c := R)).smul ((turn θ).contDiff.comp ?_)
  exact contDiff_iff_contDiffAt.2 fun z =>
    (contDiffAt_inversionBall (denom_stretch_pos L z).ne').comp z hs.contDiffAt

/-- The inverse of the coordinates of a star. -/
def starInv (θ R L : ℝ) (q : Space) : Space :=
  !₂[inversionBall (unturn θ (R⁻¹ • q)) 0 / L,
    Real.log (2 * inversionBall (unturn θ (R⁻¹ • q)) 1 + 1) / L - 1,
    inversionBall (unturn θ (R⁻¹ • q)) 2 / L]

/-- Where the inverse of the coordinates of a star is defined. -/
def starDomain (θ R : ℝ) : Set Space :=
  {q | 0 < denom (unturn θ (R⁻¹ • q)) ∧ 0 < 2 * inversionBall (unturn θ (R⁻¹ • q)) 1 + 1}

/-- The coordinates of a star take their values where their inverse is defined. -/
lemma starCoord_mem_starDomain (hR : R ≠ 0) (z : Space) :
    starCoord θ R L z ∈ starDomain θ R := by
  have hd := denom_stretch_pos L z
  simp only [starDomain, Set.mem_ofPred_eq, starCoord, smul_smul, inv_mul_cancel₀ hR, one_smul,
    unturn_turn, inversionBall_inversionBall hd.ne', denom_inversionBall hd.ne']
  refine ⟨div_pos four_pos hd, ?_⟩
  simp [stretch]
  linarith [Real.exp_pos (L * (z 1 + 1))]

/-- The inverse undoes the coordinates of a star. -/
lemma starInv_starCoord (hR : R ≠ 0) (hL : L ≠ 0) (z : Space) :
    starInv θ R L (starCoord θ R L z) = z := by
  simp only [starInv, starCoord, smul_smul, inv_mul_cancel₀ hR, one_smul, unturn_turn,
    inversionBall_inversionBall (denom_stretch_pos L z).ne']
  ext i
  fin_cases i <;> simp [stretch, hL]
  rw [mul_div_cancel₀ _ two_ne_zero, sub_add_cancel, Real.log_exp, mul_div_cancel_left₀ _ hL]
  ring

/-- The inverse of the coordinates of a star is smooth where it is defined. -/
lemma contDiffAt_starInv {q : Space} (hq : q ∈ starDomain θ R) :
    ContDiffAt ℝ ∞ (starInv θ R L) q := by
  have hu : ContDiff ℝ ∞ fun q : Space => unturn θ (R⁻¹ • q) :=
    contDiff_piLp' 2 fun i => by fin_cases i <;> simp [unturn] <;> fun_prop
  have hi : ContDiffAt ℝ ∞ (inversionBall ∘ fun q => unturn θ (R⁻¹ • q)) q :=
    (contDiffAt_inversionBall hq.1.ne').comp q hu.contDiffAt
  have hc : ∀ i, ContDiffAt ℝ ∞ (fun q => inversionBall (unturn θ (R⁻¹ • q)) i) q := fun i =>
    (contDiff_piLp_apply (p := 2) (i := i)).contDiffAt.comp q hi
  refine (contDiffAt_piLp' 2) fun i => ?_
  fin_cases i
  · exact (hc 0).div_const L
  · exact (((contDiffAt_const.mul (hc 1)).add contDiffAt_const).log hq.2.ne').div_const L |>.sub
      contDiffAt_const
  · exact (hc 2).div_const L

/-- The inverse of the coordinates of a star undoes their derivative. -/
lemma fderiv_starInv_fderiv_starCoord (hR : R ≠ 0) (hL : L ≠ 0) (z v : Space) :
    fderiv ℝ (starInv θ R L) (starCoord θ R L z) (fderiv ℝ (starCoord θ R L) z v) = v := by
  have h := fderiv_comp (g := starInv θ R L) z
    ((contDiffAt_starInv (L := L) (starCoord_mem_starDomain hR z)).differentiableAt (by simp))
    ((contDiff_starCoord θ R L).differentiable (by simp) z)
  rw [show starInv θ R L ∘ starCoord θ R L = id from funext (starInv_starCoord hR hL),
    fderiv_id] at h
  exact (DFunLike.congr_fun h v).symm

/-- The derivative of the coordinates of a star is injective. -/
lemma injective_fderiv_starCoord (hR : R ≠ 0) (hL : L ≠ 0) (z : Space) :
    Injective (fderiv ℝ (starCoord θ R L) z) :=
  LeftInverse.injective (g := fderiv ℝ (starInv θ R L) (starCoord θ R L z))
    (fderiv_starInv_fderiv_starCoord hR hL z)

/-- The coordinates of a star are a positive embedding. -/
theorem isPositiveEmbedding_starCoord (θ : ℝ) (hR : 0 < R) (hL : 0 < L) :
    IsPositiveEmbedding (standardOrientation 3) (starCoord θ R L) := by
  refine isPositiveEmbedding_of_isOrientationPreserving (contDiff_starCoord θ R L).contMDiff
    (injective_starCoord hR.ne' hL.ne') fun p => ?_
  have hbij : ∀ y, Bijective (fderiv ℝ (starCoord θ R L) y) := fun y =>
    ⟨injective_fderiv_starCoord hR.ne' hL.ne' y,
      LinearMap.surjective_of_injective (f := (fderiv ℝ (starCoord θ R L) y).toLinearMap)
        (injective_fderiv_starCoord hR.ne' hL.ne' y)⟩
  refine PreservesOrientationAt.of_isPreconnected isPreconnected_univ
    (fun y _ => ((contDiff_starCoord θ R L).contMDiff y).of_le (by simp)) (fun y _ => ?_)
    (mem_univ !₂[0, -1, 0]) ?_ (mem_univ p)
  · rw [show differential (𝓡 3) (𝓡 3) (starCoord θ R L) y = fderiv ℝ (starCoord θ R L) y from
      Closure.differential_eq_fderiv _ _]
    exact hbij y
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  set z : Space := !₂[0, -1, 0]
  have hline : ∀ v : Space, HasDerivAt (fun t : ℝ => starCoord θ R L (z + t • v))
      (R • turn θ !₂[-(2 * (L * v 0)), -(L * v 1), 2 * (L * v 2)]) 0 := by
    intro v
    have ha : HasDerivAt (fun t : ℝ => L * (t * v 0)) (L * v 0) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (v 0)).const_mul L
    have hc : HasDerivAt (fun t : ℝ => L * (t * v 2)) (L * v 2) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (v 2)).const_mul L
    have hb : HasDerivAt (fun t : ℝ => (Real.exp (L * (t * v 1)) - 1) / 2) (L * v 1 / 2) 0 := by
      simpa using (((((hasDerivAt_id' (0 : ℝ)).mul_const (v 1)).const_mul L).exp).sub_const
        1).div_const 2
    have hD := ((ha.pow 2).fun_add ((hb.add_const 1).pow 2)).fun_add (hc.pow 2)
    have hn := (((ha.pow 2).fun_add (hb.pow 2)).fun_add (hc.pow 2)).const_sub 1
    have hi := hD.fun_inv (by simp)
    have hg : HasDerivAt (fun t : ℝ => inversionBall (stretch L (z + t • v)))
        !₂[-(2 * (L * v 0)), -(L * v 1), 2 * (L * v 2)] 0 := by
      suffices hi' : ∀ i, HasDerivAt (fun t : ℝ => inversionBall (stretch L (z + t • v)) i)
          (![-(2 * (L * v 0)), -(L * v 1), 2 * (L * v 2)] i) 0 from
        (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt
          (0 : ℝ) (hasDerivAt_pi.2 hi')
      intro i
      fin_cases i
      · exact ((hi.fun_mul (ha.const_mul 2).fun_neg).congr_deriv (by simp)).congr_of_eventuallyEq
          (.of_forall fun t => by simp [inversionBall, stretch, z])
      · exact ((hi.fun_mul hn).congr_deriv (by simp; ring)).congr_of_eventuallyEq
          (.of_forall fun t => by simp [inversionBall, stretch, z])
      · exact ((hi.fun_mul (hc.const_mul 2)).congr_deriv (by simp)).congr_of_eventuallyEq
          (.of_forall fun t => by simp [inversionBall, stretch, z])
    exact ((turn θ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hg).const_smul R
  have hd : ∀ v, fderiv ℝ (starCoord θ R L) z v =
      R • turn θ !₂[-(2 * (L * v 0)), -(L * v 1), 2 * (L * v 2)] := fun v =>
    (((contDiff_starCoord θ R L).differentiable (by simp) z).hasFDerivAt.hasLineDerivAt
      v).lineDeriv.symm.trans (HasLineDerivAt.lineDeriv (hline v))
  set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, Closure.differential_eq_fderiv, hd, b, turn_apply]
  nlinarith [mul_pos (pow_pos hR 3) (pow_pos hL 3), Real.sin_sq_add_cos_sq θ]

/-- The square of the norm of a point in the coordinates of a star. -/
theorem norm_sq_starCoord (θ R L : ℝ) (z : Space) : ‖starCoord θ R L z‖ ^ 2 =
    R ^ 2 * (1 - 2 * (Real.exp (L * (z 1 + 1)) - 1) / denom (stretch L z)) := by
  rw [starCoord, norm_smul, norm_turn, mul_pow, Real.norm_eq_abs, sq_abs,
    norm_sq_inversionBall (denom_stretch_pos L z).ne']
  simp only [stretch, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
  ring

/-- The space above the bottom of the cube goes into the ball. -/
theorem norm_starCoord_lt (θ : ℝ) (hR : 0 < R) (hL : 0 < L) {z : Space} (hz : -1 < z 1) :
    ‖starCoord θ R L z‖ < R := by
  refine lt_of_pow_lt_pow_left₀ 2 hR.le ?_
  rw [norm_sq_starCoord]
  have h1 : 1 < Real.exp (L * (z 1 + 1)) := Real.one_lt_exp_iff.2 (by nlinarith)
  have := denom_stretch_pos L z
  have : 0 < 2 * (Real.exp (L * (z 1 + 1)) - 1) / denom (stretch L z) :=
    div_pos (by linarith) this
  nlinarith [pow_pos hR 2]

/-- The bottom of the cube goes into the sphere. -/
theorem norm_starCoord_bottom (θ : ℝ) (hR : 0 ≤ R) {z : Space} (hz : z 1 = -1) :
    ‖starCoord θ R L z‖ = R := by
  refine (pow_left_inj₀ (norm_nonneg _) hR two_ne_zero).1 ?_
  rw [norm_sq_starCoord]
  simp [hz]

/-- The plane of a drawing is the part of space that goes to height zero. -/
theorem starCoord_two (θ R L : ℝ) (z : Space) :
    starCoord θ R L z 2 = R * (2 * (L * z 2) / denom (stretch L z)) := by
  rw [starCoord, turn_apply]
  simp [(inversionBall_apply _).2.2, stretch]

/-- A large cube takes in any compact subset of the closed ball that misses the direction `θ`,
and the points on the sphere lie on the bottom face. -/
theorem eventually_exists_starCoord (θ : ℝ) (hR : 0 < R) {K : Set Space} (hK : IsCompact K)
    (hKR : K ⊆ closedBall 0 R) (hne : R • radialVector θ ∉ K) :
    ∀ᶠ L in atTop, ∀ p ∈ K, ∃ z, starCoord θ R L z = p ∧ |z 0| < 1 ∧ |z 2| < 1 ∧
      -1 ≤ z 1 ∧ z 1 < 1 := by
  set g : Space → Space := fun p => inversionBall (unturn θ (R⁻¹ • p)) with hg
  have hle : ∀ p ∈ K, ‖unturn θ (R⁻¹ • p)‖ ≤ 1 := fun p hp => by
    rw [← norm_turn θ, turn_unturn, norm_smul, norm_inv, Real.norm_of_nonneg hR.le,
      inv_mul_le_one₀ hR]
    exact mem_closedBall_zero_iff.1 (hKR hp)
  have hden : ∀ p ∈ K, 0 < denom (unturn θ (R⁻¹ • p)) := fun p hp => by
    set u := unturn θ (R⁻¹ • p) with hu
    rcases (show 0 ≤ denom u by rw [denom]; positivity).lt_or_eq with h | h
    · exact h
    rw [denom] at h
    have h0 : u 0 = 0 := by nlinarith [sq_nonneg (u 1 + 1), sq_nonneg (u 2), sq_nonneg (u 0)]
    have h1 : u 1 = -1 := by nlinarith [sq_nonneg (u 1 + 1), sq_nonneg (u 2), sq_nonneg (u 0)]
    have h2 : u 2 = 0 := by nlinarith [sq_nonneg (u 1 + 1), sq_nonneg (u 2), sq_nonneg (u 0)]
    have e : R⁻¹ • p = radialVector θ := by
      rw [← turn_unturn θ (R⁻¹ • p), ← hu, turn_apply]
      ext i
      fin_cases i <;> simp [radialVector, h0, h1, h2]
    refine absurd ?_ hne
    rw [← e, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
    exact hp
  have hcont : ContinuousOn g K := by
    have hu : Continuous fun p : Space => unturn θ (R⁻¹ • p) := by unfold unturn; fun_prop
    intro p hp
    have hi : ContinuousAt inversionBall (unturn θ (R⁻¹ • p)) := by
      unfold inversionBall
      exact ContinuousAt.smul (ContinuousAt.inv₀ (f := fun y : Space =>
        y 0 ^ 2 + (y 1 + 1) ^ 2 + y 2 ^ 2) (by fun_prop) (hden p hp).ne') (by fun_prop)
    exact (ContinuousAt.comp (f := fun q : Space => unturn θ (R⁻¹ • q)) hi
      hu.continuousAt).continuousWithinAt
  have hpos : ∀ p ∈ K, 0 ≤ g p 1 := fun p hp => by
    rw [hg]
    simp only
    rw [(inversionBall_apply _).2.1, ← norm_sq_eq]
    exact div_nonneg (by nlinarith [hle p hp, norm_nonneg (unturn θ (R⁻¹ • p))]) (hden p hp).le
  obtain ⟨B, hB⟩ := (hK.image_of_continuousOn hcont).isBounded.exists_norm_le
  have hBi : ∀ p ∈ K, ∀ i, |g p i| ≤ B := fun p hp i =>
    (by simpa using PiLp.norm_apply_le (p := 2) (g p) i : |g p i| ≤ ‖g p‖).trans
      (hB _ ⟨p, hp, rfl⟩)
  filter_upwards [eventually_gt_atTop (max 1 (2 * B + 1))] with L hL p hp
  have hL1 : 1 < L := (le_max_left _ _).trans_lt hL
  have hL2 : 2 * B + 1 < L := (le_max_right _ _).trans_lt hL
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hBi p hp 0)
  have hL0 : 0 < L := by linarith
  refine ⟨!₂[g p 0 / L, Real.log (2 * g p 1 + 1) / L - 1, g p 2 / L], ?_, ?_, ?_, ?_, ?_⟩
  · have e : stretch L !₂[g p 0 / L, Real.log (2 * g p 1 + 1) / L - 1, g p 2 / L] = g p := by
      ext i
      fin_cases i <;> simp [stretch, mul_div_cancel₀ _ hL0.ne',
        Real.exp_log (show 0 < 2 * g p 1 + 1 by linarith [hpos p hp])]
    rw [starCoord, e, hg]
    simp only
    rw [inversionBall_inversionBall (hden p hp).ne', turn_unturn, smul_smul,
      mul_inv_cancel₀ hR.ne', one_smul]
  · simp [abs_div, abs_of_pos hL0, div_lt_one hL0]; linarith [hBi p hp 0]
  · simp [abs_div, abs_of_pos hL0, div_lt_one hL0]; linarith [hBi p hp 2]
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    linarith [div_nonneg (Real.log_nonneg (show 1 ≤ 2 * g p 1 + 1 by linarith [hpos p hp]))
      hL0.le]
  · have h2 : Real.log (2 * g p 1 + 1) ≤ 2 * g p 1 :=
      (Real.log_le_sub_one_of_pos (by linarith [hpos p hp])).trans (by linarith)
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    have h3 : Real.log (2 * g p 1 + 1) / L < 1 :=
      (div_lt_one hL0).2 (by linarith [(abs_le.1 (hBi p hp 1)).2])
    linarith

/-- The derivative along a line in a coordinate. -/
lemma hasDerivAt_starCoord_line (θ R L : ℝ) (z v : Space) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => starCoord θ R L (z + t • v) i)
      (fderiv ℝ (starCoord θ R L) z v i) 0 :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((((contDiff_starCoord θ R L).differentiable (by simp)) z).hasFDerivAt.hasLineDerivAt v)

/-- The derivative at a point `(x, -1, 0)` of the bottom edge of the middle plane: across the
sphere along the radius, and twice as fast along the sphere. -/
theorem fderiv_starCoord_edge (θ R L x : ℝ) (v : Space) :
    fderiv ℝ (starCoord θ R L) !₂[x, -1, 0] v =
      (2 * (R * L / (1 + (L * x) ^ 2)) * v 0) •
          radialVector (θ + Real.pi + 2 * Real.arctan (L * x) + Real.pi / 2) -
        (R * L / (1 + (L * x) ^ 2) * v 1) •
          radialVector (θ + Real.pi + 2 * Real.arctan (L * x)) +
        (2 * (R * L / (1 + (L * x) ^ 2)) * v 2) • !₂[0, 0, 1] := by
  set z : Space := !₂[x, -1, 0]
  set X := L * x
  have hX : 0 < X ^ 2 + 1 := by positivity
  have ha : HasDerivAt (fun t : ℝ => L * (x + t * v 0)) (L * v 0) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (v 0)).const_add x).const_mul L
  have hc : HasDerivAt (fun t : ℝ => L * (t * v 2)) (L * v 2) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (v 2)).const_mul L
  have hb : HasDerivAt (fun t : ℝ => (Real.exp (L * (t * v 1)) - 1) / 2) (L * v 1 / 2) 0 := by
    simpa using (((((hasDerivAt_id' (0 : ℝ)).mul_const (v 1)).const_mul L).exp).sub_const
      1).div_const 2
  have hD := ((ha.pow 2).fun_add ((hb.add_const 1).pow 2)).fun_add (hc.pow 2)
  have hn := (((ha.pow 2).fun_add (hb.pow 2)).fun_add (hc.pow 2)).const_sub 1
  have hi := hD.fun_inv (by simp; positivity)
  set D := X ^ 2 + 1 with hDdef
  have h0 := (hi.fun_mul (ha.const_mul 2).fun_neg).congr_of_eventuallyEq
    (f₁ := fun t : ℝ => inversionBall (stretch L (z + t • v)) 0)
    (.of_forall fun t => by simp [inversionBall, stretch, z])
  have h1 := (hi.fun_mul hn).congr_of_eventuallyEq
    (f₁ := fun t : ℝ => inversionBall (stretch L (z + t • v)) 1)
    (.of_forall fun t => by simp [inversionBall, stretch, z])
  have h2 := (hi.fun_mul (hc.const_mul 2)).congr_of_eventuallyEq
    (f₁ := fun t : ℝ => inversionBall (stretch L (z + t • v)) 2)
    (.of_forall fun t => by simp [inversionBall, stretch, z])
  have hsc := Real.cos_arctan X
  have hss := Real.sin_arctan X
  have hsq : √(1 + X ^ 2) ^ 2 = D := by rw [Real.sq_sqrt (by positivity), hDdef]; ring
  have hsin : Real.sin (2 * Real.arctan X) = 2 * X / D := by
    rw [Real.sin_two_mul, hsc, hss, ← hsq]; field_simp
  have hcos : Real.cos (2 * Real.arctan X) = (1 - X ^ 2) / D := by
    rw [Real.cos_two_mul, hsc, div_pow, hsq, one_pow, hDdef]; field_simp; ring
  have hD' : D ≠ 0 := hX.ne'
  have hD'' : 1 + X ^ 2 = D := by rw [hDdef]; ring
  ext i
  refine (hasDerivAt_starCoord_line θ R L z v i).unique ?_
  simp only [starCoord, turn_apply]
  fin_cases i
  · refine (((h0.const_mul (Real.sin θ)).fun_neg.fun_sub (h1.const_mul (Real.cos θ))).const_mul
      R).congr_deriv ?_ |>.congr_of_eventuallyEq (.of_forall fun t => by simp)
    simp [radialVector, Real.cos_add, Real.sin_add, hsin, hcos, ← hDdef, hD'', X]
    field_simp
    simp only [hDdef, X]
    ring
  · refine (((h0.const_mul (Real.cos θ)).fun_sub (h1.const_mul (Real.sin θ))).const_mul
      R).congr_deriv ?_ |>.congr_of_eventuallyEq (.of_forall fun t => by simp)
    simp [radialVector, Real.cos_add, Real.sin_add, hsin, hcos, ← hDdef, hD'', X]
    field_simp
    simp only [hDdef, X]
    ring
  · refine (h2.const_mul R).congr_deriv ?_ |>.congr_of_eventuallyEq (.of_forall fun t => by simp)
    simp [radialVector, ← hDdef, hD'', X]
    field_simp

/-- Barely below the bottom face the image is barely outside the sphere. -/
theorem norm_starCoord_lt_of_exp_le (θ : ℝ) (hR : 0 < R) {z : Space}
    (hz : 99 / 100 ≤ Real.exp (L * (z 1 + 1))) : ‖starCoord θ R L z‖ < 41 / 40 * R := by
  refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
  rw [norm_sq_starCoord]
  set d := denom (stretch L z) with hd'
  have hd : (199 / 200 : ℝ) ^ 2 ≤ d := by
    simp [hd', denom, stretch]
    nlinarith [sq_nonneg (L * z 0), sq_nonneg (L * z 2)]
  have h : -(1 / 40) < 2 * (Real.exp (L * (z 1 + 1)) - 1) / d :=
    (lt_div_iff₀ (by nlinarith)).2 (by nlinarith)
  nlinarith [mul_lt_mul_of_pos_left h (pow_pos hR 2)]

/-- On the middle segment of the bottom face the angle increases from left to right. -/
theorem starCoord_face (θ R L : ℝ) {z : Space} (h1 : z 1 = -1) (h2 : z 2 = 0) :
    starCoord θ R L z = R • radialVector (θ + Real.pi + 2 * Real.arctan (L * z 0)) := by
  set x := L * z 0
  have hx : 0 < x ^ 2 + 1 := by positivity
  have hc := Real.cos_arctan x
  have hs := Real.sin_arctan x
  have hsq : √(1 + x ^ 2) ^ 2 = x ^ 2 + 1 := by rw [Real.sq_sqrt (by positivity)]; ring
  have hsin : Real.sin (2 * Real.arctan x) = 2 * x / (x ^ 2 + 1) := by
    rw [Real.sin_two_mul, hc, hs, ← hsq]; field_simp
  have hcos : Real.cos (2 * Real.arctan x) = (1 - x ^ 2) / (x ^ 2 + 1) := by
    rw [Real.cos_two_mul, hc, div_pow, hsq, one_pow]; field_simp; ring
  obtain ⟨g0, g1, g2⟩ := inversionBall_apply (stretch L z)
  rw [starCoord, turn_apply, g0, g1, g2]
  congr 1
  ext i
  fin_cases i
  · simp [radialVector, stretch, denom, h1, h2, Real.cos_add, Real.sin_add, hsin, hcos, x]
    ring
  · simp [radialVector, stretch, denom, h1, h2, Real.cos_add, Real.sin_add, hsin, hcos, x]
    ring
  · simp [radialVector, stretch, h2]

end Canon.Skein.StarCube
