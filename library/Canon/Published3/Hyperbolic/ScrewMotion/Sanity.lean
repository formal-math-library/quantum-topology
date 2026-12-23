import Canon.Published3.Hyperbolic.ScrewMotion
import Canon.Lemmas.Hyperbolic.MoebiusHeight
import Canon.Lemmas.Hyperbolic.OrientationSign
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Tests for `Canon.Published3.Hyperbolic.ScrewMotion`

* Values: the screw motion with parameter `u` moves the points of the directed geodesic forwards by
  `re u`, and moves no point by less than `|re u|`; for a purely imaginary parameter it is a
  rotation fixing the geodesic pointwise.
* The one-parameter subgroups of `PSL(2, ℂ)` of Thurston's notes are groups of screw motions.
* The kernel consists of the multiples of `2 π i`.
* The screw motions along a directed geodesic are all the orientation-preserving isometries that
  shift it along itself. So no parabolic translation is a screw motion.
* Reversing the direction of the geodesic changes the sign of the parameter, and a reflection in a
  plane through it conjugates the parameter.
-/

namespace Published3.Hyperbolic.ScrewMotionSanity

open _root_.Hyperbolic Complex Matrix
open scoped ComplexConjugate

/-- A screw motion, applied to the image of a point under `h`. -/
theorem screwMotion_apply (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) (u : ℂ) (p : UpperHalfSpace) :
    screwMotion h (.ofAdd u) (h p) =
      h (.mk (exp u * p.z) (Real.exp u.re * p.t) (mul_pos (Real.exp_pos _) p.t_pos)) :=
  congrArg (fun q => h (UpperHalfSpace.axial u q)) (h.symm_apply_apply p)

/-- The screw motion with parameter `u` moves the points of the directed geodesic forwards by the
distance `re u`: in the parametrisation `s ↦ h (0, exp s)` by arc length it adds `re u`. -/
theorem screwMotion_axis (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) (u : ℂ) (s : ℝ) :
    screwMotion h (.ofAdd u) (h (.mk 0 (Real.exp s) (Real.exp_pos _))) =
      h (.mk 0 (Real.exp (s + u.re)) (Real.exp_pos _)) := by
  rw [screwMotion_apply]
  congr 1
  exact UpperHalfSpace.ext (by simp) (by simp [Real.exp_add, mul_comm])

/-- The screw motion with parameter `u` moves every point by at least the distance `|re u|`. -/
theorem abs_re_le_dist_screwMotion (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) (u : ℂ)
    (q : UpperHalfSpace) : |u.re| ≤ dist q (screwMotion h (.ofAdd u) q) := by
  obtain ⟨p, rfl⟩ := h.surjective q
  rw [screwMotion_apply, h.dist_eq]
  have h1 := UpperHalfSpace.abs_log_t_sub_log_t_le p
    (.mk (exp u * p.z) (Real.exp u.re * p.t) (mul_pos (Real.exp_pos _) p.t_pos))
  rwa [UpperHalfSpace.mk_t, Real.log_mul (Real.exp_pos _).ne' p.t_pos.ne', Real.log_exp,
    sub_add_cancel_right, abs_neg] at h1

/-- A screw motion with a purely imaginary parameter is a rotation: it fixes the geodesic
pointwise and multiplies the complex coordinate about it by a number of absolute value one. -/
theorem screwMotion_ofReal_mul_I (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) (θ : ℝ)
    (p : UpperHalfSpace) :
    screwMotion h (.ofAdd (θ * I)) (h p) = h (.mk ((cos θ + sin θ * I) * p.z) p.t p.t_pos) := by
  rw [screwMotion_apply]
  congr 1
  exact UpperHalfSpace.ext (by simp [exp_mul_I]) (by simp)

/-- The subgroup of the matrices `!![exp w, a * sinh w; 0, exp (-w)]` of Thurston's notes, with the
complex parameter `w`, consists of the screw motions along the vertical geodesic over `-a / 2`, with
parameter `2 * w`. -/
theorem moebius_thurston (a w : ℂ) :
    moebius ⟨!![exp w, a * sinh w; 0, exp (-w)], by simp [← exp_add]⟩ =
      screwMotion (translation (-a / 2)) (.ofAdd (2 * w)) := by
  refine IsometryEquiv.ext fun q => ?_
  obtain ⟨p, rfl⟩ := (translation (-a / 2)).surjective q
  rw [screwMotion_apply]
  have h2 : exp (2 * w) = exp w * exp w := by rw [← exp_add, two_mul]
  have h3 : exp w * exp (-w) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  refine UpperHalfSpace.ext ?_ ?_
  · refine (smul_z_of_lower_left_eq_zero _ rfl _).trans ?_
    simp only [translation_apply_z, UpperHalfSpace.mk_z, h2, sinh]
    change exp w ^ 2 * _ + exp w * (a * _) = _
    linear_combination (-a / 2) * h3
  · refine (smul_t_of_lower_left_eq_zero _ rfl _).trans ?_
    simp only [translation_apply_t, UpperHalfSpace.mk_t]
    change normSq (exp w) * _ = _
    rw [normSq_eq_norm_sq, norm_exp, ← Real.exp_nat_mul]
    simp

/-- A screw motion is the identity exactly when its parameter is a multiple of `2 π i`. -/
theorem screwMotion_eq_one_iff (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) (u : ℂ) :
    screwMotion h (.ofAdd u) = 1 ↔ ∃ n : ℤ, u = n * (2 * Real.pi * I) := by
  rw [← exp_eq_one_iff]
  constructor
  · intro h1
    have h2 := congrArg (fun g : UpperHalfSpace ≃ᵢ UpperHalfSpace => g (h (.mk 1 1 one_pos))) h1
    simp only [screwMotion_apply] at h2
    simpa using congrArg UpperHalfSpace.z (h.injective h2)
  · intro h1
    refine IsometryEquiv.ext fun q => ?_
    obtain ⟨p, rfl⟩ := h.surjective q
    rw [screwMotion_apply]
    exact congrArg h (UpperHalfSpace.ext (by simp [h1]) (by simp [← norm_exp, h1]))

/-- The screw motions along a directed geodesic are the orientation-preserving isometries that
shift it along itself by some distance. -/
theorem mem_range_screwMotion_iff (h g : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    g ∈ (screwMotion h).range ↔ g ∈ orientationPreserving ∧ ∃ d : ℝ, ∀ s : ℝ,
      g (h (.mk 0 (Real.exp s) (Real.exp_pos _))) =
        h (.mk 0 (Real.exp (s + d)) (Real.exp_pos _)) := by
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨?_, u.toAdd.re, screwMotion_axis h u.toAdd⟩
    have hu : verticalScrewMotion u.toAdd ∈ orientationPreserving :=
      ⟨affineMatrix u.toAdd 0, IsometryEquiv.ext fun p => UpperHalfSpace.ext
        ((affineMatrix_smul_z _ _ _).trans (add_zero _)) (affineMatrix_smul_t _ _ _)⟩
    change h * verticalScrewMotion u.toAdd * h⁻¹ ∈ orientationPreserving
    rw [mul_mem_orientationPreserving_iff, mul_mem_orientationPreserving_iff, inv_mem_iff]
    simp only [hu, iff_true]
  · rintro ⟨hg, d, hd⟩
    have hk : h⁻¹ * g * h ∈ orientationPreserving := by
      rw [mul_mem_orientationPreserving_iff, mul_mem_orientationPreserving_iff, inv_mem_iff]
      simp only [hg, iff_true]
    obtain ⟨A, hA⟩ := hk
    have hAp : ∀ p, A • p = h.symm (g (h p)) := fun p =>
      congrArg (fun k : UpperHalfSpace ≃ᵢ UpperHalfSpace => k p) hA
    have hs : ∀ s : ℝ, A • UpperHalfSpace.mk 0 (Real.exp s) (Real.exp_pos _) =
        .mk 0 (Real.exp (s + d)) (Real.exp_pos _) := fun s => by
      rw [hAp, hd, h.symm_apply_apply]
    have ht : ∀ s : ℝ, normSq (A 1 1) + normSq (A 1 0) * Real.exp s ^ 2 = Real.exp (-d) := by
      intro s
      have h1 := congrArg UpperHalfSpace.t (hs s)
      rw [smul_t_eq, UpperHalfSpace.mk_t, UpperHalfSpace.mk_t, UpperHalfSpace.mk_z, mul_zero,
        zero_add, div_eq_iff, Real.exp_add, mul_assoc] at h1
      · rw [Real.exp_neg]
        have h2 := mul_left_cancel₀ (Real.exp_pos s).ne' ((mul_one _).trans h1)
        exact eq_inv_of_mul_eq_one_right h2.symm
      · intro h0
        rw [h0, div_zero] at h1
        exact (Real.exp_pos _).ne h1
    have h10 : A 1 0 = 0 := by
      have h1 := ht 0
      have h2 := ht (Real.log 2)
      rw [Real.exp_log two_pos] at h2
      rw [Real.exp_zero] at h1
      exact normSq_eq_zero.1 (by linarith)
    have h00 : A 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one (diag_mul_eq_one_of_lower_left_eq_zero A h10)
    have h01 : A 0 1 = 0 := by
      have h1 := congrArg UpperHalfSpace.z (hs 0)
      rw [smul_z_of_lower_left_eq_zero A h10, UpperHalfSpace.mk_z, UpperHalfSpace.mk_z, mul_zero,
        zero_add] at h1
      exact (mul_eq_zero.1 h1).resolve_left h00
    refine ⟨.ofAdd (log (A 0 0 ^ 2)), IsometryEquiv.ext fun q => ?_⟩
    obtain ⟨p, rfl⟩ := h.surjective q
    rw [screwMotion_apply, ← h.apply_symm_apply (g (h p)), ← hAp]
    refine congrArg h (UpperHalfSpace.ext ?_ ?_)
    · rw [smul_z_of_lower_left_eq_zero A h10, h01, mul_zero, add_zero, UpperHalfSpace.mk_z,
        exp_log (pow_ne_zero 2 h00)]
    · rw [smul_t_of_lower_left_eq_zero A h10, UpperHalfSpace.mk_t, ← norm_exp,
        exp_log (pow_ne_zero 2 h00), norm_pow, normSq_eq_norm_sq]

/-- A parabolic isometry is not a screw motion: no translation `(z, t) ↦ (z + b, t)` by a number
`b ≠ 0` is one, along any geodesic. -/
theorem translation_notMem_range_screwMotion (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) {b : ℂ}
    (hb : b ≠ 0) : translation b ∉ (screwMotion h).range := by
  rintro ⟨u, hu⟩
  obtain ⟨u, rfl⟩ := Multiplicative.ofAdd.surjective u
  have h1 : u.re = 0 := by
    by_contra hne
    have hc := Real.one_lt_cosh.2 hne
    have hn := normSq_pos.2 hb
    have ht : 0 < √(normSq b / (Real.cosh u.re - 1)) := Real.sqrt_pos.2 (div_pos hn (by linarith))
    have h2 := Real.cosh_le_cosh.2 ((abs_re_le_dist_screwMotion h u (.mk 0 _ ht)).trans
      (le_abs_self _))
    rw [hu, UpperHalfSpace.cosh_dist] at h2
    simp only [UpperHalfSpace.mk_z, UpperHalfSpace.mk_t, translation_apply_z, translation_apply_t,
      zero_add, zero_sub, normSq_neg, sub_self, mul_assoc, Real.mul_self_sqrt
        (div_pos hn (sub_pos.2 hc)).le] at h2
    have h3 : (normSq b + 0 ^ 2) / (2 * (normSq b / (Real.cosh u.re - 1))) =
        (Real.cosh u.re - 1) / 2 := by
      have := (sub_pos.2 hc).ne'
      field_simp
      ring
    rw [h3] at h2
    linarith
  have h2 := screwMotion_axis h u 0
  rw [hu, h1, add_zero] at h2
  exact hb ((translation_apply_eq_self_iff b _).1 h2)

/-- Reversing the direction of the geodesic, by the inversion that exchanges `0` and `∞`, changes
the sign of the parameter. -/
theorem screwMotion_mul_inversion (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) (u : ℂ) :
    screwMotion (h * moebius inversionMatrix) (.ofAdd u) = screwMotion h (.ofAdd (-u)) := by
  refine IsometryEquiv.ext fun q => ?_
  obtain ⟨p, rfl⟩ := (h * moebius inversionMatrix).surjective q
  rw [screwMotion_apply, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, screwMotion_apply]
  refine congrArg h ?_
  have h1 : ∀ (v : ℂ) (r : UpperHalfSpace), UpperHalfSpace.mk (exp v * r.z) (Real.exp v.re * r.t)
      (mul_pos (Real.exp_pos _) r.t_pos) = affineMatrix v 0 • r := fun v r =>
    UpperHalfSpace.ext ((affineMatrix_smul_z _ _ _).trans (add_zero _)).symm
      (affineMatrix_smul_t _ _ _).symm
  rw [h1, h1]
  change inversionMatrix • affineMatrix u 0 • p = affineMatrix (-u) 0 • inversionMatrix • p
  rw [← mul_smul, ← mul_smul, inversionMatrix_mul_affineMatrix]

/-- Reflecting the geodesic in a plane through it replaces the parameter by its complex conjugate:
the angle is counted in the other sense. -/
theorem screwMotion_mul_reflection (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) (u : ℂ) :
    screwMotion (h * reflection) (.ofAdd u) = screwMotion h (.ofAdd (conj u)) := by
  refine IsometryEquiv.ext fun q => ?_
  obtain ⟨p, rfl⟩ := (h * reflection).surjective q
  rw [screwMotion_apply, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, screwMotion_apply]
  exact congrArg h (UpperHalfSpace.ext (by simp [exp_conj]) (by simp))

end Published3.Hyperbolic.ScrewMotionSanity
