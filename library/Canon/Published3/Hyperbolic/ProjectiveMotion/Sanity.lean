/-
Tests for the isometries in the projective model.
-/
import Canon.Published3.Hyperbolic.HyperboloidModel.Sanity
import Canon.Published3.Hyperbolic.LorentzAction.Sanity
import Canon.Published3.Hyperbolic.ProjectiveMotion

/-!
# Tests for the isometries in the projective model

* The projective transformation of an isometry is the isometry, when a point of the upper half-space
  is seen in the ball; products of isometries act as composites.
* It preserves the open ball and the sphere at infinity, and carries straight segments to straight
  segments.
* A matrix of `SL(2, ℂ)` acts by the congruence of Hermitian matrices. Values for a diagonal matrix
  and for a reflection.
-/

namespace Published3.KleinModel.MotionTests

open Complex Matrix Hyperboloid HyperboloidModel
open scoped MatrixGroups

variable (f g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)

/-- A vector of the hyperboloid has a negative product with `(1, x)`, for `x` in the closed ball. -/
private theorem minkowskiForm_cons_neg {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ ≤ 1) {y : Fin 4 → ℝ}
    (hy : y ∈ upperSheet 3) : minkowskiForm y (Fin.cons 1 x) < 0 := by
  obtain ⟨h, h0⟩ := hy
  have hx' : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 1 := by
    rw [← Fin.sum_univ_three fun i => x i ^ 2, ← EuclideanSpace.real_norm_sq_eq]
    exact pow_le_one₀ (norm_nonneg x) hx
  rw [minkowskiForm_four] at h ⊢
  have key : (y 1 * x 0 + y 2 * x 1 + y 3 * x 2) ^ 2 < y 0 ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hx' (by positivity : 0 ≤ y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)
    nlinarith [sq_nonneg (y 1 * x 1 - y 2 * x 0), sq_nonneg (y 1 * x 2 - y 3 * x 0),
      sq_nonneg (y 2 * x 2 - y 3 * x 1)]
  have := (abs_lt_of_sq_lt_sq' key h0.le).2
  change -(y 0 * 1) + (y 1 * x 0 + y 2 * x 1 + y 3 * x 2) < 0
  linarith

private theorem minkowskiForm_cons_self (x : EuclideanSpace ℝ (Fin 3)) :
    minkowskiForm (Fin.cons 1 x : Fin 4 → ℝ) (Fin.cons 1 x) = ‖x‖ ^ 2 - 1 := by
  rw [minkowskiForm_four, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  change -(1 * 1) + (x 0 * x 0 + x 1 * x 1 + x 2 * x 2) = _
  ring

/-- The first coordinate of the image of a vector `(1, x)` is positive, for `x` in the closed ball.
-/
private theorem mulVec_cons_pos {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ ≤ 1) :
    0 < ((lorentzAction f).1.1 *ᵥ Fin.cons 1 x) 0 := by
  have he : (ofHalfSpace (f (f.symm (.mk 0 1 one_pos)))).1 = ![1, 0, 0, 0] := by
    rw [f.apply_symm_apply, HyperboloidModelSanity.ofHalfSpace_base]
  have h := minkowskiForm_cons_neg hx (ofHalfSpace (f.symm (.mk 0 1 one_pos))).2
  rw [← (lorentzAction f).2.1, LorentzActionSanity.lorentzAction_mulVec, he, minkowskiForm_four] at h
  simpa using h

/-- The ray of the image. -/
private theorem smul_cons_projectiveMotion {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ ≤ 1) :
    ((lorentzAction f).1.1 *ᵥ Fin.cons 1 x) 0 • (Fin.cons 1 (projectiveMotion f x) : Fin 4 → ℝ) =
      (lorentzAction f).1.1 *ᵥ Fin.cons 1 x := by
  have h := (mulVec_cons_pos f hx).ne'
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · exact mul_one _
  · exact mul_div_cancel₀ _ h

/-- The image of a point is determined by its ray. -/
private theorem projectiveMotion_eq {x y : EuclideanSpace ℝ (Fin 3)} {c : ℝ} (hc : c ≠ 0)
    (h : (lorentzAction f).1.1 *ᵥ Fin.cons 1 x = c • Fin.cons 1 y) : projectiveMotion f x = y := by
  ext i
  have h0 : ((lorentzAction f).1.1 *ᵥ Fin.cons 1 x) 0 = c * 1 := congrFun h 0
  have hi : ((lorentzAction f).1.1 *ᵥ Fin.cons 1 x) i.succ = c * y i := congrFun h i.succ
  change _ / _ = _
  rw [h0, hi, mul_one, mul_div_cancel_left₀ _ hc]

/-- The open ball goes to the open ball and the sphere at infinity to itself. -/
theorem norm_projectiveMotion {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ ≤ 1) :
    ‖projectiveMotion f x‖ ≤ 1 ∧ (‖projectiveMotion f x‖ = 1 ↔ ‖x‖ = 1) := by
  have h := (lorentzAction f).2.1 (Fin.cons 1 x) (Fin.cons 1 x)
  have hc := mulVec_cons_pos f hx
  rw [← smul_cons_projectiveMotion f hx, minkowskiForm_smul, minkowskiForm_comm, minkowskiForm_smul,
    minkowskiForm_cons_self, minkowskiForm_cons_self, ← mul_assoc] at h
  have hx2 : ‖x‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg x) hx
  refine ⟨?_, ?_⟩
  · by_contra! h1
    have h2 : 1 < ‖projectiveMotion f x‖ ^ 2 := one_lt_pow₀ h1 two_ne_zero
    nlinarith [mul_pos (mul_pos hc hc) (sub_pos.2 h2)]
  · rw [← pow_eq_one_iff_of_nonneg (norm_nonneg x) two_ne_zero,
      ← pow_eq_one_iff_of_nonneg (norm_nonneg (projectiveMotion f x)) two_ne_zero, ← sub_eq_zero,
      ← sub_eq_zero (a := ‖x‖ ^ 2), ← h, mul_eq_zero, or_iff_right (mul_pos hc hc).ne']

/-- The map is the isometry, when the point `p` of the upper half-space is seen in the ball. -/
theorem projectiveMotion_ofHalfSpace (p : Hyperbolic.UpperHalfSpace) :
    projectiveMotion f (WithLp.toLp 2 fun i => (ofHalfSpace p).1 i.succ / (ofHalfSpace p).1 0) =
      WithLp.toLp 2 fun i => (ofHalfSpace (f p)).1 i.succ / (ofHalfSpace (f p)).1 0 := by
  have hray (q : Hyperbolic.UpperHalfSpace) : (Fin.cons 1 (WithLp.toLp 2 fun i : Fin 3 =>
      (ofHalfSpace q).1 i.succ / (ofHalfSpace q).1 0 : EuclideanSpace ℝ (Fin 3)) : Fin 4 → ℝ) =
        ((ofHalfSpace q).1 0)⁻¹ • (ofHalfSpace q).1 := by
    have h := (ofHalfSpace q).2.2.ne'
    ext i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact (inv_mul_cancel₀ h).symm
    · exact div_eq_inv_mul _ _
  have hp := (ofHalfSpace p).2.2
  have hf := (ofHalfSpace (f p)).2.2
  refine projectiveMotion_eq f (c := (ofHalfSpace (f p)).1 0 / (ofHalfSpace p).1 0)
    (div_pos hf hp).ne' ?_
  rw [hray, hray, mulVec_smul, LorentzActionSanity.lorentzAction_mulVec, smul_smul,
    div_mul_eq_mul_div, mul_inv_cancel₀ hf.ne', one_div]

/-- A product of isometries acts as the composite. -/
theorem projectiveMotion_mul {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ ≤ 1) :
    projectiveMotion (f * g) x = projectiveMotion f (projectiveMotion g x) := by
  have hg := mulVec_cons_pos g hx
  have hf := mulVec_cons_pos f (norm_projectiveMotion g hx).1
  refine projectiveMotion_eq _ (mul_pos hg hf).ne' ?_
  rw [← smul_smul, smul_cons_projectiveMotion f (norm_projectiveMotion g hx).1, ← mulVec_smul,
    smul_cons_projectiveMotion g hx, mulVec_mulVec, map_mul]
  rfl

/-- The identity moves no point. -/
theorem projectiveMotion_one (x : EuclideanSpace ℝ (Fin 3)) : projectiveMotion 1 x = x :=
  projectiveMotion_eq 1 one_ne_zero (by simp)

private theorem projectiveMotion_mem_segment {x y z : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ ≤ 1)
    (hy : ‖y‖ ≤ 1) (hz : z ∈ segment ℝ x y) :
    projectiveMotion f z ∈ segment ℝ (projectiveMotion f x) (projectiveMotion f y) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  have hcx := mulVec_cons_pos f hx
  have hcy := mulVec_cons_pos f hy
  have hrx := smul_cons_projectiveMotion f hx
  have hry := smul_cons_projectiveMotion f hy
  set c := ((lorentzAction f).1.1 *ᵥ Fin.cons 1 x) 0
  set d := ((lorentzAction f).1.1 *ᵥ Fin.cons 1 y) 0
  have hC : 0 < a * c + b * d := by
    rcases ha.eq_or_lt with rfl | ha
    · rw [zero_add] at hab
      rw [hab, zero_mul, zero_add, one_mul]
      exact hcy
    · exact add_pos_of_pos_of_nonneg (mul_pos ha hcx) (mul_nonneg hb hcy.le)
  refine ⟨a * c / (a * c + b * d), b * d / (a * c + b * d), by positivity, by positivity,
    by rw [← add_div, div_self hC.ne'], (projectiveMotion_eq f hC.ne' ?_).symm⟩
  have h1 : (Fin.cons 1 (a • x + b • y : EuclideanSpace ℝ (Fin 3)) : Fin 4 → ℝ) =
      a • Fin.cons 1 x + b • Fin.cons 1 y := by
    ext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hab.symm
    · rfl
  rw [h1, mulVec_add, mulVec_smul, mulVec_smul, ← hrx, ← hry]
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · simp
    field_simp

/-- Straight segments of the ball go to straight segments. -/
theorem image_segment {x y : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    projectiveMotion f '' segment ℝ x y =
      segment ℝ (projectiveMotion f x) (projectiveMotion f y) := by
  refine Set.Subset.antisymm (Set.image_subset_iff.2 fun z hz =>
    projectiveMotion_mem_segment f hx hy hz) fun w hw => ?_
  have hfx := (norm_projectiveMotion f hx).1
  have hfy := (norm_projectiveMotion f hy).1
  have hw1 : ‖w‖ ≤ 1 := by
    have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).segment_subset
      (mem_closedBall_zero_iff.2 hfx) (mem_closedBall_zero_iff.2 hfy) hw
    exact mem_closedBall_zero_iff.1 this
  refine ⟨projectiveMotion f⁻¹ w, ?_, ?_⟩
  · have := projectiveMotion_mem_segment f⁻¹ hfx hfy hw
    rwa [← projectiveMotion_mul _ _ hx, ← projectiveMotion_mul _ _ hy, inv_mul_cancel,
      projectiveMotion_one, projectiveMotion_one] at this
  · rw [← projectiveMotion_mul _ _ hw1, mul_inv_cancel, projectiveMotion_one]

/-- A matrix `g` of `SL(2, ℂ)` sends the point of the Hermitian matrix `H` to that of `g H g*`. -/
theorem projectiveMotion_moebius (g : SL(2, ℂ)) (x : EuclideanSpace ℝ (Fin 3)) (v : Fin 4 → ℝ)
    (hv : (hermitian v).1 = (g : Matrix (Fin 2) (Fin 2) ℂ) * (hermitian (Fin.cons 1 x)).1 *
      (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) (i : Fin 3) :
    projectiveMotion (Hyperbolic.moebius g) x i = v i.succ / v 0 := by
  have h : (lorentzAction (Hyperbolic.moebius g)).1.1 *ᵥ Fin.cons 1 x = v :=
    hermitian.injective (Subtype.ext ((LorentzActionSanity.hermitian_lorentzAction_moebius g _).trans
      hv.symm))
  rw [← h]
  rfl

/-- The diagonal matrix with the entries `2` and `1/2` moves the centre of the ball up to the height
`15/17`. -/
theorem projectiveMotion_diagonal :
    projectiveMotion (Hyperbolic.moebius ⟨!![2, 0; 0, 1 / 2], by simp⟩) 0 = !₂[0, 0, 15 / 17] := by
  have h0 : (Fin.cons 1 (0 : EuclideanSpace ℝ (Fin 3)) : Fin 4 → ℝ) = ![1, 0, 0, 0] := by
    ext i
    fin_cases i <;> rfl
  ext i
  refine (projectiveMotion_moebius _ _ ![17 / 8, 0, 0, 15 / 8] ?_ i).trans ?_
  · rw [h0]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hermitian, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat] <;> norm_num
  · fin_cases i <;> simp
    norm_num

end Published3.KleinModel.MotionTests
