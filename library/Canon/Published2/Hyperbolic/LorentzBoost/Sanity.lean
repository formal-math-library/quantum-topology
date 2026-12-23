import Canon.LinearAlgebra.BilinearForm.Minkowski
import Canon.Published2.Hyperbolic.LorentzBoost
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Projectivization.Basic

/-!
# Tests of the Lorentz boosts and of the hyperbolic transformations of the sphere
-/

namespace Published2.LorentzBoost.Sanity

open Metric Real Filter Topology
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : sphere (0 : E) 1)

theorem inner_self : ⟪(v : E), v⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 v.2, one_pow]

private theorem boost_apply (t : ℝ) (p : E × ℝ) :
    boost v t p = (p.1 + ((cosh t - 1) * ⟪(v : E), p.1⟫ + sinh t * p.2) • (v : E),
      sinh t * ⟪(v : E), p.1⟫ + cosh t * p.2) := rfl

theorem boost_self (t : ℝ) : boost v t (v, 0) = (cosh t • (v : E), sinh t) := by
  rw [boost_apply, inner_self]
  ext
  · module
  · simp

theorem boost_time (t : ℝ) : boost v t (0, 1) = (sinh t • (v : E), cosh t) := by
  simp [boost_apply]

theorem boost_of_inner_eq_zero (t : ℝ) {x : E} (h : ⟪(v : E), x⟫ = 0) :
    boost v t (x, 0) = (x, 0) := by
  simp [boost_apply, h]

theorem boost_add (s t : ℝ) (p : E × ℝ) : boost v (s + t) p = boost v s (boost v t p) := by
  simp only [boost_apply, inner_add_right, inner_smul_right, inner_self, cosh_add, sinh_add]
  ext
  · module
  · ring

theorem inner_boost (t : ℝ) (p q : E × ℝ) :
    ⟪(boost v t p).1, (boost v t q).1⟫ - (boost v t p).2 * (boost v t q).2 =
      ⟪p.1, q.1⟫ - p.2 * q.2 := by
  have h := cosh_sq t
  simp only [boost_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_self, conj_trivial, real_inner_comm (v : E) p.1]
  linear_combination (⟪(v : E), p.1⟫ * ⟪(v : E), q.1⟫ - p.2 * q.2) * h

/-- In coordinates a boost is an element of the library's orthogonal group of Minkowski space. -/
theorem exists_mem_orthogonalGroup {n : ℕ} (v : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (t : ℝ) :
    ∃ A ∈ MinkowskiSpace.orthogonalGroup (n + 1), ∀ (x : EuclideanSpace ℝ (Fin n)) (s : ℝ),
      A (Fin.cons s x) = Fin.cons (boost v t (x, s)).2 (boost v t (x, s)).1 := by
  let e : (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    (LinearEquiv.prodComm ℝ _ _).trans <|
      (LinearEquiv.prodCongr (.refl ℝ ℝ) (WithLp.linearEquiv 2 ℝ (Fin n → ℝ))).trans <|
        Fin.consLinearEquiv ℝ fun _ => ℝ
  have he : ∀ p q, MinkowskiSpace.form (n + 1) (e p) (e q) = p.2 * q.2 - ⟪p.1, q.1⟫ := by
    intro p q
    simp [MinkowskiSpace.form, e, Matrix.toBilin'_apply', Fin.consLinearEquiv,
      Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_succ, PiLp.inner_apply, mul_comm,
      sub_eq_add_neg]
  refine ⟨e.symm.trans ((boost v t).toLinearEquiv.trans e), fun a b => ?_, fun x s => ?_⟩
  · obtain ⟨p, rfl⟩ := e.surjective a
    obtain ⟨q, rfl⟩ := e.surjective b
    simp only [LinearEquiv.trans_apply, e.symm_apply_apply, he]
    have := inner_boost v t p q
    simp only [ContinuousLinearEquiv.coe_toLinearEquiv]
    linarith
  · have : (Fin.cons s x : Fin (n + 1) → ℝ) = e (x, s) := rfl
    rw [this, LinearEquiv.trans_apply, e.symm_apply_apply]
    rfl

/-- The boosts add up relativistic velocities. -/
theorem projectiveMap_tanh (s t : ℝ) :
    projectiveMap (boost v t) (tanh s • (v : E)) = tanh (s + t) • (v : E) := by
  have hs := (cosh_pos s).ne'
  have ht := (cosh_pos (s + t)).ne'
  rw [cosh_add] at ht
  have h : boost v t (tanh s • (v : E), 1) =
      (cosh s)⁻¹ • ((sinh (s + t) • (v : E), cosh (s + t)) : E × ℝ) := by
    rw [boost_apply, inner_smul_right, inner_self, tanh_eq_sinh_div_cosh, sinh_add, cosh_add]
    ext
    · simp only [Prod.smul_fst]
      match_scalars
      field_simp
      ring
    · simp only [Prod.smul_snd, smul_eq_mul]
      field_simp
      ring
  rw [projectiveMap, h, Prod.smul_fst, Prod.smul_snd, smul_smul, smul_smul, tanh_eq_sinh_div_cosh,
    smul_eq_mul]
  congr 1
  rw [sinh_add, cosh_add]
  field_simp

/-- The transformation maps the points of the projective space of Minkowski space as the projective
transformation does, wherever the image lies in the chart. -/
theorem mk_projectiveMap (A : (E × ℝ) ≃L[ℝ] (E × ℝ)) {x : E} (hx : (A (x, 1)).2 ≠ 0) :
    Projectivization.mk ℝ (projectiveMap A x, (1 : ℝ))
        (fun h => one_ne_zero (congrArg Prod.snd h)) =
      Projectivization.map A.toLinearMap A.injective
        (Projectivization.mk ℝ (x, (1 : ℝ)) fun h => one_ne_zero (congrArg Prod.snd h)) := by
  rw [Projectivization.map_mk, Projectivization.mk_eq_mk_iff']
  exact ⟨(A (x, 1)).2⁻¹, Prod.ext rfl (inv_mul_cancel₀ hx)⟩

section Isometry

variable {A : (E × ℝ) ≃L[ℝ] (E × ℝ)} (hA : ∀ p q, ⟪(A p).1, (A q).1⟫ - (A p).2 * (A q).2 =
  ⟪p.1, q.1⟫ - p.2 * q.2)

include hA

/-- If the automorphism preserves the quadratic form, then the points of the closed ball have their
images in the space. -/
theorem snd_ne_zero {x : E} (hx : ‖x‖ ≤ 1) : (A (x, 1)).2 ≠ 0 := by
  intro h
  have h1 := hA (x, 1) (x, 1)
  simp only [real_inner_self_eq_norm_sq, mul_one, h, mul_zero, sub_zero] at h1
  have h2 : A (x, 1) = 0 := by
    have h3 : ‖(A (x, 1)).1‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg x]
    exact Prod.ext (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h3.antisymm (sq_nonneg _)))) h
  exact one_ne_zero (congrArg Prod.snd ((map_eq_zero_iff A A.injective).1 h2))

/-- The formula for the angle of the images, from which it follows that the transformation preserves
the hyperbolic distance: for points of the ball the square of the hyperbolic cosine of the distance
is the quotient of `(1 - ⟪x, y⟫) ^ 2` and `(1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2)`. -/
theorem one_sub_inner_projectiveMap {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    1 - ⟪projectiveMap A x, projectiveMap A y⟫ =
      (1 - ⟪x, y⟫) / ((A (x, 1)).2 * (A (y, 1)).2) := by
  have h1 := snd_ne_zero hA hx
  have h2 := snd_ne_zero hA hy
  have h3 := hA (x, 1) (y, 1)
  rw [projectiveMap, projectiveMap, inner_smul_left, inner_smul_right, conj_trivial]
  field_simp
  linarith

/-- The transformation preserves the hyperbolic distance of the points of the ball. -/
theorem dist_projectiveMap {x y : E} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    (1 - ⟪projectiveMap A x, projectiveMap A y⟫) ^ 2 /
        ((1 - ‖projectiveMap A x‖ ^ 2) * (1 - ‖projectiveMap A y‖ ^ 2)) =
      (1 - ⟪x, y⟫) ^ 2 / ((1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2)) := by
  have h1 := snd_ne_zero hA hx.le
  have h2 := snd_ne_zero hA hy.le
  simp only [← real_inner_self_eq_norm_sq]
  rw [one_sub_inner_projectiveMap hA hx.le hy.le, one_sub_inner_projectiveMap hA hx.le hx.le,
    one_sub_inner_projectiveMap hA hy.le hy.le]
  field_simp

/-- The transformation maps the unit sphere to itself. -/
theorem norm_projectiveMap {x : E} (hx : ‖x‖ = 1) : ‖projectiveMap A x‖ = 1 := by
  have h := one_sub_inner_projectiveMap hA hx.le hx.le
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hx, one_pow, sub_self, zero_div,
    sub_eq_zero] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h.symm

/-- The transformation maps the open unit ball to itself. -/
theorem norm_projectiveMap_lt_one {x : E} (hx : ‖x‖ < 1) : ‖projectiveMap A x‖ < 1 := by
  have h := one_sub_inner_projectiveMap hA hx.le hx.le
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  have h1 : 0 < (1 - ‖x‖ ^ 2) / ((A (x, 1)).2 * (A (x, 1)).2) :=
    div_pos (by nlinarith [norm_nonneg x]) (mul_self_pos.2 (snd_ne_zero hA hx.le))
  nlinarith [norm_nonneg (projectiveMap A x)]

end Isometry

private theorem neg_one_le_inner (x : sphere (0 : E) 1) : -1 ≤ ⟪(v : E), x⟫ ∧ ⟪(v : E), x⟫ ≤ 1 :=
  abs_le.1 ((abs_real_inner_le_norm (v : E) x).trans_eq
    (by rw [mem_sphere_zero_iff_norm.1 v.2, mem_sphere_zero_iff_norm.1 x.2, one_mul]))

theorem sinh_mul_add_cosh_pos (t : ℝ) (x : sphere (0 : E) 1) :
    0 < sinh t * ⟪(v : E), x⟫ + cosh t := by
  have h := neg_one_le_inner v x
  have h1 : 0 < cosh t + sinh t := by rw [cosh_add_sinh]; exact exp_pos t
  have h2 : 0 < cosh t - sinh t := by rw [cosh_sub_sinh]; exact exp_pos (-t)
  rcases h.2.lt_or_eq with h3 | h3
  · linarith [mul_pos (sub_pos.2 h3) h2, mul_nonneg (neg_le_iff_add_nonneg'.1 h.1) h1.le]
  · rwa [h3, mul_one, add_comm]

theorem coe_sphereMap (t : ℝ) (x : sphere (0 : E) 1) :
    (sphereMap v t x : E) = (sinh t * ⟪(v : E), x⟫ + cosh t)⁻¹ •
      ((x : E) + ((cosh t - 1) * ⟪(v : E), x⟫ + sinh t) • (v : E)) := by
  simp [sphereMap, projectiveMap, boost_apply]

/-- The height of a point above the hyperplane orthogonal to `v` changes by the addition of
relativistic velocities. -/
theorem inner_sphereMap {s t : ℝ} {x : sphere (0 : E) 1} (h : ⟪(v : E), x⟫ = tanh s) :
    ⟪(v : E), sphereMap v t x⟫ = tanh (s + t) := by
  have hs := (cosh_pos s).ne'
  have ht := (cosh_pos (s + t)).ne'
  rw [coe_sphereMap, inner_smul_right, inner_add_right, inner_smul_right, inner_self, h,
    tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, sinh_add]
  rw [cosh_add] at ht ⊢
  have h1 : sinh t * (sinh s / cosh s) + cosh t = (cosh s * cosh t + sinh s * sinh t) / cosh s := by
    field_simp
    ring
  rw [h1]
  field_simp
  ring

/-- In the stereographic coordinate with the pole `v` the transformation is the dilation by the
factor `exp t`. -/
theorem stereoToFun_sphereMap (t : ℝ) (x : sphere (0 : E) 1) :
    stereoToFun (v : E) (sphereMap v t x) = exp t • stereoToFun (v : E) x := by
  have ha := (sinh_mul_add_cosh_pos v t x).ne'
  have hp : (ℝ ∙ (v : E))ᗮ.orthogonalProjectionOnto (v : E) = 0 := by
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal]
    exact Submodule.mem_span_singleton_self _
  have hi : 1 - ⟪(v : E), sphereMap v t x⟫ =
      exp (-t) * (1 - ⟪(v : E), x⟫) / (sinh t * ⟪(v : E), x⟫ + cosh t) := by
    rw [coe_sphereMap, inner_smul_right, inner_add_right, inner_smul_right, inner_self,
      ← cosh_sub_sinh]
    field_simp
    ring
  rw [stereoToFun_apply, stereoToFun_apply, innerSL_apply_apply, innerSL_apply_apply, hi,
    coe_sphereMap, map_smul, map_add, map_smul, hp, smul_zero, add_zero, smul_smul, smul_smul]
  congr 1
  generalize sinh t * ⟪(v : E), x⟫ + cosh t = a at ha ⊢
  have := exp_ne_zero t
  rw [exp_neg]
  by_cases hw : 1 - ⟪(v : E), x⟫ = 0
  · simp [hw]
  · field_simp

/-- The formula for the distance of two image points, from which it follows that the
transformation is conformal. -/
theorem dist_sphereMap (t : ℝ) (x y : sphere (0 : E) 1) :
    dist (sphereMap v t x) (sphereMap v t y) ^ 2 = dist x y ^ 2 /
      ((sinh t * ⟪(v : E), x⟫ + cosh t) * (sinh t * ⟪(v : E), y⟫ + cosh t)) := by
  have hx := (sinh_mul_add_cosh_pos v t x).ne'
  have hy := (sinh_mul_add_cosh_pos v t y).ne'
  have h (a b : sphere (0 : E) 1) : dist a b ^ 2 = 2 - 2 * ⟪(a : E), b⟫ := by
    rw [Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real, mem_sphere_zero_iff_norm.1 a.2,
      mem_sphere_zero_iff_norm.1 b.2]
    ring
  have h1 := inner_boost v t (x, 1) (y, 1)
  simp only [boost_apply, mul_one] at h1
  rw [h, h, coe_sphereMap, coe_sphereMap, inner_smul_left, inner_smul_right, conj_trivial,
    eq_add_of_sub_eq h1]
  field_simp
  ring

/-- The transformation preserves the cross ratios of the points of the sphere, so that it is a
Möbius transformation. -/
theorem crossRatio_sphereMap (t : ℝ) (x y z w : sphere (0 : E) 1) :
    dist (sphereMap v t x) (sphereMap v t z) * dist (sphereMap v t y) (sphereMap v t w) *
        (dist x y * dist z w) =
      dist x z * dist y w *
        (dist (sphereMap v t x) (sphereMap v t y) * dist (sphereMap v t z) (sphereMap v t w)) := by
  have hx := (sinh_mul_add_cosh_pos v t x).ne'
  have hy := (sinh_mul_add_cosh_pos v t y).ne'
  have hz := (sinh_mul_add_cosh_pos v t z).ne'
  have hw := (sinh_mul_add_cosh_pos v t w).ne'
  rw [← sq_eq_sq₀ (by positivity) (by positivity)]
  simp only [mul_pow, dist_sphereMap]
  field_simp

theorem sphereMap_self (t : ℝ) : sphereMap v t v = v := by
  ext1
  have := (exp_ne_zero t)
  rw [coe_sphereMap, inner_self, mul_one, mul_one, add_comm (sinh t), cosh_add_sinh]
  have h : (v : E) + (cosh t - 1 + sinh t) • (v : E) = exp t • (v : E) := by
    rw [← cosh_add_sinh]
    module
  rw [h, smul_smul, inv_mul_cancel₀ this, one_smul]

theorem sphereMap_neg_self (t : ℝ) : sphereMap v t (-v) = -v := by
  ext1
  have := (exp_ne_zero (-t))
  have h : ((-v : sphere (0 : E) 1) : E) + ((cosh t - 1) * -1 + sinh t) • (v : E) =
      -(exp (-t) • (v : E)) := by
    rw [← cosh_sub_sinh, coe_neg_sphere]
    module
  have h1 : sinh t * -1 + cosh t = exp (-t) := by rw [← cosh_sub_sinh]; ring
  have h2 : ⟪(v : E), (-v : sphere (0 : E) 1)⟫ = -1 := by
    rw [coe_neg_sphere, inner_neg_right, inner_self]
  rw [coe_sphereMap, h2, h, h1, smul_neg, smul_smul, inv_mul_cancel₀ this, one_smul, coe_neg_sphere]

/-- Every point other than `-v` is moved towards `v`. -/
theorem tendsto_sphereFlow {x : sphere (0 : E) 1} (hx : x ≠ -v) :
    Tendsto (fun t => sphereFlow v t x) atTop (𝓝 v) := by
  have hw : 0 < 1 + ⟪(v : E), x⟫ := by
    refine lt_of_le_of_ne (neg_le_iff_add_nonneg'.1 (neg_one_le_inner v x).1) fun h => hx ?_
    exact Subtype.ext ((inner_eq_neg_one_iff_of_norm_eq_one (mem_sphere_zero_iff_norm.1 x.2)
      (mem_sphere_zero_iff_norm.1 v.2)).1 (by rw [real_inner_comm]; linarith))
  have h (t : ℝ) : dist (sphereFlow v t x) v = √(dist x v ^ 2 /
      ((1 + ⟪(v : E), x⟫) / 2 * exp (2 * t) + (1 - ⟪(v : E), x⟫) / 2)) := by
    have hd : dist (sphereFlow v t x) v = dist (sphereMap v t x) (sphereMap v t v) := by
      rw [sphereMap_self]
      rfl
    rw [← Real.sqrt_sq (dist_nonneg (x := sphereFlow v t x) (y := v)), hd, dist_sphereMap,
      inner_self, two_mul t, exp_add, mul_one, add_comm (sinh t) (cosh t), cosh_add_sinh, sinh_eq,
      cosh_eq, exp_neg]
    have := exp_ne_zero t
    congr 2
    field_simp
    ring
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [h]
  rw [← Real.sqrt_zero]
  refine (Real.continuous_sqrt.tendsto 0).comp (tendsto_const_nhds.div_atTop ?_)
  exact tendsto_atTop_add_const_right _ _ ((tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop two_pos)).const_mul_atTop (half_pos hw))

end Published2.LorentzBoost.Sanity
