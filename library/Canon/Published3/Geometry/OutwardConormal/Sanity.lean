/-
Tests of `Published3.outwardConormal`.
-/
import Canon.Published3.Geometry.OutwardConormal
import Canon.Lemmas.Knot.StandardCurves
import Mathlib.Tactic.LinearCombination

/-!
# Tests of the outward conormal

It is a unit vector, orthogonal to the boundary curve and to the normal of the surface, it points
away from the surface, and the three vectors are positively oriented.  Values: the disc, the
hemisphere and the inner boundary circle of an annulus.
-/

namespace Published3.OutwardConormalSanity

open scoped Matrix RealInnerProductSpace

variable {γ N : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}

/-! ### First properties -/

/-- The inner product of `ℝ³` in coordinates. -/
theorem inner_eq_dotProduct (x y : EuclideanSpace ℝ (Fin 3)) : ⟪x, y⟫ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl

/-- The conormal is orthogonal to the boundary curve. -/
theorem inner_deriv_outwardConormal : ⟪deriv γ t, outwardConormal γ N t⟫ = 0 := by
  rw [outwardConormal, inner_smul_right, inner_eq_dotProduct, dot_self_cross, mul_zero]

/-- The conormal is tangent to the surface, that is, orthogonal to its normal. -/
theorem inner_normal_outwardConormal : ⟪N t, outwardConormal γ N t⟫ = 0 := by
  rw [outwardConormal, inner_smul_right, inner_eq_dotProduct, dot_cross_self, mul_zero]

/-- The cross product of the velocity and an orthogonal unit vector is as long as the velocity. -/
theorem norm_cross (hN : ‖N t‖ = 1) (h : ⟪deriv γ t, N t⟫ = 0) :
    ‖(WithLp.toLp 2 ((deriv γ t).ofLp ⨯₃ (N t).ofLp) : EuclideanSpace ℝ (Fin 3))‖ =
      ‖deriv γ t‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, inner_eq_dotProduct, cross_dot_cross, ← inner_eq_dotProduct,
    ← inner_eq_dotProduct, ← inner_eq_dotProduct, h, real_inner_self_eq_norm_sq (N t), hN]
  ring

/-- The conormal has length one. -/
theorem norm_outwardConormal (hγ : deriv γ t ≠ 0) (hN : ‖N t‖ = 1) (h : ⟪deriv γ t, N t⟫ = 0) :
    ‖outwardConormal γ N t‖ = 1 := by
  rw [outwardConormal, norm_smul, norm_inv, norm_norm, norm_cross hN h,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hγ)]

/-- The conormal, the velocity of the boundary and the normal of the surface are a positively
oriented basis. -/
theorem det_outwardConormal_pos (hγ : deriv γ t ≠ 0) (hN : ‖N t‖ = 1)
    (h : ⟪deriv γ t, N t⟫ = 0) :
    0 < Matrix.det ![⇑(outwardConormal γ N t), ⇑(deriv γ t), ⇑(N t)] := by
  rw [← triple_product_eq_det, ← inner_eq_dotProduct _ (WithLp.toLp 2 _), outwardConormal,
    real_inner_smul_left, real_inner_self_eq_norm_sq, norm_cross hN h]
  have := norm_pos_iff.2 hγ
  positivity

/-- The conormal points out of the surface.  Let `b` be a vector that is tangent to the surface at a
point of its boundary and points into the surface, the normal of the surface being the unit vector
in the direction of `γ' × b`.  Then `b` makes an obtuse angle with the conormal. -/
theorem inner_outwardConormal_neg {b : EuclideanSpace ℝ (Fin 3)} {c : ℝ} (hc : 0 < c)
    (hN : ‖N t‖ = 1) (h : (deriv γ t).ofLp ⨯₃ b.ofLp = c • (N t).ofLp) :
    ⟪b, outwardConormal γ N t⟫ < 0 := by
  have h₀ : ⟪deriv γ t, N t⟫ = 0 := by
    have e := dot_self_cross (deriv γ t).ofLp b.ofLp
    rw [h, dotProduct_smul, ← inner_eq_dotProduct] at e
    exact (mul_eq_zero.1 e).resolve_left hc.ne'
  have hγ : deriv γ t ≠ 0 := fun e => by
    rw [e, WithLp.ofLp_zero, map_zero, LinearMap.zero_apply] at h
    have : N t = 0 := WithLp.ofLp_injective 2 ((smul_eq_zero.1 h.symm).resolve_left hc.ne')
    simp [this] at hN
  have e : ⟪b, WithLp.toLp 2 ((deriv γ t).ofLp ⨯₃ (N t).ofLp)⟫ = -c := by
    rw [inner_eq_dotProduct, triple_product_permutation, triple_product_permutation,
      ← cross_anticomm, h, dotProduct_neg, dotProduct_smul, ← inner_eq_dotProduct,
      real_inner_self_eq_norm_sq, hN]
    simp
  rw [outwardConormal, inner_smul_right, e, norm_cross hN h₀, mul_neg, neg_lt_zero]
  have := norm_pos_iff.2 hγ
  positivity

/-! ### Values -/

/-- The conormal is the unit vector `u` if the cross product is a positive multiple of it. -/
theorem outwardConormal_eq {v u : EuclideanSpace ℝ (Fin 3)} {c : ℝ} (hv : HasDerivAt γ v t)
    (hc : 0 < c) (hu : ‖u‖ = 1) (h : v.ofLp ⨯₃ (N t).ofLp = c • u.ofLp) :
    outwardConormal γ N t = u := by
  have e : (WithLp.toLp 2 ((deriv γ t).ofLp ⨯₃ (N t).ofLp) : EuclideanSpace ℝ (Fin 3)) = c • u := by
    rw [hv.deriv, h]
    rfl
  rw [outwardConormal, e, norm_smul, hu, mul_one, Real.norm_of_nonneg hc.le, smul_smul,
    inv_mul_cancel₀ hc.ne', one_smul]

/-- The closed unit disc of the plane, with the normal that points upwards: the conormal at a
boundary point is its radius vector. -/
theorem outwardConormal_disc (t : ℝ) :
    outwardConormal (fun t => !₂[Real.cos t, Real.sin t, 0]) (fun _ => !₂[0, 0, 1]) t =
      !₂[Real.cos t, Real.sin t, 0] := by
  refine outwardConormal_eq (Knot.hasDerivAt_unknotCurve t) one_pos ?_ ?_
  · simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  · simp [cross_apply]

/-- The upper half of the unit sphere, with the outer normal: the conormal points downwards. -/
theorem outwardConormal_hemisphere (t : ℝ) :
    outwardConormal (fun t => !₂[Real.cos t, Real.sin t, 0])
      (fun t => !₂[Real.cos t, Real.sin t, 0]) t = !₂[0, 0, -1] := by
  refine outwardConormal_eq (Knot.hasDerivAt_unknotCurve t) one_pos ?_ ?_
  · simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  · simp [cross_apply]
    linear_combination -Real.sin_sq_add_cos_sq t

/-- The annulus between the circles of radii `r` and `R > r`, with the normal that points upwards.
Its inner boundary circle runs clockwise, and the conormal there points to the centre. -/
theorem outwardConormal_annulus {r : ℝ} (hr : 0 < r) (t : ℝ) :
    outwardConormal (fun t => !₂[r * Real.cos t, -(r * Real.sin t), 0]) (fun _ => !₂[0, 0, 1]) t =
      -!₂[Real.cos t, -Real.sin t, 0] := by
  refine outwardConormal_eq (v := !₂[-(r * Real.sin t), -(r * Real.cos t), 0]) ?_ hr ?_ ?_
  · refine Knot.hasDerivAt_euclidean_iff.2 fun i => ?_
    fin_cases i
    · simpa using (Real.hasDerivAt_cos t).const_mul r
    · simpa using ((Real.hasDerivAt_sin t).const_mul r).fun_neg
    · simpa using hasDerivAt_const t (0 : ℝ)
  · simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  · simp [cross_apply]

end Published3.OutwardConormalSanity
