import Canon.Published3.Knot.ComplementaryCircle

/-!
# Tests for the complementary great circle

The curve and its tube are computed in coordinates.  The tube fills the complement of the standard
great circle, and its closed solid torus is the exterior of the standard tube of that circle.
-/

namespace Published3.ComplementaryCircleSanity

open Metric Set Knot.SphereTube

/-- The tube in coordinates. -/
theorem coe_complementaryTube (t : ℝ) (w : ℂ) :
    ((complementaryTube 0 (t, w) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) =
      (√(1 + ‖w‖ ^ 2))⁻¹ • !₂[w.re, w.im, Real.cos t, Real.sin t] := by
  have h : twist 0 (t, w) = w := by simp [twist]
  refine (Manifold.swapPairs_apply (tubeFun 0 (t, w))).trans ?_
  ext i
  fin_cases i <;> simp [tubeFun, h, rho]

/-- The curve in coordinates. -/
theorem coe_complementaryCircle (t : ℝ) :
    ((complementaryCircle 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, Real.cos t, Real.sin t] := by
  rw [← complementaryTube.core, coe_complementaryTube]
  simp

/-- The two complex coordinates of a point of the sphere. -/
theorem norm_coord_sq (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ‖zCoord x.1‖ ^ 2 + ‖wCoord x.1‖ ^ 2 = 1 := by
  have h := norm_eq_of_mem_sphere x
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [zCoord, wCoord]
  linarith

/-- A point is on the tube iff its last two coordinates do not both vanish, and then the disc
coordinate is the quotient of the two complex coordinates in absolute value. -/
theorem exists_complementaryTube_eq {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : wCoord x.1 ≠ 0) :
    ∃ p : ℝ × ℂ, complementaryTube 0 p = x ∧ ‖p.2‖ = ‖zCoord x.1‖ / ‖wCoord x.1‖ := by
  have hr : 0 < ‖wCoord x.1‖ := norm_pos_iff.2 hx
  have h2 : (√(1 + ‖zCoord x.1 / (‖wCoord x.1‖ : ℂ)‖ ^ 2))⁻¹ = ‖wCoord x.1‖ := by
    rw [norm_div, Complex.norm_real, norm_norm, div_pow, one_add_div (pow_pos hr 2).ne',
      add_comm, norm_coord_sq, one_div, Real.sqrt_inv, inv_inv, Real.sqrt_sq hr.le]
  refine ⟨(Complex.arg (wCoord x.1), zCoord x.1 / (‖wCoord x.1‖ : ℂ)), Subtype.ext ?_, ?_⟩
  · rw [coe_complementaryTube, h2]
    ext i
    fin_cases i
    · exact (congrArg (‖wCoord x.1‖ * ·) (Complex.div_ofReal_re _ _)).trans
        (mul_div_cancel₀ _ hr.ne')
    · exact (congrArg (‖wCoord x.1‖ * ·) (Complex.div_ofReal_im _ _)).trans
        (mul_div_cancel₀ _ hr.ne')
    · exact Complex.norm_mul_cos_arg _
    · exact Complex.norm_mul_sin_arg _
  · rw [norm_div, Complex.norm_real, norm_norm]

/-- The two complex coordinates of a point of the tube. -/
theorem coord_complementaryTube (t : ℝ) (w : ℂ) :
    zCoord (complementaryTube 0 (t, w)).1 = (√(1 + ‖w‖ ^ 2))⁻¹ * w ∧
      wCoord (complementaryTube 0 (t, w)).1 = (√(1 + ‖w‖ ^ 2))⁻¹ * Complex.exp (t * Complex.I) := by
  rw [coe_complementaryTube]
  constructor <;> apply Complex.ext <;>
    simp [zCoord, wCoord, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The standard great circle is given by the equation `z₂ = 0`. -/
theorem mem_carrier_greatCircle {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    x ∈ greatCircle.carrier ↔ wCoord x.1 = 0 := by
  constructor
  · intro h
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
    rw [coe_greatCircle]
    exact Complex.ext rfl rfl
  · intro h
    have h1 := norm_coord_sq x
    rw [h, norm_zero, zero_pow two_ne_zero, add_zero,
      pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at h1
    obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff _).1 h1
    refine mem_iUnion.2 ⟨0, θ, Subtype.ext ?_⟩
    rw [coe_greatCircle]
    ext i
    fin_cases i
    · exact (Complex.exp_ofReal_mul_I_re θ).symm.trans (congrArg Complex.re hθ)
    · exact (Complex.exp_ofReal_mul_I_im θ).symm.trans (congrArg Complex.im hθ)
    · exact (congrArg Complex.re h).symm
    · exact (congrArg Complex.im h).symm

/-- The tube fills the complement of the standard great circle. -/
theorem range_complementaryTube :
    range (complementaryTube 0) = greatCircle.carrierᶜ := by
  ext x
  rw [mem_compl_iff, mem_carrier_greatCircle]
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨⟨t, w⟩, rfl⟩
    rw [(coord_complementaryTube t w).2]
    refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
    exact_mod_cast inv_ne_zero (Real.sqrt_pos.2 (by positivity)).ne'
  · obtain ⟨p, hp, -⟩ := exists_complementaryTube_eq h
    exact ⟨p, hp⟩

/-- The closed solid torus of the tube is the exterior of the standard tube of the great circle: the
two solid tori together make up the 3-sphere. -/
theorem closedTube_complementaryTube : complementaryTube.closedTube = (tube 0).exterior := by
  ext x
  constructor
  · intro hx hx'
    obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, hi⟩ := mem_iUnion.1 hx
    obtain ⟨j, ⟨s, v⟩, ⟨-, hv⟩, hj⟩ := mem_iUnion.1 hx'
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have hw : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hw
    have hv : ‖v‖ < 1 := mem_ball_zero_iff.1 hv
    have hx1 : ‖zCoord x.1‖ ≤ ‖wCoord x.1‖ := by
      rw [← hi, (coord_complementaryTube t w).1, (coord_complementaryTube t w).2, norm_mul,
        norm_mul, Complex.norm_exp_ofReal_mul_I]
      exact mul_le_mul_of_nonneg_left hw (norm_nonneg _)
    have hx2 : ‖wCoord x.1‖ < ‖zCoord x.1‖ := by
      rw [← hj]
      change ‖wCoord (tubeFun 0 (s, v))‖ < ‖zCoord (tubeFun 0 (s, v))‖
      have hρ := inv_pos.2 (rho_pos (s, v))
      rw [norm_zCoord_tubeFun, wCoord_tubeFun, norm_mul, norm_twist, Complex.norm_real,
        Real.norm_of_nonneg hρ.le]
      exact mul_lt_of_lt_one_right hρ hv
    exact absurd hx1 (not_le.2 hx2)
  · intro hx
    by_cases h : ‖wCoord x.1‖ < ‖zCoord x.1‖
    · refine absurd ?_ hx
      let y := Manifold.sphereEquiv Manifold.swapPairs x
      have hz : zCoord y.1 = wCoord x.1 := by
        simp [y, zCoord, wCoord, Manifold.swapPairs_apply]
      have hw : wCoord y.1 = zCoord x.1 := by
        simp [y, zCoord, wCoord, Manifold.swapPairs_apply]
      have hpos : 0 < ‖zCoord x.1‖ := (norm_nonneg _).trans_lt h
      obtain ⟨p, hp, hp'⟩ := exists_complementaryTube_eq (x := y) (by
        rw [hw]
        exact norm_pos_iff.1 hpos)
      rw [hz, hw] at hp'
      refine mem_iUnion.2 ⟨0, p, ⟨mem_univ _, mem_ball_zero_iff.2 ?_⟩,
        (Manifold.sphereEquiv Manifold.swapPairs).injective hp⟩
      rw [hp']
      exact (div_lt_one hpos).2 h
    · have hpos : 0 < ‖wCoord x.1‖ := by
        by_contra h0
        have h1 := norm_coord_sq x
        nlinarith [norm_nonneg (wCoord x.1), norm_nonneg (zCoord x.1)]
      obtain ⟨p, hp, hp'⟩ := exists_complementaryTube_eq (norm_pos_iff.1 hpos)
      refine mem_iUnion.2 ⟨0, p, ⟨mem_univ _, mem_closedBall_zero_iff.2 ?_⟩, hp⟩
      rw [hp']
      exact (div_le_one hpos).2 (not_lt.1 h)

end Published3.ComplementaryCircleSanity
