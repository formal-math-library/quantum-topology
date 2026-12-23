import Canon.Lemmas.Links2.Hyperbolic.Perpendicular
import Canon.Published2.Hyperbolic.GeodesicProjection

/-!
# Tests for the projection to a geodesic line
-/

namespace Published2.GeodesicProjectionTest

open _root_.Hyperbolic UpperHalfSpace Geodesic Hyperbolic

variable (L : {L : Set UpperHalfSpace // IsGeodesicLine L}) (p q : UpperHalfSpace)

/-- The nearest point of the line is unique. -/
theorem eq_iff : geodesicProjection L p = q ↔ q ∈ L.1 ∧ ∀ r ∈ L.1, dist p q ≤ dist p r := by
  have h := existsUnique_nearest L.2 p
  have h' := @Classical.epsilon_spec _ (fun q => q ∈ L.1 ∧ ∀ r ∈ L.1, dist p q ≤ dist p r) h.exists
  exact ⟨fun e => e ▸ h', h.unique h'⟩

/-- The right angle at the foot of the perpendicular: the hyperbolic theorem of Pythagoras. -/
theorem cosh_dist_eq {r : UpperHalfSpace} (hr : r ∈ L.1) : Real.cosh (dist p r) =
    Real.cosh (dist p (geodesicProjection L p)) *
      Real.cosh (dist (geodesicProjection L p) r) := by
  obtain ⟨q, hq, h⟩ := exists_perpendicular L.2 p
  rw [(eq_iff L p q).2 ⟨hq, fun r hr => dist_le_of_perpendicular (h r hr)⟩]
  exact h r hr

/-- The points of the line are the fixed points. -/
theorem eq_self_iff : geodesicProjection L p = p ↔ p ∈ L.1 := by
  rw [eq_iff, and_iff_left fun r _ => by rw [dist_self]; exact dist_nonneg]

/-- The isometries of hyperbolic space carry the projection along. -/
theorem map_isometry (e : UpperHalfSpace ≃ᵢ UpperHalfSpace) (h : IsGeodesicLine (e '' L.1)) :
    geodesicProjection ⟨_, h⟩ (e p) = e (geodesicProjection L p) := by
  obtain ⟨hm, hle⟩ := (eq_iff L p _).1 rfl
  refine (eq_iff _ _ _).2 ⟨⟨_, hm, rfl⟩, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  rw [e.dist_eq, e.dist_eq]
  exact hle r hr

/-- The vertical line over a point of the boundary plane. -/
def vertical (b : ℂ) : {L : Set UpperHalfSpace // IsGeodesicLine L} :=
  ⟨{p | p.z = b}, .inl ⟨b, rfl⟩⟩

/-- To the vertical line over `b` a point goes along the half-circle with the centre `b`. -/
theorem vertical_eq (b : ℂ) : geodesicProjection (vertical b) p = verticalFoot b p :=
  (eq_iff _ _ _).2
    ⟨rfl, fun _ hr => dist_le_of_perpendicular (cosh_dist_verticalFoot b p hr)⟩

/-- The projection does not increase distances. -/
theorem dist_le : dist (geodesicProjection L p) (geodesicProjection L q) ≤ dist p q := by
  obtain ⟨L, hL⟩ := L
  obtain ⟨g, rfl⟩ := (verticalLine_or_halfCircle_iff L).1 hL
  have h : ∀ p, geodesicProjection ⟨_, hL⟩ p = g • verticalFoot 0 (g⁻¹ • p) := fun p => by
    have := map_isometry (vertical 0) (g⁻¹ • p) (IsometryEquiv.constSMul g) hL
    rw [vertical_eq] at this
    exact (congrArg _ (smul_inv_smul g p).symm).trans this
  rw [h, h, dist_smul, ← dist_smul g⁻¹ p q]
  generalize g⁻¹ • p = p, g⁻¹ • q = q
  have hp := verticalFoot_t_sq 0 p
  have hq := verticalFoot_t_sq 0 q
  have hs := (verticalFoot 0 p).t_pos
  have hs' := (verticalFoot 0 q).t_pos
  have ht := p.t_pos
  have ht' := q.t_pos
  rw [← abs_of_nonneg (dist_nonneg (x := p) (y := q)), ← abs_of_nonneg dist_nonneg,
    ← Real.cosh_le_cosh, cosh_dist, cosh_dist, show (verticalFoot 0 p).z = 0 from rfl,
    show (verticalFoot 0 q).z = 0 from rfl, sub_zero, map_zero, zero_add, add_le_add_iff_left,
    div_le_div_iff₀ (by positivity) (by positivity)]
  generalize (verticalFoot 0 p).t = s, (verticalFoot 0 q).t = s' at *
  rw [sub_zero, Complex.normSq_apply] at hp hq
  have hC : p.z.re * q.z.re + p.z.im * q.z.im + p.t * q.t ≤ s * s' := by
    refine le_of_abs_le (abs_le_of_sq_le_sq ?_ (mul_pos hs hs').le)
    rw [mul_pow, hp, hq]
    linarith [sq_nonneg (p.z.re * q.z.im - p.z.im * q.z.re),
      sq_nonneg (p.z.re * q.t - p.t * q.z.re), sq_nonneg (p.z.im * q.t - p.t * q.z.im)]
  have hT : p.t * q.t ≤ s * s' := mul_le_mul (by nlinarith) (by nlinarith) ht'.le hs.le
  have hD : Complex.normSq (p.z - q.z) + (p.t - q.t) ^ 2 =
      s ^ 2 + s' ^ 2 - 2 * (p.z.re * q.z.re + p.z.im * q.z.im) - 2 * (p.t * q.t) := by
    rw [hp, hq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  rw [hD]
  generalize p.z.re * q.z.re + p.z.im * q.z.im = c at *
  rcases le_total 0 c with hc | hc
  · nlinarith [mul_nonneg hc (sq_nonneg (s - s')),
      mul_nonneg (add_nonneg (sq_nonneg s) (sq_nonneg s')) (sub_nonneg.2 hC)]
  · nlinarith [mul_nonneg (neg_nonneg.2 hc) (mul_pos hs hs').le,
      mul_nonneg (add_nonneg (sq_nonneg s) (sq_nonneg s')) (sub_nonneg.2 hT)]

end Published2.GeodesicProjectionTest
