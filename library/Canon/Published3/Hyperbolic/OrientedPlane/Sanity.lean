/-
Tests of the oriented planes of hyperbolic 3-space, `Published3.Hyperbolic.OrientedPlane`, and of
the reflections in them.
-/
import Canon.Lemmas.Hyperbolic.Reflection.Wall
import Canon.Published3.Hyperbolic.HyperboloidModel
import Canon.Published3.Hyperbolic.OrientedPlane

namespace Published3.Hyperbolic.OrientedPlane

open Complex ComplexConjugate Matrix Hyperboloid
open _root_.Hyperbolic (Wall moebius orientationPreserving)

variable (u v : OrientedPlane) (p : _root_.Hyperbolic.UpperHalfSpace)

/-- The side function is half the linear function of the coefficients. -/
theorem side_eq : u.side p = Wall.value ⟨u.a, u.b, u.d, u.normSq_sub_mul⟩ p / 2 := by
  have hp := p.t_pos.ne'
  simp only [side, Wall.value, Wall.coordN, Wall.coordW, Wall.coordD, mul_re, div_ofReal_re,
    div_ofReal_im]
  field_simp

/-- The reflection as an isometry of the linear coordinates. -/
theorem reflection_eq : u.reflection = Wall.refl ⟨u.a, u.b, u.d, u.normSq_sub_mul⟩ :=
  rfl

/-- For `a ≠ 0` the plane is the hemisphere with centre `-b / a` and radius `1 / |a|`. -/
theorem side_eq_zero_iff_hemisphere (ha : u.a ≠ 0) :
    u.side p = 0 ↔ normSq (p.z - -u.b / u.a) + p.t ^ 2 = (1 / |u.a|) ^ 2 := by
  have hp := p.t_pos.ne'
  have hn := u.normSq_sub_mul
  have h : normSq (p.z - -u.b / u.a) + p.t ^ 2 - (1 / |u.a|) ^ 2 = 2 * p.t / u.a * u.side p := by
    rw [div_pow, sq_abs]
    simp only [side, normSq_apply, sub_re, sub_im, neg_re, neg_im, div_ofReal_re, div_ofReal_im,
      mul_re, conj_re, conj_im] at hn ⊢
    field_simp
    linear_combination hn
  rw [← sub_eq_zero (b := (1 / |u.a|) ^ 2), h]
  simp [ha, hp]

/-- For `a = 0` the plane is vertical. -/
theorem side_eq_zero_iff_vertical (ha : u.a = 0) :
    u.side p = 0 ↔ 2 * (conj u.b * p.z).re + u.d = 0 := by
  have hp := p.t_pos.ne'
  rw [side, ha, zero_mul, zero_add, div_eq_zero_iff, or_iff_left (by simpa using hp)]

/-- The side function is the Lorentzian product with a unit vector of Minkowski space. -/
theorem side_eq_minkowskiForm : u.side p = minkowskiForm
    ![-(u.a + u.d) / 2, u.b.re, u.b.im, (u.a - u.d) / 2] (HyperboloidModel.ofHalfSpace p).1 := by
  have hp := p.t_pos.ne'
  rw [HyperboloidModel.minkowskiForm_four]
  simp only [side, HyperboloidModel.ofHalfSpace, Equiv.coe_fn_mk, cons_val_zero, cons_val_one,
    cons_val, mul_re, conj_re, conj_im]
  field_simp
  ring

/-- A point and its mirror image are twice as far apart as the point is from the plane. -/
theorem cosh_dist_reflection :
    Real.cosh (dist p (u.reflection p)) = 1 + 2 * u.side p ^ 2 := by
  rw [reflection_eq, dist_comm, Wall.cosh_dist_refl, dist_self, Real.cosh_zero, side_eq]
  ring

/-- The reflection exchanges the two sides. -/
theorem side_reflection : u.side (u.reflection p) = -u.side p := by
  rw [side_eq, side_eq, reflection_eq, Wall.value_refl_self, neg_div]

/-- The reflection fixes exactly the points of the plane. -/
theorem reflection_eq_self_iff : u.reflection p = p ↔ u.side p = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := u.side_reflection p
    rw [h] at this
    linarith
  · rw [side_eq, div_eq_zero_iff, or_iff_left two_ne_zero] at h
    rw [reflection_eq, Wall.refl_eq_self h]

/-- A reflection is an involution. -/
theorem reflection_reflection : u.reflection (u.reflection p) = p := by
  rw [reflection_eq, Wall.refl_refl]

/-- On the boundary the matrix gives the inversion in the circle with centre `-b / a` and radius
`1 / |a|`. -/
theorem reflectionMatrix_inversion (ha : u.a ≠ 0) {z : ℂ} (hz : z ≠ -u.b / u.a) :
    (u.reflectionMatrix 0 0 * conj z + u.reflectionMatrix 0 1) /
        (u.reflectionMatrix 1 0 * conj z + u.reflectionMatrix 1 1) =
      (1 / |u.a| : ℝ) ^ 2 / conj (z - -u.b / u.a) + -u.b / u.a := by
  have ha' : (u.a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha
  have h0 : u.a * conj z + conj u.b ≠ 0 := fun h => hz <| by
    have := congrArg conj h
    simp only [map_add, map_mul, conj_ofReal, conj_conj, map_zero] at this
    rw [eq_div_iff ha']
    linear_combination this
  have h1 : conj (z - -u.b / u.a) = (u.a * conj z + conj u.b) / u.a := by
    simp only [map_sub, map_div₀, map_neg, conj_ofReal]
    field_simp
    ring
  have h2 : u.b * conj u.b = 1 + u.a * u.d := by
    rw [mul_conj, ← sub_eq_iff_eq_add]
    exact_mod_cast u.normSq_sub_mul
  have h3 : ((1 / |u.a| : ℝ) : ℂ) ^ 2 = 1 / (u.a : ℂ) ^ 2 := by
    rw [← ofReal_pow, div_pow, sq_abs]
    simp
  rw [h1, h3]
  simp only [reflectionMatrix, SpecialLinearGroup.coe_mk, of_apply, cons_val', cons_val_zero,
    cons_val_one, cons_val_fin_one]
  rw [show I * (u.a : ℂ) * conj z + I * conj u.b = I * (u.a * conj z + conj u.b) by ring]
  obtain ⟨D, hD⟩ : ∃ D : ℂ, D = u.a * conj z + conj u.b := ⟨_, rfl⟩
  rw [← hD] at h0 ⊢
  have := I_ne_zero
  field_simp
  rw [hD]
  linear_combination h2

/-- Reflections reverse the orientation. -/
theorem reflection_notMem : u.reflection ∉ orientationPreserving := fun h =>
  _root_.Hyperbolic.reflection_notMem_orientationPreserving <|
    (Subgroup.mul_mem_cancel_left _ (MonoidHom.mem_range.2 ⟨u.reflectionMatrix, rfl⟩)).1 h

/-- The mirror image of an oriented plane carries the mirror images of its points and of its
sides. -/
theorem side_reflect : (u.reflect v).side (u.reflection p) = v.side p := by
  have h : (u.reflect v).side (u.reflection p) =
      v.side (u.reflection p) - 2 * u.lorentzProduct v * u.side (u.reflection p) := by
    have hp := (u.reflection p).t_pos.ne'
    simp only [side, reflect, map_sub, map_mul, conj_ofReal, sub_mul, sub_re, mul_re, mul_im,
      ofReal_re, ofReal_im, conj_re, conj_im]
    field_simp
    ring
  rw [h, side_reflection, side_eq v, reflection_eq, Wall.value_refl, side_eq v, side_eq u]
  simp only [lorentzProduct, Wall.inner]
  ring

/-- Every hemisphere with centre on the boundary is a plane, with exactly two orientations. -/
theorem hemisphere (c : ℂ) {r : ℝ} (hr : 0 < r) :
    {u : OrientedPlane | ∀ p, u.side p = 0 ↔ normSq (p.z - c) + p.t ^ 2 = r ^ 2}.ncard = 2 := by
  have hr0 := hr.ne'
  have hone : ∀ s : ℝ, s ^ 2 = 1 →
      normSq (-(s / r : ℝ) * c) - s / r * (s / r * (normSq c - r ^ 2)) = 1 := by
    intro s hs
    rw [normSq_mul, normSq_neg, normSq_ofReal]
    field_simp
    linear_combination r ^ 2 * hs
  have h1 : (1 : ℝ) ^ 2 = 1 := one_pow 2
  have h2 : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have hside : ∀ (s : ℝ) (hs : s ^ 2 = 1) (p : _root_.Hyperbolic.UpperHalfSpace),
      side ⟨_, _, _, hone s hs⟩ p = 0 ↔ normSq (p.z - c) + p.t ^ 2 = r ^ 2 := by
    intro s hs p
    have hp := p.t_pos.ne'
    have hs0 : s ≠ 0 := fun h => by simp [h] at hs
    have h3 : side ⟨_, _, _, hone s hs⟩ p =
        s / (2 * r * p.t) * (normSq (p.z - c) + p.t ^ 2 - r ^ 2) := by
      simp only [side, normSq_apply, map_mul, map_neg, conj_ofReal, mul_re, mul_im, neg_re, neg_im,
        ofReal_re, ofReal_im, conj_re, conj_im, sub_re, sub_im]
      field_simp
      ring
    rw [h3, mul_eq_zero, sub_eq_zero, or_iff_right (by positivity)]
  have key : {u : OrientedPlane | ∀ p, u.side p = 0 ↔ normSq (p.z - c) + p.t ^ 2 = r ^ 2} =
      {⟨_, _, _, hone 1 h1⟩, ⟨_, _, _, hone (-1) h2⟩} := by
    ext u
    constructor
    · intro h
      have e : ∀ w : ℂ, ∀ t : ℝ, 0 < t → normSq w + t ^ 2 = r ^ 2 →
          u.a * (normSq (c + w) + t ^ 2) + 2 * (conj u.b * (c + w)).re + u.d = 0 := by
        intro w t ht hw
        have := (h (.mk (c + w) t ht)).2 (by simpa using hw)
        simpa [side, ht.ne'] using this
      have e0 := e 0 r hr (by simp)
      have e1 := e (3 / 5 * r : ℝ) (4 / 5 * r) (by positivity) (by rw [normSq_ofReal]; ring)
      have e2 := e ((3 / 5 * r : ℝ) * I) (4 / 5 * r) (by positivity)
        (by rw [normSq_mul, normSq_ofReal, normSq_I]; ring)
      have hn := u.normSq_sub_mul
      simp only [normSq_apply, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, conj_re,
        conj_im, I_re, I_im, zero_re, zero_im] at e0 e1 e2 hn
      have hb1 : u.b.re = -u.a * c.re :=
        mul_left_cancel₀ hr0 (by linear_combination 5 / 6 * (e1 - e0))
      have hb2 : u.b.im = -u.a * c.im :=
        mul_left_cancel₀ hr0 (by linear_combination 5 / 6 * (e2 - e0))
      have hd : u.d = u.a * (normSq c - r ^ 2) := by
        rw [hb1, hb2] at e0
        rw [normSq_apply]
        linear_combination e0
      have ha : (u.a * r) ^ 2 = 1 := by
        rw [hb1, hb2, hd, normSq_apply] at hn
        linear_combination hn
      have hu : ∀ (s : ℝ) (hs : s ^ 2 = 1), u.a * r = s → u = ⟨_, _, _, hone s hs⟩ := by
        intro s hs h3
        have h4 : u.a = s / r := by rw [← h3, mul_div_cancel_right₀ _ hr0]
        refine OrientedPlane.ext h4 (Complex.ext ?_ ?_) (by rw [hd, h4])
        · simp [hb1, h4]
        · simp [hb2, h4]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (ha.trans h1.symm) with h3 | h3
      exacts [Or.inl (hu 1 h1 h3), Or.inr (hu (-1) h2 h3)]
    · rintro (rfl | rfl) p
      exacts [hside 1 h1 p, hside (-1) h2 p]
  rw [key, Set.ncard_pair]
  intro h
  have := congrArg OrientedPlane.a h
  simp only at this
  field_simp at this
  norm_num at this

end Published3.Hyperbolic.OrientedPlane
