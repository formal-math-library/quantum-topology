import Canon.Hyperbolic.FigureEightSurgery
import Canon.Hyperbolic.GeneralizedDehnSurgery
import Canon.Published2.DehnSurgery.Coefficient

/-!
# Tests for generalized Dehn surgery coefficients

An end has exactly one coefficient. For a fixed quotient `t` of the two lengths, the coefficients
other than `(0, 0)` correspond to the lengths. The coefficients of the library, for the figure-eight
knot and for an end of a hyperbolic structure given by a developing map, are the ones defined here.
-/

namespace Published2.DehnSurgeryCoefficientTest

open Published2.DehnSurgery Complex

/-- Two complex numbers are linearly independent over `ℝ` if and only if a determinant does not
vanish. -/
theorem linearIndependent_iff (u v : ℂ) :
    LinearIndependent ℝ ![u, v] ↔ u.re * v.im - u.im * v.re ≠ 0 := by
  rw [LinearIndependent.pair_iff]
  constructor
  · intro h h0
    have h1 := h v.re (-u.re) (by
      apply Complex.ext
      · simp; ring
      · simp; linarith)
    have h2 := h v.im (-u.im) (by
      apply Complex.ext
      · simp; linarith
      · simp; ring)
    have h3 := h 1 0 (by
      apply Complex.ext
      · simp; linarith [h1.2]
      · simp; linarith [h2.2])
    exact one_ne_zero h3.1
  · intro h s t hst
    have h1 : s * u.re + t * v.re = 0 := by simpa using congrArg re hst
    have h2 : s * u.im + t * v.im = 0 := by simpa using congrArg im hst
    constructor
    · apply (mul_eq_zero.1 (?_ : s * (u.re * v.im - u.im * v.re) = 0)).resolve_right h
      linear_combination v.im * h1 - v.re * h2
    · apply (mul_eq_zero.1 (?_ : t * (u.re * v.im - u.im * v.re) = 0)).resolve_right h
      linear_combination u.re * h2 - u.im * h1

/-- Property. The end has the coefficient `∞` exactly when it is a cusp. -/
theorem isCoefficient_infty_iff (u v : ℂ) :
    IsCoefficient u v OnePoint.infty ↔ u = 0 ∧ v = 0 := by
  constructor
  · rintro (h | ⟨-, a, b, h, -⟩)
    · exact ⟨h.1, h.2.1⟩
    · exact absurd h (OnePoint.infty_ne_coe _)
  · exact fun h => Or.inl ⟨h.1, h.2, rfl⟩

/-- Property. The pair `(a, b)` is the coefficient of an end that is no cusp when `a` times the
first and `b` times the second length make a full turn without a translation. -/
theorem isCoefficient_coe_iff (u v : ℂ) (a b : ℝ) :
    IsCoefficient u v ((a, b) : ℝ × ℝ) ↔ u.re * v.im - u.im * v.re ≠ 0 ∧
      a * u.re + b * v.re = 0 ∧ a * u.im + b * v.im = 2 * Real.pi := by
  rw [← linearIndependent_iff]
  constructor
  · rintro (h | ⟨h, a', b', h', h''⟩)
    · exact absurd h.2.2 (OnePoint.coe_ne_infty _)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (OnePoint.coe_injective h')
      exact ⟨h, by simpa using congrArg re h'', by simpa using congrArg im h''⟩
  · rintro ⟨h, h1, h2⟩
    refine Or.inr ⟨h, a, b, rfl, Complex.ext ?_ ?_⟩
    · simpa using h1
    · simpa using h2

/-- Property. Every end has exactly one coefficient. -/
theorem existsUnique_isCoefficient (u v : ℂ)
    (h : u = 0 ∧ v = 0 ∨ u.re * v.im - u.im * v.re ≠ 0) : ∃! d, IsCoefficient u v d := by
  rcases h with ⟨rfl, rfl⟩ | h
  · refine ⟨_, (isCoefficient_infty_iff 0 0).2 ⟨rfl, rfl⟩, fun d hd => ?_⟩
    induction d using OnePoint.rec with
    | infty => rfl
    | coe d => exact absurd ((isCoefficient_coe_iff 0 0 d.1 d.2).1 hd).1 (by simp)
  · refine ⟨((-2 * Real.pi * v.re / (u.re * v.im - u.im * v.re),
      2 * Real.pi * u.re / (u.re * v.im - u.im * v.re)) : ℝ × ℝ),
      (isCoefficient_coe_iff u v _ _).2 ⟨h, ?_, ?_⟩, fun d hd => ?_⟩
    · field_simp
      ring
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff h]
      ring
    · induction d using OnePoint.rec with
      | infty =>
        obtain ⟨rfl, rfl⟩ := (isCoefficient_infty_iff u v).1 hd
        simp at h
      | coe d =>
        obtain ⟨-, h1, h2⟩ := (isCoefficient_coe_iff u v d.1 d.2).1 hd
        refine congrArg _ (Prod.ext ?_ ?_)
        · rw [eq_div_iff h]
          linear_combination v.im * h1 - v.re * h2
        · rw [eq_div_iff h]
          linear_combination u.re * h2 - u.im * h1

/-- Non-example. Two lengths on one real line through `0` do not belong to an end, and there is no
coefficient for them. -/
theorem not_isCoefficient_of_parallel (d : OnePoint (ℝ × ℝ)) : ¬ IsCoefficient I (2 * I) d := by
  induction d using OnePoint.rec with
  | infty => simp [isCoefficient_infty_iff]
  | coe d => exact fun h => ((isCoefficient_coe_iff _ _ d.1 d.2).1 h).1 (by simp)

/-- Value. If the first generator only turns, once about the geodesic, then the solid torus that
closes the end is glued along it: the coefficient is `(1, 0)`, whatever the other length is. -/
theorem isCoefficient_fullTurn (v : ℂ) (hv : v.re ≠ 0) :
    IsCoefficient (2 * Real.pi * I) v (((1, 0) : ℝ × ℝ)) := by
  rw [isCoefficient_coe_iff]
  simp [hv, Real.pi_ne_zero]

/-- Value. If the second generator turns through the angle `θ`, the closed end has a singular line
of this cone angle, and its coefficient is `(0, 2 * π / θ)`. -/
theorem isCoefficient_cone (u : ℂ) (hu : u.re ≠ 0) {θ : ℝ} (hθ : θ ≠ 0) :
    IsCoefficient u (θ * I) (((0, 2 * Real.pi / θ) : ℝ × ℝ)) := by
  rw [isCoefficient_coe_iff]
  simp [hu, hθ]

/-- Property. With the other direction of the geodesic the lengths and the coefficient change their
signs. -/
theorem isCoefficient_neg_iff (u v : ℂ) (a b : ℝ) :
    IsCoefficient (-u) (-v) (((-a, -b) : ℝ × ℝ)) ↔ IsCoefficient u v (((a, b) : ℝ × ℝ)) := by
  simp [isCoefficient_coe_iff]

/-- Property. If `t` is the quotient of the two lengths, the first length of an end with the
coefficient `(a, b)` is the full turn divided by `a + b * t`. -/
theorem isCoefficient_mul_iff {t : ℂ} (ht : t.im ≠ 0) (u : ℂ) (a b : ℝ) :
    IsCoefficient u (t * u) (((a, b) : ℝ × ℝ)) ↔ u * (a + b * t) = 2 * Real.pi * I := by
  have hdet : u.re * (t * u).im - u.im * (t * u).re = t.im * normSq u := by
    rw [mul_im, mul_re, normSq_apply]
    ring
  have h1 : (u * (a + b * t)).re = a * u.re + b * (t * u).re := by
    simp
    ring
  have h2 : (u * (a + b * t)).im = a * u.im + b * (t * u).im := by
    simp
    ring
  rw [isCoefficient_coe_iff, hdet, ← h1, ← h2]
  constructor
  · exact fun h => Complex.ext (by simpa using h.2.1) (by simpa using h.2.2)
  · intro h
    refine ⟨mul_ne_zero ht ?_, by simp [h], by simp [h]⟩
    rw [Ne, normSq_eq_zero]
    rintro rfl
    simp [Real.pi_ne_zero] at h

/-- Property. For a fixed quotient `t` of the two lengths, every coefficient apart from `(0, 0)`
belongs to exactly one first length. -/
theorem existsUnique_length {t : ℂ} (ht : t.im ≠ 0) {d : OnePoint (ℝ × ℝ)}
    (hd : d ≠ ((0, 0) : ℝ × ℝ)) : ∃! u, IsCoefficient u (t * u) d := by
  induction d using OnePoint.rec with
  | infty =>
    exact ⟨0, (isCoefficient_infty_iff _ _).2 ⟨rfl, mul_zero t⟩,
      fun u hu => ((isCoefficient_infty_iff _ _).1 hu).1⟩
  | coe d =>
    obtain ⟨a, b⟩ := d
    have h : (a + b * t : ℂ) ≠ 0 := by
      intro h
      have hb : b = 0 := by simpa [ht] using congrArg im h
      subst hb
      exact hd (by simpa using h)
    exact ⟨2 * Real.pi * I / (a + b * t), (isCoefficient_mul_iff ht _ a b).2 (div_mul_cancel₀ _ h),
      fun u hu => (eq_div_iff h).2 ((isCoefficient_mul_iff ht u a b).1 hu)⟩

/-- The coefficients of the library for the two ideal tetrahedra of the figure-eight knot are those
of an end with the lengths of its meridian and its longitude. -/
theorem isFigureEightDehnSurgeryCoefficient_iff (z w : ℂ) (d : ℝ × ℝ) :
    Hyperbolic.IsFigureEightDehnSurgeryCoefficient z w d ↔
      0 < z.im ∧ 0 < w.im ∧ z * w * (z - 1) * (w - 1) = 1 ∧
        IsCoefficient (log (w * (1 - z))) (2 * log (z * (1 - z))) d := by
  rw [Hyperbolic.IsFigureEightDehnSurgeryCoefficient]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [isCoefficient_coe_iff _ _ d.1 d.2, linearIndependent_iff]
  refine and_congr_right fun _ => ⟨fun h => ⟨?_, ?_⟩, fun h => Complex.ext ?_ ?_⟩
  · simpa using congrArg re h
  · simpa using congrArg im h
  · simpa using h.1
  · simpa using h.2

/-- The coefficient of the complex lengths of an end is the coefficient, in the sense of the
library, of the hyperbolic structure that is given by a developing map. -/
theorem hasDehnSurgeryCoefficient {X : Type*} [TopologicalSpace X]
    {S : Hyperbolic.CompleteStructure X} (P : Hyperbolic.DevelopingPair S.homeomorph) {m l : S.Γ}
    (h : S.IsCuspGenerators m l) (hm : P.hol m ≠ 1 ∨ P.hol l ≠ 1) {u v : ℂ}
    (hu : P.IsTubeEnd m l u v) {d : ℝ × ℝ} (hd : IsCoefficient u v d) :
    P.HasDehnSurgeryCoefficient m l d := by
  obtain ⟨-, h1, h2⟩ := (isCoefficient_coe_iff u v d.1 d.2).1 hd
  refine ⟨h, Or.inr ⟨d.1, d.2, u, v, rfl, hm, hu, Complex.ext ?_ ?_⟩⟩
  · simpa using h1
  · simpa using h2

end Published2.DehnSurgeryCoefficientTest
