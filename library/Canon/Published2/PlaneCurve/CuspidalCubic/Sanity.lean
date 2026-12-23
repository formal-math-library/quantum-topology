/-
Tests for `Canon.Published2.PlaneCurve.CuspidalCubic`.
-/
import Canon.Published2.PlaneCurve.CuspidalCubic
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic

/-!
# Tests for the cuspidal cubic

* The points of the curve are the points `(t², t³)`, each for exactly one `t`.
* A point `(a, b)` lies on the curve exactly when the cubic `z³ - 3 a z + 2 b` has a multiple root,
  unless the characteristic is two or three.
* The curve is the Weierstrass curve with all coefficients zero.  The origin is its only singular
  point, unless the characteristic is three.
* Over the rational numbers the point `(4, 8)` is on the curve and the point `(-1, 1)` is not.
-/

namespace Published2.PlaneCurve.CuspidalCubicSanity

open Published2.PlaneCurve Polynomial

variable {k : Type*} [Field k]

/-- The points of the curve are the points `(t², t³)`. -/
theorem cuspidalCubic_eq_range : cuspidalCubic k = Set.range fun t : k => (t ^ 2, t ^ 3) := by
  ext ⟨x, y⟩
  constructor
  · intro (h : y ^ 2 = x ^ 3)
    rcases eq_or_ne x 0 with rfl | hx
    · exact ⟨0, by simp_all⟩
    · refine ⟨y / x, Prod.ext ?_ ?_⟩
      · change (y / x) ^ 2 = x
        rw [div_pow, h]
        field_simp
      · change (y / x) ^ 3 = y
        rw [div_pow, div_eq_iff (pow_ne_zero _ hx), ← h]
        ring
  · rintro ⟨t, ht⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 ht
    change (t ^ 3) ^ 2 = (t ^ 2) ^ 3
    ring

/-- The parameter of a point of the curve is unique. -/
theorem injective_param : Function.Injective fun t : k => (t ^ 2, t ^ 3) := by
  intro s t h
  obtain ⟨h₂, h₃⟩ : s ^ 2 = t ^ 2 ∧ s ^ 3 = t ^ 3 := Prod.ext_iff.1 h
  rcases eq_or_ne t 0 with rfl | ht
  · simpa using h₂
  · have : t ^ 2 * s = t ^ 2 * t := by rw [← h₂, ← pow_succ, h₃, h₂]; ring
    exact mul_left_cancel₀ (pow_ne_zero 2 ht) this

/-- **The discriminant.**  A point `(a, b)` lies on the curve exactly when the depressed cubic
`z³ - 3 a z + 2 b` has a multiple root. -/
theorem mem_cuspidalCubic_iff_multiple_root (h₂ : (2 : k) ≠ 0) (h₃ : (3 : k) ≠ 0) {a b : k} :
    (a, b) ∈ cuspidalCubic k ↔
      ∃ r : k, (X - C r) ^ 2 ∣ X ^ 3 - C (3 * a) * X + C (2 * b) := by
  rw [cuspidalCubic_eq_range]
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hr
    refine ⟨r, X + C (2 * r), ?_⟩
    simp only [map_mul, map_pow, map_ofNat]
    ring
  · rintro ⟨r, q, hq⟩
    have h₀ := congrArg (eval r) hq
    have h₁ := congrArg (fun p => eval r (derivative p)) hq
    simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C, sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul] at h₀
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_C,
      derivative_X, derivative_pow, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at h₁
    have ha : a = r ^ 2 := by
      refine mul_left_cancel₀ h₃ ?_
      norm_num at h₁
      linear_combination -h₁
    have hb : b = r ^ 3 := by
      refine mul_left_cancel₀ h₂ ?_
      rw [ha] at h₀
      linear_combination h₀
    exact ⟨r, by rw [ha, hb]⟩

/-- The curve is the Weierstrass curve with all coefficients zero. -/
theorem mem_cuspidalCubic_iff_equation {x y : k} :
    (x, y) ∈ cuspidalCubic k ↔
      (⟨0, 0, 0, 0, 0⟩ : WeierstrassCurve k).toAffine.Equation x y := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [cuspidalCubic]

/-- The origin is the only singular point of the curve. -/
theorem nonsingular_iff (h₃ : (3 : k) ≠ 0) {x y : k} (h : (x, y) ∈ cuspidalCubic k) :
    (⟨0, 0, 0, 0, 0⟩ : WeierstrassCurve k).toAffine.Nonsingular x y ↔ (x, y) ≠ (0, 0) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff, ← mem_cuspidalCubic_iff_equation]
  have h' : y ^ 2 = x ^ 3 := h
  have hx : x = 0 ↔ y = 0 := by
    rw [← pow_eq_zero_iff (n := 3) (by norm_num), ← h', pow_eq_zero_iff (by norm_num)]
  simp only [h, true_and, ne_eq, Prod.mk.injEq, hx, and_self, zero_mul, mul_zero, add_zero,
    sub_zero, eq_comm (a := (0 : k)), mul_eq_zero, h₃, false_or, OfNat.ofNat_ne_zero,
    not_false_eq_true, pow_eq_zero_iff]
  exact or_iff_left_of_imp fun hy hy₀ => hy (by rw [hy₀, neg_zero])

/-- Over the rational numbers the point `(4, 8)` is on the curve. -/
theorem mem_cuspidalCubic : ((4, 8) : ℚ × ℚ) ∈ cuspidalCubic ℚ := by
  change (8 : ℚ) ^ 2 = 4 ^ 3
  norm_num

/-- Over the rational numbers the point `(-1, 1)` is not on the curve. -/
theorem notMem_cuspidalCubic : ((-1, 1) : ℚ × ℚ) ∉ cuspidalCubic ℚ := by
  change ¬(1 : ℚ) ^ 2 = (-1) ^ 3
  norm_num

end Published2.PlaneCurve.CuspidalCubicSanity
