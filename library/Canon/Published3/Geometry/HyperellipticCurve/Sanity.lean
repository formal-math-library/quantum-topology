/-
Tests for affine hyperelliptic curves.
-/
import Canon.Geometry.Manifold.RiemannSurface.PeriodMatrix
import Canon.Published3.Geometry.HyperellipticCurve
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Separable

/-!
# Tests for `Published3.hyperellipticPolynomial` and `Published3.affineHyperellipticCurve`

The points of the curve, its double covering of the line and the involution of this covering, its
singular points, its irreducibility, and the special cases of the curves with an even number of
branch points and of the elliptic curves.
-/

namespace Published3.HyperellipticCurveSanity

open Polynomial Polynomial.Bivariate

/-- The curve consists of the points `(x, y)` with `y² = f(x)`. -/
theorem mem_affineHyperellipticCurve (f : ℂ[X]) (x y : ℂ) :
    (x, y) ∈ affineHyperellipticCurve f ↔ y ^ 2 = f.eval x := by
  simp [affineHyperellipticCurve, hyperellipticPolynomial, evalEval, sub_eq_zero]

/-- The curve branched at an even number of distinct points is the one in the library. -/
theorem affineHyperellipticCurve_prod {n : ℕ} (z : Fin (2 * n) ↪ ℂ) :
    affineHyperellipticCurve (∏ i, (X - C (z i))) = RiemannSurface.hyperellipticCurve z := by
  ext ⟨x, y⟩
  rw [mem_affineHyperellipticCurve]
  simp [RiemannSurface.hyperellipticCurve, eval_prod]

/-- The affine elliptic curve `y² = x³ + a₂ x² + a₄ x + a₆` is the case of a cubic polynomial. -/
theorem hyperellipticPolynomial_cubic (a₂ a₄ a₆ : ℂ) :
    hyperellipticPolynomial (X ^ 3 + C a₂ * X ^ 2 + C a₄ * X + C a₆) =
      (⟨0, a₂, 0, a₄, a₆⟩ : WeierstrassCurve ℂ).toAffine.polynomial := by
  simp [hyperellipticPolynomial, WeierstrassCurve.Affine.polynomial]

/-- On `y² = x⁵ - 1` lie the point `(1, 0)` and the points `(0, i)` and `(0, -i)`, but not the point
`(0, 1)`. -/
theorem mem_fermat_five :
    (1, 0) ∈ affineHyperellipticCurve (X ^ 5 - 1) ∧
      (0, Complex.I) ∈ affineHyperellipticCurve (X ^ 5 - 1) ∧
      (0, -Complex.I) ∈ affineHyperellipticCurve (X ^ 5 - 1) ∧
      (0, 1) ∉ affineHyperellipticCurve (X ^ 5 - 1) := by
  simp only [mem_affineHyperellipticCurve]
  refine ⟨by simp, by simp, by simp, ?_⟩
  norm_num

/-- The involution `(x, y) ↦ (x, -y)` maps the curve to itself. -/
theorem neg_mem_affineHyperellipticCurve (f : ℂ[X]) (x y : ℂ) :
    (x, -y) ∈ affineHyperellipticCurve f ↔ (x, y) ∈ affineHyperellipticCurve f := by
  simp [mem_affineHyperellipticCurve]

/-- Over a point `x` of the line lie two points of the curve if `f(x)` is not zero, and one point
if `f(x)` is zero: the double covering is branched at the zeros of `f`. -/
theorem ncard_fibre (f : ℂ[X]) (x : ℂ) :
    {y | (x, y) ∈ affineHyperellipticCurve f}.ncard = if f.eval x = 0 then 1 else 2 := by
  simp only [mem_affineHyperellipticCurve]
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (f.eval x) two_pos
  have h : {y : ℂ | y ^ 2 = f.eval x} = {r, -r} := by
    ext y
    simp only [← hr, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      sq_eq_sq_iff_eq_or_eq_neg]
  rw [h]
  split_ifs with h0
  · have : r = 0 := by rw [h0] at hr; exact pow_eq_zero_iff two_ne_zero |>.1 hr
    simp [this]
  · refine Set.ncard_pair fun hrr => h0 ?_
    rw [← hr, self_eq_neg.1 hrr, zero_pow two_ne_zero]

/-- The curve is smooth, that is, the two partial derivatives of `y² - f(x)` have no common zero on
it, exactly when `f` has no multiple zero. -/
theorem smooth_iff (f : ℂ[X]) :
    (∀ p ∈ affineHyperellipticCurve f, 2 * p.2 ≠ 0 ∨ f.derivative.eval p.1 ≠ 0) ↔
      f.Separable := by
  rw [Polynomial.separable_def, Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
  simp only [coe_aeval_eq_eval]
  constructor
  · intro h x
    by_contra! h0
    have := h (x, 0) (by rw [mem_affineHyperellipticCurve, h0.1]; norm_num)
    simp [h0.2] at this
  · rintro h ⟨x, y⟩ hp
    rw [mem_affineHyperellipticCurve] at hp
    refine (h x).imp (fun h0 => ?_) id
    rw [← hp] at h0
    exact mul_ne_zero two_ne_zero (pow_ne_zero_iff two_ne_zero |>.1 h0)

/-- The polynomial `y² - f(x)` is irreducible exactly when `f` is not a square. -/
theorem irreducible_iff (f : ℂ[X]) : Irreducible (hyperellipticPolynomial f) ↔ ¬ IsSquare f := by
  have hm : (hyperellipticPolynomial f).Monic := monic_X_pow_sub_C f two_ne_zero
  have hd : (hyperellipticPolynomial f).natDegree = 2 := natDegree_X_pow_sub_C
  rw [← not_iff_not, not_not, hm.not_irreducible_iff_exists_add_mul_eq_coeff hd]
  have h0 : (hyperellipticPolynomial f).coeff 0 = -f := by simp [hyperellipticPolynomial]
  have h1 : (hyperellipticPolynomial f).coeff 1 = 0 := by
    simp [hyperellipticPolynomial, coeff_X_pow]
  rw [h0, h1]
  constructor
  · rintro ⟨a, b, hab, h⟩
    obtain rfl : b = -a := (neg_eq_of_add_eq_zero_right h.symm).symm
    exact ⟨a, neg_injective (by rw [hab, mul_neg])⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, -a, by rw [mul_neg], by rw [add_neg_cancel]⟩

end Published3.HyperellipticCurveSanity
