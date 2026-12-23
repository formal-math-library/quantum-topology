/-
The decomposition of the 3-sphere into two solid tori along the Clifford torus.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Clifford torus and its two solid tori

A point of the unit sphere of `ℝ⁴` is written as a pair of complex numbers `z₁ = x₀ + i x₁` and
`z₂ = x₂ + i x₃`.  The torus `|z₁| = |z₂|` cuts the sphere into the solid tori `|z₁| ≤ |z₂|` and
`|z₂| ≤ |z₁|`.

## Main definitions

* `Published3.cliffordLower`, `Published3.cliffordUpper`: the two solid tori, as subsets.
* `Published3.cliffordTorus`: the Clifford torus, as a subset.
* `Published3.cliffordTorusMap`, `Published3.cliffordTorusHomeomorph`: the Clifford torus as
  the product of two circles.
* `Published3.cliffordLowerHomeomorph`: the first solid torus as the product of a circle and the
  closed unit disc.
-/

noncomputable section

namespace Published3

open Metric

/-- The **first solid torus** of the decomposition of the 3-sphere along the Clifford torus: the
points of the unit sphere of `ℝ⁴` with `x₀² + x₁² ≤ 1/2`.  In the coordinates `z₁ = x₀ + i x₁`,
`z₂ = x₂ + i x₃` this is `|z₁| ≤ |z₂|`, a neighbourhood of the great circle `z₁ = 0`.

See more: clay-rolfsen-ordered-groups p.72
Convention: the source's coordinates `(x, w)` and `(y, z)` are here `(x₀, x₁)` and `(x₂, x₃)`. -/
def cliffordLower : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | x.1 0 ^ 2 + x.1 1 ^ 2 ≤ 1 / 2}

/-- The **second solid torus** of the decomposition of the 3-sphere along the Clifford torus: the
points of the unit sphere of `ℝ⁴` with `x₂² + x₃² ≤ 1/2`, that is `|z₂| ≤ |z₁|`.

See more: clay-rolfsen-ordered-groups p.72
Convention: the source's coordinates `(x, w)` and `(y, z)` are here `(x₀, x₁)` and `(x₂, x₃)`. -/
def cliffordUpper : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | x.1 2 ^ 2 + x.1 3 ^ 2 ≤ 1 / 2}

/-- The **Clifford torus**: the points of the unit sphere of `ℝ⁴` with `x₀² + x₁² = 1/2` and
`x₂² + x₃² = 1/2`.

See more: clay-rolfsen-ordered-groups p.72
Convention: the source's coordinates `(x, w)` and `(y, z)` are here `(x₀, x₁)` and `(x₂, x₃)`. -/
def cliffordTorus : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | x.1 0 ^ 2 + x.1 1 ^ 2 = 1 / 2 ∧ x.1 2 ^ 2 + x.1 3 ^ 2 = 1 / 2}

/-- The squared norm of the complex number `a + i b`. -/
private theorem sq_norm_add_mul_I (a b : ℝ) : ‖(a + b * Complex.I : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_add_mul_I]

/-- The squared norm of a complex number in terms of its real and imaginary part. -/
private theorem sq_norm_eq (a : ℂ) : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]

/-- The coordinates of a point of the unit sphere have squares of sum `1`. -/
private theorem sum_sq (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x.1 0 ^ 2 + x.1 1 ^ 2 + (x.1 2 ^ 2 + x.1 3 ^ 2) = 1 := by
  have h := mem_sphere_zero_iff_norm.1 x.2
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four] at h
  simpa [add_assoc] using h

/-- The point `(a, b)` of `ℂ²` in real coordinates, divided by the square root of
`s = |a|² + |b|²`, lies on the unit sphere. -/
private theorem mem_sphere_pair {s : ℝ} (a b : ℂ) (hs : 0 < s) (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = s) :
    (√s)⁻¹ • (!₂[a.re, a.im, b.re, b.im] : EuclideanSpace ℝ (Fin 4)) ∈ sphere 0 1 := by
  have e : ‖(!₂[a.re, a.im, b.re, b.im] : EuclideanSpace ℝ (Fin 4))‖ = √s := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_four, ← h, sq_norm_eq, sq_norm_eq]
    simp [add_assoc]
  rw [mem_sphere_zero_iff_norm, norm_smul, e, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg s),
    inv_mul_cancel₀ (Real.sqrt_pos.2 hs).ne']

/-- A complex number whose squared norm is `1/2` becomes a unit complex number after
multiplication by `√2`. -/
private theorem norm_sqrt_two_mul {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1 / 2) :
    (√2 * (a + b * Complex.I) : ℂ) ∈ sphere 0 1 := by
  rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_mul, mul_pow,
    sq_norm_add_mul_I, h]
  simp

/-- The parametrisation of the Clifford torus by two unit complex numbers: it sends `(p, q)` to
the point `(p, q) / √2` of the unit sphere of `ℝ⁴ = ℂ²`.

See more: clay-rolfsen-ordered-groups p.72
Convention: the page gives the torus and no parametrisation of it; this is the standard one, where the source's coordinates `(x, w)` and `(y, z)` are `(x₀, x₁)` and `(x₂, x₃)`. -/
def cliffordTorusMap : C(Circle × Circle, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) where
  toFun p := ⟨(√2)⁻¹ • !₂[(p.1 : ℂ).re, (p.1 : ℂ).im, (p.2 : ℂ).re, (p.2 : ℂ).im],
    mem_sphere_pair _ _ two_pos (by rw [Circle.norm_coe, Circle.norm_coe]; norm_num)⟩

/-- The **homeomorphism between the product of two circles and the Clifford torus** that sends
`(p, q)` to the point `(p, q) / √2`.

See more: standard notion (the Clifford torus is a product of two circles) -/
def cliffordTorusHomeomorph : Circle × Circle ≃ₜ cliffordTorus where
  toFun p := ⟨cliffordTorusMap p, by
    have h1 := sq_norm_eq p.1
    have h2 := sq_norm_eq p.2
    rw [Circle.norm_coe] at h1 h2
    constructor <;> simp [cliffordTorusMap, mul_pow, ← mul_add, ← h1, ← h2]⟩
  invFun x := (⟨√2 * (x.1.1 0 + x.1.1 1 * Complex.I), norm_sqrt_two_mul x.2.1⟩,
    ⟨√2 * (x.1.1 2 + x.1.1 3 * Complex.I), norm_sqrt_two_mul x.2.2⟩)
  left_inv p := by
    have h (a : ℝ) : √2 * (√2 / 2 * a) = a := by
      rw [← mul_assoc, ← mul_div_assoc, Real.mul_self_sqrt zero_le_two, div_self two_ne_zero,
        one_mul]
    refine Prod.ext (Circle.ext ?_) (Circle.ext ?_) <;>
    · refine Complex.ext ?_ ?_ <;> simp [cliffordTorusMap, h]
  right_inv x := by
    refine Subtype.ext (Subtype.ext (PiLp.ext fun i => ?_))
    fin_cases i <;> simp [cliffordTorusMap]

/-- In the first solid torus the norm of `z₁` is at most that of `z₂`, which is positive. -/
private theorem norm_le_of_mem_lower {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hx : x ∈ cliffordLower) :
    ‖(x.1 0 + x.1 1 * Complex.I : ℂ)‖ ≤ ‖(x.1 2 + x.1 3 * Complex.I : ℂ)‖ ∧
      0 < ‖(x.1 2 + x.1 3 * Complex.I : ℂ)‖ := by
  have h1 := sum_sq x
  rw [← sq_norm_add_mul_I, ← sq_norm_add_mul_I] at h1
  have h2 : ‖(x.1 0 + x.1 1 * Complex.I : ℂ)‖ ^ 2 ≤ 1 / 2 := by
    rw [sq_norm_add_mul_I]
    exact hx
  refine ⟨(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith),
    (norm_nonneg _).lt_of_ne fun h => ?_⟩
  rw [← h] at h1
  linarith

/-- The **homeomorphism between the first solid torus and the product of the circle and the closed
unit disc** that sends the point `(z₁, z₂)` with `|z₁| ≤ |z₂|` to `(z₂ / |z₂|, z₁ / |z₂|)`.

See more: clay-rolfsen-ordered-groups p.72 -/
def cliffordLowerHomeomorph : cliffordLower ≃ₜ Circle × closedBall (0 : ℂ) 1 where
  toFun x := (⟨(x.1.1 2 + x.1.1 3 * Complex.I) / ‖(x.1.1 2 + x.1.1 3 * Complex.I : ℂ)‖, by
      refine mem_sphere_zero_iff_norm.2 ?_
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_le_of_mem_lower x.2).2.ne']⟩,
    ⟨(x.1.1 0 + x.1.1 1 * Complex.I) / ‖(x.1.1 2 + x.1.1 3 * Complex.I : ℂ)‖, by
      rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, norm_norm]
      exact div_le_one_of_le₀ (norm_le_of_mem_lower x.2).1 (norm_nonneg _)⟩)
  invFun p := ⟨⟨(√(‖(p.2 : ℂ)‖ ^ 2 + 1))⁻¹ •
      !₂[(p.2 : ℂ).re, (p.2 : ℂ).im, (p.1 : ℂ).re, (p.1 : ℂ).im],
    mem_sphere_pair _ _ (by positivity) (by rw [Circle.norm_coe, one_pow])⟩, by
      have h := pow_le_one₀ (n := 2) (norm_nonneg _) (mem_closedBall_zero_iff.1 p.2.2)
      have h1 : (√(‖(p.2 : ℂ)‖ ^ 2 + 1))⁻¹ ^ 2 * ‖(p.2 : ℂ)‖ ^ 2 ≤ 1 / 2 := by
        rw [inv_pow, Real.sq_sqrt (by positivity), inv_mul_le_iff₀ (by positivity)]
        linarith
      rw [sq_norm_eq] at h1
      simpa [cliffordLower, mul_pow, ← mul_add, sq_norm_eq] using h1⟩
  left_inv x := by
    have h := norm_le_of_mem_lower x.2
    have h1 := sum_sq x.1
    refine Subtype.ext (Subtype.ext (PiLp.ext fun i => ?_))
    rw [← sq_norm_add_mul_I, ← sq_norm_add_mul_I] at h1
    have h2 : √((‖(x.1.1 0 + x.1.1 1 * Complex.I : ℂ)‖ /
        ‖(x.1.1 2 + x.1.1 3 * Complex.I : ℂ)‖) ^ 2 + 1) =
        ‖(x.1.1 2 + x.1.1 3 * Complex.I : ℂ)‖⁻¹ := by
      rw [div_pow, div_add_one (pow_pos h.2 2).ne', h1, ← inv_eq_one_div, Real.sqrt_inv,
        Real.sqrt_sq h.2.le]
    fin_cases i <;> simp [h2, mul_div_cancel₀, h.2.ne']
  right_inv p := by
    have h (c : ℂ) (r : ℝ) : (r * c.re + r * c.im * Complex.I : ℂ) = r * c := by
      rw [mul_assoc, ← mul_add, Complex.re_add_im]
    have h1 := h (p.1 : ℂ) (√(‖(p.2 : ℂ)‖ ^ 2 + 1))⁻¹
    have h2 := h (p.2 : ℂ) (√(‖(p.2 : ℂ)‖ ^ 2 + 1))⁻¹
    have h3 : (√(‖(p.2 : ℂ)‖ ^ 2 + 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
    push_cast at h1 h2
    refine Prod.ext (Circle.ext ?_) (Subtype.ext ?_)
    · simp [h1, Circle.norm_coe, abs_of_nonneg (Real.sqrt_nonneg _),
        mul_div_cancel_left₀ _ (inv_ne_zero h3)]
    · simp [h1, h2, Circle.norm_coe, abs_of_nonneg (Real.sqrt_nonneg _),
        mul_div_cancel_left₀ _ (inv_ne_zero h3)]
  continuous_toFun := by
    have h (x : cliffordLower) := (norm_le_of_mem_lower x.2).2.ne'
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
    · exact Continuous.div (by fun_prop) (by fun_prop) fun x => Complex.ofReal_ne_zero.2 (h x)
    · exact Continuous.div (by fun_prop) (by fun_prop) fun x => Complex.ofReal_ne_zero.2 (h x)
  continuous_invFun := by
    have h : Continuous fun p : Circle × closedBall (0 : ℂ) 1 => (√(‖(p.2 : ℂ)‖ ^ 2 + 1))⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun p => by positivity
    exact ((h.smul (by fun_prop)).subtype_mk _).subtype_mk _

end Published3

end
