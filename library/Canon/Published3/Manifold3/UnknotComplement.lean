/-
The complement of the unknot in the 3-sphere as an open solid torus.
-/
import Canon.Knot.SphereUnknot
import Mathlib.Analysis.Complex.Circle

/-!
# The complement of the unknot

A point of the unit sphere of `ℝ⁴` is written as a pair of complex numbers `z₁ = x₀ + i x₁` and
`z₂ = x₂ + i x₃`.  The unknot is the great circle `z₂ = 0`.  Its complement is an open solid torus,
whose core is the great circle `z₁ = 0`.

## Main definitions

* `Published3.unknotComplementHomeomorph`: the homeomorphism of an open solid torus with the
  complement of the unknot.
-/

open Metric

namespace Published3

/-- The squared norm of a complex number in terms of its real and imaginary part. -/
private theorem sq_norm_eq (a : ℂ) : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]

/-- A point of the sphere off the unknot has `z₂ ≠ 0`. -/
private theorem snd_ne_zero
    (x : (Knot.sphereUnknotᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))) :
    (⟨x.1.1 2, x.1.1 3⟩ : ℂ) ≠ 0 :=
  fun h => x.2 ⟨congrArg Complex.re h, congrArg Complex.im h⟩

/-- The **homeomorphism of the open solid torus `S¹ × ℂ` with the complement of the unknot** in the
3-sphere.  The point `(u, w)` goes to `(z₁, z₂) = (w, u) / √(|w|² + 1)`; the inverse sends the point
`(z₁, z₂)` to `(z₂ / |z₂|, z₁ / |z₂|)`.  The core `w = 0` of the solid torus goes to the great
circle `z₁ = 0`, and the points `(u, w)` come near to the unknot as `|w|` grows.

See more: gukov-a-polynomial p.55 ; purcell-hyperbolic-knot-theory p.163
Convention: the unknot is the great circle `z₂ = 0` of the unit sphere of `ℂ²`; the plane `ℂ` stands for the open disc. -/
noncomputable def unknotComplementHomeomorph :
    Circle × ℂ ≃ₜ (Knot.sphereUnknotᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) where
  toFun p := ⟨⟨(√(‖p.2‖ ^ 2 + 1))⁻¹ • !₂[p.2.re, p.2.im, (p.1 : ℂ).re, (p.1 : ℂ).im], by
      have h := sq_norm_eq p.1
      rw [Circle.norm_coe, one_pow] at h
      have e : ‖(!₂[p.2.re, p.2.im, (p.1 : ℂ).re, (p.1 : ℂ).im] : EuclideanSpace ℝ (Fin 4))‖ =
          √(‖p.2‖ ^ 2 + 1) := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_four, h, sq_norm_eq]
        simp [add_assoc]
      rw [mem_sphere_zero_iff_norm, norm_smul, e, norm_inv,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_mul_cancel₀ (by positivity)]⟩, fun h => by
      have h1 := sq_norm_eq p.1
      have h2 : √(‖p.2‖ ^ 2 + 1) ≠ 0 := by positivity
      have h3 : (p.1 : ℂ).re = 0 ∧ (p.1 : ℂ).im = 0 := by simpa [Knot.sphereUnknot, h2] using h
      simp [h3.1, h3.2] at h1⟩
  invFun x := (⟨⟨x.1.1 2, x.1.1 3⟩ / ‖(⟨x.1.1 2, x.1.1 3⟩ : ℂ)‖, by
      refine mem_sphere_zero_iff_norm.2 ?_
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (snd_ne_zero x))]⟩,
    ⟨x.1.1 0, x.1.1 1⟩ / ‖(⟨x.1.1 2, x.1.1 3⟩ : ℂ)‖)
  left_inv p := by
    set r := (√(‖p.2‖ ^ 2 + 1))⁻¹ with hr
    have h0 : 0 < r := by positivity
    have h1 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0.ne'
    have h2 (a : ℂ) : (⟨r * a.re, r * a.im⟩ : ℂ) = r * a := by apply Complex.ext <;> simp
    have h3 : ‖(r * p.1 : ℂ)‖ = r := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg h0.le]
    refine Prod.ext (Circle.ext ?_) ?_
    · show (⟨r * (p.1 : ℂ).re, r * (p.1 : ℂ).im⟩ : ℂ) /
        ‖(⟨r * (p.1 : ℂ).re, r * (p.1 : ℂ).im⟩ : ℂ)‖ = p.1
      rw [h2, h3, mul_div_cancel_left₀ _ h1]
    · show (⟨r * p.2.re, r * p.2.im⟩ : ℂ) / ‖(⟨r * (p.1 : ℂ).re, r * (p.1 : ℂ).im⟩ : ℂ)‖ = p.2
      rw [h2, h2, h3, mul_div_cancel_left₀ _ h1]
  right_inv x := by
    have h0 := norm_pos_iff.2 (snd_ne_zero x)
    have h1 : ‖(⟨x.1.1 0, x.1.1 1⟩ : ℂ)‖ ^ 2 + ‖(⟨x.1.1 2, x.1.1 3⟩ : ℂ)‖ ^ 2 = 1 := by
      have h := mem_sphere_zero_iff_norm.1 x.1.2
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four] at h
      simpa [sq_norm_eq, add_assoc] using h
    have h2 : √((‖(⟨x.1.1 0, x.1.1 1⟩ : ℂ)‖ / ‖(⟨x.1.1 2, x.1.1 3⟩ : ℂ)‖) ^ 2 + 1) =
        ‖(⟨x.1.1 2, x.1.1 3⟩ : ℂ)‖⁻¹ := by
      rw [div_pow, div_add_one (pow_pos h0 2).ne', h1, ← inv_eq_one_div, Real.sqrt_inv,
        Real.sqrt_sq h0.le]
    refine Subtype.ext (Subtype.ext (PiLp.ext fun i => ?_))
    fin_cases i <;> simp [h2, mul_div_cancel₀, h0.ne']
  continuous_toFun := by
    have h : Continuous fun p : Circle × ℂ => (√(‖p.2‖ ^ 2 + 1))⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun p => by positivity
    exact ((h.smul (by fun_prop)).subtype_mk _).subtype_mk _
  continuous_invFun := by
    have h (i j : Fin 4) : Continuous
        fun x : (Knot.sphereUnknotᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =>
          (⟨x.1.1 i, x.1.1 j⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous.comp
        (show Continuous fun x : (Knot.sphereUnknotᶜ : Set _) => (x.1.1 i, x.1.1 j) by fun_prop)
    have h1 := Complex.continuous_ofReal.comp (h 2 3).norm
    have h2 := fun x => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (snd_ne_zero x))
    exact (((h 2 3).div h1 h2).subtype_mk _).prodMk ((h 0 1).div h1 h2)

end Published3
