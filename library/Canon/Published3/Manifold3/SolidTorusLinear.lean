/-
The standard linear diffeomorphisms of the solid torus.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Linear diffeomorphisms of the solid torus

The open solid torus is `S¹ × ℂ`, with the core circle `S¹ × {0}`.  It has the diffeomorphisms
`(z, w) ↦ (z ^ a, z ^ b σ(w))`, where `a` is a sign, `b` an integer and `σ` the identity or the
complex conjugation.  They keep the absolute value of `w`, so they restrict to every closed solid
torus `‖w‖ ≤ r` and to its boundary torus.

## Main definitions

* `Published3.solidTorusLinear a b σ`: the diffeomorphism `(z, w) ↦ (z ^ a, z ^ b σ(w))`.
-/

open scoped Manifold ContDiff

namespace Published3

attribute [local instance] finrank_real_complex_fact'

/-- The powers of the circle are smooth. -/
private theorem contMDiff_circle_zpow : ∀ n : ℤ, ContMDiff (𝓡 1) (𝓡 1) ∞ fun z : Circle => z ^ n
  | .ofNat n => by simpa using contMDiff_pow (I := 𝓡 1) (G := Circle) (n := ∞) n
  | .negSucc n => by
    simpa using (contMDiff_pow (I := 𝓡 1) (G := Circle) (n := ∞) (n + 1)).inv

/-- The map `(z, w) ↦ (z ^ a, τ(z ^ b σ(w)))` is smooth. -/
private theorem contMDiff_solidTorusLinear (a b : ℤ) (σ τ : ℂ ≃ₐ[ℝ] ℂ) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      fun p : Circle × ℂ => (p.1 ^ a, τ ((p.1 ^ b : Circle) * σ p.2)) := by
  have hσ (σ : ℂ ≃ₐ[ℝ] ℂ) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ σ :=
    (LinearMap.toContinuousLinearMap σ.toLinearMap).contDiff.contMDiff
  have hb : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      fun p : Circle × ℂ => ((p.1 ^ b : Circle) : ℂ) :=
    contMDiff_coe_sphere.comp ((contMDiff_circle_zpow b).comp contMDiff_fst)
  have hm : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ fun q : ℂ × ℂ => q.1 * q.2 := contDiff_mul.contMDiff
  exact ((contMDiff_circle_zpow a).comp contMDiff_fst).prodMk
    ((hσ τ).comp (hm.comp (hb.prodMk_space ((hσ σ).comp contMDiff_snd))))

/-- The **linear diffeomorphism** `(z, w) ↦ (z ^ a, z ^ b σ(w))` of the solid torus `S¹ × ℂ`, for a
sign `a`, an integer `b` and an automorphism `σ` of the complex numbers over the real numbers, that
is, the identity or the complex conjugation.  It turns the meridian discs `b` times about the core
while going once around, reverses the direction of the core if `a = -1`, and reflects the meridian
discs if `σ` is the conjugation.

See more: standard textbooks
Convention: the solid torus is taken in its open form `S¹ × ℂ`, circle factor first; the closed solid torus `‖w‖ ≤ 1` and its boundary are mapped to themselves. -/
noncomputable def solidTorusLinear (a : ℤˣ) (b : ℤ) (σ : ℂ ≃ₐ[ℝ] ℂ) :
    (Circle × ℂ) ≃ₘ^∞⟮(𝓡 1).prod 𝓘(ℝ, ℂ), (𝓡 1).prod 𝓘(ℝ, ℂ)⟯ (Circle × ℂ) where
  toFun p := (p.1 ^ (a : ℤ), (p.1 ^ b : Circle) * σ p.2)
  invFun p := (p.1 ^ (a : ℤ), σ.symm ((p.1 ^ (-(a * b)) : Circle) * p.2))
  left_inv p := by
    have ha : (a : ℤ) * a = 1 := by rcases Int.units_eq_one_or a with rfl | rfl <;> rfl
    have hz : (p.1 ^ (a : ℤ)) ^ (-(a * b)) * p.1 ^ b = 1 := by
      rw [← zpow_mul, mul_neg, ← mul_assoc, ha, one_mul, zpow_neg, inv_mul_cancel]
    refine Prod.ext (by simp [← zpow_mul, ha]) ?_
    change σ.symm (_ * (_ * σ p.2)) = p.2
    rw [← mul_assoc, ← Circle.coe_mul, hz, Circle.coe_one, one_mul, AlgEquiv.symm_apply_apply]
  right_inv p := by
    have ha : (a : ℤ) * a = 1 := by rcases Int.units_eq_one_or a with rfl | rfl <;> rfl
    have hz : (p.1 ^ (a : ℤ)) ^ b * p.1 ^ (-(a * b)) = 1 := by
      rw [← zpow_mul, zpow_neg, mul_inv_cancel]
    refine Prod.ext (by simp [← zpow_mul, ha]) ?_
    change _ * σ (σ.symm (_ * p.2)) = p.2
    rw [AlgEquiv.apply_symm_apply, ← mul_assoc, ← Circle.coe_mul, hz, Circle.coe_one, one_mul]
  contMDiff_toFun := contMDiff_solidTorusLinear a b σ AlgEquiv.refl
  contMDiff_invFun := contMDiff_solidTorusLinear a (-(a * b)) AlgEquiv.refl σ.symm

end Published3
