import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.UnitDisc.Basic

/-!
# Möbius automorphisms of the unit disc

For a point `a` of the open unit disc, the Möbius transformation `φ_a(z) = (z - a) / (1 - ā z)`
has its pole outside the closed disc. It maps the open disc onto itself, `a` going to `0`, and it
maps the unit circle onto itself.

## Main definitions

* `Published2.DiscAutomorphism.onDisc a`: the automorphism `φ_a` of the open unit disc.
* `Published2.DiscAutomorphism.onCircle a`: the homeomorphism of the unit circle given by `φ_a`.
-/

open Complex
open scoped ComplexConjugate UnitDisc

namespace Published2.DiscAutomorphism

private theorem one_sub_ne_zero (a : 𝔻) {z : ℂ} (hz : ‖z‖ ≤ 1) : 1 - conj (a : ℂ) * z ≠ 0 := by
  intro h
  have h₁ : ‖conj (a : ℂ) * z‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
  rw [norm_mul, RCLike.norm_conj] at h₁
  nlinarith [a.norm_lt_one, norm_nonneg (a : ℂ), norm_nonneg z]

private theorem norm_sq_sub (a z : ℂ) :
    ‖1 - conj a * z‖ ^ 2 - ‖z - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
  simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im,
    one_re, one_im]
  ring

private theorem norm_div_lt_one (a z : 𝔻) : ‖((z : ℂ) - a) / (1 - conj (a : ℂ) * z)‖ < 1 := by
  have h := norm_pos_iff.2 (one_sub_ne_zero a z.norm_lt_one.le)
  rw [norm_div, div_lt_one h]
  refine lt_of_pow_lt_pow_left₀ 2 h.le ?_
  nlinarith [norm_sq_sub (a : ℂ) z, a.sq_norm_lt_one, z.sq_norm_lt_one]

private theorem norm_div_eq_one (a : 𝔻) (z : Circle) :
    ‖((z : ℂ) - a) / (1 - conj (a : ℂ) * z)‖ = 1 := by
  have h := norm_pos_iff.2 (one_sub_ne_zero a z.norm_coe.le)
  rw [norm_div, div_eq_one_iff_eq h.ne']
  refine (sq_eq_sq₀ (norm_nonneg _) h.le).1 ?_
  have := norm_sq_sub (a : ℂ) z
  rw [z.norm_coe] at this
  linarith

private theorem div_neg_div (a : 𝔻) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ((z - a) / (1 - conj (a : ℂ) * z) - (-a : 𝔻)) /
      (1 - conj ((-a : 𝔻) : ℂ) * ((z - a) / (1 - conj (a : ℂ) * z))) = z := by
  have h := one_sub_ne_zero a hz
  have h' := one_sub_ne_zero a a.norm_lt_one.le
  rw [UnitDisc.coe_neg, map_neg]
  have h₁ : (z - a) / (1 - conj (a : ℂ) * z) - -(a : ℂ) =
      (1 - conj (a : ℂ) * a) * z / (1 - conj (a : ℂ) * z) := by
    rw [div_sub' h]
    ring
  have h₂ : 1 - -conj (a : ℂ) * ((z - a) / (1 - conj (a : ℂ) * z)) =
      (1 - conj (a : ℂ) * a) / (1 - conj (a : ℂ) * z) := by
    rw [← mul_div_assoc, sub_div' h]
    ring
  rw [h₁, h₂, div_div_div_cancel_right₀ h, mul_div_cancel_left₀ _ h']

/-- The **Möbius automorphism** `φ_a` of the open unit disc, for a point `a` of the disc:
`φ_a(z) = (z - a) / (1 - ā z)`. It sends `a` to `0`.

See more: standard textbooks -/
noncomputable def onDisc (a : 𝔻) : 𝔻 ≃ₜ 𝔻 where
  toFun z := .mk ((z - a) / (1 - conj (a : ℂ) * z)) (norm_div_lt_one a z)
  invFun z := .mk ((z + a) / (1 + conj (a : ℂ) * z)) (by
    simpa using norm_div_lt_one (-a) z)
  left_inv z := by
    refine UnitDisc.coe_injective ?_
    simpa using div_neg_div a z.norm_lt_one.le
  right_inv z := by
    refine UnitDisc.coe_injective ?_
    simpa using div_neg_div (-a) z.norm_lt_one.le
  continuous_toFun := by
    refine UnitDisc.isEmbedding_coe.continuous_iff.2 ?_
    exact (UnitDisc.continuous_coe.sub continuous_const).div₀
      (continuous_const.sub (continuous_const.mul UnitDisc.continuous_coe))
      fun z => one_sub_ne_zero a z.norm_lt_one.le
  continuous_invFun := by
    refine UnitDisc.isEmbedding_coe.continuous_iff.2 ?_
    refine (UnitDisc.continuous_coe.add continuous_const).div₀
      (continuous_const.add (continuous_const.mul UnitDisc.continuous_coe)) fun z => ?_
    simpa using one_sub_ne_zero (-a) z.norm_lt_one.le

/-- The **Möbius homeomorphism of the unit circle** given by a point `a` of the open unit disc:
`z ↦ (z - a) / (1 - ā z)`.

See more: standard textbooks -/
noncomputable def onCircle (a : 𝔻) : Circle ≃ₜ Circle where
  toFun z := ⟨(z - a) / (1 - conj (a : ℂ) * z), mem_sphere_zero_iff_norm.2 (norm_div_eq_one a z)⟩
  invFun z := ⟨(z + a) / (1 + conj (a : ℂ) * z), mem_sphere_zero_iff_norm.2 (by
    simpa using norm_div_eq_one (-a) z)⟩
  left_inv z := by
    refine Circle.ext ?_
    simpa using div_neg_div a z.norm_coe.le
  right_inv z := by
    refine Circle.ext ?_
    simpa using div_neg_div (-a) z.norm_coe.le
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_subtype_val.sub continuous_const).div₀
      (continuous_const.sub (continuous_const.mul continuous_subtype_val))
      fun z : Circle => one_sub_ne_zero a z.norm_coe.le
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine (continuous_subtype_val.add continuous_const).div₀
      (continuous_const.add (continuous_const.mul continuous_subtype_val)) fun z : Circle => ?_
    simpa using one_sub_ne_zero (-a) z.norm_coe.le

end Published2.DiscAutomorphism
