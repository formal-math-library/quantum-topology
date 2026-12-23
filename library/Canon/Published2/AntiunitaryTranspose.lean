/-
Transposes of bounded operators with respect to an antiunitary operator.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Transposition by an antiunitary operator

An antiunitary operator `J` of a Hilbert space turns a bounded operator `S` into the linear operator
`J S* J⁻¹`.  This reverses products.  For complex conjugation of coordinates it is the transposition
of matrices; for the conjugation `J` of the standard representation of a finite von Neumann algebra
it carries the algebra onto its commutant.

## Main definition

* `Published2.antiunitaryTranspose J`: the map `S ↦ J S* J⁻¹`.
-/

open scoped InnerProductSpace

namespace Published2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem inner_map_map (J : H ≃ₗᵢ⋆[ℂ] H) (x y : H) : ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ := by
  have h (u v : H) : (⟪J u, J v⟫_ℂ).re = (⟪u, v⟫_ℂ).re := by
    have := norm_add_sq (𝕜 := ℂ) (J u) (J v)
    rw [← map_add, J.norm_map, J.norm_map, J.norm_map, norm_add_sq (𝕜 := ℂ)] at this
    simpa using this.symm
  refine Complex.ext ((h x y).trans (inner_re_symm (𝕜 := ℂ) x y)) ?_
  have := (h (Complex.I • x) y).trans (inner_re_symm (𝕜 := ℂ) _ y)
  simpa [map_smulₛₗ, inner_smul_left, inner_smul_right] using this

variable [CompleteSpace H]

private theorem star_comp (J : H ≃ₗᵢ⋆[ℂ] H) (S : H →L[ℂ] H) :
    star ((J : H →L⋆[ℂ] H) ∘SL S ∘SL (J.symm : H →L⋆[ℂ] H)) =
      (J : H →L⋆[ℂ] H) ∘SL star S ∘SL (J.symm : H →L⋆[ℂ] H) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => ?_).symm
  have h₁ := inner_map_map J (star S (J.symm x)) (J.symm y)
  have h₂ := inner_map_map J (J.symm x) (S (J.symm y))
  rw [J.apply_symm_apply] at h₁ h₂
  exact h₁.trans ((ContinuousLinearMap.adjoint_inner_right S _ _).trans h₂.symm)

/-- The **transposition** of bounded operators by an antiunitary operator `J` of a Hilbert space:
the isomorphism from the `*`-algebra of bounded operators to its opposite algebra that sends `S` to
`J S* J⁻¹`.  It is linear, since both `J` and the adjoint are conjugate linear.

See more: standard textbooks -/
noncomputable def antiunitaryTranspose (J : H ≃ₗᵢ⋆[ℂ] H) :
    (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)ᵐᵒᵖ where
  toFun S := .op ((J : H →L⋆[ℂ] H) ∘SL star S ∘SL (J.symm : H →L⋆[ℂ] H))
  invFun S := (J.symm : H →L⋆[ℂ] H) ∘SL star S.unop ∘SL (J : H →L⋆[ℂ] H)
  left_inv S := by
    dsimp only
    rw [MulOpposite.unop_op, star_comp]
    ext x
    simp
  right_inv S := MulOpposite.unop_injective <| by
    have := star_comp J.symm (star S.unop)
    rw [J.symm_symm] at this
    dsimp only
    rw [MulOpposite.unop_op, this]
    ext x
    simp
  map_mul' S T := MulOpposite.unop_injective <| by
    ext x
    simp
  map_add' S T := MulOpposite.unop_injective <| by
    ext x
    simp
  map_star' S := MulOpposite.unop_injective (star_comp J _).symm
  map_smul' c S := MulOpposite.unop_injective <| by
    ext x
    simp

end Published2
