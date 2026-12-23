import Canon.AlgebraicGeometry.Variety.ComplexTopology
import Canon.AlgebraicGeometry.Variety.ComplexTopology.Sanity

namespace RT.Witnesses.AlgebraicGeometry.Variety.ComplexTopology

/-- The cotangent bundle `T*ℂ = ℂ × ℂ` of the complex line, with the canonical holomorphic
symplectic form `dq ∧ dp` (`ω((a, b), (c, d)) = a d − b c`) at every point: nondegenerate,
constant in the single chart, hence holomorphic and closed. See more: de Cataldo–Migliorini, §4.2
(cotangent bundles are holomorphic symplectic). -/
noncomputable def cotangentPlaneForm : HolomorphicSymplecticForm (ℂ × ℂ) (ℂ × ℂ) where
  form := fun _ ↦ stdSymplecticForm
  nondegenerate := fun _ v h ↦ by
    have h1 := h (0, 1)
    have h2 := h (1, 0)
    simp only [stdSymplecticForm_apply, mul_zero, mul_one, sub_zero, zero_sub, neg_eq_zero] at h1 h2
    exact Prod.ext h1 h2
  holomorphic_closed := fun x₀ ↦ by
    have hD : ∀ y : ℂ × ℂ, fderiv ℂ (chartAt (ℂ × ℂ) ((chartAt (ℂ × ℂ) x₀).symm y) ∘
        (chartAt (ℂ × ℂ) x₀).symm) y = ContinuousLinearMap.id ℂ (ℂ × ℂ) := fun y ↦ fderiv_id
    dsimp only
    simp only [hD]
    exact ⟨differentiableOn_const _, fun y _ ↦ by
      rw [extDerivWithin, fderivWithin_const_apply,
        ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_zero]⟩

/-- The form of `cotangentPlaneForm` is `dq ∧ dp`: `ω((a, b), (c, d)) = a d − b c`. -/
theorem cotangentPlaneForm_form_apply (x u v : ℂ × ℂ) :
    cotangentPlaneForm.form x ![u, v] = u.1 * v.2 - u.2 * v.1 :=
  stdSymplecticForm_apply u v

end RT.Witnesses.AlgebraicGeometry.Variety.ComplexTopology

