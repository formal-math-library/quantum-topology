import Canon.Published.CompactQuantumGroup.CoefficientAlgebra

/-!
# The comultiplication of the coefficient algebra

The algebraic tensor square `𝒜 ⊗ 𝒜` of the coefficient algebra of a compact quantum group `(A, Δ)`
lies in the minimal tensor square `A ⊗ A`, and `Δ` maps `𝒜` to `𝒜 ⊗ 𝒜`.

## Main definitions

* `Published.CompactQuantumGroup.tensorInclusion hΔ`: the inclusion of `𝒜 ⊗ 𝒜` in `A ⊗ A`.
* `Published.CompactQuantumGroup.comul hΔ`: the restriction of `Δ` to a map from `𝒜` to `𝒜 ⊗ 𝒜`.
-/

noncomputable section

open scoped TensorProduct
open CStarMinTensor CompactMatrixQuantumGroup StandardForms.CompactQuantumGroup

universe u

namespace Published.CompactQuantumGroup

variable {A : Type u} [CStarAlgebra A] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}
  (hΔ : IsCompactQuantumGroup Δ)

/-- The inclusion `a ⊗ b ↦ a ⊗ b` of the algebraic tensor square of the coefficient algebra in the
minimal tensor square of `A`.

See more: standard textbooks -/
def tensorInclusion :
    coefficientAlgebra hΔ ⊗[ℂ] coefficientAlgebra hΔ →⋆ₐ[ℂ] CStarMinTensor A A where
  toAlgHom := (ofAlgTensor A A).toAlgHom.comp (Algebra.TensorProduct.map
    (coefficientAlgebra hΔ).subtype.toAlgHom (coefficientAlgebra hΔ).subtype.toAlgHom)
  map_star' x := by
    change ((ofAlgTensor A A).toAlgHom.comp (Algebra.TensorProduct.map _ _)) (star x) =
      star (((ofAlgTensor A A).toAlgHom.comp (Algebra.TensorProduct.map _ _)) x)
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => exact (star_tmul (a : A) (b : A)).symm
    | add x y hx hy => rw [star_add, map_add, map_add, hx, hy, star_add]

theorem isHopfStarSubalgebra_coefficientAlgebra :
    IsHopfStarSubalgebra Δ (coefficientAlgebra hΔ) := by
  obtain ⟨S, hS, -, h⟩ := exists_isHopfStarSubalgebra hΔ
  rwa [show coefficientAlgebra hΔ = S from SetLike.coe_injective hS.symm]

theorem tensorInclusion_injective : Function.Injective (tensorInclusion hΔ) :=
  (isHopfStarSubalgebra_coefficientAlgebra hΔ).1

theorem mem_range_tensorInclusion (a : coefficientAlgebra hΔ) :
    Δ a ∈ (tensorInclusion hΔ).range := by
  obtain ⟨-, δ, -, -, h, -⟩ := isHopfStarSubalgebra_coefficientAlgebra hΔ
  exact ⟨δ a, h a⟩

/-- The *comultiplication* of the coefficient algebra: the restriction of `Δ` to `𝒜`, with values in
`𝒜 ⊗ 𝒜`.

See more: bdv-ergodic-coactions-with p.6 -/
def comul : coefficientAlgebra hΔ →⋆ₐ[ℂ] coefficientAlgebra hΔ ⊗[ℂ] coefficientAlgebra hΔ :=
  (StarAlgEquiv.ofInjective _ (tensorInclusion_injective hΔ)).symm.toStarAlgHom.comp
    ((Δ.comp (coefficientAlgebra hΔ).subtype).codRestrict _ (mem_range_tensorInclusion hΔ))

/-- In `A ⊗ A` the comultiplication of the coefficient algebra is that of `A`. -/
theorem tensorInclusion_comul (a : coefficientAlgebra hΔ) :
    tensorInclusion hΔ (comul hΔ a) = Δ a :=
  congrArg Subtype.val <| (StarAlgEquiv.ofInjective _
    (tensorInclusion_injective hΔ)).apply_symm_apply ⟨Δ a, mem_range_tensorInclusion hΔ a⟩

end Published.CompactQuantumGroup

end
