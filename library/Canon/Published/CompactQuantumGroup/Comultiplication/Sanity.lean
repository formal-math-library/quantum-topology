import Canon.Lemmas.Links.CompactQuantumGroup.Coefficient
import Canon.Published.CompactQuantumGroup.CoefficientAlgebra.Sanity
import Canon.Published.CompactQuantumGroup.Comultiplication

/-!
# Tests of the comultiplication of the coefficient algebra

The comultiplication of the coefficient algebra is the restriction of that of the compact quantum
group, and the only such map. In `SU_q(2)` it sends `γ` to `γ ⊗ α + α* ⊗ γ`.
-/

noncomputable section

open scoped TensorProduct CStarAlgebra
open CStarMinTensor CompactMatrixQuantumGroup StandardForms.CompactQuantumGroup

universe u

namespace Published.CompactQuantumGroup.ComultiplicationSanity

section General

variable {A : Type u} [CStarAlgebra A] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}

/-- Value. The inclusion keeps the two legs in their order. -/
theorem tensorInclusion_tmul (hΔ : IsCompactQuantumGroup Δ) (a b : coefficientAlgebra hΔ) :
    tensorInclusion hΔ (a ⊗ₜ b) = tmul (a : A) (b : A) :=
  rfl

/-- Property. The image of the algebraic tensor square is dense. -/
theorem denseRange_tensorInclusion (hΔ : IsCompactQuantumGroup Δ) :
    DenseRange (tensorInclusion hΔ) := by
  have h : ∀ a b : A, tmul a b ∈ closure (Set.range (tensorInclusion hΔ)) := fun a b => by
    have hc : Continuous fun p : A × A => inl A A p.1 * inr A A p.2 :=
      ((map_continuous (inl A A)).comp continuous_fst).mul
        ((map_continuous (inr A A)).comp continuous_snd)
    simp only [inl_mul_inr] at hc
    exact map_mem_closure₂ hc (CoefficientAlgebraSanity.dense_coefficientAlgebra hΔ a)
      (CoefficientAlgebraSanity.dense_coefficientAlgebra hΔ b) fun a ha b hb =>
        ⟨(⟨a, ha⟩ : coefficientAlgebra hΔ) ⊗ₜ (⟨b, hb⟩ : coefficientAlgebra hΔ), rfl⟩
  refine dense_iff_closure_eq.2 (Set.eq_univ_of_univ_subset ?_)
  rw [← denseRange_ofAlgTensor.closure_eq]
  refine closure_minimal ?_ isClosed_closure
  rintro _ ⟨x, rfl⟩
  induction x using TensorProduct.induction_on with
  | zero => exact subset_closure ⟨0, by simp⟩
  | tmul a b => exact h a b
  | add x y hx hy =>
    rw [map_add]
    exact map_mem_closure₂ continuous_add hx hy fun _ ⟨x, hx⟩ _ ⟨y, hy⟩ =>
      ⟨x + y, by rw [map_add, hx, hy]⟩

/-- Property. The comultiplication is the restriction of `Δ`. -/
theorem tensorInclusion_comul_eq (hΔ : IsCompactQuantumGroup Δ) (a : coefficientAlgebra hΔ) :
    tensorInclusion hΔ (comul hΔ a) = Δ a :=
  tensorInclusion_comul hΔ a

/-- Property. There is only one restriction of `Δ` with values in the algebraic tensor square. -/
theorem eq_comul (hΔ : IsCompactQuantumGroup Δ)
    (δ : coefficientAlgebra hΔ → coefficientAlgebra hΔ ⊗[ℂ] coefficientAlgebra hΔ)
    (h : ∀ a, tensorInclusion hΔ (δ a) = Δ a) : δ = comul hΔ :=
  funext fun a => tensorInclusion_injective hΔ ((h a).trans (tensorInclusion_comul hΔ a).symm)

end General

/-- Example. In `SU_q(2)` the comultiplication of `γ` is `γ ⊗ α + α* ⊗ γ`. -/
theorem comul_gamma (q : ℝ) (hq : q ≠ 0) :
    comul (isCompactQuantumGroup_comul (SUq q hq))
        (coefficient _ (isUnitaryCorepMatrix_fund (SUq q hq)) 1 0) =
      coefficient _ (isUnitaryCorepMatrix_fund (SUq q hq)) 1 0 ⊗ₜ
          coefficient _ (isUnitaryCorepMatrix_fund (SUq q hq)) 0 0 +
        star (coefficient _ (isUnitaryCorepMatrix_fund (SUq q hq)) 0 0) ⊗ₜ
          coefficient _ (isUnitaryCorepMatrix_fund (SUq q hq)) 1 0 :=
  (comul_coefficient _ _ 1 0).trans (Fin.sum_univ_two _)

end Published.CompactQuantumGroup.ComultiplicationSanity

end
