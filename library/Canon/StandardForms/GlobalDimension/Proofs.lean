import Canon.Lemmas.StandardForms.GlobalDimension.AlgebraicUnit
import Canon.Lemmas.StandardForms.GlobalDimension.Galois
import Canon.Lemmas.StandardForms.GlobalDimension.SquaredNorm
import Canon.StandardForms.GlobalDimension.Statements
import Canon.TensorCat.GlobalDim.TotallyPositive.Proofs

/-!
# Squared norms and the global dimension: proof of the standard form

`StandardForms.GlobalDimension.squaredNorm_globalDim_arithmetic_proved` assembles the lemmas of
`Canon/Lemmas/StandardForms/GlobalDimension` and the earlier theorem on the global dimension.
-/

universe w v u

namespace StandardForms.GlobalDimension

open CategoryTheory MonoidalCategory TensorCat

-- The instance that the statement finds is preferred here, where more of them are in sight.
attribute [local instance high] SubsemiringClass.instCharZero

/-- The squared norms of the simple objects and the global dimension of a fusion category over
an algebraically closed field of characteristic zero are totally positive algebraic integers of
`k_cyc^R`; the conjugates of the global dimension, and in the braided case of each squared norm,
differ from it by units.

Route: the source deduces the first two parts from [ENO, Remark 3.1] and [ENO, Corollary 8.53].
Remark 3.1 is replaced by the spherical cover `TensorCat.SphericalCover` with
`StandardForms.GlobalDimension.exists_lift_squaredNorm_eq`; Corollary 8.53 is proved for its
dimensions as `StandardForms.GlobalDimension.scalarDim_mem_maxCyclotomic`, by the count
`StandardForms.GlobalDimension.exists_sum_scalarDim_center_eq` of the dimension of an induced
object in the Drinfeld centre, whose dimensions are cyclotomic
(`TensorCat.IsModular.ribbonScalarDim_mem_maxCyclotomic`); integrality and total positivity of
each squared norm come from `TensorCat.exists_monic_aeval_squaredNormOf_out`, and the same
facts for the sum from `TensorCat.globalDim_mem_maxCyclotomicReal_proved`.  For the last two
parts the source cites [O3], Ostrik on formal codegrees: here the conjugate of the dimension
character of the centre of the cover is a row of its S-matrix
(`StandardForms.GlobalDimension.exists_row_ringEquiv_dim`), which gives
`StandardForms.GlobalDimension.isIntegral_ringEquiv_globalDim_div` and, through the embedding
of a braided category in that centre,
`StandardForms.GlobalDimension.isIntegral_ringEquiv_squaredNorm_div`.  The forms with ideals
follow by `StandardForms.GlobalDimension.exists_span_map_eq_of_forall_isIntegral`, an
automorphism of the algebraic numbers extending to the field.  Departure: formal codegrees are
not used. -/
theorem squaredNorm_globalDim_arithmetic_proved (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [RightRigidCategory C] [IsFusion k C] :
    (∀ (X : C) [Simple X], Nonempty (X ≅ ((Xᘁ : C)ᘁ : C)) ∧
        (∀ ψ : X ≅ ((Xᘁ : C)ᘁ : C), squaredNormOf k ψ = squaredNorm k X) ∧
        squaredNorm k X ∈ maxCyclotomicReal k ∧ IsIntegral ℤ (squaredNorm k X) ∧
        IsTotallyPositiveB (squaredNorm k X)) ∧
      (globalDim k C ∈ maxCyclotomicReal k ∧ IsIntegral ℤ (globalDim k C) ∧
        IsTotallyPositiveB (globalDim k C) ∧
        ∀ (S : SimpleClass C → C) [∀ a, Simple (S a)], (∀ a, SimpleClass.mk (S a) = a) →
          ∀ ψ : ∀ a, S a ≅ (((S a)ᘁ : C)ᘁ : C),
            ∑ᶠ a, squaredNormOf k (ψ a) = globalDim k C) ∧
      ((∀ σ : k ≃+* k, IsIntegral ℤ (σ (globalDim k C) / globalDim k C) ∧
          IsIntegral ℤ (σ (globalDim k C) / globalDim k C)⁻¹) ∧
        ∃ d : integralClosure ℤ (algebraicClosure ℚ k),
          ((d : algebraicClosure ℚ k) : k) = globalDim k C ∧
          ∀ τ : algebraicClosure ℚ k ≃ₐ[ℚ] algebraicClosure ℚ k,
            (Ideal.span {d}).map (τ.restrictScalars ℤ).mapIntegralClosure = Ideal.span {d}) ∧
      (Nonempty (BraidedCategory C) → ∀ (X : C) [Simple X],
        (∀ σ : k ≃+* k, IsIntegral ℤ (σ (squaredNorm k X) / squaredNorm k X) ∧
          IsIntegral ℤ (σ (squaredNorm k X) / squaredNorm k X)⁻¹) ∧
        ∃ d : integralClosure ℤ (algebraicClosure ℚ k),
          ((d : algebraicClosure ℚ k) : k) = squaredNorm k X ∧
          ∀ τ : algebraicClosure ℚ k ≃ₐ[ℚ] algebraicClosure ℚ k,
            (Ideal.span {d}).map (τ.restrictScalars ℤ).mapIntegralClosure = Ideal.span {d}) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hunit : ∀ {x : k}, (∀ σ : k ≃+* k, IsIntegral ℤ (σ x / x)) →
      ∀ σ : k ≃+* k, IsIntegral ℤ (σ x / x) ∧ IsIntegral ℤ (σ x / x)⁻¹ := by
    intro x h σ
    exact ⟨h σ, inv_div (σ x) x ▸ forall_isIntegral_ringEquiv_div_iff.mp h σ⟩
  obtain ⟨hmem, hint, hpos, -⟩ := globalDim_mem_maxCyclotomicReal_proved k C
  have hD := hunit fun σ => isIntegral_ringEquiv_globalDim_div k (C := C) σ
  have hD0 : globalDim k C ≠ 0 := by
    intro h0
    obtain ⟨r, hr, h⟩ := hpos 0 (by rw [h0, minpoly.zero, Polynomial.aeval_X])
    exact hr.ne (Complex.ofReal_eq_zero.mp h.symm).symm
  refine ⟨fun X _ => ⟨nonempty_iso_rightDual_rightDual k X,
      fun ψ => (squaredNorm_eq_squaredNormOf k X ψ).symm, squaredNorm_mem_maxCyclotomicReal k X,
      isIntegral_squaredNorm k X, isTotallyPositiveB_squaredNorm k X⟩,
    ⟨hmem, hint, hpos, fun S _ hS ψ => ?_⟩,
    ⟨hD, exists_span_map_eq_of_forall_isIntegral hint hD0 hD⟩, fun ⟨B⟩ X _ => ?_⟩
  · rw [globalDim_eq_finsum]
    refine finsum_congr fun a => ?_
    rw [← squaredNorm_eq_squaredNormOf k (S a) (ψ a)]
    obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso (S a)
    rw [hS a] at e
    exact (squaredNorm_eq_of_iso k e).symm
  · let _ : BraidedCategory C := B
    have hX := hunit fun σ => isIntegral_ringEquiv_squaredNorm_div k X σ
    exact ⟨hX, exists_span_map_eq_of_forall_isIntegral (isIntegral_squaredNorm k X)
      (squaredNorm_ne_zero k X) hX⟩

end StandardForms.GlobalDimension
