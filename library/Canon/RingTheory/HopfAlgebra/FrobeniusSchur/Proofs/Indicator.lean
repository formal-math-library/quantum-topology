/-
Proofs of the Frobenius–Schur theorem for the second indicator of a semisimple Hopf algebra.
-/
import Canon.RingTheory.HopfAlgebra.FrobeniusSchur.Statements
import Canon.RingTheory.HopfAlgebra.FrobeniusSchur.Basic
import Canon.Lemmas.Hopf.FrobeniusSchurTwo
import Canon.Lemmas.Hopf.InvolutorySemisimple
import Canon.Lemmas.Hopf.LarsonRadford
import Canon.Lemmas.Hopf.SweedlerPeriod
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The second Frobenius–Schur indicator: proofs

Over `ℂ` the antipode of a finite-dimensional semisimple Hopf algebra is an involution, so the
coproduct of the normalised integral is symmetric and
`Hopf.trace_mul'_comul_cases` of `Canon.Lemmas.Hopf.FrobeniusSchurTwo` applies.
-/

open Coalgebra

namespace Hopf

/-- In a finite-dimensional semisimple complex Hopf algebra the coproduct of the normalised
integral is symmetric. -/
private theorem comm_comul_normalizedIntegral (H : Type*) [Ring H] [HopfAlgebra ℂ H]
    [FiniteDimensional ℂ H] [IsSemisimpleRing H] :
    TensorProduct.comm ℂ H H (comul (normalizedIntegral ℂ H)) =
      comul (normalizedIntegral ℂ H) := by
  have : Nontrivial H := nontrivial_of_ne 1 0 (one_ne_zero_of_hopfAlgebra ℂ H)
  exact comm_comul_eq_of_isLeftIntegral (isInvolutory_of_isSemisimpleRing ℂ H)
    (Nat.cast_ne_zero.2 Module.finrank_pos.ne') (isLeftIntegral_normalizedIntegral ℂ H)
    (counit_normalizedIntegral ℂ H)

/-- The second indicator is `χ (∑ Λ₁ Λ₂)`. -/
private theorem frobeniusSchurIndicator_two {k H V : Type*} [Field k] [Ring H] [Bialgebra k H]
    [IsSemisimpleRing H] [AddCommGroup V] [Module k V] (ρ : H →ₐ[k] Module.End k V) :
    frobeniusSchurIndicator 2 ρ =
      LinearMap.trace k V (ρ (LinearMap.mul' k H (comul (normalizedIntegral k H)))) := by
  rw [frobeniusSchurIndicator, sweedlerPower, convPow_id_two_apply]

/-- A simple module over a finite-dimensional semisimple complex Hopf algebra is
finite-dimensional, and its second indicator vanishes exactly when it is not isomorphic to its
dual.

Route: Larson–Radford is `isInvolutory_of_isSemisimpleRing`; the two-sided integral and the
symmetry of its coproduct are `isRightIntegral_normalizedIntegral` and
`comm_comul_eq_of_isLeftIntegral`. Departure: in place of matrix blocks, Albert's theorem on
involutions, the integral of the dual as the regular character (Larson) and the dual bases from the
integrals (Oberst–Schneider), the indicator is computed as the trace of the flip on the invariants
of `V ⊗ V`, which Schur's lemma bounds by a line (`trace_mul'_comul_cases`). -/
theorem frobeniusSchurIndicator_two_eq_zero_iff_proved
    {H V : Type*} [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H] [IsSemisimpleRing H]
    [AddCommGroup V] [Module ℂ V] (ρ : H →ₐ[ℂ] Module.End ℂ V) (hρ : IsIrreducibleRep ρ) :
    FiniteDimensional ℂ V ∧
      (frobeniusSchurIndicator 2 ρ = 0 ↔
        ¬ ∃ e : V ≃ₗ[ℂ] Module.Dual ℂ V, IsRepHom ρ (dualRep ρ) e.toLinearMap) := by
  have hV := hρ.finiteDimensional
  refine ⟨hV, ?_⟩
  rw [frobeniusSchurIndicator_two]
  exact trace_mul'_comul_eq_zero_iff hρ (isRightIntegral_normalizedIntegral ℂ H)
    (counit_normalizedIntegral ℂ H) (comm_comul_normalizedIntegral H)

/-- A simple module over a finite-dimensional semisimple complex Hopf algebra is
finite-dimensional, and its second indicator is `1` exactly when it carries a non-degenerate
symmetric invariant bilinear form.

Route: Larson–Radford is `isInvolutory_of_isSemisimpleRing`, used through
`comm_comul_eq_of_isLeftIntegral`; the integral is two-sided by
`isRightIntegral_normalizedIntegral`. Departure: Albert's theorem on involutions, the integral of
the dual as the regular character (Larson) and the dual bases from the integrals (Oberst–Schneider)
are replaced by Schur's lemma for the invariant forms (`IsIrreducibleRep.exists_form_eq_smul`): the
flip acts on their line by a sign, which is the indicator (`trace_mul'_comul_eq_one_iff`). -/
theorem frobeniusSchurIndicator_two_eq_one_iff_proved
    {H V : Type*} [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H] [IsSemisimpleRing H]
    [AddCommGroup V] [Module ℂ V] (ρ : H →ₐ[ℂ] Module.End ℂ V) (hρ : IsIrreducibleRep ρ) :
    FiniteDimensional ℂ V ∧
      (frobeniusSchurIndicator 2 ρ = 1 ↔
        ∃ β : LinearMap.BilinForm ℂ V,
          β.Nondegenerate ∧ (∀ v w, β v w = β w v) ∧ IsInvariantForm ρ β) := by
  have hV := hρ.finiteDimensional
  refine ⟨hV, ?_⟩
  rw [frobeniusSchurIndicator_two]
  exact trace_mul'_comul_eq_one_iff hρ (isRightIntegral_normalizedIntegral ℂ H)
    (counit_normalizedIntegral ℂ H) (comm_comul_normalizedIntegral H)

/-- The second indicator of a simple module over a finite-dimensional semisimple complex Hopf
algebra is `0`, `1` or `-1`, and it is `-1` exactly when the module carries a non-zero,
non-degenerate, skew-symmetric invariant bilinear form.

Route: Larson–Radford is `isInvolutory_of_isSemisimpleRing`, used through
`comm_comul_eq_of_isLeftIntegral`; the integral is two-sided by
`isRightIntegral_normalizedIntegral`. Departure: Albert's theorem, the traces on matrix units, the
integral of the dual as the regular character (Larson) and the dual bases from the integrals
(Oberst–Schneider) are replaced by the sign of the flip on the line of invariant forms
(`trace_mul'_comul_mem_and_eq_neg_one_iff`). -/
theorem frobeniusSchurIndicator_two_mem_and_eq_neg_one_iff_proved
    {H V : Type*} [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H] [IsSemisimpleRing H]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : H →ₐ[ℂ] Module.End ℂ V)
    (hρ : IsIrreducibleRep ρ) :
    (frobeniusSchurIndicator 2 ρ = 0 ∨ frobeniusSchurIndicator 2 ρ = 1 ∨
        frobeniusSchurIndicator 2 ρ = -1) ∧
      (frobeniusSchurIndicator 2 ρ = -1 ↔
        ∃ b : LinearMap.BilinForm ℂ V,
          b ≠ 0 ∧ IsInvariantForm ρ b ∧ b.Nondegenerate ∧ ∀ v w, b w v = -b v w) := by
  rw [frobeniusSchurIndicator_two]
  exact trace_mul'_comul_mem_and_eq_neg_one_iff hρ (isRightIntegral_normalizedIntegral ℂ H)
    (counit_normalizedIntegral ℂ H) (comm_comul_normalizedIntegral H)

end Hopf
