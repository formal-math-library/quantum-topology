import Canon.Lemmas.QuantumGroup.Haar.Cancellation
import Canon.Lemmas.QuantumGroup.Haar.Existence
import Canon.QuantumGroup.Woronowicz.Statements

/-!
# The Haar state of a compact matrix quantum group

Woronowicz's theorem that a nonzero compact matrix quantum group has exactly one Haar state.
-/

noncomputable section

open CStarAlgebra CStarMinTensor QuantumHaar

universe u

namespace CompactMatrixQuantumGroup

/-- A nonzero compact matrix quantum group has exactly one Haar state.

Route: the cited page states the theorem without proof.  The cancellation density of both
`(A ⊗ 1) Δ A` and `(1 ⊗ A) Δ A` follows from the invertibility of `u` and of its conjugate
(`QuantumHaar.dense_span_inl_mul_comul`, `QuantumHaar.dense_span_inr_mul_comul`).  Departure: the
existence is Van Daele's argument rather than Woronowicz's: a Cesàro limit fixed by one state
(`QuantumHaar.exists_isFixed`), the passage from a mean of states to each state
(`QuantumHaar.IsFixed.of_average`) and weak-* compactness (`QuantumHaar.exists_haar`); uniqueness is
`QuantumHaar.eq_of_invariant`. -/
theorem existsUnique_isHaarState_proved {A : Type u} [CStarAlgebra A] [Nontrivial A] {n : ℕ}
    {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} {u : Matrix (Fin n) (Fin n) A}
    (hu : IsCompactMatrixQuantumGroup Δ u) :
    ∃! h : A →ₗ[ℂ] ℂ, IsHaarState Δ h := by
  have hbar : IsUnit (u.map star) := isUnit_map_star_of_transpose hu.isUnit_transpose
  obtain ⟨h, hh, hr, hl⟩ := exists_haar (dense_coeffSpan hu.comul_apply hu.dense_adjoin)
    (dense_span_inl_mul_comul hu.comul_apply hu.isUnit hbar hu.dense_adjoin)
    (dense_span_inr_mul_comul hu.comul_apply hu.isUnit hbar hu.dense_adjoin)
  refine ⟨h.toLinearMap, ⟨hh, rightSlice h, leftSlice h, rightSlice_tmul hh, leftSlice_tmul hh,
    fun a => ⟨hr a, hl a⟩⟩, ?_⟩
  rintro k ⟨hk, L, R, hL, -, hinv⟩
  set k' : StrongDual ℂ A :=
    k.mkContinuous 1 fun a => (one_mul ‖a‖).symm ▸ hk.norm_apply_le a
  have hk' : IsState k'.toLinearMap := hk
  have hLk : L = rightSlice k' :=
    clm_ext fun a b => (hL a b).trans (rightSlice_tmul hk' a b).symm
  have hkh : k' = h := eq_of_invariant hh hk' hr hl (Or.inl fun a => by
    rw [rightConv, ContinuousLinearMap.comp_apply, comulCLM_apply, ← hLk]
    exact (hinv a).1)
  exact LinearMap.ext fun a => congrArg (fun F : StrongDual ℂ A => F a) hkh

end CompactMatrixQuantumGroup
