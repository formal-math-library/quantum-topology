/-
Proof: the Lieb–Robinson bound of the finite-volume spectral flow, with its growth in time.
-/
import Canon.Lemmas.StandardForms.SpectralFlow.FiniteVolumeGrowth
import Canon.StandardForms.SpectralFlow.Finite.Statements

/-!
# The Lieb–Robinson bound of the spectral flow, proof of the standard form

The bound with its growth in time is `exists_norm_commutator_propagator_le`; its linear growth at
short times is that of `exp (K s) - 1`.
-/

open Set
open Quantum.Lattice

namespace StandardForms.SpectralFlow

/-- The Lieb–Robinson bound of the spectral flow with its growth in time.

Route: the source's weight is `Quantum.SpectralFlow.exists_isWeight`, here a band-limited kernel
times squared sinc factors instead of an infinite product alone; its bound on the interaction of
the generator is `LatticeDynamics.exists_norm_generatorPiece_le` with
`LatticeDynamics.exists_pieceBound_le_exp`; its Lieb–Robinson bound for time-dependent
interactions is `LatticeDynamics.norm_commutator_evolution_le`; they are joined, with the factor
`exp (K s) - 1` kept and unspecified constants, in `exists_norm_commutator_flow_le_min` and
`exists_norm_commutator_propagator_le`. Linear growth is `exp_mul_sub_one_le`. -/
theorem norm_commutator_spectralFlow_le_min_proved (ν : ℕ) (hν : 1 ≤ ν) (N : ℕ) (hN : 2 ≤ N) (R M γ : ℝ)
    (hR : 0 ≤ R) (hM : 0 < M) (hγ : 0 < γ) :
    (∃ w : ℝ → ℝ, Quantum.SpectralFlow.IsWeight γ w ∧ (∀ t, w (-t) = w t) ∧
      ∃ K₀ > 0, ∃ η > 0, ∀ t,
        |w t| ≤ K₀ * Real.exp (-η * |t| / Real.log (Real.exp 1 + |t|) ^ 2)) ∧
    ∀ w : ℝ → ℝ, Quantum.SpectralFlow.IsWeight γ w → (∀ t, w (-t) = w t) →
      (∃ K₀ > 0, ∃ η > 0, ∀ t,
        |w t| ≤ K₀ * Real.exp (-η * |t| / Real.log (Real.exp 1 + |t|) ^ 2)) →
    MeasureTheory.Integrable (Quantum.SpectralFlow.filter w) ∧
    ∃ C > 0, ∃ c > 0, ∃ K > 0, ∃ L : ℝ,
      ∀ Φ : ℝ → ∀ X : Finset (Fin ν → ℤ), VolumeOp (fun _ => N) X,
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ X, IsSelfAdjoint (Φ s X)) →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ X : Finset (Fin ν → ℤ),
        (∃ x ∈ X, ∃ y ∈ X, R < ∑ i, |((x i - y i : ℤ) : ℝ)|) → Φ s X = 0) →
      (∀ X, ContDiffOn ℝ 1 (fun s => Φ s X) (Icc 0 1)) →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ X,
        ‖Φ s X‖ ≤ M ∧ ‖derivWithin (fun r => Φ r X) (Icc 0 1) s‖ ≤ M) →
    ∀ Λ : Finset (Fin ν → ℤ), ∀ D : ℝ → VolumeOp (fun _ => N) Λ,
      (∀ s, D s = Quantum.SpectralFlow.generator (Quantum.SpectralFlow.filter w)
        (volumeHamiltonian (Φ s) Λ)
        (volumeHamiltonian (fun X => derivWithin (fun r => Φ r X) (Icc 0 1) s) Λ)) →
      (∀ s ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (D s)) ∧
      (∃ U, Quantum.SpectralFlow.IsPropagator D 0 U) ∧
      (∀ U V, Quantum.SpectralFlow.IsPropagator D 0 U → Quantum.SpectralFlow.IsPropagator D 0 V →
        EqOn U V (Icc 0 1)) ∧
      ∀ U, Quantum.SpectralFlow.IsPropagator D 0 U → ∀ s ∈ Icc (0 : ℝ) 1,
        U s ∈ unitary (VolumeOp (fun _ => N) Λ) ∧
        ∀ (X Y : Finset (Fin ν → ℤ)) (hX : X ⊆ Λ) (hY : Y ⊆ Λ)
          (A : VolumeOp (fun _ => N) X) (B : VolumeOp (fun _ => N) Y),
          ‖star (U s) * includeOp hX A * U s * includeOp hY B -
              includeOp hY B * (star (U s) * includeOp hX A * U s)‖ ≤
            2 * ‖A‖ * ‖B‖ * min 1
              ((if Disjoint X Y then C * (Real.exp (K * s) - 1) else C * Real.exp (K * s)) *
                ∑ x ∈ X, ∑ y ∈ Y, Real.exp (-c * (∑ i, |((x i - y i : ℤ) : ℝ)|) /
                  Real.log (Real.exp 1 + ∑ i, |((x i - y i : ℤ) : ℝ)|) ^ 2)) ∧
          (Disjoint X Y →
            2 * ‖A‖ * ‖B‖ * min 1 (C * (Real.exp (K * s) - 1) *
                ∑ x ∈ X, ∑ y ∈ Y, Real.exp (-c * (∑ i, |((x i - y i : ℤ) : ℝ)|) /
                  Real.log (Real.exp 1 + ∑ i, |((x i - y i : ℤ) : ℝ)|) ^ 2)) ≤
              L * s * (‖A‖ * ‖B‖ *
                ∑ x ∈ X, ∑ y ∈ Y, Real.exp (-c * (∑ i, |((x i - y i : ℤ) : ℝ)|) /
                  Real.log (Real.exp 1 + ∑ i, |((x i - y i : ℤ) : ℝ)|) ^ 2))) := by
  refine ⟨Quantum.SpectralFlow.exists_isWeight hγ, fun w hw heven hdec => ?_⟩
  obtain ⟨K₀, -, η, hη, hdec⟩ := hdec
  obtain ⟨W, hfW, -, hW, -⟩ := Quantum.SpectralFlow.filter_decay hw heven hη hdec
  refine ⟨hW.congr hfW.symm, ?_⟩
  obtain ⟨C, c, K, hC, hc, hK, hmain⟩ :=
    exists_norm_commutator_propagator_le (ν := ν) (N := N) hR hM.le hw heven hη hdec
  refine ⟨C, hC, c, hc, K, hK, 2 * C * K * Real.exp K,
    fun Φ hsa hrange hdiff hbd Λ D hD => ?_⟩
  have hΦ : IsAdmissibleFamily (fun x y => ∑ i, |((x i - y i : ℤ) : ℝ)|) R M Φ :=
    ⟨hsa, hrange, hdiff, fun s hs X => (hbd s hs X).1, fun s hs X => (hbd s hs X).2⟩
  obtain ⟨hDsa, hex, huniq, hbound⟩ := hmain Φ hΦ Λ D hD
  refine ⟨hDsa, hex, huniq, fun U hU s hs => ?_⟩
  refine ⟨hU.mem_unitary s hs, fun X Y hX hY A B => ⟨?_, fun _ => ?_⟩⟩
  · exact hbound U hU s hs X Y hX hY A B
  set E := ∑ x ∈ X, ∑ y ∈ Y, Real.exp (-c * (∑ i, |((x i - y i : ℤ) : ℝ)|) /
    Real.log (Real.exp 1 + ∑ i, |((x i - y i : ℤ) : ℝ)|) ^ 2) with hE
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  calc 2 * ‖A‖ * ‖B‖ * min 1 (C * (Real.exp (K * s) - 1) * E)
      ≤ 2 * ‖A‖ * ‖B‖ * (C * (K * Real.exp K * s) * E) :=
        mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (exp_mul_sub_one_le hK.le hs.1 hs.2) hC.le) hE0))
          (by positivity)
    _ = 2 * C * K * Real.exp K * s * (‖A‖ * ‖B‖ * E) := by ring

end StandardForms.SpectralFlow
