/-
Proof: the Lieb–Robinson bound of the spectral flow.
-/
import Canon.Lemmas.LatticeDynamics.FlowLocality
import Canon.Lemmas.LatticeDynamics.LatticeGeometry
import Canon.Lemmas.Quantum.Lattice.FiniteVolumeFlow
import Canon.Lemmas.Quantum.Lattice.Propagator
import Canon.Lemmas.Quantum.Lattice.Weights
import Canon.Quantum.Lattice.AutomorphicEquivalence.Statements

/-!
# Quasi-locality of the spectral flow

The generator splits into pieces decaying like a stretched exponential in the radius, uniformly in
the volume, and an iteration of the commutator inequality for such an interaction gives the bound.
-/

open Filter Topology Set MeasureTheory LatticeDynamics
open Quantum.SpectralFlow
open scoped CStarAlgebra

namespace Quantum.Lattice

/-- The Lieb–Robinson bound of the spectral flow.

Route: the source's weight is `Quantum.SpectralFlow.exists_isWeight`, here a band-limited kernel
times squared sinc factors instead of an infinite product alone, and the decay of its tail function
is `Quantum.SpectralFlow.filter_decay`; the flow with its generator is
`Quantum.Lattice.exists_flowPropagator` with `Quantum.SpectralFlow.flow_eq_conj`; the approximation
of an element with small commutators by a local one is
`LatticeDynamics.IsLocalNet.norm_expect_sub_le`; the Lieb–Robinson bound of the Hamiltonians, which
the source assumes, is proved as `LatticeDynamics.exists_norm_commutator_heisenberg_le`; the bound
on the interaction of the generator is `LatticeDynamics.exists_norm_generatorPiece_le`, with pieces
in balls around points, and `LatticeDynamics.exists_pieceBound_le_exp`, and its decay function
convolves to a multiple of itself by `LatticeDynamics.exists_sum_weight_mul_weight_le`; the
Lieb–Robinson bound for time-dependent interactions is
`LatticeDynamics.norm_commutator_evolution_le`; they are joined in
`LatticeDynamics.exists_norm_commutator_flow_le`, with unspecified constants, used here for minus
the tail function, whose generator is `-D`. -/
theorem norm_commutator_spectralFlow_le_proved (ν : ℕ) (hν : 1 ≤ ν) (N : ℕ) (hN : 2 ≤ N) (R M γ : ℝ)
    (hR : 0 ≤ R) (hM : 0 < M) (hγ : 0 < γ) :
    (∃ w : ℝ → ℝ, IsWeight γ w ∧ (∀ t, w (-t) = w t) ∧ ∃ K > 0, ∃ η > 0, ∀ t,
      |w t| ≤ K * Real.exp (-η * |t| / Real.log (Real.exp 1 + |t|) ^ 2)) ∧
    ∀ w : ℝ → ℝ, IsWeight γ w → (∀ t, w (-t) = w t) →
      (∃ K > 0, ∃ η > 0, ∀ t,
        |w t| ≤ K * Real.exp (-η * |t| / Real.log (Real.exp 1 + |t|) ^ 2)) →
    ∃ C > 0, ∃ c > 0, ∀ Φ : ℝ → ∀ X : Finset (Fin ν → ℤ), VolumeOp (fun _ => N) X,
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ X, IsSelfAdjoint (Φ s X)) →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ X : Finset (Fin ν → ℤ),
        (∃ x ∈ X, ∃ y ∈ X, R < ∑ i, |((x i - y i : ℤ) : ℝ)|) → Φ s X = 0) →
      (∀ X, ContDiffOn ℝ 1 (fun s => Φ s X) (Icc 0 1)) →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ X,
        ‖Φ s X‖ ≤ M ∧ ‖derivWithin (fun r => Φ r X) (Icc 0 1) s‖ ≤ M) →
    ∀ Λ : Finset (Fin ν → ℤ), ∀ D : ℝ → VolumeOp (fun _ => N) Λ,
      (∀ s, D s = generator (SpectralFlow.filter w) (volumeHamiltonian (Φ s) Λ)
        (volumeHamiltonian (fun X => derivWithin (fun r => Φ r X) (Icc 0 1) s) Λ)) →
      (∀ s ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (D s)) ∧ (∃ U, IsPropagator (-D) 0 U) ∧
      (∀ U V, IsPropagator (-D) 0 U → IsPropagator (-D) 0 V → EqOn U V (Icc 0 1)) ∧
      ∀ U, IsPropagator (-D) 0 U → ∀ s ∈ Icc (0 : ℝ) 1, U s ∈ unitary (VolumeOp (fun _ => N) Λ) ∧
      ∀ (X Y : Finset (Fin ν → ℤ)) (hX : X ⊆ Λ) (hY : Y ⊆ Λ), Disjoint X Y →
      ∀ (A : VolumeOp (fun _ => N) X) (B : VolumeOp (fun _ => N) Y),
        ‖flow (SpectralFlow.filter w) (fun r => volumeHamiltonian (Φ r) Λ) 0 s (includeOp hX A) *
              includeOp hY B - includeOp hY B *
            flow (SpectralFlow.filter w) (fun r => volumeHamiltonian (Φ r) Λ) 0 s
                (includeOp hX A)‖ ≤
          C * ‖A‖ * ‖B‖ * ∑ x ∈ X, ∑ y ∈ Y,
            Real.exp (-c * (∑ i, |((x i - y i : ℤ) : ℝ)|) /
              Real.log (Real.exp 1 + ∑ i, |((x i - y i : ℤ) : ℝ)|) ^ 2) := by
  refine ⟨?_, fun w hw heven hdec => ?_⟩
  · exact exists_isWeight hγ
  obtain ⟨K, -, η, hη, hdec⟩ := hdec
  obtain ⟨W₀, hfW₀, hodd₀, hW₀, K', -, hWdec₀⟩ := filter_decay hw heven hη hdec
  obtain ⟨W, hW₀W⟩ : ∃ W, W = -W₀ := ⟨_, rfl⟩
  have hodd : ∀ t, W (-t) = -W t := fun t => by simp [hW₀W, hodd₀]
  have hW : Integrable W := hW₀W ▸ hW₀.neg
  have hWdec : ∀ t, |W t| ≤ K' * Real.exp (-(η / 2 * logDampedExponent |t|)) := fun t => by
    rw [hW₀W, Pi.neg_apply, abs_neg]; exact hWdec₀ t
  set G := taxicabGeometry (Fin ν)
  set R' := ⌊R⌋₊
  have hRR : ∀ x y, R' < G.dist x y →
      R < (fun x y : Fin ν → ℤ => ∑ i, |((x i - y i : ℤ) : ℝ)|) x y := fun x y h => by
    simp only
    rw [sum_abs_eq_taxicabGeometry]
    exact (Nat.floor_lt hR).1 h
  obtain ⟨c, C, hc, hC, hflow⟩ :=
    exists_norm_commutator_flow_le G R' (smallSetMult G R') hM.le (half_pos hη) hW hWdec
  refine ⟨C, hC, c, hc, fun Φ hsa hrange hdiff hbd Λ D hD' => ?_⟩
  have hΦ : IsAdmissibleFamily (fun x y => ∑ i, |((x i - y i : ℤ) : ℝ)|) R M Φ :=
    ⟨hsa, hrange, hdiff, fun s hs X => (hbd s hs X).1, fun s hs X => (hbd s hs X).2⟩
  have hD : ∀ s, -D s = generator W (volumeHamiltonian (Φ s) Λ)
      (volumeHamiltonian (derivInteraction Φ s) Λ) := fun s => by
    rw [hW₀W, generator_neg_weight, hD' s]
    exact congrArg _ (generator_congr_ae hfW₀ _ _)
  obtain ⟨U, hU1, hUu, hU, -, -, hprop⟩ := exists_flowPropagator hΦ Λ hW
  obtain ⟨hUprop, huniq⟩ := hprop (-D) hD
  refine ⟨fun s hs => ?_, ⟨U 0, hUprop 0 ⟨le_rfl, zero_le_one⟩⟩, fun U₁ U₂ h₁ h₂ t ht => ?_,
      fun U' hU' s hs => ?_⟩
  · have h := isSelfAdjoint_clampedGenerator hΦ Λ W s
    rw [clampedGenerator, clamp_of_mem hs, ← generator_eq_smearedEvolution, ← hD] at h
    exact neg_neg (D s) ▸ IsSelfAdjoint.neg (R := VolumeOp (fun _ => N) Λ) h
  · rw [huniq 0 ⟨le_rfl, zero_le_one⟩ U₁ h₁ t ht, huniq 0 ⟨le_rfl, zero_le_one⟩ U₂ h₂ t ht]
  refine ⟨hU'.mem_unitary s hs, fun X Y hX hY _ A B => ?_⟩
  rw [flow_eq_conj (hUprop 0 ⟨le_rfl, zero_le_one⟩) (fun r hr => ?_) hs]
  swap
  · rw [Pi.neg_apply, hD' r]
    exact congrArg (fun T => -generator _ _ T)
      ((hΦ.hasDerivWithinAt_volumeHamiltonian Λ hr).derivWithin
        (uniqueDiffOn_Icc zero_lt_one r hr)).symm
  have hgen : clampedGenerator Φ W Λ = fun r =>
      smearedEvolution W
        (∑ i : smallSetsIn G R' Λ, includeHom (mem_smallSetsIn.1 i.2) (Φ (clamp r) i.1.1))
        (∑ i : smallSetsIn G R' Λ,
          includeHom (mem_smallSetsIn.1 i.2) (derivInteraction Φ (clamp r) i.1.1)) := by
    funext r
    rw [clampedGenerator_eq hΦ Λ hRR hW hodd]
    simp only [includeHom_apply]
  have hmem : ∀ (i : smallSetsIn G R' Λ) (T : VolumeOp (fun _ => N) i.1.1),
      includeHom (mem_smallSetsIn.1 i.2) T ∈ volumeNet (fun _ => N) Λ i.1.1 := fun i T => by
    rw [includeHom_apply]
    exact includeOp_mem_volumeNet _ T
  have h := hflow (isLocalNet_volumeNet (d := fun _ => N) Λ)
    (fun i : smallSetsIn G R' Λ => i.1.1) (fun i => i.1.center)
    (fun i r => includeHom (mem_smallSetsIn.1 i.2) (Φ (clamp r) i.1.1))
    (fun i r => includeHom (mem_smallSetsIn.1 i.2) (derivInteraction Φ (clamp r) i.1.1)) Λ
    (fun i => i.1.subset_ball) (fun i => mem_smallSetsIn.1 i.2)
    (fun i => mem_smallSetsIn.1 i.2 i.1.center_mem) (card_center_le Λ)
    (fun i r => hmem i _) (fun i r => (hΦ.isSelfAdjoint _ (clamp_mem r) _).map _)
    (fun i r => hΦ.norm_map_le _ (clamp_mem r)) (fun i r => hmem i _)
    (fun i r => (hΦ.isSelfAdjoint_derivInteraction _ (clamp_mem r)).map _)
    (fun i r => hΦ.norm_map_deriv_le _ (clamp_mem r))
    (fun i => hΦ.continuous_map_clamp _) (fun i => hΦ.continuous_map_deriv_clamp _)
    (U 0) 0 (hU1 0) (hUu 0) (fun r => hgen ▸ hU 0 r)
    X Y _ (includeOp_mem_volumeNet hX A) _ (includeOp_mem_volumeNet hY B) s
    (by rw [sub_zero, abs_of_nonneg hs.1]; exact hs.2)
  refine h.trans ?_
  simp only [exp_neg_mul_div_log_sq, sum_abs_eq_taxicabGeometry]
  refine mul_le_mul_of_nonneg_right ?_
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  have hA : ‖includeOp hX A‖ ≤ ‖A‖ := by
    rw [← includeHom_apply]; exact NonUnitalStarAlgHom.norm_apply_le (includeHom hX) A
  have hB : ‖includeOp hY B‖ ≤ ‖B‖ := by
    rw [← includeHom_apply]; exact NonUnitalStarAlgHom.norm_apply_le (includeHom hY) B
  exact mul_le_mul (mul_le_mul_of_nonneg_left hA hC.le) hB (norm_nonneg _) (by positivity)

end Quantum.Lattice
