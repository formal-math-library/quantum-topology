/-
Proof: the spectral flow of a gapped finite volume.
-/
import Canon.Lemmas.Analysis.FilterFunction
import Canon.Lemmas.LatticeDynamics.FlowLocality
import Canon.Lemmas.LatticeDynamics.VolumePieces
import Canon.Lemmas.LatticeDynamics.LatticeGeometry
import Canon.Lemmas.LatticeDynamics.SpectralFlow
import Canon.Lemmas.Quantum.Lattice.FilterTransform
import Canon.Lemmas.Quantum.Lattice.FiniteVolumeFlow
import Canon.Lemmas.Quantum.Lattice.Propagator
import Canon.Lemmas.Quantum.Lattice.SpectralProjection
import Canon.Quantum.Lattice.AutomorphicEquivalence.Statements

/-!
# The finite-volume spectral flow

The filter is the odd primitive of a band-limited kernel.  The generator splits into the sum over
centres and radii of differences of conditional expectations of the averaged terms, small by the
Lieb–Robinson bound of the Hamiltonian.  The propagator of the generator of any filter with
transform `-i / ω` outside the gap carries the projection below the gap.
-/

open Filter Topology Set MeasureTheory LatticeDynamics
open Quantum.SpectralFlow

namespace Quantum.Lattice

/-- The finite-volume spectral flow of a gapped path.

Route: the transform of the tail function of a weight, which passes from the double integral to the
single one, is `IsWeight.integral_neg_filter_mul_exp`; the source's flow of a gapped projection is
`spectralFlow_conj_gapProjection`; its Lieb–Robinson bound of the dynamics is
`exists_norm_commutator_heisenberg_le`, and its local decomposition of the generator, by conditional
expectations averaging over site unitaries, is `exists_hasSum_pieces`. Departure: the projection is
differentiated through a two-sided averaged evolution instead of a contour integral of the
resolvent, so the theorem of Birman and Solomyak on double operator integrals is not used; the
filter is `exists_odd_filter_fourier_eq_neg_I_div`, decaying faster than every power, in place of
the tail of the weight that is an infinite product; and the transform of such a tail comes
from a translate and a convolution instead of an integration by parts. -/
theorem exists_spectralFlow_groundProjection_proved (ν : ℕ) (hν : 1 ≤ ν) (R C γ : ℝ) (hR : 0 ≤ R)
    (hC : 0 < C) (hγ : 0 < γ) :
    (∀ w : ℝ → ℝ, IsWeight γ w → MeasureTheory.Integrable (SpectralFlow.filter w) →
      ∀ ω : ℝ, γ ≤ |ω| → ∫ t, ((-SpectralFlow.filter w t : ℝ) : ℂ) *
        Complex.exp (Complex.I * ω * t) = -Complex.I / ω) ∧
    ∃ (W : ℝ → ℝ) (f : ℕ → ℝ), (∀ t, W (-t) = -W t) ∧ MeasureTheory.Integrable W ∧
      (∀ ω : ℝ, γ ≤ |ω| → ∫ t, (W t : ℂ) * Complex.exp (Complex.I * ω * t) = -Complex.I / ω) ∧
      (∀ n, 0 ≤ f n) ∧
      (∀ k : ℕ, 1 ≤ k → Tendsto (fun n : ℕ => (n : ℝ) ^ k * f n) atTop (𝓝 0)) ∧
      ∀ (d : (Fin ν → ℤ) → ℕ), (∀ x, 1 ≤ d x) →
      ∀ (Φ : ℝ → ∀ X : Finset (Fin ν → ℤ), VolumeOp d X),
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ X, IsSelfAdjoint (Φ s X)) →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ X : Finset (Fin ν → ℤ),
        (∃ x ∈ X, ∃ y ∈ X, R < dist x y) → Φ s X = 0) →
      (∀ X, ContDiffOn ℝ 1 (fun s => Φ s X) (Icc 0 1)) →
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ X,
        ‖Φ s X‖ ≤ C ∧ ‖derivWithin (fun r => Φ r X) (Icc 0 1) s‖ ≤ C) →
      ∀ Λ : Finset (Fin ν → ℤ),
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ e ∈ spectrum ℝ (volumeHamiltonian (Φ s) Λ),
        e ≠ sInf (spectrum ℝ (volumeHamiltonian (Φ s) Λ)) →
          sInf (spectrum ℝ (volumeHamiltonian (Φ s) Λ)) + γ ≤ e) →
      (∀ W' : ℝ → ℝ, MeasureTheory.Integrable W' →
        (∀ ω : ℝ, γ ≤ |ω| → ∫ t, (W' t : ℂ) * Complex.exp (Complex.I * ω * t) = -Complex.I / ω) →
        ∀ D : ℝ → VolumeOp d Λ, (∀ s, D s = generator W' (volumeHamiltonian (Φ s) Λ)
          (volumeHamiltonian (fun X => derivWithin (fun r => Φ r X) (Icc 0 1) s) Λ)) →
        (∀ s ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (D s)) ∧ ContinuousOn D (Icc 0 1) ∧
        (∃ U, IsPropagator D 0 U) ∧
        ∀ U, IsPropagator D 0 U →
          (∀ V : ℝ → VolumeOp d Λ, V 0 = 1 → (∀ s ∈ Icc (0 : ℝ) 1,
            HasDerivWithinAt V ((-Complex.I) • (D s * V s)) (Icc 0 1) s) → EqOn V U (Icc 0 1)) ∧
          ∀ s ∈ Icc (0 : ℝ) 1, U s ∈ unitary (VolumeOp d Λ) ∧
            (groundSpace (volumeHamiltonian (Φ s) Λ)).starProjection =
              U s * (groundSpace (volumeHamiltonian (Φ 0) Λ)).starProjection * star (U s)) ∧
      ∀ D : ℝ → VolumeOp d Λ, (∀ s, D s = generator W (volumeHamiltonian (Φ s) Λ)
        (volumeHamiltonian (fun X => derivWithin (fun r => Φ r X) (Icc 0 1) s) Λ)) →
      ∀ s ∈ Icc (0 : ℝ) 1, ∃ Ψ : Λ → ℕ → VolumeOp d Λ,
        (∀ x n, IsSelfAdjoint (Ψ x n) ∧ ‖Ψ x n‖ ≤ f n ∧
          ∃ a, Ψ x n = includeOp (Finset.filter_subset (fun y => dist (x : Fin ν → ℤ) y ≤ n) Λ) a) ∧
        HasSum (fun p : Λ × ℕ => Ψ p.1 p.2) (D s) := by
  refine ⟨fun w hw hint ω hω => hw.integral_neg_filter_mul_exp hint hω
    (abs_pos.1 (hγ.trans_le hω)), ?_⟩
  obtain ⟨W, hW, hodd, -, hmom, hF⟩ := exists_odd_filter_fourier_eq_neg_I_div hγ
  set G := supGeometry (Fin ν)
  set R' := ⌊R⌋₊
  have hRR : ∀ x y, R' < G.dist x y → R < dist x y := fun x y h => by
    rw [dist_eq_supGeometry]
    exact (Nat.floor_lt hR).1 h
  obtain ⟨v, Cp, hv, hCp, hpiece⟩ :=
    exists_hasSum_pieces G R' (smallSetMult G R') hC.le hW
  refine ⟨W, fun n => Cp * pieceBound W v n, hodd, hW, fun ω hω => ?_,
    fun n => mul_nonneg hCp.le (pieceBound_nonneg W v n), fun k _ => ?_,
    fun d hd Φ hsa hrange hdiff hbd Λ hgap => ?_⟩
  · rw [← hF ω hω]
    exact integral_congr_ae (.of_forall fun t => by push_cast; ring_nf)
  · simpa [mul_left_comm] using (tendsto_pow_mul_pieceBound hv hmom k).const_mul Cp
  have hΦ : IsAdmissibleFamily dist R C Φ :=
    ⟨hsa, hrange, hdiff, fun s hs X => (hbd s hs X).1, fun s hs X => (hbd s hs X).2⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hDeq : ∀ (W' : ℝ → ℝ) (D : ℝ → VolumeOp d Λ),
      (∀ s, D s = generator W' (volumeHamiltonian (Φ s) Λ)
        (volumeHamiltonian (derivInteraction Φ s) Λ)) →
      ∀ s ∈ Icc (0 : ℝ) 1, D s = clampedGenerator Φ W' Λ s := fun W' D hD s hs => by
    rw [hD, generator_eq_smearedEvolution, clampedGenerator, clamp_of_mem hs]
  refine ⟨fun W' hW' hF' D hD => ?_, fun D hD s hs => ?_⟩
  · obtain ⟨U, hU1, hUu, hU, -, -, hprop⟩ := exists_flowPropagator hΦ Λ hW'
    obtain ⟨hUprop, huniq⟩ := hprop D hD
    refine ⟨fun s hs => hDeq W' D hD s hs ▸ isSelfAdjoint_clampedGenerator hΦ Λ W' s,
      (continuous_clampedGenerator hΦ Λ hW').continuousOn.congr (hDeq W' D hD),
      ⟨U 0, hUprop 0 h0⟩, fun U' hU' => ⟨fun V hV1 hV => (hU'.eqOn_solution hV1 hV).symm,
        fun s hs => ?_⟩⟩
    rw [huniq 0 h0 U' hU' s hs]
    refine ⟨hUu 0 s, ?_⟩
    set H := fun r => volumeHamiltonian (Φ r) Λ
    set μ := fun r => sInf (spectrum ℝ (H r))
    have hHsa : ∀ r ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (H r) := fun r hr =>
      hΦ.isSelfAdjoint_volumeHamiltonian Λ hr
    have hkey := spectralFlow_conj_gapProjection (H := H)
      (H' := fun r => volumeHamiltonian (derivInteraction Φ r) Λ) (μ := μ) hW' hγ
      (fun ω hω => by
        rw [← hF' ω hω]
        exact integral_congr_ae (.of_forall fun t => by push_cast; ring_nf))
      hHsa (fun r hr => hΦ.isSelfAdjoint_derivHamiltonian Λ hr)
      (fun r _ => finite_spectrum_real _)
      (fun r hr => inter_Ioo_eq_empty_of_sInf_gap (hgap r hr))
      (continuousOn_sInf_spectrum (fun r hr =>
        (hΦ.hasDerivWithinAt_volumeHamiltonian Λ hr).continuousWithinAt) hHsa)
      (fun r hr => hΦ.hasDerivWithinAt_volumeHamiltonian Λ hr) (U := U 0) (fun r _ => hUu 0 r)
      (fun r hr => ((hU 0 r).hasDerivWithinAt).congr_deriv (by
        rw [generatorField, generatorField, clampedGenerator, clamp_of_mem hr]))
      h0 hs
    rw [hU1, star_one, mul_one] at hkey
    rw [starProjection_groundSpace_eq_gapProjection (hHsa s hs),
      starProjection_groundSpace_eq_gapProjection (hHsa 0 h0)]
    calc gapProjection (H s) (μ s)
        = gapProjection (H s) (μ s) * U 0 s * star (U 0 s) := by
          rw [mul_assoc, Unitary.mul_star_self_of_mem (hUu 0 s), mul_one]
      _ = _ := by rw [hkey]
  · obtain ⟨Ψ, hΨ, hsum⟩ := hpiece (isLocalNet_volumeNet (d := d) Λ)
      (fun i : smallSetsIn G R' Λ => i.1.1) (fun i => i.1.center)
      (fun i => includeHom (mem_smallSetsIn.1 i.2) (Φ s i.1.1))
      (fun i => includeHom (mem_smallSetsIn.1 i.2) (derivInteraction Φ s i.1.1)) Λ
      (fun i => i.1.center_mem) (fun i => mem_smallSetsIn.1 i.2) (fun i => i.1.subset_ball)
      (card_center_le Λ)
      (fun i => (includeHom_apply (d := d) _ _).symm ▸ includeOp_mem_volumeNet _ _)
      (fun i => (hΦ.isSelfAdjoint s hs _).map _) (fun i => hΦ.norm_map_le _ hs)
      (fun i => (includeHom_apply (d := d) _ _).symm ▸ includeOp_mem_volumeNet _ _)
      (fun i => (hΦ.isSelfAdjoint_derivInteraction _ hs).map _)
      (fun i => hΦ.norm_map_deriv_le _ hs)
    refine ⟨Ψ, fun x n => ⟨(hΨ x n).1, (hΨ x n).2.1,
      exists_eq_includeOp _ ((isLocalNet_volumeNet Λ).mono ?_ (hΨ x n).2.2)⟩, ?_⟩
    · intro z hz
      obtain ⟨hzΛ, hzx⟩ := Finset.mem_inter.1 hz
      refine Finset.mem_filter.2 ⟨hzΛ, ?_⟩
      rw [dist_eq_supGeometry]
      exact Nat.cast_le.2 ((G.mem_ball _ _ _).1 hzx)
    · simp only [includeHom_apply] at hsum
      rw [hDeq W D hD s hs, clampedGenerator_eq hΦ Λ hRR hW hodd, clamp_of_mem hs]
      exact hsum

end Quantum.Lattice
