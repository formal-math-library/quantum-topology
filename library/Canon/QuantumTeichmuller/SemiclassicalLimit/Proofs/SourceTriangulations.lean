import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.Models
import Canon.Lemmas.QuantisationTheory.FiveTwoPartition.WaveFunction
import Canon.QuantumTeichmuller.SemiclassicalLimit.Proofs.VolumeLimit

/-!
# The semiclassical limit on the H-triangulation of Andersen and Kashaev

For each of the two signs the profile of the partition functions of `5₂`, a smooth function, gives,
at every `ℏ > 0`, the renormalised partition values on every copy of the H-triangulation, as given
by its table of gluings, and decays at the rate of the hyperbolic volume of the complement.

The identification of the glued space with `(S³, 5₂)` is not addressed here.

## Main results

* `QuantisationTheory.FiveTwo.semiclassicalLimit_signedWaveFunction`
-/

noncomputable section

open Filter MeasureTheory QuantumTeichmuller TuraevViro
open scoped Manifold Topology Real ContDiff

namespace QuantisationTheory.FiveTwo

open Classical in
/-- **The semiclassical limit of `5₂` on the H-triangulation of Andersen and Kashaev**, for either
sign `s` of its tetrahedra.

Route: the integral of Andersen and Kashaev for the H-triangulation, the removal of the Gaussian
damping by dominated convergence, and the steepest descent of
`QuantisationTheory.FiveTwo.tendsto_log_norm_value_hbar`. -/
theorem semiclassicalLimit_signedWaveFunction
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : Knot.IsFiveTwo K) (s : ℤˣ) :
    let J : ℝ → ℝ → ℂ := signedWaveFunction s
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => J q.1 q.2) (Set.Ioi 0 ×ˢ Set.univ) ∧
      (∀ (Y : OrderedTriangulation) (τ : Fin 4 ≃ Y.Tet), IsHTriangulation Y τ s →
        ∃ p : MvPolynomial (Y.Tet × Fin 3) ℝ, p.totalDegree ≤ 2 ∧
          ∀ b : ℂ, 0 < b.re → (b + b⁻¹).im = 0 →
            let ħ : ℝ := ((b + b⁻¹).re ^ 2)⁻¹
            let e : Y.Edge := Y.edge (τ 0) (tetEdge 5)
            let L : Filter Y.Shape := comap OrderedTriangulation.Shape.weight
              (𝓝 (Function.update (fun _ : Y.Edge => 2 * π) e 0))
            ∃ Z : Y.Shape → ℂ, (∀ α : Y.Shape, α.HasPartitionValue b (Z α)) ∧
              Tendsto (fun α => Complex.faddeevPhiC b
                    (((π - α.weight e : ℝ) : ℂ) / (2 * π * Complex.I * Real.sqrt ħ)) * Z α *
                  Complex.exp (-(Complex.I *
                    (MvPolynomial.eval (fun s => α.angle s.1 s.2) p : ℝ)) / ħ))
                L (𝓝 (Complex.exp (-(π * Complex.I) / 12) * J ħ 0))) ∧
      (∀ᶠ ħ in 𝓝[>] (0 : ℝ), J ħ 0 ≠ 0) ∧
      Tendsto (fun ħ : ℝ => 2 * π * ħ * Real.log ‖J ħ 0‖) (𝓝[>] 0)
        (𝓝 (-(Hyperbolic.volume ↥K.complement).toReal)) := by
  refine ⟨contDiffOn_signedWaveFunction s, fun Y τ h => ?_, ?_⟩
  · obtain ⟨p, hp, hZ⟩ := h.exists_partitionValue
    refine ⟨p, hp, fun b hre him => ?_⟩
    simpa only [signedWaveFunction_eq ⟨hre, him⟩] using hZ b ⟨hre, him⟩
  · refine tendsto_log_norm_value_hbar hK (ε := fun b => StateIntegral.phiHalfWidth b / 2) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with b hb
      have := StateIntegral.phiHalfWidth_pos hb
      exact ⟨by positivity, by simp only [StateIntegral.phiHalfWidth] at this ⊢; linarith⟩
    · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with ħ h
      obtain ⟨hb, -, -, hħ⟩ := paramOfHbar_spec h.1 h.2.le
      rw [← norm_waveProfile_zero hb]
      have e := signedWaveFunction_eq (isParameter_ofReal hb) s 0
      rw [← Complex.ofReal_inv, ← Complex.ofReal_add, Complex.ofReal_re] at e
      conv_lhs => rw [← hħ, e, signedProfile]
      split_ifs <;> simp

end QuantisationTheory.FiveTwo

end
