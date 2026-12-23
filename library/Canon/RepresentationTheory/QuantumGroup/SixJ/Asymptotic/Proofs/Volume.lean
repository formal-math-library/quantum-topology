/-
The asymptotics of quantum 6j-symbols of hyperbolic type.
-/
import Canon.RepresentationTheory.QuantumGroup.SixJ.Asymptotic.Statements
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.HyperbolicType
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Volume
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Uniqueness
import Canon.Lemmas.FurtherNotions.HyperidealTetrahedron
import Canon.Lemmas.QuantumGroup.SixJ.HyperbolicGrowthTotal

/-!
# The volume asymptotics of quantum 6j-symbols

Racah's sum grows like its largest term; the greatest exponent, as a function of the six angles,
and the volume of the truncated tetrahedron have the same derivative along a ray and the same
value at zero.

## Main results

* `QuantumGroup.tendsto_log_sixJLeadingAbs_proved`.
-/

open Filter Real UpperHalfSpace FurtherNotions.HyperidealTetrahedron
open scoped Topology

namespace QuantumGroup

/-- **Quantum 6j-symbols of hyperbolic type grow like the volume of the truncated tetrahedron.**

Route: Costantino's, up to the volume.  Lemma 3.7 is `QuantumGroup.tendsto_mul_logSinFactorial`,
Proposition 3.8 is `QuantumGroup.tendsto_log_sqrt_triangleSq`, Lemma 3.11 is
`VolumeConjecture.tendsto_log_sum_exp_sixjTermExponent`, the single critical point is
`VolumeConjecture.phaseCrit_zero_unique`, and the uniqueness in Theorem 2.3 is
`UpperHalfSpace.TruncatedTetrahedron.isIsometric_of_angles_eq`, its existence
`UpperHalfSpace.isHyperbolicAngleTuple_iff_exists`, and the hyperideal tetrahedra
`FurtherNotions.HyperidealTetrahedron.isHyperideal_iff`.  Instead of Ushijima's Theorem 2.5 and, for
`θᵢ < 1/2`, Proposition 2.8 with the analytic continuation over the hyperbolic structures of a link
complement, the growth rate at the signed angles is shown equal to the volume
(`UpperHalfSpace.TruncatedTetrahedron.volume_eq_sixjTotal`) by integrating the same Schläfli
derivative (`VolumeConjecture.hasDerivAt_sixjTotal`,
`UpperHalfSpace.TruncatedTetrahedron.exists_hasDerivAt_pieceSum`) from the ideal octahedron. -/
theorem tendsto_log_sixJLeadingAbs_proved {θ : Fin 6 → ℝ} :
    (((∀ i, 0 < θ i) ∧ ∃ T, IsHyperidealAngleTuple θ T) ↔ IsHyperbolicAngleTuple θ) ∧
    (∀ T, IsHyperidealAngleTuple θ T → (T.IsHyperideal ↔ ∀ i, θ i ≠ 1 / 2)) ∧
    (∀ T T', IsHyperidealAngleTuple θ T → IsHyperidealAngleTuple θ T' → T.IsIsometric T') ∧
    (IsHyperbolicAngleTuple θ →
      ∀ b : ℕ → Fin 6 → ℚ, (∀ n, 2 ≤ n → IsAdmissibleSpinTuple (b n)) →
        (∀ i, Tendsto (fun n : ℕ => (b n i : ℝ) / n) atTop (𝓝 (θ i))) →
        (∀ᶠ n : ℕ in atTop, sixJLeadingAbs n (b n) ≠ 0) ∧
        ∀ T, IsHyperidealAngleTuple θ T →
          Tendsto (fun n : ℕ => 2 * π / n * log (sixJLeadingAbs n (b n))) atTop
            (𝓝 (2 * T.volume))) := by
  refine ⟨isHyperbolicAngleTuple_iff_exists.symm, fun T hT => isHyperideal_iff hT,
    fun T T' hT hT' => TruncatedTetrahedron.isIsometric_of_angles_eq (Eq.trans hT (Eq.symm hT')),
    fun hθ b hadm hlim => ?_⟩
  obtain ⟨ho, hl⟩ := tendsto_log_sixJLeadingAbs_sixjTotal hθ hadm hlim
  refine ⟨ho, fun T hT => ?_⟩
  rwa [T.volume_eq_sixjTotal hT]

end QuantumGroup
