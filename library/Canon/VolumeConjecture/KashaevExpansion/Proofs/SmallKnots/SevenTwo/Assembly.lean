/-
The expansion at the closures of the word of the knot 7₂.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.CertifiedInvariant
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SumTransfer
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenTwo.Expansion
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenTwo.Flattening
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenTwo.Holonomy
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenTwo.Rate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenTwo.Value

/-!
# The knot `7₂`

The flattenings of the gluing are those of the conjugate of the rate at the saddle of the double
twist sum, and the values are the conjugates of that sum, so every closure of the word is
hyperbolic and its Kashaev invariants have the expansion of the statements.

## Main results

* `VolumeConjecture.Expansion.SevenTwo.isHyperbolic_and_hasKashaevExpansion`
-/

noncomputable section

open scoped Manifold Real ComplexConjugate
open Complex Filter Metric

namespace VolumeConjecture.Expansion.SevenTwo

/-- **The statements at every closure of the word.** -/
theorem isHyperbolic_and_hasKashaevExpansion
    (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (hw : Braid.IsClosure (Braid.BraidGroup.mk 4 (FreeGroup.mk word)) L₀) :
    L₀.toSphere.IsHyperbolic ∧ ∀ oU : Manifold.Orientation (𝓡 3) ↥L₀.toSphere.complement,
      oU.Preserves (Manifold.sphereOrientation 3) Subtype.val →
        HasKashaevExpansion L₀.toSphere oU := by
  obtain ⟨u, hu⟩ := exists_isRoot
  obtain ⟨v, hv⟩ := exists_isSaddleRoot
  obtain ⟨F, hF⟩ := exists_flattening hu
  obtain ⟨k, hk⟩ := exists_two_pi_I_mul_conj_rate hu hv (fun i => (hF i).2.2.1)
    (fun i => (hF i).2.2.2.1) fun i => (hF i).2.2.2.2
  have hσ : sumData.rate (saddleData.point v) = sumData.potential (saddleData.point v) := by
    have : sumData.signSum = 0 := by
      show ∑ j : Fin 4, _ = _
      simp [sumData, Fin.sum_univ_four]
    simp [DilogData.rate, this]
  rw [hσ] at hk
  obtain ⟨a, ha, h⟩ := exists_hasExpansion_sum hv
  obtain ⟨w, κ, hw0, hexp⟩ := h.exists_root_zpow_mul_conj ha 0
  obtain ⟨e⟩ := nonempty_homeomorph_gluing hw u
  exact SmallKnots.isHyperbolic_and_hasKashaevExpansion_of_certificates gluingData_isValid hu
    holonomyData_isValid orderTest (fun i => ⟨(hF i).1, (hF i).2.1⟩) hw e (k := k) hk
    ((eventually_ne_atTop 0).mono fun N hN => by
      rw [zpow_zero, one_mul, sum_summand_eq hN]
      exact kashaevValue_of_isClosure hw (Nat.one_le_iff_ne_zero.2 hN)) hw0 hexp

end VolumeConjecture.Expansion.SevenTwo

end
