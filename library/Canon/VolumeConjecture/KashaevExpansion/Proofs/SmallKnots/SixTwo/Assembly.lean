/-
The expansion at the closures of the word of the knot 6₂.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.CertifiedInvariant
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SumTransfer
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixTwo.Expansion
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixTwo.Holonomy
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixTwo.Rate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixTwo.Sum

/-!
# The knot `6₂`

The values are `q` times the conjugate of the reduced sum, and `2π i` times the conjugate of its
rate is the signed sum of the Rogers values of the certified flattenings.  So every closure of the
word is hyperbolic and its values have the expansion of the statements.

## Main results

* `VolumeConjecture.Expansion.SixTwo.isHyperbolic_and_hasKashaevExpansion`
-/

noncomputable section

open scoped Manifold Real ComplexConjugate
open Complex Filter Metric

namespace VolumeConjecture.Expansion.SixTwo

/-- **The statements at every closure of the word.** -/
theorem isHyperbolic_and_hasKashaevExpansion
    (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (hw : Braid.IsClosure (Braid.BraidGroup.mk 3 (FreeGroup.mk word)) L₀) :
    L₀.toSphere.IsHyperbolic ∧ ∀ oU : Manifold.Orientation (𝓡 3) ↥L₀.toSphere.complement,
      oU.Preserves (Manifold.sphereOrientation 3) Subtype.val →
        HasKashaevExpansion L₀.toSphere oU := by
  obtain ⟨u, hu⟩ := exists_isRoot
  obtain ⟨F, hF⟩ := exists_flattening hu
  obtain ⟨k, hk⟩ := exists_two_pi_I_mul_conj_rate hu (fun i => (hF i).2.2.1)
    (fun i => (hF i).2.2.2.1) fun i => (hF i).2.2.2.2
  obtain ⟨a, ha, hexp⟩ := exists_hasExpansion_sum (u := conj u) hu.conjRoot
  obtain ⟨w, κ, hw', hd⟩ := hexp.exists_root_zpow_mul_conj ha 1
  obtain ⟨e⟩ := nonempty_homeomorph_gluing hw u
  refine SmallKnots.isHyperbolic_and_hasKashaevExpansion_of_certificates gluingData_isValid hu
    holonomyData_isValid orderTest (fun i => ⟨(hF i).1, (hF i).2.1⟩) hw e (k := k) ?_
    ((eventually_ge_atTop 1).mono fun N hN => ?_) hw' hd
  · exact hk
  · have : NeZero N := ⟨by omega⟩
    rw [kashaevValue_eq_sum hw, zpow_one]

end VolumeConjecture.Expansion.SixTwo

end
