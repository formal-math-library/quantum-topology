/-
The expansion at the closures of the word of the knot 6₃.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.CertifiedInvariant
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixThree.Expansion
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixThree.Flattening
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixThree.Holonomy
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixThree.Rate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixThree.Sum

/-!
# The knot `6₃`

The flattenings of the gluing are those of the rate at the saddle of the reduced sum, so every
closure of the word is hyperbolic and its Kashaev invariants have the expansion of the statements.

## Main results

* `VolumeConjecture.Expansion.SixThree.isHyperbolic_and_hasKashaevExpansion`
-/

noncomputable section

open scoped Manifold Real
open Complex Filter Metric

namespace VolumeConjecture.Expansion.SixThree

/-- **The statements at every closure of the word.** -/
theorem isHyperbolic_and_hasKashaevExpansion
    (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (hw : Braid.IsClosure (Braid.BraidGroup.mk 3 (FreeGroup.mk braidWord)) L₀) :
    L₀.toSphere.IsHyperbolic ∧ ∀ oU : Manifold.Orientation (𝓡 3) ↥L₀.toSphere.complement,
      oU.Preserves (Manifold.sphereOrientation 3) Subtype.val →
        HasKashaevExpansion L₀.toSphere oU := by
  obtain ⟨u, hu⟩ := exists_isRoot
  obtain ⟨v, hv⟩ := exists_isRoot_saddle
  obtain ⟨F, hF⟩ := exists_flattening hu
  obtain ⟨k, hk⟩ := exists_two_pi_I_mul_rate hu hv (fun i => (hF i).2.2.1)
    (fun i => (hF i).2.2.2.1) fun i => (hF i).2.2.2.2
  have hl : ∀ i, _ ∧ _ := fun i => ⟨(hF i).1, (hF i).2.1⟩
  obtain ⟨a, ha, hexp⟩ := exists_hasExpansion_sum hv
  obtain ⟨w, κ, hw0, hκ⟩ := hexp.exists_kashaevForms ha
  obtain ⟨e⟩ := nonempty_homeomorph_gluing hw u
  exact SmallKnots.isHyperbolic_and_hasKashaevExpansion_of_certificates gluingData_isValid hu
    holonomyData_isValid orderTest hl hw e (k := k) hk
    ((eventually_ge_atTop 1).mono fun N hN =>
      have : NeZero N := ⟨by omega⟩
      kashaevValue_of_isClosure hw) hw0 fun d => (hκ d).1

end VolumeConjecture.Expansion.SixThree

end
