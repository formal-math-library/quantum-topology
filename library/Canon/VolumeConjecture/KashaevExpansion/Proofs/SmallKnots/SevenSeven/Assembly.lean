/-
The expansion at the closures of the word of the knot 7₇.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.CertifiedInvariant
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SumTransfer
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSeven.Expansion
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSeven.Flattening
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSeven.Holonomy
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSeven.Rate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSeven.Sum

/-!
# The knot `7₇`

The flattenings of the gluing are those of the conjugate rate at the saddle of the reduced sum, so
every closure of the word is hyperbolic and its Kashaev invariants have the expansion of the
statements.

## Main results

* `VolumeConjecture.Expansion.SevenSeven.isHyperbolic_and_hasKashaevExpansion`
-/

noncomputable section

open scoped Manifold Real ComplexConjugate
open Complex Filter Metric

namespace VolumeConjecture.Expansion.SevenSeven

/-- **The statements at every closure of the word.** -/
theorem isHyperbolic_and_hasKashaevExpansion
    (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (hw : Braid.IsClosure (Braid.BraidGroup.mk 4 (FreeGroup.mk word)) L₀) :
    L₀.toSphere.IsHyperbolic ∧ ∀ oU : Manifold.Orientation (𝓡 3) ↥L₀.toSphere.complement,
      oU.Preserves (Manifold.sphereOrientation 3) Subtype.val →
        HasKashaevExpansion L₀.toSphere oU := by
  obtain ⟨u, hu⟩ := exists_isRoot
  obtain ⟨v, hv⟩ := exists_isRoot_saddle
  obtain ⟨F, hF⟩ := exists_flattening hu
  obtain ⟨k, hk⟩ := exists_two_pi_I_mul_conj_rate hu hv (fun i => (hF i).2.2.1)
    (fun i => (hF i).2.2.2.1) fun i => (hF i).2.2.2.2
  obtain ⟨a, ha, h⟩ := exists_hasExpansion_sum hv
  obtain ⟨w, κ, hw0, hexp⟩ := h.exists_root_zpow_mul_conj ha 0
  obtain ⟨e⟩ := nonempty_homeomorph_gluing hw u
  exact SmallKnots.isHyperbolic_and_hasKashaevExpansion_of_certificates gluingData_isValid hu
    holonomyData_isValid orderTest (fun i => ⟨(hF i).1, (hF i).2.1⟩) hw e (k := k) hk
    ((eventually_ne_atTop 0).mono fun N hN =>
      have : NeZero N := ⟨hN⟩
      (kashaevValue_eq_sum hw).trans (by rw [zpow_zero, one_mul])) hw0 hexp

end VolumeConjecture.Expansion.SevenSeven

end
