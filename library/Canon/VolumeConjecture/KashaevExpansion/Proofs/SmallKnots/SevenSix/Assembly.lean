/-
The expansion at the closures of the word of the knot 7₆.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.CertifiedInvariant
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SumTransfer
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSix.Bounds
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSix.Flattening
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSix.Holonomy
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSix.Rate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSix.Sum

/-!
# The knot `7₆`

The flattenings of the gluing are those of the rate at the saddle of the reduced sum, so every
closure of the word is hyperbolic and its Kashaev invariants have the expansion of the statements.

## Main results

* `VolumeConjecture.Expansion.SevenSix.isHyperbolic_and_hasKashaevExpansion`
-/

noncomputable section

open scoped Manifold Real ComplexConjugate
open Complex Filter Metric

namespace VolumeConjecture.Expansion.SevenSix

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
  obtain ⟨a, ha, h⟩ := exists_hasExpansion_saddle hv
  obtain ⟨w, κ, hw0, hexp⟩ := h.exists_root_zpow_mul_conj ha (-1)
  obtain ⟨e⟩ := nonempty_homeomorph_gluing hw u
  have hw' : Braid.IsClosure (Braid.BraidGroup.mk 4 (FreeGroup.mk tableWord)) L₀.mirror :=
    isClosure_mirror hw
  exact SmallKnots.isHyperbolic_and_hasKashaevExpansion_of_certificates gluingData_isValid hu
    holonomyData_isValid orderTest (fun i => ⟨(hF i).1, (hF i).2.1⟩) hw e (k := k) hk
    ((eventually_ne_atTop 0).mono fun N hN =>
      have : NeZero N := ⟨hN⟩
      show kashaevValue L₀.toSphere N = _ by
        rw [← Knot.Link.mirror_mirror L₀, kashaevValue_mirror, kashaevValue_eq_sum hw', map_mul,
          conj_root, _root_.zpow_neg_one]) hw0 hexp

end VolumeConjecture.Expansion.SevenSix

end
