/-
The expansion at the closures of the word of the knot 7₃.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.CertifiedInvariant
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenThree.Expansion
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenThree.Flattening
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenThree.Holonomy
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenThree.Rate
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenThree.Saddle
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenThree.Sum

/-!
# The knot `7₃`

The flattenings of the gluing are those of the rate at the saddle of the reduced sum, so every
closure of the word is hyperbolic and its Kashaev invariants have the expansion of the statements.

## Main results

* `VolumeConjecture.Expansion.SevenThree.isHyperbolic_and_hasKashaevExpansion`
-/

noncomputable section

open scoped Manifold Real
open Complex Filter Metric

namespace VolumeConjecture.Expansion.SevenThree

/-- **The statements at every closure of the word.** -/
theorem isHyperbolic_and_hasKashaevExpansion
    (L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (hw : Braid.IsClosure (Braid.BraidGroup.mk 3 (FreeGroup.mk braidWord)) L₀) :
    L₀.toSphere.IsHyperbolic ∧ ∀ oU : Manifold.Orientation (𝓡 3) ↥L₀.toSphere.complement,
      oU.Preserves (Manifold.sphereOrientation 3) Subtype.val →
        HasKashaevExpansion L₀.toSphere oU := by
  obtain ⟨u, hu⟩ := exists_isRoot
  obtain ⟨F, hF⟩ := exists_flattening hu
  obtain ⟨k, hk⟩ := exists_two_pi_I_mul_rate hu (fun i => (hF i).2.2.1) (fun i => (hF i).2.2.2.1)
    fun i => (hF i).2.2.2.2
  obtain ⟨a, κ, ha, hexp⟩ := exists_expansion hu
  obtain ⟨e⟩ := nonempty_homeomorph_gluing hw u
  exact SmallKnots.isHyperbolic_and_hasKashaevExpansion_of_certificates gluingData_isValid hu
    holonomyData_isValid orderTest (fun i => ⟨(hF i).1, (hF i).2.1⟩) hw e (κ := κ) (k := k) hk
    ((eventually_ge_atTop 1).mono fun N hN =>
      have : NeZero N := ⟨by omega⟩
      (eval₂_ofLink_eq_stateSum (n := 2) hw (Knot.Link.IsotopicB.refl _) (NeZero.ne N)).trans
        stateSum_eq) ha hexp

end VolumeConjecture.Expansion.SevenThree

end
