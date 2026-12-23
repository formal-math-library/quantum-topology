import Canon.Bridge.Proofs.Hyperbolic.Knot
import Canon.Bridge.Proofs.Knot.SmallTwistKnots
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FiveTwo.Volume
import Canon.VolumeConjecture.KashaevExpansion.Proofs.FiveTwo.Complement

/-!
# The volume of the complement of `5₂`

The complement of a knot `5₂` of the sphere is hyperbolic with the volume of the three tetrahedra
of `Canon.FiveTwo.gluing`, which is `2π` times the real part of the exponential rate
`potential t₀ u₀ - 3πi/8` at a saddle.

## Main results

* `VolumeConjecture.Expansion.FiveTwo.isHyperbolic_and_volume`
-/

open scoped Manifold Real

namespace VolumeConjecture.Expansion.FiveTwo

/-- A knot `5₂` of the sphere is hyperbolic, of volume `2π` times the real part of the rate. -/
theorem isHyperbolic_and_volume
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : Knot.IsFiveTwo K) {t₀ u₀ : ℂ} (hs : Canon.FiveTwo.IsSaddle t₀ u₀) :
    K.IsHyperbolic ∧ (Hyperbolic.volume ↥K.complement).toReal =
      2 * π * (Canon.FiveTwo.potential t₀ u₀ - 3 * π * Complex.I / 8).re := by
  obtain ⟨K₀, hiso, hK₀⟩ := hK.exists_isotopicB_toSphere
  obtain ⟨e⟩ := nonempty_compl_homeomorph_gluing hK₀
    (Complex.exp (-(π * Complex.I * t₀)))
  obtain ⟨hhyp, hvol⟩ := Knot.Link.isHyperbolic_and_volume_of_toPeriodOne hiso
    (hs.hasHyperbolicVolume_gluing.congr e.symm)
  refine ⟨hhyp, ?_⟩
  rw [hvol, ENNReal.toReal_ofReal hs.hasHyperbolicVolume_gluing.1]
  simp

end VolumeConjecture.Expansion.FiveTwo
