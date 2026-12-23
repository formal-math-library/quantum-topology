/-
Ambient isotopic smooth knots of the 3-sphere differ by a diffeomorphism: proof.
-/
import Canon.Port.Knot.IsotopicDiffeomorph.Statements
import Canon.Lemmas.Port.Compare.Isotopy
import Canon.Lemmas.Port.Compare.SphereTube
import Canon.Lemmas.Port.Knot.Isotopy.IsotopicDiffeomorph

/-!
# Isotopic smooth knots differ by a diffeomorphism: proof

## Main results

* `Canon.Port.exists_diffeomorph_of_ambientIsotopic_proved`
-/

open scoped Manifold ContDiff
open Metric

namespace Canon.Port

/-- Ambient isotopic smooth knots differ by an orientation-preserving diffeomorphism; proved.

Route: the end of the isotopy is a homeomorphism isotopic to the identity, hence orientation
preserving; it is smoothed relative to a tube of the knot by
`Port.IsSeifertFramedTube.exists_diffeomorph_of_areAmbientIsotopic`, after the tubes are read on
`S¹ × ℂ` by `Knot.Tube.isSeifertFramedTube_sphere'`. Departure: the end map of a topological
isotopy is not itself smooth, so it is replaced by a diffeomorphism equal to it on a tube. -/
theorem exists_diffeomorph_of_ambientIsotopic_proved
    (K L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (hK : ∃ T : Knot.Tube K,
      T.PreservesOrientation (Manifold.sphereOrientation 3) ∧ T.IsZeroFramed)
    (hL : ∃ T : Knot.Tube L,
      T.PreservesOrientation (Manifold.sphereOrientation 3) ∧ T.IsZeroFramed)
    (h : Knot.AmbientIsotopic K.carrier L.carrier) :
    ∃ D : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) D ∧
        D '' K.carrier = L.carrier := by
  obtain ⟨T, hT, hT0⟩ := hK
  obtain ⟨T', hT', hT0'⟩ := hL
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  obtain ⟨D, hD, hDK⟩ :=
    (T.isSeifertFramedTube_sphere' hT0 hT).exists_diffeomorph_of_areAmbientIsotopic
      (T'.isSeifertFramedTube_sphere' hT0' hT')
      (_root_.Port.areAmbientIsotopic_iff_of_compactSpace.2 h)
  refine ⟨D, ?_, hDK⟩
  rw [← Manifold.toPort_sphereOrientation] at hD
  exact (Manifold.Orientation.preserves_toPort_iff _ _ _).1 hD

end Canon.Port
