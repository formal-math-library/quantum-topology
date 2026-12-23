/-
Invariance under single moves from systems and signed ends of triangles.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.Diffeomorphism
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.Dual
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.LocalParameter
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.SamePaths
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.SlideInvariance
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.TranslateMaps
import Canon.Lemmas.FloerApplications.Based.Signs.Finger.Proofs.LocalCount
import Canon.Lemmas.FloerApplications.Based.Signs.Finger.Proofs.Step
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.BaseSystems
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.HatSquareZero
import Canon.Lemmas.FloerApplications.Based.Sutured.Proofs.SystemTransfer
import Canon.Sutured.Floer.Proofs.MoveInvariance
import Canon.Sutured.Floer.Proofs.StabilisationInvariance

/-!
# Invariance under single moves from triangles

On admissible based diagrams the hat groups are independent of the data and of the complex
structure and the counts square to zero; systems pass to cappings and back, and stabilisations in
outer regions give linked partners.  Systems for tamed triangles with signed ends give the maps of
translates, fingers and thin slides, so invariance under the single moves of balanced diagrams.

## Main results

* `FarFloer.Sutured.hasMoveInvariance_of_triangles`: invariance under single moves.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Sutured

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

open Based in
/-- **Invariance under single moves**, from systems and signed ends of triangles. -/
theorem hasMoveInvariance_of_triangles
    (hsys : Signs.HasTamedTriangleSystems) (hends : HasHatSignedEnds) :
    HasMoveInvariance γ := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hsame : ∀ P : BasedDiagram, P.IsAdmissible → HasSameHatGroups P P := fun _ hP =>
    hasSameHatGroups_self hP
  have hsq : ∀ P : BasedDiagram, P.IsAdmissible → HasHatSquareZero P := fun _ hP =>
    hasHatSquareZero hP
  have hdiff := hasSameHatGroups_of_isPointedDiffeomorphism hsame
    fun _ _ F hD t₀ => Beltrami.Deformation.eventually_hasSameHatGroups F t₀ hD
  have hR := isMoveRelation_hasSameHatGroups hdiff
  have htr := Isotopy.isTranslateInvariant_hasSameHatGroups hR hsq fun _ _ =>
    Isotopy.hasHatTranslateMaps_of_signedEnds hends fun _ Δ _ =>
      hasTamedTriangleBase_of_tamed hsys Δ (by decide) (by decide) (by decide)
  have hbase : ∀ {N : MultiDiagram 3} (Δ : MultiAnalyticData N),
      N.IsAdmissible → HasTamedTriangleBase Δ 0 1 2 := fun Δ _ =>
    hasTamedTriangleBase_of_tamed hsys Δ (by decide) (by decide) (by decide)
  have hfi := isFingerInvariant_hasSameHatGroups hsame hsq
    fun _ _ _ _ _ _ _ _ _ hQ hwit hG W =>
      hasHatFingerMaps_of_signedEnds hbase hends hQ hwit hG W
  exact hasMoveInvariance_of_capped (hasSystemTransfer γ) hdiff htr hfi
    (isSlideInvariant_of_isotopy hbase hends hR htr hfi)
    (hasSameHatGroups_of_dual hsq) fun _ _ hD hD' h =>
      hasLinkedPartners_of_isOuterStabilisation (hasSystemTransfer γ) hdiff hD hD' h

end FarFloer.Sutured

end
