/-
Single moves give linked partners, from the moves of based diagrams.
-/
import Canon.Lemmas.FloerApplications.Based.Sutured.Proofs.CappedDiffeomorphism
import Canon.Lemmas.FloerApplications.Based.Sutured.Proofs.CappedIsotopy
import Canon.Lemmas.FloerApplications.Based.Sutured.Proofs.CappedSlide
import Canon.Sutured.Floer.Proofs.LinkedPartnerGroups

/-!
# Invariance under single moves from based diagrams

Isotopies, handleslides and diffeomorphisms of balanced diagrams are those of their cappings.  So
once systems pass to cappings and back and the moves of based diagrams keep the hat groups, they
give linked partners in both directions.  With the same for stabilisations in outer regions this
is invariance under all single moves.

## Main results

* `FarFloer.Sutured.hasMoveInvariance_of_capped`: invariance under single moves.
-/

open scoped Manifold ContDiff
open Set Sutured

noncomputable section

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

open Based in
/-- **Invariance under single moves**, from the moves of based diagrams and the transfer of
systems to cappings, and from stabilisations. -/
theorem hasMoveInvariance_of_capped (htrans : HasSystemTransfer γ)
    (hdiff : ∀ (P Q : BasedDiagram) (e : P.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface),
      P.IsAdmissible → Q.IsAdmissible → P.IsPointedDiffeomorphism Q e → HasSameHatGroups P Q)
    (htr : Isotopy.IsTranslateInvariant (Isotopy.OneBasepoint HasSameHatGroups))
    (hfi : Isotopy.IsFingerInvariant (Isotopy.OneBasepoint HasSameHatGroups))
    (hsl : Isotopy.IsSlideInvariant (Isotopy.OneBasepoint HasSameHatGroups))
    (hdual : ∀ P Q : BasedDiagram, P.IsAdmissible → Q.IsAdmissible →
      HasSameHatGroups P.dual Q.dual → HasSameHatGroups P Q)
    (hstab : ∀ ⦃D D' : BalancedDiagram γ⦄, D.IsAdmissible → D'.IsAdmissible →
      IsOuterStabilisation D D' → HasLinkedPartners D D' ∧ HasLinkedPartners D' D) :
    HasMoveInvariance γ where
  isotopy _ _ := hasLinkedPartners_of_isIsotopy htrans (isMoveRelation_hasSameHatGroups hdiff)
    htr hfi
  handleslide _ _ := hasLinkedPartners_of_isHandleslide htrans
    (isMoveRelation_hasSameHatGroups hdiff) htr hfi hsl hdual
  stabilisation := hstab
  diffeomorphism _ _ := hasLinkedPartners_of_areDiffeomorphic htrans hdiff

end FarFloer.Sutured

end
