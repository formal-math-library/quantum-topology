import Canon.Lemmas.StandardForms.AssociatorIndependence.Links
import Canon.StandardForms.AssociatorIndependence
import Canon.Kontsevich.FramedLink

/-!
# Associator independence for framed links

The part of the theorem on links: every framed link has a diagram, on which two associators give
the same integral, the same value at the unknot and the same normalised integrals.
-/

open StrandChord
open scoped Manifold

namespace StandardForms.AssociatorIndependence

/-- Two associators give every framed link the same integral and the same normalised integrals.
The framing lift applies as an associator has no term of degree one. -/
theorem link_integrals_eq {K : Type*} [Field K] [CharZero K]
    {Φ Φ' : CompletedChordAlgebra K (Fin 3)} (hΦ : IsGroupLikeAssociator K Φ)
    (hΦ' : IsGroupLikeAssociator K Φ') (k : ℕ)
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) :
    (∃ D : Kontsevich.ParenthesizedDiagram k, D.Presents L) ∧
      ∀ D : Kontsevich.ParenthesizedDiagram k, D.Presents L →
        D.combinatorialIntegral Φ = D.combinatorialIntegral Φ' ∧
        Kontsevich.ParenthesizedDiagram.humpValue Φ =
          Kontsevich.ParenthesizedDiagram.humpValue Φ' ∧
        connectedSumEach (fun _ => Ring.inverse (Kontsevich.ParenthesizedDiagram.humpValue Φ))
            (D.combinatorialIntegral Φ) =
          connectedSumEach (fun _ => Ring.inverse (Kontsevich.ParenthesizedDiagram.humpValue Φ'))
            (D.combinatorialIntegral Φ') ∧
        unknotNormalizedIntegral D Φ = unknotNormalizedIntegral D Φ' ∧
        ∀ D' : Kontsevich.ParenthesizedDiagram k, D'.Presents L →
          D.normalizedCombinatorialIntegral Φ = D'.normalizedCombinatorialIntegral Φ' := by
  refine ⟨Kontsevich.ParenthesizedDiagram.exists_presents L, fun D hD => ?_⟩
  have h₁ := combinatorialIntegral_eq hΦ.toIsAssociator hΦ.groupLike hΦ'.toIsAssociator
    hΦ'.groupLike hD
  have h₂ := humpValue_eq hΦ.toIsAssociator hΦ.groupLike hΦ'.toIsAssociator hΦ'.groupLike
  refine ⟨h₁, h₂, by rw [h₁, h₂], by simp only [unknotNormalizedIntegral, h₁, h₂],
    fun D' hD' => ?_⟩
  exact normalizedCombinatorialIntegral_eq hΦ.toIsAssociator hΦ.groupLike hΦ'.toIsAssociator
    hΦ'.groupLike hD hD'

end StandardForms.AssociatorIndependence
