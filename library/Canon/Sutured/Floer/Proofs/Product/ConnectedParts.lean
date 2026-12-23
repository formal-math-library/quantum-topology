/-
A component that is no product has a model with two odd parts.
-/
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.Assembly
import Canon.Sutured.Floer.Proofs.Product.BasePiece
import Canon.Sutured.Floer.Proofs.Product.Induction
import Canon.Sutured.Floer.Proofs.Product.RootProduct

/-!
# Two odd parts in a component that is no product

A component of a taut balanced sutured manifold is a taut piece of a closed manifold with an
isolated flow.  If that piece has no two odd parts, the germs along its edge are onto down a
hierarchy, so both sides carry the fundamental group and the component is a product.

## Main results

* `FarFloer.Sutured.exists_pieceModel_hasTwoParts`
-/

noncomputable section

open Set Topology TopologicalSpace Canon Canon.Sutured FarFloer.FibredDetection
open scoped Manifold ContDiff

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : Sutured.SuturedManifold o}

/-- **Two odd parts off products.**  A component of a taut balanced sutured manifold that is no
product is a piece of a closed oriented manifold with an isolated flow and two odd parts. -/
theorem exists_pieceModel_hasTwoParts (ht : γ.IsTaut) (hb : γ.IsBalanced) (U : Opens M)
    [CompactSpace U] [ConnectedSpace U] (hU : IsClosed (U : Set M))
    (hnot : ¬ (restrictPart γ U hU).IsProduct) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : CompactSpace N)
      (_ : ConnectedSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (oN : Manifold.Orientation (𝓡 3) N)
      (P : Piece N) (e : U → N),
      (restrictPart γ U hU).IsPieceModel P e ∧
        (∀ x, (𝓡∂ 3).IsInteriorPoint x → (o.restrictOpens U).PreservesAt oN e x) ∧
        HasIsolatedFlow oN P.height P.sign ∧ HasTwoParts oN P.height P.sign := by
  have hbU := TautFlow.isBalanced_restrictPart hU ht hb
  obtain ⟨N, _, _, _, _, _, _, oN, P, e, hm, hP, hE, hne, hr, hL, ho⟩ :=
    TautFlow.exists_closedPiece hbU (TautFlow.isIrreducible_manifoldInterior_part hU ht)
      fun N _ _ _ _ _ oN P e hm => TautFlow.isTaut_of_isPieceModel_restrictPart hU ht hb oN hm
  obtain ⟨hflow, hgerm⟩ := hasIsolatedFlow_and_isGermOnto_of_base (o := oN) hP hE hm.filled_eq hne
    hr hL fun Q hQ hQE _ hQne hQr hQno =>
      ⟨TautFlow.hasIsolatedFlow_of_noChain oN Q hQ hQE hQne hQr hQno,
        fun h => isGermOnto_of_noChain oN Q hQ hQE hQne hQr hQno h⟩
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  refine ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, oN, P, e, hm, ho, hflow, by_contra fun h => hnot ?_⟩
  exact isProduct_of_isGermOnto hbU (isIrreducible_of_isClopen ht.1 ⟨hU, U.2⟩)
    (isOrientableManifold_of_manifoldOrientation oN.toOther) hm hP (hgerm h)

end FarFloer.Sutured

end
