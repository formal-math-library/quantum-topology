/-
A taut sutured manifold that is no product has homology modulo two of rank at least two.
-/
import Canon.Lemmas.FloerApplications.Sutured.TautFlow.Proofs.Assembly
import Canon.Sutured.Floer.Proofs.FlowParts
import Canon.Sutured.Floer.Proofs.Product.Components
import Canon.Sutured.Floer.Proofs.Product.ConnectedParts
import Canon.Sutured.Floer.Proofs.Product.PartsUnion

/-!
# Taut manifolds that are no products

Some component of a taut balanced sutured manifold that is no product is no product, so it is a
piece with two odd parts; with the isolated flows of the other components it gives two odd parts
on a copy of the whole, and they give rank at least two modulo two.

## Main results

* `FarFloer.Sutured.exists_sideCopy_hasTwoParts_of_isTaut`
* `FarFloer.Sutured.exists_hasGroupModTwo_two_le_finrank_of_isTaut`
-/

noncomputable section

open Set Topology TopologicalSpace
open Canon Canon.Sutured FarFloer.FibredDetection FarFloer.Sutured.TautFlow
open scoped Manifold ContDiff

namespace FarFloer.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : Sutured.SuturedManifold o}

/-- **Taut and no product gives two parts.** A taut balanced sutured manifold that is no product
is a copy of a side of a closed oriented manifold with two odd parts. -/
theorem exists_sideCopy_hasTwoParts_of_isTaut (ht : γ.IsTaut) (hb : γ.IsBalanced)
    (hp : ¬ γ.IsProduct) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : T2Space N) (_ : CompactSpace N)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N) (_ : IsManifold (𝓡 3) ∞ N)
      (oN : Manifold.Orientation (𝓡 3) N) (h s : N → ℝ) (e : M → N),
      Chartwise.IsCompactSide h ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s ∧
        γ.IsSideCopy oN h s e ∧ HasTwoParts oN h s := by
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) M
  obtain ⟨x₀, U, hUc, hU, hUx, hnp⟩ : ∃ (x₀ : M) (U : Opens M) (_ : CompactSpace U)
      (hU : IsClosed (U : Set M)), (U : Set M) = connectedComponent x₀ ∧
        ¬ (restrictPart γ U hU).IsProduct := by
    by_contra hne
    push Not at hne
    exact hp (isProduct_of_components hb.tori_eq_empty fun x U _ hU hUx =>
      hne x U ‹_› hU hUx)
  have : ConnectedSpace U :=
    isConnected_iff_connectedSpace.1 (hUx ▸ isConnected_connectedComponent)
  obtain ⟨N, _, _, _, _, _, _, oN, P, e, hm, ho, -, h2⟩ :=
    exists_pieceModel_hasTwoParts ht hb U hU hnp
  refine exists_sideCopy_hasTwoParts_of_components hb.tori_eq_empty (fun x => ?_) x₀ U hU hUx hm
    ho h2
  let V : Opens M := ⟨connectedComponent x, isOpen_connectedComponent⟩
  have : CompactSpace V := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ConnectedSpace V := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  exact hasFlowModelOn_of_isTaut ht hb V isClosed_connectedComponent

/-- **Taut and no product gives rank at least two.** A nonempty taut balanced sutured manifold
that is no product has an admissible diagram with homology modulo two of rank at least two. -/
theorem exists_hasGroupModTwo_two_le_finrank_of_isTaut [Nonempty M] (ht : γ.IsTaut)
    (hb : γ.IsBalanced) (hp : ¬ γ.IsProduct) :
    ∃ (E : _root_.Sutured.BalancedDiagram γ) (_ : Nonempty E.Surface)
      (G : ModuleCat.{0} (ZMod 2)),
      E.IsAdmissible ∧ 2 ≤ Module.finrank (ZMod 2) G ∧ HasGroupModTwo G E := by
  obtain ⟨N, _, _, _, _, _, oN, h, s, e, hh, hs, hc, h2⟩ :=
    exists_sideCopy_hasTwoParts_of_isTaut ht hb hp
  exact exists_hasGroupModTwo_two_le_finrank_of_hasTwoParts hb hh hs hc h2

end FarFloer.Sutured

end
