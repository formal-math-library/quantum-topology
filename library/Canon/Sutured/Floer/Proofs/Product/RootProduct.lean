/-
A sutured manifold whose piece has onto germs is a product.
-/
import Canon.Bridge.Proofs.Sutured.PieceBridge.Taut
import Canon.KnotFloer.Proofs.Fibred.Inclusions
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.PartsRetreat
import Canon.Sutured.Floer.Proofs.Product.GermParts
import Canon.Sutured.Floer.Proofs.Product.Recognition
import Canon.Sutured.Floer.Proofs.Product.SideGroup

/-!
# Products from onto germs

When the germs along the edge of the piece of a sutured manifold are onto and the piece is taut,
both parts of the edge carry the fundamental group of the piece, so both sides of the sutures carry
that of the manifold, which is then a product.

## Main results

* `FarFloer.Sutured.isProduct_of_isGermOnto`
-/

noncomputable section

open Set Filter Topology Function Manifold
open Canon Canon.Sutured FarFloer.FibredDetection
open scoped Manifold ContDiff unitInterval

namespace FarFloer.Sutured

open _root_.Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o}
  {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {P : Piece N} {e : M → N}

/-- **A product from onto germs.**  A connected irreducible balanced sutured manifold with a taut
model piece whose germs along the edge are onto is a product. -/
theorem isProduct_of_isGermOnto [ConnectedSpace M] [SigmaCompactSpace N] (hb : γ.IsBalanced)
    (hM : Manifold3.IsIrreducible M) (hN : IsOrientableManifold 3 N) (hm : γ.IsPieceModel P e)
    (hP : P.IsTaut) (hg : IsGermOnto P.height P.sign) : γ.IsProduct := by
  have hT := hb.tori_eq_empty
  obtain ⟨x₀, -, hx₀⟩ := hb.1 (Classical.arbitrary M)
  obtain ⟨z, -, hz⟩ := hm.hasEdgeSutures hb (e x₀) (hm.image_boundary.subset ⟨x₀, hx₀, rfl⟩)
  have hne : P.sutures.Nonempty := ⟨z, hz⟩
  have hrm := hP.discsRetreat_rMinus_diff_filled hN hne
  have hrp := hP.discsRetreat_rPlus_diff_filled hN hne
  rw [hm.filled_eq, sdiff_empty] at hrm hrp
  obtain ⟨h1, h2⟩ := isGroupoidOnto_parts_of_isGermOnto P hg
  have hside := isPathConnected_side P
  obtain ⟨hcP, hπP⟩ := bijective_map_of_part hm.isEmbedding hm.range_eq hm.image_boundary
    (hm.isSideOfPiece_rPlus hT) (fun i p => by
      rw [hm.sign_collar, one_mul, one_mul, (Profile.sign_saturate p.2).2.1])
    (S := P.rPlus) (by simp [Piece.rPlus]) (h2.isPathConnected hside)
    fun h x => ⟨injective_map_inclusion_of_discsRetreat hrp h x, h2.surjective_map x⟩
  obtain ⟨hcM, hπM⟩ := bijective_map_of_part hm.isEmbedding hm.range_eq hm.image_boundary
    (hm.isSideOfPiece_rMinus hT) (fun i p => by
      rw [hm.sign_collar, neg_one_mul, neg_one_mul, neg_nonneg, neg_nonneg,
        (Profile.sign_saturate p.2).2.2])
    (S := P.rMinus) (by simp [Piece.rMinus]) (h1.isPathConnected hside)
    fun h x => ⟨injective_map_inclusion_of_discsRetreat hrm h x, h1.surjective_map x⟩
  exact isProduct_of_bijective_map γ hb hM hcP hcM hπP hπM

end FarFloer.Sutured

end
