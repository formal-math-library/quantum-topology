/-
Pieces glued along the prism over their common curve.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.GluedSum
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.Piece
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.PrismGlue

/-!
# Pieces glued along a prism

Two pieces with a common middle curve and a cylinder between them make a piece of the glued
surface: the second piece comes first, and the prism over the middle curve joins the two.

## Main definitions

* `ShortProofs.TuraevViroExtended.Pieces.Piece.IsPrismPiece`: a piece glued along a prism.

## Main results

* `Piece.exists_isPrismPiece`: two pieces have one.
-/

open Set Function BordismB DefectTQFT TuraevViro
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces.Piece

variable {L M N : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve L} {B : MarkedCurve M}
  {E : MarkedCurve N} {f : BordismB L M} {g : BordismB M N} {h : BordismB L N}

/-- The piece `R` is glued from `P` and from `Q` before it along the prism over the middle curve;
`jP`, `jQ` and `jT` are the embeddings of the three parts. -/
structure IsPrismPiece (R : Piece A E h) (P : Piece A B f) (Q : Piece B E g)
    (jP : f.carrier → h.carrier) (jQ : g.carrier → h.carrier)
    (jT : PrismSpace 1 M.carrier → h.carrier) (gA : Fin P.T.numVertices → Fin R.T.numVertices)
    (gR : Fin Q.T.numVertices → Fin R.T.numVertices) : Prop where
  prism : ShortProofs.TuraevViro.IsPrismGlued (m := 1) R.T P.T Q.T B.triangulation P.ι₁ Q.ι₀
    jP jQ jT gA gR
  ι₀_eq : R.ι₀ = gA ∘ P.ι₀
  ι₁_eq : R.ι₁ = gR ∘ Q.ι₁

/-- **Two pieces and the prism between them make a piece.** -/
theorem exists_isPrismPiece {y : BordismB L M} {i₁ : f.carrier → y.carrier}
    {i₂ : (BordismB.cylinder M).carrier → y.carrier} {j₁ : y.carrier → h.carrier}
    {j₂ : g.carrier → h.carrier} (h₁ : BordismB.IsGluing f (BordismB.cylinder M) y i₁ i₂)
    (h₂ : BordismB.IsGluing y g h j₁ j₂) (P : Piece A B f) (Q : Piece B E g) :
    ∃ (R : Piece A E h) (gA : Fin P.T.numVertices → Fin R.T.numVertices)
      (gR : Fin Q.T.numVertices → Fin R.T.numVertices),
      IsPrismPiece R P Q (j₁ ∘ i₁) j₂ (j₁ ∘ i₂) gA gR := by
  obtain ⟨C, gA, gR, hC, h0, h1⟩ := FullEndsTriangulation.exists_prismGlued h₁ h₂
    P.toFullEndsTriangulation Q.toFullEndsTriangulation B.isOfClass
  refine ⟨⟨C, fun u x => ?_⟩, gA, gR, hC, h0, h1⟩
  rw [h0, h1]
  exact hC.lt _ _

end ShortProofs.TuraevViroExtended.Pieces.Piece

end
