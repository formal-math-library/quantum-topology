/-
The bands of glued prism pieces follow replacements, and the value of a whiskered class on them.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedInsertion
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.WhiskeredValue

/-!
# Glued prism pieces follow replacements

The bands of two glued prism pieces with one second piece intertwine the replacements of their
first pieces, so the value of a whiskered class carries a glued state of the one to the image of
the first state glued in the other.

## Main results

* `Piece.IsPrismPiece.glued_followsReplacements`: **the bands follow them.**
-/

universe s w v u

open Set Function CategoryTheory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open TuraevViro.Surfaces TuraevViro.Excision
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces.Piece.IsPrismPiece

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {M N L : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M} {B : MarkedCurve N}
  {E : MarkedCurve L} {f f' : BordismB M N} {g : BordismB N L} {h h' : BordismB M L}
  {P : Piece A B f} {P' : Piece A B f'} {Q : Piece B E g} {R : Piece A E h} {R' : Piece A E h'}
  {jP : f.carrier → h.carrier} {jP' : f'.carrier → h'.carrier} {jQ : g.carrier → h.carrier}
  {jQ' : g.carrier → h'.carrier} {jT : PrismSpace 1 N.carrier → h.carrier}
  {jT' : PrismSpace 1 N.carrier → h'.carrier}
  {gA : Fin P.T.numVertices → Fin R.T.numVertices}
  {gR : Fin Q.T.numVertices → Fin R.T.numVertices}
  {gA' : Fin P'.T.numVertices → Fin R'.T.numVertices}
  {gR' : Fin Q.T.numVertices → Fin R'.T.numVertices}
  (hR : IsPrismPiece R P Q jP jQ jT gA gR) (hR' : IsPrismPiece R' P' Q jP' jQ' jT' gA' gR')
  {y : BordismB M N} {i₁ : f.carrier → y.carrier}
  {i₂ : (BordismB.cylinder N).carrier → y.carrier} {j₁ : y.carrier → h.carrier}
  (hG₁ : BordismB.IsGluing f (BordismB.cylinder N) y i₁ i₂)
  (hG₂ : BordismB.IsGluing y g h j₁ jQ) (hjP : jP = j₁ ∘ i₁)
  {y' : BordismB M N} {i₁' : f'.carrier → y'.carrier}
  {i₂' : (BordismB.cylinder N).carrier → y'.carrier} {j₁' : y'.carrier → h'.carrier}
  (hG₁' : BordismB.IsGluing f' (BordismB.cylinder N) y' i₁' i₂')
  (hG₂' : BordismB.IsGluing y' g h' j₁' jQ') (hjP' : jP' = j₁' ∘ i₁')
  (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})

/-- **The bands of glued prism pieces follow replacements** of their first pieces. -/
theorem glued_followsReplacements :
    (hR.glued.{s} hG₁ hG₂ hjP k ⟨r.1, r.2.1⟩ r.2.2.1).FollowsReplacements r D
      (hR'.glued.{s} hG₁' hG₂' hjP' k ⟨r.1, r.2.1⟩ r.2.2.1)
      (P.surfaceMap R gA) (P'.surfaceMap R' gA') (Q.surfaceMap R gR) (Q.surfaceMap R' gR') :=
  fun hrep hb hkept => by
    obtain ⟨M₀, h₀, hsq⟩ := hR.exists_glued_square hR' hG₁ hG₂ hjP hG₁' hG₂' hjP' k r D hrep hb
    exact ⟨_, M₀, _, _, _, h₀, hkept, hsq⟩

end ShortProofs.TuraevViroExtended.Pieces.Piece.IsPrismPiece

end
