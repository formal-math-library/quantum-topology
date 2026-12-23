/-
The spine of a piece glued from three.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.Proofs.InsertionTubes
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.CutSpines
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.SeamedTreeBands
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.TwiceJoined
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.ValueColours

/-!
# The spine of a piece glued from three

Two pieces side by side, each with one outgoing circle, are glued to a third piece.  Spines of the
three pieces which hang from their circles join to a spine of the glued piece.

## Main results

* `Piece.IsPrismPiece.exists_isTwiceJoined`: **the spine of the glued piece.**
-/

universe w v u

open CategoryTheory hiding SimpleClass
open MonoidalCategory TensorCat StringNet BordismB DefectTQFT TuraevViro TuraevViro.Excision
open TuraevViro.Surfaces (bandShape bandOrder isShapeOf_bandShape)
open Set Function

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  {M N M' N' L : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M} {B : MarkedCurve N}
  {A' : MarkedCurve M'} {B' : MarkedCurve N'} {E : MarkedCurve L} {f : BordismB M N}
  {f' : BordismB M' N'} {g : BordismB (N.sum N') L} {h : BordismB (M.sum M') L}
  {P : Piece (A.sum A') (B.sum B') (f.sum f')} {P₁ : Piece A B f} {P₂ : Piece A' B' f'}
  {Q : Piece (B.sum B') E g} {R : Piece (A.sum A') E h}
  {i₁ : Fin P₁.surface.triangulation.numVertices → Fin P.surface.triangulation.numVertices}
  {i₂ : Fin P₂.surface.triangulation.numVertices → Fin P.surface.triangulation.numVertices}
  {jP : (f.sum f').carrier → h.carrier} {jQ : g.carrier → h.carrier}
  {jT : PrismSpace 1 (N.sum N').carrier → h.carrier}
  {gA : Fin P.T.numVertices → Fin R.T.numVertices}
  {gR : Fin Q.T.numVertices → Fin R.T.numVertices}
  (hU : Piece.IsUnion P P₁ P₂ i₁ i₂) (hR : Piece.IsPrismPiece R P Q jP jQ jT gA gR)
  {y : BordismB (M.sum M') (N.sum N')} {k₁ : (f.sum f').carrier → y.carrier}
  {k₂ : (BordismB.cylinder (N.sum N')).carrier → y.carrier} {j₁ : y.carrier → h.carrier}
  (hG₁ : BordismB.IsGluing (f.sum f') (BordismB.cylinder (N.sum N')) y k₁ k₂)
  (hG₂ : BordismB.IsGluing y g h j₁ jQ) (hjP : jP = j₁ ∘ k₁)
  {Γ₁ : Set P₁.complex.OrdEdge} {Γ₂ : Set P₂.complex.OrdEdge} {Γ₃ : Set Q.complex.OrdEdge}

include hU hR hG₁ hG₂ hjP

open Classical in
/-- **The spine of a piece glued from three**, joined from those of the parts. -/
theorem Piece.IsPrismPiece.exists_isTwiceJoined
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (hdual : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    {b : B.Letter} {b' : B'.Letter} (hb : ∀ x : B.Letter, x = b) (hb' : ∀ x : B'.Letter, x = b')
    (h₁ : IsHangingSpine P₁.surface.closure Γ₁) (h₂ : IsHangingSpine P₂.surface.closure Γ₂)
    (h₃ : IsHangingSpine Q.surface.closure Γ₃) :
    ∃ Γ : Set R.complex.OrdEdge,
      IsTwiceJoined R.surface.closure Γ P₂.surface.closure Γ₂ (Sum.inl b') (P.surfaceMap R gA ∘ i₂)
        P₁.surface.closure Γ₁ (Sum.inl b) (P.surfaceMap R gA ∘ i₁) Q.surface.closure Γ₃
        (Sum.inr (Sum.inr b')) (Sum.inr (Sum.inl b)) (Q.surfaceMap R gR) := by
  have hout : ∀ u, (B.sum B').letter u = Sum.inr b' →
      P.surfaceMap R gA (P.outVertex u) ∈ range (P.surfaceMap R gA ∘ i₂) := fun u hu =>
    (hU.outVertex_mem_right hu).imp fun _ hx => congrArg (P.surfaceMap R gA) hx
  obtain ⟨n₁, ι₁, -, K₁, P₁', v₁, T₁, i, c, -, -, -, Γ₁', Γ, hJ₁, hJ, hm, hside, hface, -⟩ :=
    exists_tubes_insertion_two (r := r) (hR.banded_inSuccessor hG₁ hG₂ hjP) (B.sum B').letter_mark
      R.surface.closure (hR.partClosure hG₁ hG₂ hjP)
      (fun j => bandShape Q.inSuccessor ((B.sum B').mark j))
      (fun j => bandOrder Q.inSuccessor ((B.sum B').mark j))
      (fun j => isShapeOf_bandShape Q.inSuccessor ((B.sum B').mark j))
      (fun _ => 𝟙_ (Center C)) (fun _ => (λ_ (𝟙_ (Center C))).hom) hdim hdual
      (hR.isUnion_partClosure hG₁ hG₂ hjP) hU.isSumSurface.closure.symm
      (jA := Sum.inr b') (jB := Sum.inl b) Sum.inr_ne_inl
      (fun j => by
        rcases j with x | x
        exacts [Or.inr (congrArg _ (hb x)), Or.inl (congrArg _ (hb' x))])
      (aA := Sum.inl b') (bB := Sum.inl b) (cA := Sum.inr (Sum.inr b')) (cB := Sum.inr (Sum.inl b))
      rfl rfl rfl rfl
      (fun u hu => ⟨hout u hu, mem_range_self _⟩)
      (h₂.isHangingCircle _) (h₁.isHangingCircle _) (h₃.isHangingCircle _) (h₃.isHangingCircle _)
      h₂.isFullSpine h₁.isFullSpine h₃.isFullSpine h₂.isSphereSpine h₁.isSphereSpine
      h₃.isSphereSpine
  exact ⟨Γ, n₁, ι₁, K₁, P₁', v₁, T₁, i, c, Γ₁', hJ₁, hJ, hm, hside, hface⟩

end ShortProofs.TuraevViroExtended.Pieces

end
