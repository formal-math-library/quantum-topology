/-
The state sum of a whiskered class between pieces glued onto one piece.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Horizontal.PrismKept
import Canon.Lemmas.ShortProofs.TuraevViro.Horizontal.Proofs.ExactBanded
import Canon.Lemmas.ShortProofs.TuraevViro.Horizontal.Proofs.WhiskeredSquare
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.Proofs.EndPoints
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedPiece

/-!
# Whiskered classes between glued pieces

Two pieces glued along a prism from different first pieces and one second piece are exchanged by
whiskered classes: when the bent surfaces are gluings of those of the first pieces and of one
bordism made of the second piece and of the prism, the state sum of the whiskered class is that
of a cylinder followed by the map of a replacement of the first piece, under which the banded
surfaces agree.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.Piece.IsPrismPiece.exists_whiskered`: **the state sum.**
-/

universe w v u

open Set Function CategoryTheory MonoidalCategory BordismB DefectTQFT TensorCat TuraevViro
open TuraevViro.Excision TuraevViro.Surfaces
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces.Piece

open TwoBordism (Class)

variable {M N : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M} {B : MarkedCurve N}
  {f : BordismB M N} (P : Piece A B f)

/-- A vertex of the outgoing curve is at its point of the outgoing circles. -/
theorem isCirclePoint_outVertex (u : Fin B.triangulation.numVertices) :
    P.surface.IsCirclePoint (stdSimplex.vertex (P.outVertex u))
      (Sum.inl (B.triangulation.toHomeomorph (B.triangulation.complex.vertex u))) := by
  let y := B.triangulation.complex.vertex u
  have hs := B.triangulation.complex.realization_subset_stdSimplex y.2
  have h := ShortProofs.TuraevViro.isCirclePoint_outgoing (A := P.toFullEndsTriangulation)
    P.surface_triangulation y hs
  rw [show (⟨y, hs⟩ : stdSimplex ℝ (Fin B.triangulation.numVertices)) = stdSimplex.vertex u from
    Subtype.ext (AbstractSimplicialComplex.coe_vertex B.triangulation.complex u),
    stdSimplex.map_vertex] at h
  exact h

namespace IsPrismPiece

variable {L : BordismB.ClosedOrientedManifold 1} {E : MarkedCurve L} {g : BordismB N L}
  {h h' : BordismB M L} {f' : BordismB M N} {P} {P' : Piece A B f'} {Q : Piece B E g}
  {R : Piece A E h} {R' : Piece A E h'} {jP : f.carrier → h.carrier}
  {jP' : f'.carrier → h'.carrier} {jQ : g.carrier → h.carrier} {jQ' : g.carrier → h'.carrier}
  {jT : PrismSpace 1 N.carrier → h.carrier} {jT' : PrismSpace 1 N.carrier → h'.carrier}
  {gA : Fin P.T.numVertices → Fin R.T.numVertices}
  {gR : Fin Q.T.numVertices → Fin R.T.numVertices}
  {gA' : Fin P'.T.numVertices → Fin R'.T.numVertices}
  {gR' : Fin Q.T.numVertices → Fin R'.T.numVertices}
  {l : BordismB (N.sum M.reverse) (L.sum M.reverse)}
  {a₂ : l.carrier → h.bendIn.carrier} {b₂ : l.carrier → h'.bendIn.carrier}
  {zR : g.carrier → l.carrier} {zT : PrismSpace 1 N.carrier → l.carrier}
  {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})

open Classical in
/-- **The state sum of a whiskered class** between two pieces glued onto one piece is that of a
cylinder followed by the map of a replacement under which the banded surfaces agree, the second
piece staying in place. -/
theorem exists_whiskered (hR : IsPrismPiece R P Q jP jQ jT gA gR)
    (hR' : IsPrismPiece R' P' Q jP' jQ' jT' gA' gR')
    (hA : BordismB.IsGluing f.bendIn l h.bendIn jP a₂)
    (hA' : BordismB.IsGluing f'.bendIn l h'.bendIn jP' b₂) (hQ : jQ = a₂ ∘ zR)
    (hQ' : jQ' = b₂ ∘ zR) (hT : jT = a₂ ∘ zT) (hT' : jT' = b₂ ∘ zT)
    (hcover : ∀ w, w ∈ range zR ∨ w ∈ range zT) {η : Class f.bendIn f'.bendIn}
    {W : TwoBordism f.bendIn f'.bendIn} (hW : Class.mk W = η)
    (K : CobordismTriangulation W P.surface P'.surface) :
    ∃ (X₀ : TwoBordism h.bendIn h.bendIn) (Z : CobordismTriangulation X₀ R.surface R.surface)
      (X₁ : TwoBordism h.bendIn h'.bendIn) (K₁ : CobordismTriangulation X₁ R.surface R'.surface),
      Class.mk X₀ = Class.id h.bendIn ∧
      Class.mk X₁ = Class.hcomp hA hA' η (Class.id l) ∧
      ∃ (mM : ℕ) (Mc : PreAbstractSimplicialComplex (Fin mM))
        (q : Fin R.surface.triangulation.numVertices → Fin mM)
        (q' : Fin R'.surface.triangulation.numVertices → Fin mM)
        (g₀ : Fin K.triangulation.numVertices → Fin mM)
        (hrep : IsReplacement K.relative R.surface.closure R'.surface.closure Mc
          (P.surfaceMap R gA) (P'.surfaceMap R' gA') q q' g₀),
        (∀ Y : (E.sum A.reverse).Letter → Center C, K₁.relative.map k Y r D =
          hrep.partialMap k Y r D ∘ₗ Z.relative.map k Y r D) ∧
        (∀ y, q (Q.surfaceMap R gR y) = q' (Q.surfaceMap R' gR' y)) ∧
        IsBandedReplacement P.complex P'.complex (P.surfaceMap R gA) (P'.surfaceMap R' gA') q q'
          R.complex R.orderings
          (imageUnion P.complex Q.complex (P.surfaceMap R gA) (Q.surfaceMap R gR))
          (P.surfaceMap R gA ∘ P.outVertex) (Q.surfaceMap R gR ∘ Q.inVertex)
          R'.complex R'.orderings
          (imageUnion P'.complex Q.complex (P'.surfaceMap R' gA') (Q.surfaceMap R' gR'))
          (P'.surfaceMap R' gA' ∘ P'.outVertex) (Q.surfaceMap R' gR' ∘ Q.inVertex) := by
  have hp := hR.isPrismGlued
  have hp' := hR'.isPrismGlued
  obtain ⟨Kl, iR, iR', hiR, hiR', hiRU, hiR'U, hiRp, hiR'p, hlow, hlow', hY, -⟩ :=
    hp.exists_keptPart hp' hA.continuous_right hA.injective_right hQ hQ' hT hT' hcover
      P.isRim_outVertex.strictMono P'.isRim_outVertex.strictMono
  obtain ⟨X, hX, Z, K₁, mM, Mc, q, q', g₀, hrep, φ, pM, hc, hkept, hswap⟩ :=
    exists_whiskered_square hA hA' W K (SurfaceTriangulation.AgreeOnCircles.refl R.surface)
      R.isChordFree_surface.haveNoCommonChord hp.strictMono_left
      (fun s hs => (hp.faces_iff _).2 (Or.inl ⟨s, hs, rfl⟩)) hp.point_left hR.full_left
      hiR hiRU hiRp hlow hp'.strictMono_left
      (fun s hs => (hp'.faces_iff _).2 (Or.inl ⟨s, hs, rfl⟩)) hp'.point_left hiR' hiR'U hiR'p
      hlow'
  subst hW
  have hkeptQ : ∀ y, q (Q.surfaceMap R gR y) = q' (Q.surfaceMap R' gR' y) := fun y => by
    obtain ⟨v, hv, hv'⟩ := hY y
    rw [← hv, ← hv']
    exact hkept v
  refine ⟨_, Z, X, K₁, rfl, hX, mM, Mc, q, q', g₀, hrep,
    fun Y => (hc.partialMap_comp_map k Y r D).symm, hkeptQ,
    hswap.isBandedReplacement hkeptQ (fun u => ?_) fun u => hkeptQ _⟩
  -- a vertex of the middle curve is one vertex of the cobordism
  exact (hswap.left.comp_eq _).trans ((congrArg g₀ (K.source_eq_target_of_vertex
    (P.isCirclePoint_outVertex u) (P'.isCirclePoint_outVertex u))).trans
      (hswap.right.comp_eq _).symm)

end IsPrismPiece

end ShortProofs.TuraevViroExtended.Pieces.Piece

end
