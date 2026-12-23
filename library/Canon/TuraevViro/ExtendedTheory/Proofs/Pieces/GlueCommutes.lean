/-
Gluing commutes with the values of whiskered classes of chosen pieces.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedFollows
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.WhiskeredJoined
import Canon.TuraevViro.ExtendedTheory.Proofs.Sentences.SentenceSystem

/-!
# Gluing commutes with the values of whiskered classes

The maps of a prism piece increase, cover and put the second piece first, so they are unique.  The
composites of a choice of pieces are glued by the canonical bands, so its bands follow replacements,
and the value of a whiskered class carries a glued vector to the value glued.

## Main results

* `Piece.IsPrismPiece.maps_unique`: the maps are unique.
* `glueCommutes`: gluing commutes with the values.
-/

universe v u

open Set Function CategoryTheory Bicategory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open BordismPresentation BordismPresentation.Surfaces
open ShortProofs.TuraevViroExtended.Pieces
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

/-- **The maps of a prism piece are unique.** -/
theorem Pieces.Piece.IsPrismPiece.maps_unique {M N L : BordismB.ClosedOrientedManifold 1}
    {A : MarkedCurve M} {B : MarkedCurve N} {E : MarkedCurve L} {f : BordismB M N}
    {g : BordismB N L} {h : BordismB M L} {P : Piece A B f} {Q : Piece B E g} {R : Piece A E h}
    {jP : f.carrier → h.carrier} {jQ : g.carrier → h.carrier}
    {jT : PrismSpace 1 N.carrier → h.carrier}
    {gA gA' : Fin P.T.numVertices → Fin R.T.numVertices}
    {gR gR' : Fin Q.T.numVertices → Fin R.T.numVertices}
    (hR : Piece.IsPrismPiece R P Q jP jQ jT gA gR)
    (hR' : Piece.IsPrismPiece R P Q jP jQ jT gA' gR') : gA = gA' ∧ gR = gR' := by
  have key : ∀ {gA : Fin P.T.numVertices → Fin R.T.numVertices}
      {gR : Fin Q.T.numVertices → Fin R.T.numVertices},
      Piece.IsPrismPiece R P Q jP jQ jT gA gR →
        StrictMono (Fin.addCases gR gA) ∧ range (Fin.addCases gR gA) = univ := by
    intro gA gR hR
    refine ⟨fun x y hxy => ?_, eq_univ_of_forall fun z => ?_⟩
    · induction x using Fin.addCases <;> induction y using Fin.addCases
      · simp only [Fin.addCases_left]
        exact hR.prism.strictMono_right hxy
      · simp only [Fin.addCases_left, Fin.addCases_right]
        exact hR.prism.lt _ _
      · exfalso
        simp only [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at hxy
        omega
      · simp only [Fin.addCases_right]
        exact hR.prism.strictMono_left (Fin.natAdd_lt_natAdd_iff _ |>.1 hxy)
    · rcases hR.prism.cover z with ⟨x, rfl⟩ | ⟨x, rfl⟩
      exacts [⟨Fin.natAdd _ x, Fin.addCases_right x⟩, ⟨Fin.castAdd _ x, Fin.addCases_left x⟩]
  have e : (Fin.addCases gR gA : _ → Fin R.T.numVertices) = Fin.addCases gR' gA' :=
    ((key hR).1.range_inj (key hR').1).1 ((key hR).2.trans (key hR').2.symm)
  exact ⟨funext fun x => by simpa using congrFun e (Fin.natAdd _ x),
    funext fun x => by simpa using congrFun e (Fin.castAdd _ x)⟩

variable {k : Type} [Field k] [IsAlgClosed k] {I : Model.BuildInput}
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1}}
  {A₀ : MarkedCurve circle} {κ : CircleColours k C}
  (P : PieceChoice A₀ (fun x => dataHom.{1, 1, 1, 0} I.data x) r κ)

/-- **Gluing commutes with the values of whiskered classes.** -/
theorem glueCommutes (D : {D : k // TensorCat.IsGlobalDimension k C D}) (hD₀ : D.1 ≠ 0) :
    GlueCommutes P hD₀ := by
  intro b d h s s' c X z Y v y
  refine P.value_whiskerRight_glue D hD₀ h (fun gA gR gA' gR' hR hR' => ?_) c X z Y v y
  obtain ⟨g₁, g₂, hR₁, e₁⟩ := P.exists_glued_eq h s
  obtain ⟨g₁', g₂', hR₁', e₁'⟩ := P.exists_glued_eq h s'
  obtain ⟨rfl, rfl⟩ := hR₁.maps_unique hR
  obtain ⟨rfl, rfl⟩ := hR₁'.maps_unique hR'
  rw [e₁, e₁']
  exact hR₁.glued_followsReplacements hR₁' (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _)
    rfl (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k r D

end ShortProofs.TuraevViroExtended

end
