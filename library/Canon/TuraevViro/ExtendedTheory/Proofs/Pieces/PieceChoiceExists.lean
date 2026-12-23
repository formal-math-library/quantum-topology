/-
The existence of a choice of pieces.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedInsertion
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.StructuralVectors

/-!
# Choices of pieces exist

Every sentence in the circle has a piece of its value, two pieces with a common curve have a piece
glued along the prism over it, which is a glued piece with the bands of the middle letters, and
two pieces have a union.  With unit vectors on cylinders the structure symbols get the moved units
as their vectors, which do not vanish when the units do not.

## Main results

* `exists_pieceChoice`: **a choice of pieces exists**, its symbols carrying moved units.
* `PieceChoice.structuralVec_ne_zero`: moved units of non-zero units are not zero.
-/

universe w v u

open Function CategoryTheory Bicategory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open TuraevViro.Excision
open Oriented.CobBicat
open BordismPresentation.Surfaces (circles)
open BordismPresentation.Generation (valueBordism)

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

open TwoBordism (Class)

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1}}
  {A₀ : MarkedCurve circle} {κ : CircleColours k C} (U : UnitVectors A₀ r κ)
  (D : {D : k // TensorCat.IsGlobalDimension k C D})
  {G₁ : FreeMonoidalCategory PUnit.{1} → FreeMonoidalCategory PUnit.{1} → Type}
  (m : ∀ {a b : FreeMonoidalCategory PUnit.{1}}, G₁ a b →
    ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a ⟶
      (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b))

open Classical in
/-- **A choice of pieces exists**, its structure symbols carrying the moved units. -/
theorem exists_pieceChoice :
    ∃ P : PieceChoice A₀ m r κ,
      (∀ {a b : FreeMonoidalCategory PUnit.{1}} (x : BinaryWord₁.Symbol PUnit.{1} a b)
        (X : WordColour κ.Colour a),
        P.symVec x X = P.structuralVec U D (.word (.sym x)) trivial X) ∧
      ∀ {a b : FreeMonoidalCategory PUnit.{1}} (x : BinaryWord₁.Symbol PUnit.{1} a b)
        (Y : WordColour κ.Colour b),
        P.symInvVec x Y = P.structuralVec U D (.word (.symInv x)) trivial Y := by
  let piece : ∀ {a b : FreeMonoidalCategory PUnit.{1}} (s : BinarySentence G₁ a b),
      SentencePiece A₀ m s := fun _ => (nonempty_piece _ _ _).some
  have hj : ∀ {a b c : FreeMonoidalCategory PUnit.{1}} (t : BinarySentence G₁ b c)
      (s : BinarySentence G₁ a b), ∃ R gA gR, Piece.IsPrismPiece R (piece s) (piece t)
        (glueL _ _ ∘ glueL _ _) (glueR _ _)
        (glueL _ _ ∘ glueR _ (BordismB.cylinder (circles b))) gA gR := fun t s =>
    Piece.exists_isPrismPiece (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) (piece s)
      (piece t)
  choose joined gA gR hR using @hj
  have hu : ∀ {a b a' b' : FreeMonoidalCategory PUnit.{1}} (s : BinarySentence G₁ a b)
      (t : BinarySentence G₁ a' b'), ∃ V i₁ i₂, Piece.IsUnion V (piece s) (piece t) i₁ i₂ :=
    fun s t => Piece.exists_isUnion (piece s) (piece t)
  choose united left right hV using @hu
  let P₀ : PieceChoice A₀ m r κ :=
    { piece := piece
      joined := joined
      isPrismPiece := fun t s => ⟨_, _, hR t s⟩
      united := united
      left := left
      right := right
      isUnion := hV
      symVec := fun _ _ => 0
      symInvVec := fun _ _ => 0 }
  refine ⟨{ P₀ with
      symVec := fun x X => P₀.structuralVec U D (.word (.sym x)) trivial X
      symInvVec := fun x Y => P₀.structuralVec U D (.word (.symInv x)) trivial Y },
    fun _ _ => rfl, fun _ _ => rfl⟩

variable {m} (P : PieceChoice A₀ m r κ) (hD₀ : D.1 ≠ 0)

include hD₀ in
/-- **A moved unit of a non-zero unit is not zero.** -/
theorem PieceChoice.structuralVec_ne_zero {a b : FreeMonoidalCategory PUnit.{1}}
    (s : BinarySentence G₁ a b) (h : IsStructural s) (X : WordColour κ.Colour a)
    (hX : U.vec a X ≠ 0) : P.structuralVec U D s h X ≠ 0 := by
  intro h0
  apply hX
  have h1 : U.moved _ _ (letterColour_some s h X) = 0 :=
    ((U.movedPiece (structuralTight _ s h) ⟨structuralCorrespondence s h⟩).valueEquiv k r D
      (P.piece s) _ _ hD₀ (structuralDiffeo _ m s h).symm).injective
      (h0.trans (map_zero _).symm)
  exact (Piece.moveVector k _ _ _ _).injective (h1.trans (map_zero _).symm)

end ShortProofs.TuraevViroExtended.Pieces

end
