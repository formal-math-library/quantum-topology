/-
The squares over structure symbols and the hypothesis that a choice of pieces carries them.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.StateSumAction
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.UnionRelabel
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.StructuralMarks
import Canon.Lemmas.Bordism.Oriented.BordismData

/-!
# Squares over structure symbols

An isomorphism of the values of two sentences over the diffeomorphisms of two structure symbols
gives a 2-morphism of the composites with the symbols.  A choice of pieces carries squares when the
value of each carries a glued vector of the symbol to the moved one glued with the other symbol.

## Main definitions

* `ShortProofs.TuraevViroExtended.Pieces.symbolSquare`: the 2-morphism of a square.
* `PieceChoice.CarriesSquares`: squares carry glued vectors to moved ones.
-/

universe w v u

open Function CategoryTheory Bicategory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open TuraevViro.Excision
open Oriented.CobBicat
open PreAbstractSimplicialComplex StringNet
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
  (D : {D : k // TensorCat.IsGlobalDimension k C D})
  {G₁ : FreeMonoidalCategory PUnit.{1} → FreeMonoidalCategory PUnit.{1} → Type}
  {m : ∀ {a b : FreeMonoidalCategory PUnit.{1}}, G₁ a b →
    ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a ⟶
      (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b)}
  {A₀ : MarkedCurve circle} [Unique A₀.Letter] {κ : CircleColours k C}
  (P : PieceChoice A₀ m r κ) (hD₀ : D.1 ≠ 0)

/-- The 2-morphism of a square of diffeomorphisms. -/
def squareHom {X X' Y Y' : Oriented.CobBicat 1} {φ : Tight X X'} {ψ : Tight Y Y'} {f : X ⟶ Y}
    {g : X' ⟶ Y'} (e : CoreDiffeo f g) (h : BordismB.IsOver φ.1 ψ.1 e) :
    f ≫ companion ψ ⟶ companion φ ≫ g :=
  (squareCell e h).hom

variable (m) in
/-- The 2-morphism of a square over two structure symbols between the values of the sentences. -/
def symbolSquare {a b a' b' : FreeMonoidalCategory PUnit.{1}}
    (x : BinaryWord₁.Symbol PUnit.{1} a a') (y : BinaryWord₁.Symbol PUnit.{1} b b')
    (s : BinarySentence G₁ a b) (s' : BinarySentence G₁ a' b')
    (e : CoreDiffeo ((BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m s)
      ((BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m s'))
    (he : BordismB.IsOver (symbolTight (fun _ : PUnit.{1} => circle) x).1
      (symbolTight (fun _ : PUnit.{1} => circle) y).1 e) :
    (BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m
        ((BinarySentence.word (.sym y)).comp s) ⟶
      (BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m
        (s'.comp (BinarySentence.word (.sym x))) :=
  Bicategory.whiskerLeft _
      (structuralMark (fun _ : PUnit.{1} => circle) m (.word (.sym y)) trivial).hom ≫
    squareHom e he ≫ Bicategory.whiskerRight
      (structuralMark (fun _ : PUnit.{1} => circle) m (.word (.sym x)) trivial).inv _

namespace PieceChoice

/-- **Squares carry glued vectors to moved ones**: for pieces of the two sentences of a square,
moved into one another along it, the square carries a vector glued with that of the symbol at the
outgoing end to the moved vector glued with that of the symbol at the incoming end. -/
def CarriesSquares : Prop :=
  ∀ {a b a' b' : FreeMonoidalCategory PUnit.{1}} (x : BinaryWord₁.Symbol PUnit.{1} a a')
    (y : BinaryWord₁.Symbol PUnit.{1} b b') (s : BinarySentence G₁ a b)
    (s' : BinarySentence G₁ a' b')
    (e : CoreDiffeo ((BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m s)
      ((BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m s'))
    (he : BordismB.IsOver (symbolTight (fun _ : PUnit.{1} => circle) x).1
      (symbolTight (fun _ : PUnit.{1} => circle) y).1 e)
    (_ : ∀ t p, e (BordismB.inCollar (valueBordism (fun _ : PUnit.{1} => circle) m s) (t, p)) =
      BordismB.inCollar (valueBordism (fun _ : PUnit.{1} => circle) m s')
        (t, (symbolTight (fun _ : PUnit.{1} => circle) x).1 p))
    (U : SentencePiece A₀ m s) (V : SentencePiece A₀ m s')
    (σ : Fin U.surface.triangulation.numVertices ≃ Fin V.surface.triangulation.numVertices)
    (R : IsRelabelling U.surface.closure V.surface.closure σ
      ((symbolCorrespondence y).letters.sumCongr (symbolCorrespondence x).letters)),
    (∀ s, s.image σ ∈ V.surface.triangulation.faces ↔ s ∈ U.surface.triangulation.faces) →
    (∀ (z : U.surface.triangulation.complex.stdRealization)
      (z' : V.surface.triangulation.complex.stdRealization),
      (∀ u, (z' : Fin V.surface.triangulation.numVertices → ℝ) (σ u) =
        (z : Fin U.surface.triangulation.numVertices → ℝ) u) →
      V.surface.triangulation.toHomeomorph z' = e (U.surface.triangulation.toHomeomorph z)) →
    (∀ j, ∀ d ∈ walk U.surface.closure.toMap (U.surface.closure.base.1 (Sum.inr j)),
      (d.1.2 < d.1.1 ↔ σ d.1.2 < σ d.1.1)) →
    ∀ (X : WordColour κ.Colour a) (Y : WordColour κ.Colour b) (u : colourSpace r κ U X Y),
      (P.piece ((BinarySentence.word (.sym y)).comp s)).value k r D
          (P.piece (s'.comp (BinarySentence.word (.sym x))))
          (κ.obj ∘ letterColour b' (symbolPerm y Y)) (κ.dual ∘ letterColour a X)
          (symbolSquare m x y s s' e he)
          (P.glue D hD₀ (.word (.sym y)) s X Y (symbolPerm y Y)
            (U.value k r D (P.piece s) _ _ (Class.ofDiffeo (CollarDiffeo.refl _)) u)
            (P.symVec y Y)) =
        P.glue D hD₀ s' (.word (.sym x)) X (symbolPerm x X) (symbolPerm y Y) (P.symVec x X)
          (V.value k r D (P.piece s') _ _ (Class.ofDiffeo (CollarDiffeo.refl _))
            (Piece.moveVector k ⟨r.1, r.2.1⟩ R
              (congrArg (κ.obj ∘ ·) (letterColour_symbolPerm y Y)).symm
              (congrArg (κ.dual ∘ ·) (letterColour_symbolPerm x X)).symm u))

end PieceChoice

end ShortProofs.TuraevViroExtended.Pieces

end
