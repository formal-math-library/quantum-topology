/-
The vectors of structural sentences in the state-sum system.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.Units
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.UnitClosureUnion

/-!
# Canonical vectors of the state-sum system

When the vectors of the structure symbols are moved units, so are those of all sentences of
structure symbols, since moved units are closed under gluing and union.  So word symbols carry
the canonical vectors to each other, and the unit of an identity is idempotent.

## Main results

* `PieceChoice.act_canon_system`: **word symbols carry canonical vectors to canonical vectors.**
* `PieceChoice.act_leftUnitComp_id`: **the vector of an identity is idempotent.**
-/

universe w v u

open Function CategoryTheory Bicategory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open Oriented.CobBicat
open BordismPresentation.Surfaces (circles)

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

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
  {G₂ : ∀ {a b : FreeMonoidalCategory PUnit.{1}}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type}
  (t₂ : ∀ {a b : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence G₁ a b}, G₂ f g →
    ((BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m f ⟶
      (BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m g))
  {A₀ : MarkedCurve circle} [Unique A₀.Letter] {κ : CircleColours k C}
  (P : PieceChoice A₀ m r κ) (hD₀ : D.1 ≠ 0) {U : UnitVectors A₀ r κ}
  (hU : UnitVectors.IsUnit D hD₀ U)
  (hdim : PivotalCategoryB.categoryDim k (fun i : TensorCat.SimpleClass C => i.out) ≠ 0)
  (σ₀ : κ.Colour ≃ TensorCat.SimpleClass (DrinfeldCenter C))
  (hobj : ∀ i, κ.obj i = ((σ₀ i).out : DrinfeldCenter C))
  (hdual : ∀ i, κ.dual i = (HasRightDual.rightDual (σ₀ i).out : DrinfeldCenter C))
  (hsym : ∀ {a b : FreeMonoidalCategory PUnit.{1}} (x : BinaryWord₁.Symbol PUnit.{1} a b)
    (X : WordColour κ.Colour a), P.symVec x X = P.structuralVec U D (.word (.sym x)) trivial X)

namespace PieceChoice

include hU hdim hobj hdual hsym in
/-- **The vector of an identity is idempotent.** -/
theorem act_leftUnitComp_id (a : FreeMonoidalCategory PUnit.{1}) (X : WordColour κ.Colour a) :
    (P.system D hD₀ t₂).act (.ofSym (.leftUnitComp (BinarySentence.id a))) X X
        ((P.system D hD₀ t₂).glue (BinarySentence.id a) (BinarySentence.id a) X X X
          ((P.system D hD₀ t₂).symVec (.id a) X) ((P.system D hD₀ t₂).symVec (.id a) X)) =
      (P.system D hD₀ t₂).symVec (.id a) X := by
  have hi : IsStructural (BinarySentence.id (G₁ := G₁) a) := by
    show True
    trivial
  have hii : IsStructural ((BinarySentence.id (G₁ := G₁) a).comp (BinarySentence.id a)) :=
    And.intro hi hi
  let A : Oriented.CobBicat 1 := (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a
  have hcan : @Companions.IsCanonical _ _ surfaceCompanions _ _ _ _
      (structuralMarked _ m ((BinarySentence.id a).comp (BinarySentence.id a)) hii)
      (structuralMarked _ m (BinarySentence.id a) hi)
      ((BordismBicat 1).evalSymbol₂ (fun _ : PUnit.{1} => circle) m
        (.leftUnitComp (BinarySentence.id (G₁ := G₁) a))).hom :=
    inferInstanceAs (surfaceCompanions.IsCanonical (Bicategory.rightUnitor (𝟙 A)).hom)
  obtain ⟨h, e'⟩ := eq_ofDiffeo_of_isCanonical _ _
    (structuralMark_hom (fun _ : PUnit.{1} => circle) m
      ((BinarySentence.id a).comp (BinarySentence.id a)) hii)
    (structuralMark_hom (fun _ : PUnit.{1} => circle) m (BinarySentence.id a) hi) hcan
  have key := value_moved U D hD₀ (X := X) (Y := X) h
    (structuralDiffeo (fun _ : PUnit.{1} => circle) m
      ((BinarySentence.id a).comp (BinarySentence.id a)) hii)
    (structuralDiffeo (fun _ : PUnit.{1} => circle) m (BinarySentence.id a) hi)
    (P.piece ((BinarySentence.id a).comp (BinarySentence.id a))) (P.piece (BinarySentence.id a))
    ⟨structuralCorrespondence _ _⟩ ⟨structuralCorrespondence _ _⟩
    (letterColour_some ((BinarySentence.id a).comp (BinarySentence.id a)) hii X)
    (letterColour_some (BinarySentence.id a) hi X)
  have hglue := P.glue_structuralVec D hD₀ hdim σ₀ hobj hdual hU (BinarySentence.id a)
    (BinarySentence.id a) hi hi X
  have e := congrArg ((P.system D hD₀ t₂).act
    (.ofSym (.leftUnitComp (BinarySentence.id a))) X X) hglue
  refine ((congrArg (fun v => (P.system D hD₀ t₂).act
    (.ofSym (.leftUnitComp (BinarySentence.id a))) X X
      ((P.system D hD₀ t₂).glue (BinarySentence.id a) (BinarySentence.id a) X X X v v))
    (hsym (.id a) X)).trans e).trans ?_
  refine (LinearMap.congr_fun (congrArg
    ((P.piece ((BinarySentence.id a).comp (BinarySentence.id a))).value k r D
      (P.piece (BinarySentence.id a)) (κ.obj ∘ letterColour a X) (κ.dual ∘ letterColour a X)) e')
    _).trans ?_
  refine key.trans ?_
  exact (hsym (.id a) X).symm

variable (hsymInv : ∀ {a b : FreeMonoidalCategory PUnit.{1}}
  (x : BinaryWord₁.Symbol PUnit.{1} a b) (Y : WordColour κ.Colour b),
  P.symInvVec x Y = P.structuralVec U D (.word (.symInv x)) trivial Y)

include hU hdim hobj hdual hsym hsymInv in
/-- **Word symbols carry canonical vectors to canonical vectors.** -/
theorem act_canon_system {a b : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence G₁ a b}
    (x : BinaryWord₂.Symbol G₁ f g) (hx : IsWordSymbol x) (hf : IsStructural f)
    (hg : IsStructural g) (X : WordColour κ.Colour a) :
    (⟨structuralPerm f hf X,
        (P.system D hD₀ t₂).act (.ofSym x) X _ ((P.system D hD₀ t₂).canon f hf X)⟩ :
        Σ Y, (P.system D hD₀ t₂).space g X Y) =
      ⟨structuralPerm g hg X, (P.system D hD₀ t₂).canon g hg X⟩ :=
  PieceSystem.act_canon_of_units (P.system D hD₀ t₂) (fun s h X => P.structuralVec U D s h X)
    (fun x X => (hsym x X).symm) (fun x Y => (hsymInv x Y).symm)
    (fun f g hf hg X => P.glue_structuralVec D hD₀ hdim σ₀ hobj hdual hU f g hf hg X)
    (fun f g hf hg X X' => P.unionEquiv_structuralVec D hD₀ hdim σ₀ hobj hdual hU f g hf hg X X')
    x hf hg X (PieceChoice.act_structuralVec (U := U) P D t₂ hD₀ x hx hf hg X)

end PieceChoice

end ShortProofs.TuraevViroExtended.Pieces

end
