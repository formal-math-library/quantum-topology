/-
The unit laws of the state-sum system of pieces.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.UnitLaws
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.StateSumAction

/-!
# Unit laws of the state-sum system

Paragraphs act by their values, so the triangle of the constraints holds for the action.  So a
spanned system in which gluing is natural and associative and the vector of each identity sentence
is idempotent has both unit laws of composition.

## Main results

* `PieceChoice.rightUnitComp_system`, `PieceChoice.leftUnitComp_system`: **the unit laws.**
-/

universe w v u

open Function CategoryTheory Bicategory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open TuraevViro.Excision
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
  {G₂ : ∀ {a b : FreeMonoidalCategory PUnit.{1}}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type}
  (t₂ : ∀ {a b : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence G₁ a b}, G₂ f g →
    ((BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m f ⟶
      (BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m g))
  (ht : ∀ {a b : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence G₁ a b} (e : G₂ f g),
    IsDiffeoClass (t₂ e))
  {A₀ : MarkedCurve circle} [Unique A₀.Letter] {κ : CircleColours k C}
  (P : PieceChoice A₀ m r κ) (hD₀ : D.1 ≠ 0)
  (hspan : (P.system D hD₀ t₂).IsSpanned)
  (hhcomp : ∀ {a b c : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence G₁ b c}
    {f' g' : BinarySentence G₁ a b} (p : Paragraph G₂ f g) (p' : Paragraph G₂ f' g')
    (X : WordColour κ.Colour a) (z : WordColour κ.Colour b) (Y : WordColour κ.Colour c)
    (v : (P.system D hD₀ t₂).space f' X z) (w : (P.system D hD₀ t₂).space f z Y),
    (P.system D hD₀ t₂).act (p.hcomp p') X Y ((P.system D hD₀ t₂).glue f f' X z Y v w) =
      (P.system D hD₀ t₂).glue g g' X z Y ((P.system D hD₀ t₂).act p' X z v)
        ((P.system D hD₀ t₂).act p z Y w))
  (hassoc : ∀ {a b c d : FreeMonoidalCategory PUnit.{1}} (f : BinarySentence G₁ c d)
    (f' : BinarySentence G₁ b c) (f'' : BinarySentence G₁ a b) (X : WordColour κ.Colour a)
    (y : WordColour κ.Colour b) (z : WordColour κ.Colour c) (Y : WordColour κ.Colour d)
    (u : (P.system D hD₀ t₂).space f'' X y) (v : (P.system D hD₀ t₂).space f' y z)
    (w : (P.system D hD₀ t₂).space f z Y),
    (P.system D hD₀ t₂).act (.ofSym (.assocComp f f' f'')) X Y
        ((P.system D hD₀ t₂).glue (f.comp f') f'' X y Y u
          ((P.system D hD₀ t₂).glue f f' y z Y v w)) =
      (P.system D hD₀ t₂).glue f (f'.comp f'') X z Y
        ((P.system D hD₀ t₂).glue f' f'' X y z u v) w)
  (hunit : ∀ (a : FreeMonoidalCategory PUnit.{1}) (X : WordColour κ.Colour a),
    (P.system D hD₀ t₂).act (.ofSym (.leftUnitComp (BinarySentence.id a))) X X
        ((P.system D hD₀ t₂).glue (BinarySentence.id a) (BinarySentence.id a) X X X
          ((P.system D hD₀ t₂).symVec (.id a) X) ((P.system D hD₀ t₂).symVec (.id a) X)) =
      (P.system D hD₀ t₂).symVec (.id a) X)
  {a b : FreeMonoidalCategory PUnit.{1}}

namespace PieceChoice

omit [Unique A₀.Letter] hD₀ in
/-- The triangle of the constraints of composition, evaluated. -/
theorem evalParagraph_triangle {c : FreeMonoidalCategory PUnit.{1}} (f : BinarySentence G₁ b c)
    (g : BinarySentence G₁ a b) :
    (BordismBicat 1).evalParagraph (fun _ : PUnit.{1} => circle) m t₂
        (.cons (.hcomp (.idCell f) (.ofSym (.leftUnitComp g)))
          (.ofSym (.assocComp f (BinarySentence.id b) g))) =
      (BordismBicat 1).evalParagraph (fun _ : PUnit.{1} => circle) m t₂
        ((Paragraph.ofSym (.rightUnitComp f)).hcomp (.idCell g)) := by
  show (Bicategory.associator _ _ _).inv ≫
      Bicategory.whiskerRight (Bicategory.rightUnitor _).hom _ ≫ Bicategory.whiskerLeft _ (𝟙 _) =
    Bicategory.whiskerRight (𝟙 _) _ ≫ Bicategory.whiskerLeft _ (Bicategory.leftUnitor _).hom
  simp

include ht hD₀ in
/-- The triangle of the action. -/
theorem act_triangle {c : FreeMonoidalCategory PUnit.{1}} (f : BinarySentence G₁ b c)
    (g : BinarySentence G₁ a b) (X : WordColour κ.Colour a) (Y : WordColour κ.Colour c)
    (v : (P.system D hD₀ t₂).space ((f.comp (BinarySentence.id b)).comp g) X Y) :
    (P.system D hD₀ t₂).act ((Paragraph.idCell f).hcomp (Paragraph.ofSym (.leftUnitComp g))) X Y
        ((P.system D hD₀ t₂).act (.ofSym (.assocComp f (BinarySentence.id b) g)) X Y v) =
      (P.system D hD₀ t₂).act ((Paragraph.ofSym (.rightUnitComp f)).hcomp (.idCell g)) X Y v :=
  (P.act_cons D t₂ ht hD₀ _ _ X Y v).symm.trans (LinearMap.congr_fun (congrArg
    ((P.piece _).value k r D (P.piece _) _ _) (evalParagraph_triangle t₂ f g)) v)

include ht hspan hhcomp hassoc hunit in
/-- **The right unit law.** -/
theorem rightUnitComp_system (f : BinarySentence G₁ a b) (X : WordColour κ.Colour a)
    (Y : WordColour κ.Colour b) (v : (P.system D hD₀ t₂).space f X Y) :
    (P.system D hD₀ t₂).act (.ofSym (.rightUnitComp f)) X Y
      ((P.system D hD₀ t₂).glue f (BinarySentence.id a) X X Y
        ((P.system D hD₀ t₂).symVec (.id a) X) v) = v :=
  PieceSystem.rightUnitComp_of_idempotent hspan f X Y (P.act_ofSym_ofSymInv D t₂ ht hD₀)
    (P.act_id D t₂ hD₀) hhcomp hassoc (fun v => (P.act_triangle D t₂ ht hD₀ f _ X Y v).symm)
    (hunit a X) v

include ht hspan hhcomp hassoc hunit in
/-- **The left unit law.** -/
theorem leftUnitComp_system (f : BinarySentence G₁ a b) (X : WordColour κ.Colour a)
    (Y : WordColour κ.Colour b) (v : (P.system D hD₀ t₂).space f X Y) :
    (P.system D hD₀ t₂).act (.ofSym (.leftUnitComp f)) X Y
      ((P.system D hD₀ t₂).glue (BinarySentence.id b) f X Y Y v
        ((P.system D hD₀ t₂).symVec (.id b) Y)) = v := by
  have he : (BordismBicat 1).evalParagraph (fun _ : PUnit.{1} => circle) m t₂
        (.ofSym (.rightUnitComp (BinarySentence.id b))) =
      (BordismBicat 1).evalParagraph (fun _ : PUnit.{1} => circle) m t₂
        (.ofSym (.leftUnitComp (BinarySentence.id b))) := by
    show (Bicategory.leftUnitor (𝟙 _)).hom = (Bicategory.rightUnitor (𝟙 _)).hom
    rw [Bicategory.unitors_equal]
  exact PieceSystem.leftUnitComp_of_idempotent hspan f X Y (P.act_ofSym_ofSymInv D t₂ ht hD₀)
    (P.act_id D t₂ hD₀) hhcomp hassoc (P.act_triangle D t₂ ht hD₀ _ f X Y)
    ((LinearMap.congr_fun (congrArg ((P.piece _).value k r D (P.piece _) _ _) he) _).trans
      (hunit b Y)) v

end PieceChoice

end ShortProofs.TuraevViroExtended.Pieces

end
