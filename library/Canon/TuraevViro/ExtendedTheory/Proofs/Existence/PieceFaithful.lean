/-
Data compared with the state sums of pieces identify the paragraphs of one bordism class.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Existence.ClassComposition
import Canon.TuraevViro.ExtendedTheory.Proofs.Existence.PieceValues
import Canon.TuraevViro.ExtendedTheory.Proofs.Sentences.SentenceSystem

/-!
# Faithfulness from the state sums of pieces

The state sums of the pieces out of the empty word depend only on the classes of bordisms.  So data
in linear categories which are compared with a system of pieces, and commute with the associator,
the braiding and the twist, identify every two paragraphs which are equal in the bordism
bicategory.

## Main results

* `ShortProofs.TuraevViroExtended.dataValue_eq_of_pieceChoice`: faithfulness.
-/

open CategoryTheory Bicategory MonoidalCategory BordismB TensorCat TuraevViro
open BordismPresentation BordismPresentation.Model CategoryTheory.FinSemisimpleLinCat
open ShortProofs.TuraevViroExtended.Pieces (MarkedCurve PieceChoice CircleColours letterColour)

universe v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type} [Field k] [IsAlgClosed k]
  {V : FinSemisimpleLinCat.DeligneSymMonBicat.{0, v, max u v} k}
  {I : BuildInput} {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1}}
  {D : {D : k // TensorCat.IsGlobalDimension k C D}}
  {A₀ : MarkedCurve circle} [Unique A₀.Letter] {κ : CircleColours k C}
  (P : PieceChoice A₀ (fun x => dataHom.{1, 1, 1, 0} I.data x) r κ) (hD₀ : D.1 ≠ 0)
  {M : ModularObjectData V.toSymMonBicat} {G : PUnit.{1} → κ.Colour → Pieces.dataCat V M}
  {hc : ∀ g, Pieces.IsSimpleFamily k (G g)}

/-- **Faithfulness from the state sums of pieces.** -/
theorem dataValue_eq_of_pieceChoice (hI : I.data.IsAnomalyFree) (hM : M.IsAnomalyFree)
    (hsimple : HasSimpleUnit V M)
    (φ : Pieces.WordIso (pieceSystem D P hD₀) (Pieces.linearSystem V (fun _ => Pieces.dataCat V M)
      (dataHom.{_, _, _, 0} M) G (fun c : CylinderCell _ _ => dataHom₂ M c.1) hc))
    (hS : (pieceSystem D P hD₀).IsCoherent) (hspan : (pieceSystem D P hD₀).IsSpanned)
    (hwhisker : GlueCommutes (D := D) P hD₀)
    (halpha : φ.Commutes (Paragraph.ofGen (G₂ := CylinderCell.{0}) ⟨.alpha, .alpha⟩))
    (hbeta : φ.Commutes (Paragraph.ofGen (G₂ := CylinderCell.{0}) ⟨.beta, .beta⟩))
    (htheta : φ.Commutes (Paragraph.ofGen (G₂ := CylinderCell.{0}) ⟨.theta, .theta⟩))
    {a b : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence RibbonGen₁.{0} a b}
    (p q : Paragraph RibbonGen₂.{0} f g) (h : dataValue I.data p = dataValue I.data q) :
    dataValue M p = dataValue M q := by
  obtain ⟨τ, -, hτ⟩ := exists_sentenceValues_of_action (S₀ := I.data) φ hS hspan
    (fun {y} s s' η Y => (P.piece s).value k r D (P.piece s') (κ.obj ∘ letterColour y Y)
      (κ.dual ∘ letterColour .unit PUnit.unit) η)
    (fun {y} s s' s'' η θ Y v => ((P.piece s).value_value_of_isVComp k r D hD₀ (P.piece s')
      (P.piece s'') _ _ (TwoBordism.Class.isVComp_vcomp η θ) v).symm)
    (fun _ _ _ => rfl) (fun h s s' η X Y v w => hwhisker h η PUnit.unit X Y v w)
  exact τ.dataValue_eq hI hM hsimple (hτ ⟨.alpha, .alpha⟩ halpha) (hτ ⟨.beta, .beta⟩ hbeta)
      (hτ ⟨.theta, .theta⟩ htheta) p q h

end ShortProofs.TuraevViroExtended

end
