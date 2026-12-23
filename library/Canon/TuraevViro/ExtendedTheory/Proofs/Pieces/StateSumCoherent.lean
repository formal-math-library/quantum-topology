/-
The coherence of the state-sum system of pieces.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.PieceChoiceExists
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.StateSumAssoc
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.StateSumCanon
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.StateSumHcomp
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.StateSumSpanned
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.StateSumSquares
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.StateSumTensorator
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.StateSumUnitNaturality
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.StateSumUnits

/-!
# The coherence of the state-sum system

Let the circle have one mark and let the colours be the simple objects of the centre.  When the
vectors of the structure symbols and of their inverses are moved units and the generating cells are
classes of isomorphisms, the state-sum system of a choice of pieces has all laws of a coherent
system: the unit laws make it carry squares, which gives the naturality of the structure symbols.

## Main results

* `PieceChoice.isCoherent_system`: **the state-sum system is coherent.**
-/

universe w v u

open CategoryTheory Bicategory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces.PieceChoice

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
  (P : PieceChoice A₀ m r κ) (hD₀ : D.1 ≠ 0) {U : UnitVectors A₀ r κ}
  (hU : UnitVectors.IsUnit D hD₀ U)
  (σ₀ : κ.Colour ≃ TensorCat.SimpleClass (DrinfeldCenter C))
  (hobj : ∀ i, κ.obj i = ((σ₀ i).out : DrinfeldCenter C))
  (hdual : ∀ i, κ.dual i = (HasRightDual.rightDual (σ₀ i).out : DrinfeldCenter C))
  (hsym : ∀ {a b : FreeMonoidalCategory PUnit.{1}} (x : BinaryWord₁.Symbol PUnit.{1} a b)
    (X : WordColour κ.Colour a), P.symVec x X = P.structuralVec U D (.word (.sym x)) trivial X)
  (hsymInv : ∀ {a b : FreeMonoidalCategory PUnit.{1}} (x : BinaryWord₁.Symbol PUnit.{1} a b)
    (Y : WordColour κ.Colour b),
    P.symInvVec x Y = P.structuralVec U D (.word (.symInv x)) trivial Y)

include ht hU hobj hdual hsym hsymInv in
/-- **The state-sum system is coherent**, when the vectors of the structure symbols and of their
inverses are moved units. -/
theorem isCoherent_system : (P.system D hD₀ t₂).IsCoherent := by
  have hdim := ShortProofs.TuraevViroExtended.categoryDim_ne_zero k D.2 hD₀
  have hspan : (P.system D hD₀ t₂).IsSpanned := P.isSpanned_system hdim σ₀ hobj hdual D hD₀ t₂
    (fun x X => (hsym x X).symm ▸ P.structuralVec_ne_zero U D hD₀ _ _ X (hU.ne_zero _ X))
    (fun x Y => (hsymInv x Y).symm ▸ P.structuralVec_ne_zero U D hD₀ _ _ Y (hU.ne_zero _ Y))
  have hunit := P.act_leftUnitComp_id D t₂ hD₀ hU hdim σ₀ hobj hdual hsym
  have hright := fun {a b : FreeMonoidalCategory PUnit.{1}} => P.rightUnitComp_system D t₂ ht hD₀
    hspan (P.act_hcomp D t₂ ht hD₀) (P.assocComp D hD₀ t₂) hunit (a := a) (b := b)
  have hleft := fun {a b : FreeMonoidalCategory PUnit.{1}} => P.leftUnitComp_system D t₂ ht hD₀
    hspan (P.act_hcomp D t₂ ht hD₀) (P.assocComp D hD₀ t₂) hunit (a := a) (b := b)
  have hsq : P.CarriesSquares D hD₀ := P.carriesSquares D hD₀ U t₂ hsym hright hleft
  exact {
    act_cons := P.act_cons D t₂ ht hD₀
    act_hcomp := P.act_hcomp D t₂ ht hD₀
    act_tensor := P.act_tensor D t₂ ht hD₀
    act_ofSym_ofSymInv := P.act_ofSym_ofSymInv D t₂ ht hD₀
    act_ofSymInv_ofSym := P.act_ofSymInv_ofSym D t₂ ht hD₀
    act_id := P.act_id D t₂ hD₀
    assocComp := P.assocComp D hD₀ t₂
    rightUnitComp := hright
    leftUnitComp := hleft
    tensorator := P.tensorator_system D hD₀ t₂
    assocNat := P.assocNat_system D t₂ ht hD₀ hsq
    leftUnitNat := P.leftUnitNat_system D t₂ ht hD₀ hU hsym hsq
    rightUnitNat := P.rightUnitNat_system D t₂ ht hD₀ hU hsym hsq
    braidNat := P.braidNat_system D t₂ ht hD₀ hsq
    act_canon := P.act_canon_system D t₂ hD₀ hU hdim σ₀ hobj hdual hsym hsymInv }

end ShortProofs.TuraevViroExtended.Pieces.PieceChoice

end
