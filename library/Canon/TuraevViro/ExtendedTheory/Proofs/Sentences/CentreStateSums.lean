/-
The state sums of the centre: a choice of pieces, the theories and the data of the centre.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Generators.CylinderDiffeo
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.Naturality
import Canon.Lemmas.ShortProofs.TuraevViro.Staircase.Proofs.Cylinder
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TubeFamily
import Canon.TuraevViro.ExtendedTheory.Proofs.Existence.PieceFaithful
import Canon.TuraevViro.ExtendedTheory.Proofs.Generators.ImageModel
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.AlphaLaw
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.BraidAbsorption
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.BraidUnit
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.BraidValues
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GlueCommutes
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.PieceChoiceExists
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.SimpleCircleColours
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.StateSumCoherent
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.TwistPiece
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.UnitVectors
import Canon.TuraevViro.ExtendedTheory.Proofs.Trees.ScaledSystem

/-!
# The state sums of the centre

On a circle in sufficiently many equal steps, coloured by the simple objects of the centre, every
choice of pieces whose structure symbols carry moved units has a coherent system and values of pants
with the laws of the associator, the braiding and the twist.  So its state sums are the values of
all data that make the centre.  Hence every homomorphism with the centre as the balanced category of
every circle is the extended Turaev–Viro theory, and the data identify any two paragraphs of one
bordism class.

## Main results

* `ShortProofs.TuraevViroExtended.exists_centrePieces`: the choice of pieces.
* `ShortProofs.TuraevViroExtended.isExtendedTheory_of_isCircleInput`: the theories of the centre.
* `ShortProofs.TuraevViroExtended.dataValue_eq_of_cellsMake`: the data of the centre.
-/

open CategoryTheory Bicategory MonoidalCategory BordismB TensorCat TuraevViro TuraevViro.Excision
open BordismPresentation BordismPresentation.Model BordismPresentation.Classification

universe v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open Pieces

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type} [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [IsFusion k C]
  {r : {r : TensorCat.SimpleClass C → k //
    (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1}}
  {D : {D : k // TensorCat.IsGlobalDimension k C D}}
  {I : BuildInput} (hI : I.IsCircleInput)

variable (r) in
include hI in
set_option maxHeartbeats 800000 in
-- the spaces of the system are unfolded to those of the pieces
/-- **The pieces of the centre.**  Some choice of pieces, coloured by the simple objects of the
centre, with moved units at the structure symbols, has a coherent system and is compared with all
data that make the centre. -/
theorem exists_centrePieces (hD₀ : D.1 ≠ 0) :
    ∃ (A₀ : MarkedCurve circle) (_ : Unique A₀.Letter) (κ : CircleColours k C)
      (σ₀ : κ.Colour ≃ TensorCat.SimpleClass (DrinfeldCenter C)) (U : UnitVectors A₀ r κ)
      (P : PieceChoice A₀ (fun x => dataHom.{1, 1, 1, 0} I.data x) r κ),
      (∀ j, A₀.point j = (1 : Circle)) ∧ (∀ i, κ.obj i = ((σ₀ i).out : DrinfeldCenter C)) ∧
      U.IsUnit D hD₀ ∧
      (∀ {a b : FreeMonoidalCategory PUnit.{1}} (x : BinaryWord₁.Symbol PUnit.{1} a b)
        (X : WordColour κ.Colour a),
        P.symVec x X = P.structuralVec U D (.word (.sym x)) trivial X) ∧
      (pieceSystem D P hD₀).IsCoherent ∧ (pieceSystem D P hD₀).IsSpanned ∧
      ∀ (V : FinSemisimpleLinCat.DeligneSymMonBicat.{0, v, max u v} k)
        (M : ModularObjectData V.toSymMonBicat), M.IsAnomalyFree →
        CellsMake V (DrinfeldCenter C) (pivotalTwist (C := DrinfeldCenter C)
          PivotalCategoryB.pivotalIso PivotalCategoryB.pivotalIso_naturality) M.obj M.mul M.unit
            M.assoc M.leftUnit M.rightUnit M.braid M.twist →
          IsComparedWith P hD₀ σ₀ M := by
  classical
  have hdim := ShortProofs.TuraevViroExtended.categoryDim_ne_zero k D.2 hD₀
  obtain ⟨n₀, ⟨σ₀⟩⟩ := CircleColours.exists_ofSimples k (C := C) hdim
  let κ : CircleColours k C := CircleColours.ofSimples k hdim σ₀
  have hobj : ∀ i, κ.obj i = ((σ₀ i).out : DrinfeldCenter C) := fun _ => rfl
  have hdual : ∀ i, κ.dual i = (HasRightDual.rightDual (σ₀ i).out : DrinfeldCenter C) :=
    fun _ => rfl
  obtain ⟨N₁, h₁⟩ := exists_isPiecePantsValues (r := r) D (κ := κ) hI hD₀
  obtain ⟨N₂, h₂⟩ := exists_act_theta_eq_smul (r := r) D (κ := κ) hI hD₀
  obtain ⟨N₃, h₃⟩ := exists_scaledTreeValues (r := r) D κ (I := I) hD₀
  obtain ⟨n, hn₁, hn₂, hn₄, hn₃⟩ : ∃ n, N₁ ≤ n ∧ N₂ ≤ n + 1 ∧ N₃ ≤ n ∧ 3 ≤ n + 1 :=
    ⟨N₁ + N₂ + N₃ + 2, by omega, by omega, by omega, by omega⟩
  obtain ⟨U, hU⟩ := UnitVectors.exists_isUnit (r := r) (κ := κ)
    (A₀ := steppedCircle (n + 1) hn₃) D hD₀ hdim σ₀ hobj hdual
  obtain ⟨P, hsym, hsymInv⟩ := exists_pieceChoice (r := r) U D
    (fun x => dataHom.{1, 1, 1, 0} I.data x)
  obtain ⟨Φ, hΦ⟩ := h₁ n hn₁ hn₃ P σ₀ hobj hdual
  have hS : (pieceSystem D P hD₀).IsCoherent := P.isCoherent_system D _
    (isDiffeoClass_cylinderCell hI) hD₀ hU σ₀ hobj hdual hsym hsymInv
  have hne : ∀ {a b : FreeMonoidalCategory PUnit.{1}} (x : BinaryWord₁.Symbol PUnit.{1} a b)
      (X : WordColour κ.Colour a), P.symVec x X ≠ 0 := fun x X =>
    (hsym x X).symm ▸ P.structuralVec_ne_zero U D hD₀ _ _ X (hU.ne_zero _ X)
  have hne' : ∀ {a b : FreeMonoidalCategory PUnit.{1}} (x : BinaryWord₁.Symbol PUnit.{1} a b)
      (Y : WordColour κ.Colour b), P.symInvVec x Y ≠ 0 := fun x Y =>
    (hsymInv x Y).symm ▸ P.structuralVec_ne_zero U D hD₀ _ _ Y (hU.ne_zero _ Y)
  have hpair : ∀ i, κ.pairing i = (show κ.dual i ⊗ κ.obj i ⟶ 𝟙_ (Center C) from
      (eqToHom (hdual i) ⊗ₘ eqToHom (hobj i)) ≫ ε_ ((σ₀ i).out : DrinfeldCenter C)
        (HasRightDual.rightDual (σ₀ i).out : DrinfeldCenter C)) := fun i =>
    ((congrArg (· ≫ _) (id_tensorHom_id _ _)).trans
      (Category.id_comp (obj := DrinfeldCenter C) _)).symm
  obtain ⟨γ, hγ, hα⟩ := h₃ n hn₄ hn₃ P U hU σ₀ hobj hdual hpair hsym hS Φ hΦ
  refine ⟨_, inferInstance, κ, σ₀, U, P, fun _ => rfl, hobj, hU, hsym, hS,
    P.isSpanned_system hdim σ₀ hobj hdual D hD₀ _ hne hne', fun V M hM hC =>
      isComparedWith_of_scaledPantsValues hI P hD₀ σ₀ (steppedCircleInv hn₃) hobj hdual hne hne' hS
        hM hC Φ γ hγ hα ?_ ?_⟩
  · refine hΦ.apply_act_beta hD₀ fun RQ hfaces hpt i j y w => ?_
    exact P.value_absorb_glue_braid D U hD₀ hsym
      (P.value_unitIn_braid D U _ hD₀ hsym fun X Y v => hS.rightUnitComp _ X Y v) RQ hfaces hpt
      i j y w
  · exact fun i t ht => h₂ (n + 1) hn₃ hn₂ P σ₀ hobj i t ht

variable {V : FinSemisimpleLinCat.DeligneSymMonBicat.{0, v, max u v} k}

include hI in
/-- **The theories of the centre have the state sums as values.** -/
theorem isExtendedTheory_of_isCircleInput
    (Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat) (hD₀ : D.1 ≠ 0)
    (hcircle : ∀ Q : BalancedPseudomonoid (BordismBicat 1),
      (BordismBicat.monoidalCells 1).IsCirclePseudomonoid Q →
        V.IsBalancedCategoryOfImage Z Q (DrinfeldCenter C)
          (pivotalTwist (C := DrinfeldCenter C) PivotalCategoryB.pivotalIso
            PivotalCategoryB.pivotalIso_naturality)) :
    IsExtendedTheory Z C r D := by
  classical
  have hdim := ShortProofs.TuraevViroExtended.categoryDim_ne_zero k D.2 hD₀
  obtain ⟨A₀, _, κ, σ₀, -, P, hA, hobj, -, -, hS, hspan, hP⟩ := exists_centrePieces r hI hD₀
  obtain ⟨M, hM, -, hC, ⟨T⟩⟩ := exists_sentenceTransport hI Z
    (hcircle _ (isCirclePseudomonoid_circlePseudomonoid hI)) (exists_eq_smul_id_center C)
  obtain ⟨E, hadd, hlin, hc, φ, hα, hβ, hθ⟩ := hP V M hM hC
  have : E.functor.Additive := hadd
  have : E.functor.Linear k := hlin
  exact isExtendedTheory_of_pieceChoice (hI := hI) P (fun i => (σ₀ i).out) T hA hobj hD₀ φ
    (bijective_tubeGlue_evaluation k (by rwa [← PivotalCategoryB.categoryDim]) σ₀
      fun _ => Iso.refl _) (glueCommutes P D hD₀) hcircle
    (fun K Y => projector_comp_map k K.relative Y r D hD₀)
    (fun T hT => exists_cylinder_absorbed r D hD₀ T hT) hS hspan hα hβ hθ

variable (r) in
include r hI in
/-- **The data of the centre identify the paragraphs of one bordism class.** -/
theorem dataValue_eq_of_cellsMake (hD₀ : D.1 ≠ 0) {M : ModularObjectData V.toSymMonBicat}
    (hM : M.IsAnomalyFree)
    (hC : CellsMake V (DrinfeldCenter C) (pivotalTwist (C := DrinfeldCenter C)
      PivotalCategoryB.pivotalIso PivotalCategoryB.pivotalIso_naturality) M.obj M.mul M.unit
        M.assoc M.leftUnit M.rightUnit M.braid M.twist)
    {a b : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence RibbonGen₁.{0} a b}
    (p q : Paragraph RibbonGen₂.{0} f g) (h : dataValue I.data p = dataValue I.data q) :
    dataValue M p = dataValue M q := by
  obtain ⟨A₀, _, κ, σ₀, -, P, -, -, -, -, hS, hspan, hP⟩ := exists_centrePieces r hI hD₀
  obtain ⟨E, -, -, hc, φ, hα, hβ, hθ⟩ := hP V M hM hC
  exact dataValue_eq_of_pieceChoice P hD₀ hI.isAnomalyFree_data hM
    (hasSimpleUnit_of_cellsMake hC (exists_eq_smul_id_center C)) φ hS hspan (glueCommutes P D hD₀)
    hα hβ hθ p q h

end ShortProofs.TuraevViroExtended

end
