/-
The vectors of the theory of the centre as the spaces of pieces.
-/
import Canon.TuraevViro.ExtendedTheory.Proofs.Existence.PieceFaithful
import Canon.TuraevViro.ExtendedTheory.Proofs.Generators.ImageModel
import Canon.TuraevViro.ExtendedTheory.Proofs.Sentences.TreeSystem
import Canon.TuraevViro.ExtendedTheory.Proofs.Vectors.SentenceStates
import Canon.TuraevViro.ExtendedTheory.Proofs.Vectors.SentenceVectors

/-!
# The vectors of the theory of the centre

A homomorphism with the centre as the category of the circle has the state sums of the pieces as
vectors: at all sentences, with the state sums of all classes of cobordisms between the surfaces of
sentences out of the empty word.

## Main definitions

* `ShortProofs.TuraevViroExtended.PieceStates`: the vectors as the spaces of pieces.

## Main results

* `ShortProofs.TuraevViroExtended.exists_pieceStates`: the correspondence.
-/

open CategoryTheory Bicategory MonoidalCategory BordismB TensorCat TuraevViro
open BordismPresentation BordismPresentation.Model BordismPresentation.Classification
open CategoryTheory.FinSemisimpleLinCat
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

variable (D) in
/-- The state sums of classes of cobordisms between the pieces of sentences out of the empty
word. -/
abbrev pieceAction {y : FreeMonoidalCategory PUnit.{1}}
    (s s' : BinarySentence RibbonGen₁.{0} .unit y)
    (η : (BordismBicat 1).evalSentence (fun _ => I.data.obj) (dataHom.{1, 1, 1, 0} I.data) s ⟶
      (BordismBicat 1).evalSentence (fun _ => I.data.obj) (dataHom.{1, 1, 1, 0} I.data) s')
    (Y : Pieces.WordColour κ.Colour y) :
    (pieceSystem D P hD₀).space s PUnit.unit Y →ₗ[k] (pieceSystem D P hD₀).space s' PUnit.unit Y :=
  (P.piece s).value k r D (P.piece s') (κ.obj ∘ letterColour y Y)
    (κ.dual ∘ letterColour .unit PUnit.unit) η

/-- The vectors of sentences in a homomorphism as the spaces of the pieces, for the colours `d` of
the circle. -/
abbrev PieceStates (hI : I.IsCircleInput)
    (Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat)
    (d : κ.Colour → (V.imageObj Z TuraevViro.circleObj).carrier) :=
  Pieces.SentenceStates Z (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data) (fun _ => d)
    (pieceSystem D P hD₀) fun s s' η Y => pieceAction D P hD₀ s s' η Y

/-- **The vectors of the theory of the centre.** -/
theorem exists_pieceStates (hI : I.IsCircleInput)
    {Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat}
    (hZ : V.IsBalancedCategoryOfImage Z (circlePseudomonoid hI) (DrinfeldCenter C)
      (pivotalTwist (C := DrinfeldCenter C) PivotalCategoryB.pivotalIso
        PivotalCategoryB.pivotalIso_naturality))
    (σ₀ : κ.Colour ≃ TensorCat.SimpleClass (DrinfeldCenter C))
    (hS : (pieceSystem D P hD₀).IsCoherent) (hspan : (pieceSystem D P hD₀).IsSpanned)
    (hglue : GlueCommutes (D := D) P hD₀)
    (hP : ∀ M : ModularObjectData V.toSymMonBicat, M.IsAnomalyFree →
        CellsMake V (DrinfeldCenter C) (pivotalTwist (C := DrinfeldCenter C)
          PivotalCategoryB.pivotalIso PivotalCategoryB.pivotalIso_naturality) M.obj M.mul M.unit
            M.assoc M.leftUnit M.rightUnit M.braid M.twist →
          IsComparedWith P hD₀ σ₀ M) :
    ∃ (e : DrinfeldCenter C ≌ (V.imageObj Z TuraevViro.circleObj).carrier) (_ : e.functor.Additive)
      (_ : e.functor.Linear k),
      Nonempty (PieceStates P hD₀ hI Z fun i => e.functor.obj ((σ₀ i).outᘁ)) := by
  obtain ⟨M, hM, hφ, hC⟩ : ∃ (M : ModularObjectData V.toSymMonBicat) (hM : M.IsAnomalyFree),
      ((Comparison.generators hI).comp Z).IsEquivalentTo
        ((freeCoordinates _).homomorphism (modelOfData M hM)) ∧
      CellsMake V (DrinfeldCenter C) (pivotalTwist (C := DrinfeldCenter C)
        PivotalCategoryB.pivotalIso PivotalCategoryB.pivotalIso_naturality) M.obj M.mul M.unit
          M.assoc M.leftUnit M.rightUnit M.braid M.twist := by
    obtain ⟨φ, hφ, h⟩ := Comparison.exists_model_of_homomorphism hI Z
    refine ⟨dataOfModel φ, isAnomalyFree_dataOfModel φ, ?_, ((h _ _).1 hZ).2⟩
    rwa [modelOfData_dataOfModel]
  obtain ⟨E, hadd, hlin, hc, Ψ, hα, hβ, hθ⟩ := hP M hM hC
  obtain ⟨τ, hτ, hagree⟩ := exists_sentenceValues_of_action (S₀ := I.data) Ψ hS hspan
    (fun {y} s s' η Y => pieceAction D P hD₀ s s' η Y)
    (fun {y} s s' s'' η θ Y v => ((P.piece s).value_value_of_isVComp k r D hD₀ (P.piece s')
      (P.piece s'') _ _ (TwoBordism.Class.isVComp_vcomp η θ) v).symm)
    (fun _ _ _ => rfl) (fun h s s' η X Y v w => hglue h η PUnit.unit X Y v w)
  obtain ⟨γ, hγ⟩ := τ.exists_correction hI.isAnomalyFree_data hM
    (hasSimpleUnit_of_cellsMake hC (exists_eq_smul_id_center C)) (hagree ⟨.alpha, .alpha⟩ hα)
    (hagree ⟨.beta, .beta⟩ hβ) (hagree ⟨.theta, .theta⟩ hθ)
  obtain ⟨f, hf, hvec⟩ := Pieces.exists_sentenceVectors hφ
  have := isEquivalence_functor (g := f PUnit.unit) (hf PUnit.unit)
  let F : (V.imageObj Z TuraevViro.circleObj).carrier ≌ Pieces.dataCat V M :=
    (f PUnit.unit).functor.asEquivalence
  have : F.functor.Additive := inferInstanceAs (f PUnit.unit).functor.Additive
  have : F.functor.Linear k := inferInstanceAs ((f PUnit.unit).functor.Linear k)
  refine ⟨E.trans F.symm, inferInstanceAs (E.functor ⋙ F.inverse).Additive,
    inferInstanceAs ((E.functor ⋙ F.inverse).Linear k), ?_⟩
  obtain ⟨v⟩ := hvec (Pieces.dataColour V M E fun i => ((σ₀ i).outᘁ : DrinfeldCenter C))
    (fun _ i => (E.trans F.symm).functor.obj ((σ₀ i).outᘁ)) fun _ i => ⟨F.counitIso.app _⟩
  refine v.nonempty_states _ Ψ γ
    (fun s s' η => Generation.exists_paragraph_eq_builtModel hI hI.isAnomalyFree_data s s' η)
    fun s s' p Y x w hw => ?_
  refine (hτ s s' _ Y x).trans ((congrArg _ (hw.trans
    (Pieces.gaugeEquiv_apply V _ γ _ s PUnit.unit Y w))).trans ?_)
  refine Eq.trans ?_ (Pieces.gaugeEquiv_apply V _ γ _ s' PUnit.unit Y _).symm
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (fun t => w ≫ NatTrans.app t _) (hγ s s' p).symm

end ShortProofs.TuraevViroExtended

end
