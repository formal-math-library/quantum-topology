/-
The field theory of dimensions one, two and three of a Drinfeld centre.
-/
import Canon.Lemmas.BordismPresentation.Comparison.CentreAnomaly
import Canon.Lemmas.BordismPresentation.DeligneUnit.Structure
import Canon.Lemmas.BordismPresentation.Generation.Assembly.Final
import Canon.Lemmas.BordismPresentation.Generation.Proofs.BuiltModelMain
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Classification.Circle
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Classification.Homomorphisms
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Classification.Image
import Canon.Lemmas.BordismPresentation.Model.CircleCellsUnique
import Canon.Lemmas.BordismPresentation.Presentation.Classification.CompareId
import Canon.Lemmas.BordismPresentation.Universal.Proofs.Cancel
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Homomorphism
import Canon.TensorCat.ModularCat
import Canon.TensorCat.RibbonEquivalence

/-!
# The theory of the centre

The generators reach the whole bordism bicategory, so homomorphisms out of it are models of the
generators: a model which identifies the paragraphs of one bordism class comes from a homomorphism,
every homomorphism has an anomaly-free modular category as that of the circle, and this category,
for instance the Drinfeld centre of a spherical fusion category of nonzero dimension, determines
the homomorphism up to equivalence.

## Main results

* `BordismPresentation.Comparison.exists_isBalancedCategoryOfImage_of_faithful`: the homomorphism
  of a faithful model.
* `BordismPresentation.Comparison.exists_modularCat_isBalancedCategoryOfImage`: the modular
  category of a homomorphism.
* `BordismPresentation.Comparison.isEquivalentTo_of_isRibbonEquivalent_image`: it determines the
  homomorphism.
* `BordismPresentation.Comparison.isEquivalentTo_of_isBalancedCategoryOfImage_center`: the theory
  of the centre is unique up to equivalence.
-/

open CategoryTheory Bicategory MonoidalCategory TensorCat BordismB
open BordismPresentation.Classification

universe v u

noncomputable section

namespace BordismPresentation.Comparison

/-- The generators, as a homomorphism out of the free bicategory on them. -/
abbrev generators {I : Model.BuildInput} (hI : I.IsCircleInput) :=
  (freeCoordinates anomalyFreeModularPresentation.{0}).homomorphism
    (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data)

/-- **The generators reach everything**, objects and surfaces up to equivalence. -/
theorem reaches_generators {I : Model.BuildInput} (hI : I.IsCircleInput) :
    (∀ c : (BordismBicat 1).carrier, ∃ x, Nonempty (Bicategory.Equivalence
      ((generators hI).obj x) c)) ∧
    (∀ x y (g : (generators hI).obj x ⟶ (generators hI).obj y),
      ∃ f : x ⟶ y, Nonempty ((generators hI).map f ≅ g)) ∧
    ∀ x y (f g : x ⟶ y) (c : (generators hI).map f ⟶ (generators hI).map g),
      ∃ a : f ⟶ g, (generators hI).map₂ a = c :=
  Generation.reaches_of_carriesTo (isBiequivalence_freeModel _) (bijective_word_freeModel _).2
    (carriesTo_freeCoordinates _ _) rfl
    (heq_of_eq (Generation.classOf_mul hI)) (heq_of_eq (Generation.classOf_comul hI))
    (heq_of_eq (Generation.classOf_unit hI)) (heq_of_eq (Generation.classOf_counit hI))
    fun f g x => Generation.exists_paragraph_eq_builtModel hI hI.isAnomalyFree_data f g x

variable {k : Type} [Field k] {V : FinSemisimpleLinCat.DeligneSymMonBicat.{0, v, u} k}

/-- **The homomorphism of a faithful model.**  A model which identifies the paragraphs of one
bordism class makes the category of a circle for some homomorphism. -/
theorem exists_isBalancedCategoryOfImage_of_faithful
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {I : Model.BuildInput} (hI : I.IsCircleInput)
    (ψ : anomalyFreeModularPresentation.{0}.Model V.toSymMonBicat)
    (hψ : IsCategoryOfData V (dataOfModel ψ) C θ)
    (hfaithful : ∀ {a b : FreeMonoidalCategory anomalyFreeModularPresentation.{0}.gen₀}
      {f g : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ a b}
      (p q : Paragraph anomalyFreeModularPresentation.{0}.gen₂ f g),
      (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).paragraph p =
        (modelOfData.{1, 1, 1, 0} I.data hI.isAnomalyFree_data).paragraph q →
      ψ.paragraph p = ψ.paragraph q) :
    ∃ Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat,
      V.IsBalancedCategoryOfImage Z (circlePseudomonoid hI) C θ := by
  obtain ⟨hobj, hhom, hfull⟩ := reaches_generators hI
  obtain ⟨Q, J, hJ⟩ := Universal.exists_presentation_of_reaches hobj hhom hfull
  obtain ⟨Z, hZ⟩ := Universal.exists_comp_isEquivalentTo_of_carriesTo (isBiequivalence_freeModel _)
    (bijective_word_freeModel _).2 (carriesTo_freeCoordinates _ _) (carriesTo_freeCoordinates _ ψ)
    hobj hhom hfull hfaithful
  exact ⟨Z, hψ.1, (cellsMake_image_iff hJ Z hZ).1 hψ.2⟩

/-- **The model of a homomorphism** makes the same categories. -/
theorem exists_model_of_homomorphism {I : Model.BuildInput} (hI : I.IsCircleInput)
    (Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat) :
    ∃ φ : anomalyFreeModularPresentation.{0}.Model V.toSymMonBicat,
      ((generators hI).comp Z).IsEquivalentTo ((freeCoordinates _).homomorphism φ) ∧
      ∀ (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
        [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C),
        V.IsBalancedCategoryOfImage Z (circlePseudomonoid hI) C θ ↔
          IsCategoryOfData V (dataOfModel φ) C θ := by
  obtain ⟨hobj, hhom, hfull⟩ := reaches_generators hI
  obtain ⟨Q, J, hJ⟩ := Universal.exists_presentation_of_reaches hobj hhom hfull
  obtain ⟨φ, hφ⟩ := exists_isEquivalentTo_freeCoordinates _ ((generators hI).comp Z)
  exact ⟨φ, hφ, fun C _ _ _ _ _ θ => and_congr_right fun _ => (cellsMake_image_iff hJ Z hφ).symm⟩

/-- The category that a homomorphism makes of one circle pseudomonoid is the one it makes of
every circle pseudomonoid. -/
theorem isBalancedCategoryOfImage_of_isCirclePseudomonoid
    {Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat}
    {P P' : BalancedPseudomonoid (BordismBicat 1)}
    (hP : (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P)
    (hP' : (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P')
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} (h : V.IsBalancedCategoryOfImage Z P C θ) :
    V.IsBalancedCategoryOfImage Z P' C θ := by
  obtain ⟨I, hI, rfl⟩ := exists_eq_circlePseudomonoid hP
  obtain ⟨I', hI', rfl⟩ := exists_eq_circlePseudomonoid hP'
  obtain ⟨e, d, cα, cl, cr, cc, ct⟩ := hI.exists_conj hI'
  exact SignatureTheory.isBalancedCategoryOfImage_of_cellsCompare h.1 Z h.2
    (g := 𝟙 Model.circleObj)
    ⟨𝟙 Model.circleObj, ⟨(Bicategory.leftUnitor (𝟙 Model.circleObj)).symm⟩,
      ⟨Bicategory.leftUnitor (𝟙 Model.circleObj)⟩⟩
    (cellsCompare_id (BordismBicat 1) e d cα cl cr cc ct)

variable [IsAlgClosed k] {P : BalancedPseudomonoid (BordismBicat 1)}
  (hP : (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P)

include hP

/-- **The modular category of a homomorphism.**  Every homomorphism has an anomaly-free modular
category as its category of the circle. -/
theorem exists_modularCat_isBalancedCategoryOfImage
    (Z : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat) :
    ∃ C : ModularCat.{0, v, u} k, IsAnomalyFree k C.twist ∧
      V.IsBalancedCategoryOfImage Z P C.carrier C.twist := by
  obtain ⟨I, hI, rfl⟩ := exists_eq_circlePseudomonoid hP
  obtain ⟨φ, -, h⟩ := exists_model_of_homomorphism hI Z
  obtain ⟨C, hC, hd⟩ := exists_modularCat_of_data V (dataOfModel φ) (isAnomalyFree_dataOfModel φ)
  exact ⟨C, hC, (h _ _).2 hd⟩

/-- **Homomorphisms with ribbon equivalent categories of the circle are equivalent.** -/
theorem isEquivalentTo_of_isRibbonEquivalent_image {C C' : ModularCat.{0, v, u} k}
    (h : IsRibbonEquivalent k C.twist C'.twist)
    {Z Z' : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat}
    (hZ : V.IsBalancedCategoryOfImage Z P C.carrier C.twist)
    (hZ' : V.IsBalancedCategoryOfImage Z' P C'.carrier C'.twist) : Z.IsEquivalentTo Z' := by
  obtain ⟨I, hI, rfl⟩ := exists_eq_circlePseudomonoid hP
  obtain ⟨hobj, hhom, hfull⟩ := reaches_generators hI
  obtain ⟨φ, hφ, hC⟩ := exists_model_of_homomorphism hI Z
  obtain ⟨φ', hφ', hC'⟩ := exists_model_of_homomorphism hI Z'
  have e := SymmetricMonoidalHomomorphism.equivalence_isEquivalentTo
    (M := anomalyFreeModularPresentation.{0}.freeQuotient) (M' := V.toSymMonBicat)
  exact Universal.isEquivalentTo_of_comp_isEquivalentTo hobj hhom hfull (e.trans hφ (e.trans
    (isEquivalentTo_of_isRibbonEquivalent V φ φ' C C' ((hC _ _).1 hZ) ((hC' _ _).1 hZ') h)
      (e.symm hφ')))

omit hP

section Centre

universe v' u'

variable (C : Type u') [Category.{v'} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
  [IsSpherical C] [IsFusion k C] {D : k}

/-- The centre, with the twist of its pivotal structure, as modular data. -/
def centerModularCat (hD : IsGlobalDimension k C D) (hD₀ : D ≠ 0) :
    ModularCat.{0, v', max u' v'} k where
  carrier := DrinfeldCenter C
  twist := pivotalTwist (C := DrinfeldCenter C) PivotalCategoryB.pivotalIso
    PivotalCategoryB.pivotalIso_naturality
  isMultimodular := (isModular_center C hD hD₀).isMultimodular

variable (V : FinSemisimpleLinCat.DeligneSymMonBicat.{0, v', max u' v'} k)

/-- **The theory of the centre is unique.**  Two homomorphisms with the centre as their category
on a circle are equivalent. -/
theorem isEquivalentTo_of_isBalancedCategoryOfImage_center (hD : IsGlobalDimension k C D)
    (hD₀ : D ≠ 0) {P : BalancedPseudomonoid (BordismBicat 1)}
    (hP : (BordismBicat.monoidalCells 1).IsCirclePseudomonoid P)
    {Z Z' : SymmetricMonoidalHomomorphism (BordismBicat 1) V.toSymMonBicat}
    (hZ : V.IsBalancedCategoryOfImage Z P (DrinfeldCenter C)
      (pivotalTwist (C := DrinfeldCenter C) PivotalCategoryB.pivotalIso
        PivotalCategoryB.pivotalIso_naturality))
    (hZ' : V.IsBalancedCategoryOfImage Z' P (DrinfeldCenter C)
      (pivotalTwist (C := DrinfeldCenter C) PivotalCategoryB.pivotalIso
        PivotalCategoryB.pivotalIso_naturality)) :
    Z.IsEquivalentTo Z' :=
  isEquivalentTo_of_isRibbonEquivalent_image hP (C := centerModularCat C hD hD₀)
    (.refl _ (isModular_center C hD hD₀).isMultimodular.2.1) hZ hZ'

end Centre

end BordismPresentation.Comparison

end
