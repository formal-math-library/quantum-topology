/-
The homomorphism of a modular category out of a componentwise-signature bordism bicategory.
-/
import Canon.Lemmas.BordismPresentation.Generation.Assembly.Carried
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.BubbleAnomaly
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.CircleCompare
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.GoodStructure
import Canon.Lemmas.BordismPresentation.Signature.Model.Proofs.RelationsHold
import Canon.Lemmas.BordismPresentation.Signature.Proofs.CircleModel.Faithful
import Canon.Lemmas.BordismPresentation.Signature.Proofs.CircleModel.Reach
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Homomorphism

/-!
# The homomorphism on the bordism bicategory with the category on the circle

The model of the data of a circle in a componentwise-signature bordism bicategory reaches
everything and is faithful, as the anomaly has signature `-1` on the cylinder.  So a modular
category and a root give a homomorphism, with the category itself on every circle compared with
the given one.

## Main results

* `SignatureTheory.reaches_circleData`: the model of the data reaches everything.
* `SignatureTheory.exists_circleHomomorphism`: the homomorphism.
-/

universe w₂ v₂ u₂ v u

open CategoryTheory Bicategory TensorCat Bordism BordismB BordismB.CSig
open scoped CategoryTheory.Prod

noncomputable section

namespace BordismPresentation.SignatureTheory

open Signature Model Classification FinSemisimpleLinCat DeligneSymMonBicat
  ModularObjectOfCategory RibbonGen₂

variable {B : ComponentwiseSignatureBordismBicategory} {D : ModularObjectData B.toSymMonBicat}
  {I : BuildInput} {hx : (B.obj D.obj).manifold = circleObj}
  {em : B.cells.bord (B.cells.obj_tensor_eq hx hx) hx D.mul ≅ I.data.mul}
  {ec : B.cells.bord hx (B.cells.obj_tensor_eq hx hx) D.comul ≅ I.data.comul}
  {eu : B.cells.bord B.cells.obj_unit_eq hx D.unit ≅ I.data.unit}
  {ee : B.cells.bord hx B.cells.obj_unit_eq D.counit ≅ I.data.counit}
  (hG : IsGoodData D) (hF : ForwardsData B.cells D I hx em ec eu ee) (hI : I.IsCircleInput)
  (hcmp : AreDiffeoComparisons D I hx em ec eu ee) (hD : D.IsModular)

include hG hF hI hcmp

/-- The anomaly on the cylinder has a representative of signature `-1`. -/
theorem exists_anomaly_signature :
    ∃ x : TwoHom (B.hom (𝟙 D.obj)) (B.hom (𝟙 D.obj)),
      TwoClass.mk x = B.hom₂ (dataValue D anomalyCylinder.{0}) ∧
        Manifold.IsSignature 1 (x.bounding.orientation.restrictOpens ⊤) (-1) := by
  have e : dataValue D anomalyCylinder.{0} = D.bubble D.twist.hom (𝟙 _) :=
    dataValue_bubble D _ _
  obtain ⟨x, hx₀⟩ := Quot.exists_rep (B.hom₂ (dataValue D anomalyCylinder.{0}))
  exact ⟨x, hx₀, hG.isSignature_bubble_twist
    (fun a b => weightsDetermine (B.obj a) (B.obj b)) (hasGoodStructureCells B) hF hI hcmp
    (hx₀.trans (congrArg B.hom₂ e))⟩

/-- Paragraphs with one value in the model of the data have one value in every model. -/
theorem paragraph_eq_circleData {N : SymMonBicat.{w₂, v₂, u₂}}
    (φ : braidedPresentation.{0}.Model N)
    {a b : FreeMonoidalCategory braidedPresentation.{0}.gen₀}
    {f g : BinarySentence braidedPresentation.{0}.gen₁ a b}
    (p q : Paragraph braidedPresentation.{0}.gen₂ f g)
    (h : (modularModelOfData D hD).paragraph p = (modularModelOfData D hD).paragraph q) :
    φ.paragraph p = φ.paragraph q :=
  let ⟨_, hx₀, hsig⟩ := exists_anomaly_signature hG hF hI hcmp
  hF.paragraph_eq hI hD hx₀ isUnit_one.neg hsig φ h

/-- The homomorphism of the model of the data reaches all objects, 1-cells and 2-cells. -/
theorem reaches_circleData :
    (∀ c : B.toSymMonBicat.carrier, ∃ x : braidedPresentation.{0}.freeQuotient.carrier,
      Nonempty (Bicategory.Equivalence (((freeCoordinates braidedPresentation.{0}).homomorphism
        (modularModelOfData D hD)).obj x) c)) ∧
    (∀ (x y : braidedPresentation.{0}.freeQuotient.carrier)
      (g : ((freeCoordinates braidedPresentation.{0}).homomorphism
          (modularModelOfData D hD)).obj x ⟶
        ((freeCoordinates braidedPresentation.{0}).homomorphism
          (modularModelOfData D hD)).obj y),
      ∃ f : x ⟶ y, Nonempty (((freeCoordinates braidedPresentation.{0}).homomorphism
        (modularModelOfData D hD)).map f ≅ g)) ∧
    ∀ (x y : braidedPresentation.{0}.freeQuotient.carrier) (f g : x ⟶ y)
      (c : ((freeCoordinates braidedPresentation.{0}).homomorphism
          (modularModelOfData D hD)).map f ⟶
        ((freeCoordinates braidedPresentation.{0}).homomorphism
          (modularModelOfData D hD)).map g),
      ∃ η : f ⟶ g, ((freeCoordinates braidedPresentation.{0}).homomorphism
        (modularModelOfData D hD)).map₂ η = c := by
  have hW := carriesTo_freeCoordinates braidedPresentation.{0} (modularModelOfData D hD)
  obtain ⟨hobj, hhom⟩ := reaches_of_circleComparisons hx em ec eu ee hI
    (invertibleOverCylinders_bicategory B) (bijective_word_freeModel _).2 hW
  obtain ⟨x, hx₀, hsig⟩ := exists_anomaly_signature hG hF hI hcmp
  exact ⟨hobj, hhom, Generation.exists_map₂_eq_of_carriesTo (isBiequivalence_freeModel _) hW
    fun f g γ => hF.exists_paragraph_eq hI hD hx₀ isUnit_one.neg hsig γ⟩

/-- **The homomorphism of a modular category and a root out of a bordism bicategory.**  For
data over a circle pseudomonoid `P₀`, a modular category `C` and a square root of its dimension
give a model on `C`, a homomorphism `Z` equivalent to it after the homomorphism of the data, and
`Z` has the category `C` on every circle pseudomonoid. -/
theorem exists_circleHomomorphism {P₀ : BalancedPseudomonoid B.toSymMonBicat}
    (hext : ExtendsPseudomonoid D P₀) (hP₀ : B.IsCirclePseudomonoid P₀)
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    (hC : TensorCat.IsModular ℂ θ) {d : ℂ} (hd : d ^ 2 = premodularDim ℂ θ)
    (V : DeligneSymMonBicat.{0, v, u} ℂ) :
    haveI := hC.1.1
    ∃ (K : V.BraidedCells (linCatObject ℂ C))
      (cop : linCatObject ℂ C ⟶ V.monoidal.tensorObj (linCatObject ℂ C) (linCatObject ℂ C))
      (cap : linCatObject ℂ C ⟶ V.monoidal.tensorUnit.unit)
      (adjm : K.m.functor ⊣ cop.functor) (adje : K.e.functor ⊣ cap.functor)
      (tA : LinearTrace ℂ C)
      (t₂ : LinearTrace ℂ (V.monoidal.tensorObj (linCatObject ℂ C) (linCatObject ℂ C)).carrier)
      (t₁ : LinearTrace ℂ V.monoidal.tensorUnit.unit.carrier)
      (φ : braidedPresentation.{0}.Model V.toSymMonBicat)
      (Z : SymmetricMonoidalHomomorphism B.toSymMonBicat V.toSymMonBicat),
      d ≠ 0 ∧
      (∀ (x : C) (f : x ⟶ x),
        ribbonTrace θ f = (d * tA.tr x f) • 𝟙 (MonoidalCategory.tensorUnit C)) ∧
      (∀ {x y : C} (f : x ⟶ x) (g : y ⟶ y),
        t₂.tr (V.box.pure (C := linCatObject ℂ C) (D := linCatObject ℂ C) x y)
            (V.box.pureHom f g) = tA.tr x f * tA.tr y g) ∧
      (∀ a : ℂ, t₁.tr V.unitObj (a • 𝟙 V.unitObj) = a) ∧
      (data K θ adjm adje tA t₂ t₁).IsModular ∧
      BalancedPseudomonoid.HexagonLaw' V.symmetric.hexagonators K.m K.α K.c ∧
      (data K θ adjm adje tA t₂ t₁).bubble (twistCell θ).hom (𝟙 _) =
        (TensorCat.gaussSum ℂ θ 1 / d) • 𝟙 (𝟙 (linCatObject ℂ C)) ∧
      φ.braidedData = data K θ adjm adje tA t₂ t₁ ∧
      (((freeCoordinates braidedPresentation.{0}).homomorphism
          (modularModelOfData D hD)).comp Z).IsEquivalentTo
        ((freeCoordinates braidedPresentation.{0}).homomorphism φ) ∧
      ∀ P : BalancedPseudomonoid B.toSymMonBicat, B.IsCirclePseudomonoid P →
        V.IsBalancedCategoryOfImage Z P C θ := by
  have := hC.1.1
  obtain ⟨hobj, hhom, hfull⟩ := reaches_circleData hG hF hI hcmp hD
  obtain ⟨K, cop, cap, adjm, adje, tA, t₂, t₁, φ, Z, h0, htA, ht₂, ht₁, hmod, hH, hbub, hφ, hZ⟩ :=
    exists_homomorphism hC hd V hobj hhom hfull
      (fun φ => paragraph_eq_circleData hG hF hI hcmp hD φ)
  refine ⟨K, cop, cap, adjm, adje, tA, t₂, t₁, φ, Z, h0, htA, ht₂, ht₁, hmod, hH, hbub, hφ, hZ,
    fun P hP => ?_⟩
  have hQ := cellsMake_image_of_isEquivalentTo K hφ hobj hhom hfull Z hZ
  obtain ⟨co, ce, e₁, e₂, e₁', e₂', ν, μ, ν', μ', rfl⟩ := hext
  obtain ⟨g, hg, sm, se, h⟩ := exists_cellsCompare_of_isCirclePseudomonoid B hP₀ hP
  exact isBalancedCategoryOfImage_of_cellsCompare hC.1.2.1 Z hQ hg h

end BordismPresentation.SignatureTheory
